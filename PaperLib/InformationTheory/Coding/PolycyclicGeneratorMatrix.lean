module

public import PaperLib.FieldTheory.Finite.OrderCount
public import PaperLib.InformationTheory.Coding.ConstacyclicCode
public import TauCeti.InformationTheory.Coding.GeneratorParityCheck

/-!
# Polycyclic Shifts, Quotient Ideals, and Generator Matrices

Algebraic and matrix theory of right polycyclic linear codes on `Fin n` over semirings,
commutative rings, and fields: right polycyclic shifts, polynomial shift identities, quotient
ring ideal correspondence, canonical monic generator polynomials, and generator matrix
presentations.

## Main declarations

* `Coding.polycyclicShift`, `Coding.codewordToPoly_polycyclicShift`,
  `Coding.modByMonic_X_mul_codewordToPoly`, `Coding.IsPolycyclicCode`,
  `Coding.polycyclicQuotientEquiv`, `Coding.polycyclicCodeOrderIsoIdeal`,
  `Coding.existsUnique_monic_dvd_cyclicCodeOfGenPoly_eq`,
  `Coding.polycyclicCodeEquivMonicDivisors`.
* `Coding.polycyclicGeneratorMatrix`, `Coding.isGeneratorMatrix_polycyclicGeneratorMatrix`,
  `Coding.isPolycyclicCode_iff_exists_polycyclicGeneratorMatrix`,
  `Coding.exists_isPolycyclicCode_iff_exists_polycyclicGeneratorMatrix`.
-/
@[expose] public section

open Finset Matrix Polynomial TauCeti

namespace Coding

/-! ### 1. Right polycyclic shift and polynomial action -/

section PolycyclicShift

/-- The right `v`-polycyclic shift linear endomorphism on `Fin n → R` over a semiring `R`. -/
def polycyclicShift (R : Type*) [Semiring R] (n : ℕ) (v : Fin n → R) :
    (Fin n → R) →ₗ[R] (Fin n → R) where
  toFun c i :=
    (if (i : ℕ) = 0 then 0 else c ⟨(i : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩) +
    c ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero (by rintro rfl; exact Nat.not_lt_zero _ i.2))
      Nat.one_pos⟩ * v i
  map_add' c₁ c₂ := funext fun i ↦ by
    simp only [Pi.add_apply]; split_ifs
    · rw [zero_add, zero_add, zero_add, add_mul]
    · rw [add_mul, add_add_add_comm]
  map_smul' a c := funext fun i ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs
    · rw [zero_add, zero_add, mul_assoc]
    · rw [mul_add, mul_assoc]

/-- Defining equation for `polycyclicShift`. -/
theorem polycyclicShift_def (R : Type*) [Semiring R] (n : ℕ) (v : Fin n → R) :
    polycyclicShift R n v =
      { toFun := fun c i ↦
          (if (i : ℕ) = 0 then 0 else c ⟨(i : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩) +
          c ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero (by rintro rfl; exact Nat.not_lt_zero _ i.2))
            Nat.one_pos⟩ * v i
        map_add' := (polycyclicShift R n v).map_add'
        map_smul' := (polycyclicShift R n v).map_smul' } := (rfl)

/-- Coordinate evaluation of `polycyclicShift R n v`. -/
@[simp, grind =]
theorem polycyclicShift_apply {R : Type*} [Semiring R] (n : ℕ) (v c : Fin n → R) (i : Fin n) :
    polycyclicShift R n v c i =
      (if (i : ℕ) = 0 then 0 else c ⟨(i : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩) +
      c ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero (by rintro rfl; exact Nat.not_lt_zero _ i.2))
        Nat.one_pos⟩ * v i := (rfl)

/-- At coordinate `0`, `polycyclicShift R (m + 1) v c` equals `c (Fin.last m) * v 0`. -/
theorem polycyclicShift_apply_zero {R : Type*} [Semiring R] {m : ℕ} (v c : Fin (m + 1) → R) :
    polycyclicShift R (m + 1) v c 0 = c (Fin.last m) * v 0 := by
  simp only [polycyclicShift_apply, Fin.val_zero, ↓reduceIte, zero_add]; rfl

/-- At coordinate `i.succ`, `polycyclicShift R (m + 1) v c` equals
`c i.castSucc + c (Fin.last m) * v i.succ`. -/
theorem polycyclicShift_apply_succ {R : Type*} [Semiring R] {m : ℕ} (v c : Fin (m + 1) → R)
    (i : Fin m) :
    polycyclicShift R (m + 1) v c i.succ = c i.castSucc + c (Fin.last m) * v i.succ := by
  simp only [polycyclicShift_apply, Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte,
    Nat.add_sub_cancel]; rfl

/-- Specialization of `polycyclicShift` to a constacyclic shift. -/
theorem polycyclicShift_constacyclic (R : Type*) [Semiring R] (n : ℕ) (c : Rˣ) :
    polycyclicShift R n (fun i : Fin n ↦ if (i : ℕ) = 0 then (c : R) else 0) =
      constacyclicShift R n c := by
  apply LinearMap.ext; intro w; ext i
  rcases n with _ | m
  · exact Fin.elim0 i
  · rw [polycyclicShift_apply, constacyclicShift_apply]
    split_ifs with hi0
    · obtain rfl : i = 0 := Fin.ext hi0; rw [zero_add, cyclicShiftPerm_symm_zero]; rfl
    · obtain ⟨j, rfl⟩ := Fin.eq_succ_of_ne_zero (fun h ↦ hi0 (congrArg Fin.val h))
      rw [cyclicShiftPerm_symm_succ, mul_zero, add_zero]; rfl

/-- Specialization of `polycyclicShift` to the standard cyclic shift. -/
theorem polycyclicShift_cyclic (R : Type*) [Semiring R] (n : ℕ) :
    polycyclicShift R n (fun i : Fin n ↦ if (i : ℕ) = 0 then (1 : R) else 0) =
      cyclicShift R n := by
  simpa only [Units.val_one, constacyclicShift_one] using polycyclicShift_constacyclic R n 1

/-- Over a commutative ring `R` (`n ≠ 0`), `polycyclicShift R n v` multiplies `codewordToPoly c`
by `X` modulo `X ^ n - codewordToPoly v`. -/
theorem codewordToPoly_polycyclicShift {R : Type*} [CommRing R] {n : ℕ} [NeZero n]
    (v c : Fin n → R) :
    codewordToPoly (polycyclicShift R n v c) =
      X * codewordToPoly c -
        C (c ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩) * (X ^ n - codewordToPoly v) := by
  have hpos : 0 < n := NeZero.pos n
  let lastIdx : Fin n := ⟨n - 1, Nat.sub_lt hpos Nat.one_pos⟩
  let e0 : Fin n → R := fun i ↦ if (i : ℕ) = 0 then 1 else 0
  have he0_poly : codewordToPoly e0 = 1 := by
    rw [← codewordToPoly_polyToCodeword_of_degree_lt
      (degree_one_le.trans_lt (WithBot.coe_lt_coe.mpr hpos))]
    congr 1; ext i; simp [e0, coeff_one]
  have hdiff : polycyclicShift R n v c - cyclicShift R n c = c lastIdx • (v - e0) := by
    ext i
    rw [Pi.sub_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, polycyclicShift_apply,
      cyclicShift_apply]
    split_ifs with hi0
    · have hsymm : (cyclicShiftPerm n).symm i = lastIdx := Fin.ext (by
        rw [cyclicShiftPerm_symm_apply_val, hi0, zero_add, Nat.mod_eq_of_lt lastIdx.2])
      rw [zero_add, hsymm]
      change c lastIdx * v i - c lastIdx = c lastIdx * (v i - if (i : ℕ) = 0 then 1 else 0)
      simp only [hi0, ↓reduceIte]; ring
    · have hsymm : (cyclicShiftPerm n).symm i =
          ⟨(i : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩ := Fin.ext (by
        rw [cyclicShiftPerm_symm_apply_val,
          show (i : ℕ) + (n - 1) = ((i : ℕ) - 1) + n by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)])
      rw [hsymm]
      change c ⟨(i : ℕ) - 1, _⟩ + c lastIdx * v i - c ⟨(i : ℕ) - 1, _⟩ =
        c lastIdx * (v i - if (i : ℕ) = 0 then 1 else 0)
      simp only [hi0, ↓reduceIte]; ring
  have hpoly_diff : codewordToPoly (polycyclicShift R n v c) - codewordToPoly (cyclicShift R n c) =
      C (c lastIdx) * (codewordToPoly v - 1) := by
    rw [← map_sub, hdiff, map_smul, map_sub, he0_poly, smul_eq_C_mul]
  linear_combination hpoly_diff + codewordToPoly_cyclicShift (R := R) (n := n) c

/-- Over any ring `R`, `X ^ n - codewordToPoly v` is monic. -/
theorem monic_X_pow_sub_codewordToPoly {R : Type*} [Ring R] {n : ℕ} (v : Fin n → R) :
    (X ^ n - codewordToPoly v).Monic := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  · exact (monic_X_pow n).sub_of_left ((degree_codewordToPoly_lt v).trans_eq (degree_X_pow n).symm)

/-- Over any nontrivial ring `R`, `(X ^ n - codewordToPoly v).natDegree = n`. -/
theorem natDegree_X_pow_sub_codewordToPoly {R : Type*} [Ring R] [Nontrivial R] {n : ℕ}
    (v : Fin n → R) : (X ^ n - codewordToPoly v).natDegree = n := by
  have hlt : (codewordToPoly v).degree < (X ^ n : R[X]).degree :=
    (degree_codewordToPoly_lt v).trans_eq (degree_X_pow n).symm
  exact Polynomial.natDegree_eq_of_degree_eq_some
    ((Polynomial.degree_sub_eq_left_of_degree_lt hlt).trans (degree_X_pow n))

/-- Over any nontrivial ring `R`, `(X ^ n - codewordToPoly v).degree = n`. -/
theorem degree_X_pow_sub_codewordToPoly {R : Type*} [Ring R] [Nontrivial R] {n : ℕ}
    (v : Fin n → R) : (X ^ n - codewordToPoly v).degree = (n : WithBot ℕ) := by
  rw [degree_eq_natDegree (monic_X_pow_sub_codewordToPoly v).ne_zero,
    natDegree_X_pow_sub_codewordToPoly]

/-- Over any commutative ring `R`, `(X * codewordToPoly c) %ₘ (X ^ n - codewordToPoly v)` equals
`codewordToPoly (polycyclicShift R n v c)`. -/
theorem modByMonic_X_mul_codewordToPoly {R : Type*} [CommRing R] {n : ℕ} (v c : Fin n → R) :
    (X * codewordToPoly c) %ₘ (X ^ n - codewordToPoly v) =
      codewordToPoly (polycyclicShift R n v c) := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  · rcases eq_or_ne n 0 with rfl | hn
    · obtain rfl : c = 0 := Subsingleton.elim c 0; obtain rfl : v = 0 := Subsingleton.elim v 0
      have h0 : polycyclicShift R 0 0 0 = 0 := Subsingleton.elim _ _
      rw [h0, map_zero, mul_zero, Polynomial.zero_modByMonic]
    · have : NeZero n := ⟨hn⟩
      set f : R[X] := X ^ n - codewordToPoly v
      set q : R[X] := C (c ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩)
      have hdiv : codewordToPoly (polycyclicShift R n v c) + f * q = X * codewordToPoly c := by
        rw [codewordToPoly_polycyclicShift]; ring
      have hdeg : (codewordToPoly (polycyclicShift R n v c)).degree < f.degree := by
        rw [degree_X_pow_sub_codewordToPoly]; exact degree_codewordToPoly_lt _
      exact (div_modByMonic_unique q _ (monic_X_pow_sub_codewordToPoly v) ⟨hdiv, hdeg⟩).2

end PolycyclicShift

/-! ### 2. Polycyclic linear codes, quotient ideal correspondence, and generator polynomials -/

noncomputable section PolycyclicCodes

section CommRingAndSemiring

/-- A linear code `C : LinearCode R (Fin n)` is **`v`-polycyclic** if it is closed under
`polycyclicShift R n v`. -/
def IsPolycyclicCode {R : Type*} [Semiring R] {n : ℕ} (v : Fin n → R)
    (C : LinearCode R (Fin n)) : Prop := ∀ c ∈ C, polycyclicShift R n v c ∈ C

/-- Defining equation for `IsPolycyclicCode`. -/
theorem isPolycyclicCode_def {R : Type*} [Semiring R] {n : ℕ} (v : Fin n → R)
    (C : LinearCode R (Fin n)) : IsPolycyclicCode v C ↔ ∀ c ∈ C, polycyclicShift R n v c ∈ C :=
  Iff.rfl

/-- Unfolding `IsPolycyclicCode` to pointwise closure under `polycyclicShift R n v`. -/
@[simp, grind =]
theorem isPolycyclicCode_iff {R : Type*} [Semiring R] {n : ℕ} {v : Fin n → R}
    {C : LinearCode R (Fin n)} : IsPolycyclicCode v C ↔ ∀ c ∈ C, polycyclicShift R n v c ∈ C :=
  Iff.rfl

/-- A linear code is `v`-polycyclic if and only if `C.map (polycyclicShift R n v) ≤ C`. -/
theorem isPolycyclicCode_iff_map_le {R : Type*} [Semiring R] {n : ℕ} {v : Fin n → R}
    {C : LinearCode R (Fin n)} : IsPolycyclicCode v C ↔ C.map (polycyclicShift R n v) ≤ C := by
  rw [isPolycyclicCode_def, Submodule.map_le_iff_le_comap]; rfl

/-- Specialization of `IsPolycyclicCode` to `IsConstacyclicCode`. -/
theorem isPolycyclicCode_constacyclic_iff {R : Type*} [Semiring R] {n : ℕ} (c : Rˣ)
    (C : LinearCode R (Fin n)) :
    IsPolycyclicCode (fun i : Fin n ↦ if (i : ℕ) = 0 then (c : R) else 0) C ↔
      IsConstacyclicCode c C := by
  rw [isPolycyclicCode_def, isConstacyclicCode_iff, polycyclicShift_constacyclic]

/-- Specialization of `IsPolycyclicCode` to `IsCyclicCode`. -/
theorem isPolycyclicCode_cyclic_iff {R : Type*} [Semiring R] {n : ℕ} (C : LinearCode R (Fin n)) :
    IsPolycyclicCode (fun i : Fin n ↦ if (i : ℕ) = 0 then (1 : R) else 0) C ↔ IsCyclicCode C := by
  rw [isPolycyclicCode_def, isCyclicCode_iff, polycyclicShift_cyclic]

/-- Whenever `g ∣ X ^ n - codewordToPoly v` (`n ≠ 0`), `cyclicCodeOfGenPoly n g` is
`v`-polycyclic. -/
theorem isPolycyclicCode_cyclicCodeOfGenPoly {R : Type*} [CommRing R] {n : ℕ} [NeZero n]
    {v : Fin n → R} {g : R[X]} (hg : g ∣ X ^ n - codewordToPoly v) :
    IsPolycyclicCode v (cyclicCodeOfGenPoly n g) := by
  intro c hc; rw [mem_cyclicCodeOfGenPoly] at hc ⊢; rw [codewordToPoly_polycyclicShift]
  exact dvd_sub (dvd_mul_of_dvd_right hc X) (dvd_mul_of_dvd_right hg _)

private lemma C_mul_modByMonic {R : Type*} [CommRing R] (a : R) (p f : R[X]) (hf : f.Monic) :
    (C a * p) %ₘ f = C a * (p %ₘ f) := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  · rcases Nat.eq_zero_or_pos f.natDegree with hdeg0 | _
    · obtain rfl : f = 1 := Polynomial.eq_one_of_monic_natDegree_zero hf hdeg0; simp
    · have hdiv : C a * (p %ₘ f) + f * (C a * (p /ₘ f)) = C a * p := by
        calc C a * (p %ₘ f) + f * (C a * (p /ₘ f)) = C a * (p %ₘ f + f * (p /ₘ f)) := by ring
          _ = C a * p := by rw [Polynomial.modByMonic_add_div p f]
      have hlt : (C a * (p %ₘ f)).degree < f.degree := by
        rcases eq_or_ne a 0 with rfl | ha
        · rw [map_zero, zero_mul, Polynomial.degree_zero, Polynomial.degree_eq_natDegree hf.ne_zero]
          exact WithBot.bot_lt_coe _
        · refine (Polynomial.degree_mul_le (C a) (p %ₘ f)).trans_lt ?_
          rw [Polynomial.degree_C ha, zero_add]; exact Polynomial.degree_modByMonic_lt p hf
      exact (Polynomial.div_modByMonic_unique (C a * (p /ₘ f)) (C a * (p %ₘ f)) hf
        ⟨hdiv, hlt⟩).2

private lemma modByMonic_eq_zero_of_dvd {R : Type*} [CommRing R] (p f : R[X]) (hf : f.Monic)
    (h : f ∣ p) : p %ₘ f = 0 := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  · rcases h with ⟨q, rfl⟩
    exact (Polynomial.div_modByMonic_unique q 0 hf ⟨by simp, by
      rw [Polynomial.degree_zero, Polynomial.degree_eq_natDegree hf.ne_zero]
      exact WithBot.bot_lt_coe _⟩).2

/-- The canonical `R`-linear isomorphism between `(Fin n → R)` and
`R[X] ⧸ Ideal.span {X ^ n - codewordToPoly v}`. -/
def polycyclicQuotientEquiv (R : Type*) [CommRing R] (n : ℕ) (v : Fin n → R) :
    (Fin n → R) ≃ₗ[R] (R[X] ⧸ Ideal.span {X ^ n - codewordToPoly v}) where
  toFun c := Ideal.Quotient.mk (Ideal.span {X ^ n - codewordToPoly v}) (codewordToPoly c)
  invFun y := Quotient.liftOn' y
    (fun p ↦ polyToCodeword n (p %ₘ (X ^ n - codewordToPoly v)))
    (fun p q hpq ↦ by
      have hdvd : X ^ n - codewordToPoly v ∣ p - q :=
        Ideal.mem_span_singleton.mp ((Submodule.quotientRel_def _).mp hpq)
      have hsub : (p - q) %ₘ (X ^ n - codewordToPoly v) = 0 :=
        modByMonic_eq_zero_of_dvd (p - q) _ (monic_X_pow_sub_codewordToPoly v) hdvd
      rw [Polynomial.sub_modByMonic, sub_eq_zero] at hsub; rw [hsub])
  map_add' _ _ := by simp
  map_smul' a c := by
    rw [map_smul]
    exact (Ideal.Quotient.mkₐ R
      (Ideal.span {X ^ n - codewordToPoly v})).toLinearMap.map_smul a (codewordToPoly c)
  left_inv c := by
    rcases subsingleton_or_nontrivial R with _ | _
    · exact Subsingleton.elim _ _
    · rcases eq_or_ne n 0 with rfl | hn
      · exact Subsingleton.elim _ _
      · have : NeZero n := ⟨hn⟩
        change polyToCodeword n ((codewordToPoly c) %ₘ (X ^ n - codewordToPoly v)) = c
        have hlt : (codewordToPoly c).degree < (X ^ n - codewordToPoly v).degree := by
          rw [degree_X_pow_sub_codewordToPoly]; exact degree_codewordToPoly_lt c
        rw [(Polynomial.div_modByMonic_unique 0 _ (monic_X_pow_sub_codewordToPoly v)
          ⟨by simp, hlt⟩).2, polyToCodeword_codewordToPoly]
  right_inv y := by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
    rcases subsingleton_or_nontrivial R with _ | _
    · exact Subsingleton.elim _ _
    · rcases eq_or_ne n 0 with rfl | hn
      · obtain rfl : v = 0 := Subsingleton.elim v 0
        have htop : Ideal.span {(X ^ 0 - codewordToPoly (0 : Fin 0 → R) : R[X])} = ⊤ := by
          rw [pow_zero, map_zero, sub_zero, Ideal.span_singleton_one]
        have : Subsingleton
            (R[X] ⧸ Ideal.span {(X ^ 0 - codewordToPoly (0 : Fin 0 → R) : R[X])}) :=
          Submodule.Quotient.subsingleton_iff.mpr htop
        exact Subsingleton.elim _ _
      · have : NeZero n := ⟨hn⟩
        change Ideal.Quotient.mk (Ideal.span {X ^ n - codewordToPoly v})
          (codewordToPoly (polyToCodeword n (p %ₘ (X ^ n - codewordToPoly v)))) =
          Ideal.Quotient.mk (Ideal.span {X ^ n - codewordToPoly v}) p
        have hlt : (p %ₘ (X ^ n - codewordToPoly v)).degree < (n : WithBot ℕ) := by
          rw [← degree_X_pow_sub_codewordToPoly v]
          exact Polynomial.degree_modByMonic_lt p (monic_X_pow_sub_codewordToPoly v)
        rw [codewordToPoly_polyToCodeword_of_degree_lt hlt, ← sub_eq_zero, ← map_sub,
          Ideal.Quotient.eq_zero_iff_dvd]
        exact ⟨-(p /ₘ _), by
          linear_combination Polynomial.modByMonic_add_div p (X ^ n - codewordToPoly v)⟩

/-- Evaluation of `polycyclicQuotientEquiv R n v`. -/
@[simp, grind =]
theorem polycyclicQuotientEquiv_apply (R : Type*) [CommRing R] (n : ℕ) (v c : Fin n → R) :
    polycyclicQuotientEquiv R n v c =
      Ideal.Quotient.mk (Ideal.span {X ^ n - codewordToPoly v}) (codewordToPoly c) := (rfl)

/-- Evaluation of `(polycyclicQuotientEquiv R n v).symm` on a polynomial residue class. -/
@[simp]
theorem polycyclicQuotientEquiv_symm_mk (R : Type*) [CommRing R] (n : ℕ) (v : Fin n → R)
    (p : R[X]) :
    (polycyclicQuotientEquiv R n v).symm
        (Ideal.Quotient.mk (Ideal.span {X ^ n - codewordToPoly v}) p) =
      polyToCodeword n (p %ₘ (X ^ n - codewordToPoly v)) := (rfl)

/-- Under `polycyclicQuotientEquiv R n v`, `polycyclicShift R n v` corresponds to
multiplication by the residue class of `X`. -/
theorem polycyclicQuotientEquiv_polycyclicShift (R : Type*) [CommRing R] (n : ℕ)
    (v c : Fin n → R) :
    polycyclicQuotientEquiv R n v (polycyclicShift R n v c) =
      Ideal.Quotient.mk (Ideal.span {X ^ n - codewordToPoly v}) X *
        polycyclicQuotientEquiv R n v c := by
  rcases eq_or_ne n 0 with rfl | hn
  · obtain rfl : v = 0 := Subsingleton.elim v 0
    have htop : Ideal.span {(X ^ 0 - codewordToPoly (0 : Fin 0 → R) : R[X])} = ⊤ := by
      rw [pow_zero, map_zero, sub_zero, Ideal.span_singleton_one]
    have : Subsingleton
        (R[X] ⧸ Ideal.span {(X ^ 0 - codewordToPoly (0 : Fin 0 → R) : R[X])}) :=
      Submodule.Quotient.subsingleton_iff.mpr htop
    exact Subsingleton.elim _ _
  · have : NeZero n := ⟨hn⟩
    rw [polycyclicQuotientEquiv_apply, polycyclicQuotientEquiv_apply,
      codewordToPoly_polycyclicShift, map_sub, map_mul, sub_eq_self,
      Ideal.Quotient.eq_zero_iff_dvd]
    exact dvd_mul_left _ _

/-- Order isomorphism between `v`-polycyclic linear codes of length `n` over `R` and ideals of
`R[X] ⧸ Ideal.span {X ^ n - codewordToPoly v}`. -/
def polycyclicCodeOrderIsoIdeal (R : Type*) [CommRing R] (n : ℕ) (v : Fin n → R) :
    {C : LinearCode R (Fin n) // IsPolycyclicCode v C} ≃o
      Ideal (R[X] ⧸ Ideal.span {X ^ n - codewordToPoly v}) where
  toFun C :=
    { carrier := C.1.map (polycyclicQuotientEquiv R n v).toLinearMap
      zero_mem' := Submodule.zero_mem _
      add_mem' := Submodule.add_mem _
      smul_mem' := fun r y hy ↦ by
        obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective r
        refine @Polynomial.induction_on R _
          (fun p ↦ ∀ y, y ∈ C.1.map (polycyclicQuotientEquiv R n v).toLinearMap →
            Ideal.Quotient.mk (Ideal.span {X ^ n - codewordToPoly v}) p * y ∈
              C.1.map (polycyclicQuotientEquiv R n v).toLinearMap)
          p ?_ ?_ ?_ y hy
        · intro a y' hy'
          obtain ⟨c, hc, rfl⟩ := Submodule.mem_map.mp hy'
          refine Submodule.mem_map.mpr ⟨a • c, C.1.smul_mem a hc, ?_⟩
          rw [LinearEquiv.coe_coe, polycyclicQuotientEquiv_apply, polycyclicQuotientEquiv_apply,
            ← map_mul, ← smul_eq_C_mul, ← map_smul]
        · intro p₁ p₂ ih₁ ih₂ y' hy'
          rw [map_add, add_mul]; exact Submodule.add_mem _ (ih₁ y' hy') (ih₂ y' hy')
        · intro m a ih y' hy'
          obtain ⟨c, hc, rfl⟩ := Submodule.mem_map.mp hy'
          rw [LinearEquiv.coe_coe, polycyclicQuotientEquiv_apply, ← map_mul,
            show Polynomial.C a * X ^ (m + 1) * codewordToPoly c =
              (Polynomial.C a * X ^ m) * (X * codewordToPoly c) by ring,
            map_mul (Ideal.Quotient.mk _) (Polynomial.C a * X ^ m),
            map_mul (Ideal.Quotient.mk _) X, ← polycyclicQuotientEquiv_apply, ← LinearEquiv.coe_coe]
          exact ih _ (Submodule.mem_map.mpr ⟨polycyclicShift R n v c, C.2 c hc,
            polycyclicQuotientEquiv_polycyclicShift R n v c⟩) }
  invFun J :=
    ⟨(J.restrictScalars R).comap (polycyclicQuotientEquiv R n v).toLinearMap, fun c hc ↦ by
      rw [Submodule.mem_comap, LinearEquiv.coe_coe, Submodule.restrictScalars_mem] at hc ⊢
      rw [polycyclicQuotientEquiv_polycyclicShift]; exact J.mul_mem_left _ hc⟩
  left_inv C := Subtype.ext <| by
    ext c
    change c ∈ Submodule.comap (polycyclicQuotientEquiv R n v).toLinearMap
        (Submodule.map (polycyclicQuotientEquiv R n v).toLinearMap C.1) ↔ c ∈ C.1
    rw [Submodule.comap_map_eq_of_injective (polycyclicQuotientEquiv R n v).injective]
  right_inv J := by
    ext y
    change y ∈ Submodule.map (polycyclicQuotientEquiv R n v).toLinearMap
        (Submodule.comap (polycyclicQuotientEquiv R n v).toLinearMap (J.restrictScalars R)) ↔
      y ∈ J
    rw [Submodule.map_comap_eq_of_surjective (polycyclicQuotientEquiv R n v).surjective,
      Submodule.restrictScalars_mem]
  map_rel_iff' {C₁ C₂} := by
    change C₁.1.map (polycyclicQuotientEquiv R n v).toLinearMap ≤
        C₂.1.map (polycyclicQuotientEquiv R n v).toLinearMap ↔ C₁.1 ≤ C₂.1
    rw [Submodule.map_le_iff_le_comap,
      Submodule.comap_map_eq_of_injective (polycyclicQuotientEquiv R n v).injective]

/-- A linear code `C` is `v`-polycyclic if and only if its image under `polycyclicQuotientEquiv`
is the `R`-restriction of an ideal of `R[X] ⧸ Ideal.span {X ^ n - codewordToPoly v}`. -/
theorem isPolycyclicCode_iff_ideal {R : Type*} [CommRing R] {n : ℕ} (v : Fin n → R)
    (C : LinearCode R (Fin n)) :
    IsPolycyclicCode v C ↔
      ∃ J : Ideal (R[X] ⧸ Ideal.span {X ^ n - codewordToPoly v}),
        J.restrictScalars R = C.map (polycyclicQuotientEquiv R n v).toLinearMap := by
  constructor
  · intro hC
    exact ⟨polycyclicCodeOrderIsoIdeal R n v ⟨C, hC⟩, by
      ext y; simp only [Submodule.restrictScalars_mem]; rfl⟩
  · rintro ⟨J, hJ⟩ c hc
    have hmem : polycyclicQuotientEquiv R n v c ∈ J := by
      rw [← Submodule.restrictScalars_mem R, hJ]; exact Submodule.mem_map_of_mem hc
    have hshift : polycyclicQuotientEquiv R n v (polycyclicShift R n v c) ∈ J := by
      rw [polycyclicQuotientEquiv_polycyclicShift]; exact J.mul_mem_left _ hmem
    rw [← Submodule.restrictScalars_mem R, hJ, Submodule.mem_map] at hshift
    obtain ⟨c', hc', heq⟩ := hshift
    exact (polycyclicQuotientEquiv R n v).injective heq ▸ hc'

/-- Under `polycyclicQuotientEquiv R n v`, `cyclicCodeOfGenPoly n g`
(`g ∣ X ^ n - codewordToPoly v`) corresponds to the principal ideal generated by `g`. -/
theorem map_cyclicCodeOfGenPoly_polycyclicQuotientEquiv {R : Type*} [CommRing R] {n : ℕ}
    {v : Fin n → R} {g : R[X]} (hg : g ∣ X ^ n - codewordToPoly v) :
    (cyclicCodeOfGenPoly n g).map (polycyclicQuotientEquiv R n v).toLinearMap =
      (Ideal.span {Ideal.Quotient.mk (Ideal.span {X ^ n - codewordToPoly v}) g}).restrictScalars
        R := by
  ext y
  obtain ⟨c, rfl⟩ := (polycyclicQuotientEquiv R n v).surjective y
  rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply, mem_cyclicCodeOfGenPoly,
    Submodule.restrictScalars_mem, polycyclicQuotientEquiv_apply, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨q, hq⟩; exact ⟨Ideal.Quotient.mk _ q, by rw [hq, map_mul]⟩
  · rintro ⟨r, hr⟩
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective r
    rw [← map_mul, Ideal.Quotient.eq, Ideal.mem_span_singleton] at hr
    rw [← sub_add_cancel (codewordToPoly c) (g * q)]
    exact dvd_add (dvd_trans hg hr) (dvd_mul_right g q)

end CommRingAndSemiring

section FieldClassification

variable {F : Type*} [Field F]

/-- Over a field `F`, if `f` is monic of `natDegree = n` and `g ∣ f`, then
`Module.finrank F (cyclicCodeOfGenPoly n g) = n - g.natDegree`. -/
theorem finrank_cyclicCodeOfGenPoly_of_dvd {n : ℕ} {f g : F[X]} (hf : f.Monic)
    (hdeg : f.natDegree = n) (hg : g ∣ f) :
    Module.finrank F (cyclicCodeOfGenPoly n g) = n - g.natDegree := by
  have hg0 : g ≠ 0 := fun h0 ↦ hf.ne_zero (zero_dvd_iff.mp (h0 ▸ hg))
  have hgn : g.natDegree ≤ n := hdeg ▸ Polynomial.natDegree_le_of_dvd hg hf.ne_zero
  have hdeg_mul : ∀ q : Polynomial.degreeLT F (n - g.natDegree),
      (q.1 * g).degree < (n : WithBot ℕ) := fun q ↦ by
    by_cases hq0 : q.1 = 0
    · rw [hq0, zero_mul, Polynomial.degree_zero]; exact WithBot.bot_lt_coe n
    · have hq_nat : q.1.natDegree < n - g.natDegree :=
        (Polynomial.natDegree_lt_iff_degree_lt hq0).mpr (Polynomial.mem_degreeLT.mp q.2)
      rw [Polynomial.degree_eq_natDegree (mul_ne_zero hq0 hg0), Polynomial.natDegree_mul hq0 hg0]
      exact Nat.cast_lt.mpr (by omega)
  let φ : Polynomial.degreeLT F (n - g.natDegree) →ₗ[F] cyclicCodeOfGenPoly n g :=
    { toFun := fun q ↦ ⟨polyToCodeword n (q.1 * g),
        polyToCodeword_mem_cyclicCodeOfGenPoly_of_degree_lt (hdeg_mul q) (dvd_mul_left g q.1)⟩
      map_add' := fun _ _ ↦ Subtype.ext (by simp [add_mul])
      map_smul' := fun _ _ ↦ Subtype.ext (by simp) }
  have hbij : Function.Bijective φ := by
    refine ⟨fun q₁ q₂ hq ↦ Subtype.ext (mul_right_cancel₀ hg0 ?_), fun ⟨v, hv⟩ ↦ ?_⟩
    · rw [← codewordToPoly_polyToCodeword_of_degree_lt (hdeg_mul q₁),
        ← codewordToPoly_polyToCodeword_of_degree_lt (hdeg_mul q₂)]
      exact congrArg codewordToPoly (congrArg Subtype.val hq)
    · obtain ⟨q, hq⟩ := mem_cyclicCodeOfGenPoly.mp hv
      have hq_mem : q ∈ Polynomial.degreeLT F (n - g.natDegree) := by
        rw [Polynomial.mem_degreeLT]
        by_cases hq0 : q = 0
        · rw [hq0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
        · have hvdeg := degree_codewordToPoly_lt v
          rw [hq, Polynomial.degree_eq_natDegree (mul_ne_zero hg0 hq0),
            Polynomial.natDegree_mul hg0 hq0, Nat.cast_lt] at hvdeg
          rw [Polynomial.degree_eq_natDegree hq0, Nat.cast_lt]; omega
      exact ⟨⟨q, hq_mem⟩, Subtype.ext (by
        change polyToCodeword n (q * g) = v; rw [mul_comm, ← hq, polyToCodeword_codewordToPoly])⟩
  rw [← (LinearEquiv.ofBijective φ hbij).finrank_eq,
    (Polynomial.degreeLTEquiv F (n - g.natDegree)).finrank_eq, Module.finrank_fin_fun]

/-- Over a field `F`, if `f` is monic of `natDegree = n` and `g ∣ f` has
`g.natDegree = n`, then `cyclicCodeOfGenPoly n g = ⊥`. -/
theorem cyclicCodeOfGenPoly_eq_bot_of_dvd_of_natDegree_eq {n : ℕ} {f g : F[X]}
    (hf : f.Monic) (hfn : f.natDegree = n) (hg : g ∣ f) (hgn : g.natDegree = n) :
    cyclicCodeOfGenPoly n g = ⊥ := by
  apply Submodule.finrank_eq_zero.mp
  rw [finrank_cyclicCodeOfGenPoly_of_dvd hf hfn hg, hgn, Nat.sub_self]

/-- Uniqueness of the monic divisor of `f` generating a given code. -/
theorem eq_of_cyclicCodeOfGenPoly_eq {n : ℕ} {f g₁ g₂ : F[X]} (hf : f.Monic)
    (hfn : f.natDegree = n) (hg₁_mon : g₁.Monic) (hg₁ : g₁ ∣ f) (hg₂_mon : g₂.Monic)
    (hg₂ : g₂ ∣ f) (hcode : cyclicCodeOfGenPoly n g₁ = cyclicCodeOfGenPoly n g₂) : g₁ = g₂ := by
  have hdeg₁_le : g₁.natDegree ≤ n := hfn ▸ Polynomial.natDegree_le_of_dvd hg₁ hf.ne_zero
  have hdeg₂_le : g₂.natDegree ≤ n := hfn ▸ Polynomial.natDegree_le_of_dvd hg₂ hf.ne_zero
  have hfin : n - g₁.natDegree = n - g₂.natDegree := by
    have h := congrArg (fun M : LinearCode F (Fin n) ↦ Module.finrank F M) hcode
    rwa [finrank_cyclicCodeOfGenPoly_of_dvd hf hfn hg₁,
      finrank_cyclicCodeOfGenPoly_of_dvd hf hfn hg₂] at h
  have hdeg_eq : g₁.natDegree = g₂.natDegree := by omega
  by_cases hlt : g₁.natDegree < n
  · have hlt₁ : g₁.degree < (n : WithBot ℕ) :=
      (Polynomial.natDegree_lt_iff_degree_lt hg₁_mon.ne_zero).mp hlt
    have hlt₂ : g₂.degree < (n : WithBot ℕ) :=
      (Polynomial.natDegree_lt_iff_degree_lt hg₂_mon.ne_zero).mp (hdeg_eq ▸ hlt)
    have hdvd₂₁ : g₂ ∣ g₁ := by
      have hmem : polyToCodeword n g₁ ∈ cyclicCodeOfGenPoly n g₂ := by
        rw [← hcode]; exact polyToCodeword_mem_cyclicCodeOfGenPoly_of_degree_lt hlt₁ dvd_rfl
      rwa [mem_cyclicCodeOfGenPoly, codewordToPoly_polyToCodeword_of_degree_lt hlt₁] at hmem
    have hdvd₁₂ : g₁ ∣ g₂ := by
      have hmem : polyToCodeword n g₂ ∈ cyclicCodeOfGenPoly n g₁ := by
        rw [hcode]; exact polyToCodeword_mem_cyclicCodeOfGenPoly_of_degree_lt hlt₂ dvd_rfl
      rwa [mem_cyclicCodeOfGenPoly, codewordToPoly_polyToCodeword_of_degree_lt hlt₂] at hmem
    exact Polynomial.eq_of_monic_of_associated hg₁_mon hg₂_mon
      (associated_of_dvd_dvd hdvd₁₂ hdvd₂₁)
  · have h1f : f = g₁ :=
      Polynomial.eq_of_monic_of_dvd_of_natDegree_le hg₁_mon hf hg₁ (hfn.symm ▸ by omega)
    have h2f : f = g₂ :=
      Polynomial.eq_of_monic_of_dvd_of_natDegree_le hg₂_mon hf hg₂ (hfn.symm ▸ by omega)
    exact h1f.symm.trans h2f

/-- Existence and uniqueness of the monic generator polynomial: over a field `F` (`n ≠ 0`), every
`v`-polycyclic linear code `C` is generated by a unique monic divisor `g` of
`X ^ n - codewordToPoly v`. -/
theorem existsUnique_monic_dvd_cyclicCodeOfGenPoly_eq {n : ℕ} [NeZero n] {v : Fin n → F}
    {C : LinearCode F (Fin n)} (hC : IsPolycyclicCode v C) :
    ∃! g : F[X], g.Monic ∧ g ∣ X ^ n - codewordToPoly v ∧ cyclicCodeOfGenPoly n g = C := by
  set f : F[X] := X ^ n - codewordToPoly v
  have hf_mon : f.Monic := monic_X_pow_sub_codewordToPoly v
  have hf_deg : f.natDegree = n := natDegree_X_pow_sub_codewordToPoly v
  let S : Set F[X] := {u : F[X] | ∃ w ∈ C, ∃ q : F[X], u = codewordToPoly w + q * f}
  have h_mul_S : ∀ r u : F[X], u ∈ S → r * u ∈ S := by
    intro r u hu
    refine @Polynomial.induction_on F _ (fun r ↦ ∀ u, u ∈ S → r * u ∈ S) r ?_ ?_ ?_ u hu
    · rintro a u ⟨w, hw, q, rfl⟩
      exact ⟨a • w, C.smul_mem a hw, Polynomial.C a * q, by rw [map_smul, smul_eq_C_mul]; ring⟩
    · intro r₁ r₂ ih₁ ih₂ u hu
      obtain ⟨w₁, hw₁, q₁, h1⟩ := ih₁ u hu; obtain ⟨w₂, hw₂, q₂, h2⟩ := ih₂ u hu
      exact ⟨w₁ + w₂, C.add_mem hw₁ hw₂, q₁ + q₂, by rw [add_mul, h1, h2, map_add]; ring⟩
    · intro m a ih u hu
      obtain ⟨w, hw, q, rfl⟩ := hu
      rw [show Polynomial.C a * X ^ (m + 1) * (codewordToPoly w + q * f) =
          (Polynomial.C a * X ^ m) * (X * (codewordToPoly w + q * f)) by ring]
      refine ih _ ⟨polycyclicShift F n v w, hC w hw,
        Polynomial.C (w ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩) + X * q, ?_⟩
      rw [mul_add, codewordToPoly_polycyclicShift]; dsimp only [f]; ring
  let I : Ideal F[X] :=
    { carrier := S, zero_mem' := ⟨0, C.zero_mem, 0, by simp⟩
      add_mem' := by rintro _ _ ⟨w₁, hw₁, q₁, rfl⟩ ⟨w₂, hw₂, q₂, rfl⟩
                     exact ⟨w₁ + w₂, C.add_mem hw₁ hw₂, q₁ + q₂, by rw [map_add]; ring⟩
      smul_mem' := h_mul_S }
  let g₀ : F[X] := Submodule.IsPrincipal.generator I
  have hg₀ : Ideal.span {g₀} = I := Submodule.IsPrincipal.span_singleton_generator I
  have hg₀_dvd_f : g₀ ∣ f := by
    rw [← Ideal.mem_span_singleton, hg₀]; exact ⟨0, C.zero_mem, 1, by simp⟩
  have hg₀_ne : g₀ ≠ 0 := fun h0 ↦ hf_mon.ne_zero (zero_dvd_iff.mp (h0 ▸ hg₀_dvd_f))
  set g : F[X] := g₀ * Polynomial.C g₀.leadingCoeff⁻¹
  have hg_mon : g.Monic := Polynomial.monic_mul_leadingCoeff_inv hg₀_ne
  have hg_assoc : Associated g₀ g :=
    ⟨(Polynomial.isUnit_C.mpr
      (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hg₀_ne)).isUnit).unit, rfl⟩
  have hI_eq : I = Ideal.span {g} :=
    hg₀.symm.trans (Ideal.span_singleton_eq_span_singleton.mpr hg_assoc)
  have hg_dvd : g ∣ f := hg_assoc.dvd_iff_dvd_left.mp hg₀_dvd_f
  have hcode_eq : cyclicCodeOfGenPoly n g = C := by
    ext c; rw [mem_cyclicCodeOfGenPoly, ← Ideal.mem_span_singleton, ← hI_eq]
    constructor
    · rintro ⟨w, hw, q, hcw⟩
      have hdiff : codewordToPoly (c - w) = q * f := by rw [map_sub, hcw]; ring
      have hq0 : q = 0 := by
        by_contra hq_ne
        have hle : (n : WithBot ℕ) ≤ (q * f).degree := by
          rw [Polynomial.degree_eq_natDegree (mul_ne_zero hq_ne hf_mon.ne_zero),
            Polynomial.natDegree_mul hq_ne hf_mon.ne_zero, hf_deg]
          exact Nat.cast_le.mpr (Nat.le_add_left n q.natDegree)
        exact not_lt_of_ge hle (hdiff ▸ degree_codewordToPoly_lt _)
      rw [hq0, zero_mul] at hdiff
      have hcw0 : c - w = 0 := codewordToPoly_injective (by simpa using hdiff)
      exact sub_eq_zero.mp hcw0 ▸ hw
    · exact fun hc ↦ ⟨c, hc, 0, by simp⟩
  exact ⟨g, ⟨hg_mon, hg_dvd, hcode_eq⟩, fun g' ⟨hg'_mon, hg'_dvd, hg'_code⟩ ↦
    eq_of_cyclicCodeOfGenPoly_eq hf_mon hf_deg hg'_mon hg'_dvd hg_mon hg_dvd
      (hg'_code.trans hcode_eq.symm)⟩

end FieldClassification

/-- Explicit bijection between `v`-polycyclic linear codes of length `n ≠ 0` over a field `F`
and monic divisors of `X ^ n - codewordToPoly v`. -/
def polycyclicCodeEquivMonicDivisors (F : Type*) [Field F] (n : ℕ) [NeZero n] (v : Fin n → F) :
    {C : LinearCode F (Fin n) // IsPolycyclicCode v C} ≃
      {g : F[X] // g.Monic ∧ g ∣ X ^ n - codewordToPoly v} where
  toFun C :=
    let h := existsUnique_monic_dvd_cyclicCodeOfGenPoly_eq C.2
    ⟨h.choose, h.choose_spec.1.1, h.choose_spec.1.2.1⟩
  invFun g := ⟨cyclicCodeOfGenPoly n g.1, isPolycyclicCode_cyclicCodeOfGenPoly g.2.2⟩
  left_inv C := Subtype.ext (existsUnique_monic_dvd_cyclicCodeOfGenPoly_eq C.2).choose_spec.1.2.2
  right_inv g := by
    have h := (existsUnique_monic_dvd_cyclicCodeOfGenPoly_eq
      (isPolycyclicCode_cyclicCodeOfGenPoly g.2.2)).choose_spec.1
    exact Subtype.ext (eq_of_cyclicCodeOfGenPoly_eq (monic_X_pow_sub_codewordToPoly v)
      (natDegree_X_pow_sub_codewordToPoly v) h.1 h.2.1 g.2.1 g.2.2 h.2.2)

/-- Inverse evaluation of `polycyclicCodeEquivMonicDivisors`. -/
@[simp]
theorem polycyclicCodeEquivMonicDivisors_symm_apply (F : Type*) [Field F] (n : ℕ) [NeZero n]
    (v : Fin n → F) (g : {g : F[X] // g.Monic ∧ g ∣ X ^ n - codewordToPoly v}) :
    ((polycyclicCodeEquivMonicDivisors F n v).symm g : LinearCode F (Fin n)) =
      cyclicCodeOfGenPoly n g.1 := (rfl)

/-- Forward evaluation of `polycyclicCodeEquivMonicDivisors` recovers the generator polynomial. -/
@[simp]
theorem cyclicCodeOfGenPoly_polycyclicCodeEquivMonicDivisors (F : Type*) [Field F] (n : ℕ)
    [NeZero n] (v : Fin n → F) (C : {C : LinearCode F (Fin n) // IsPolycyclicCode v C}) :
    cyclicCodeOfGenPoly n (polycyclicCodeEquivMonicDivisors F n v C).1 = C.1 :=
  (existsUnique_monic_dvd_cyclicCodeOfGenPoly_eq C.2).choose_spec.1.2.2

end PolycyclicCodes

/-! ### 3. Polycyclic generator matrices -/

noncomputable section PolycyclicGeneratorMatrix

/-- The `k × n` polynomial shift matrix `polycyclicGeneratorMatrix R n k g` whose `r`-th row
represents `X ^ r * g(X)` truncated to `Fin n`. -/
def polycyclicGeneratorMatrix (R : Type*) [Semiring R] (n k : ℕ) (g : R[X]) :
    Matrix (Fin k) (Fin n) R :=
  Matrix.of fun (r : Fin k) (c : Fin n) ↦
    if (r : ℕ) ≤ (c : ℕ) then g.coeff ((c : ℕ) - (r : ℕ)) else 0

/-- Defining equation for `polycyclicGeneratorMatrix`. -/
theorem polycyclicGeneratorMatrix_def (R : Type*) [Semiring R] (n k : ℕ) (g : R[X]) :
    polycyclicGeneratorMatrix R n k g = Matrix.of fun (r : Fin k) (c : Fin n) ↦
      if (r : ℕ) ≤ (c : ℕ) then g.coeff ((c : ℕ) - (r : ℕ)) else 0 := (rfl)

/-- Entry evaluation of `polycyclicGeneratorMatrix R n k g`. -/
@[simp, grind =]
theorem polycyclicGeneratorMatrix_apply {R : Type*} [Semiring R] (n k : ℕ) (g : R[X])
    (r : Fin k) (c : Fin n) :
    polycyclicGeneratorMatrix R n k g r c =
      if (r : ℕ) ≤ (c : ℕ) then g.coeff ((c : ℕ) - (r : ℕ)) else 0 := (rfl)

/-- When `k + g.natDegree ≤ n`, the `r`-th row of `polycyclicGeneratorMatrix R n k g` has
codeword polynomial `X ^ (r : ℕ) * g`. -/
theorem codewordToPoly_polycyclicGeneratorMatrix_row {R : Type*} [Semiring R] {n k : ℕ}
    {g : R[X]} (hk : k + g.natDegree ≤ n) (r : Fin k) :
    codewordToPoly ((polycyclicGeneratorMatrix R n k g).row r) = X ^ (r : ℕ) * g := by
  ext m; rw [Polynomial.coeff_X_pow_mul']
  by_cases hm : m < n
  · change (codewordToPoly ((polycyclicGeneratorMatrix R n k g).row r)).coeff (⟨m, hm⟩ : Fin n).1 =
      _
    rw [coeff_codewordToPoly, Matrix.row_apply, polycyclicGeneratorMatrix_apply]
  · rw [coeff_codewordToPoly_of_ge _ (Nat.not_lt.mp hm)]
    split_ifs with hrm
    · by_cases hg0 : g = 0
      · simp [hg0]
      · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
    · rfl

private lemma codewordToPoly_vecMul_polycyclicGeneratorMatrix {R : Type*} [CommSemiring R]
    {n k : ℕ} {g : R[X]} (hk : k + g.natDegree ≤ n) (a : Fin k → R) :
    codewordToPoly (a ᵥ* polycyclicGeneratorMatrix R n k g) = codewordToPoly a * g := by
  have hrow : ∀ r : Fin k, codewordToPoly (polycyclicGeneratorMatrix R n k g r) =
      X ^ (r : ℕ) * g := codewordToPoly_polycyclicGeneratorMatrix_row hk
  rw [Matrix.vecMul_eq_sum, map_sum]
  simp_rw [map_smul, hrow, smul_eq_C_mul, ← mul_assoc, Polynomial.C_mul_X_pow_eq_monomial,
    ← Finset.sum_mul]
  rfl

/-- Over a field `F`, when `g.natDegree ≤ n` and `k = n - g.natDegree`,
`polycyclicGeneratorMatrix F n k g` is a generator matrix for `cyclicCodeOfGenPoly n g`. -/
theorem isGeneratorMatrix_polycyclicGeneratorMatrix {F : Type*} [Field F] {n k : ℕ}
    {g : F[X]} (hgn : g.natDegree ≤ n) (hk : k = n - g.natDegree) :
    (cyclicCodeOfGenPoly n g).IsGeneratorMatrix (polycyclicGeneratorMatrix F n k g) := by
  rw [LinearCode.isGeneratorMatrix_iff_forall]
  have hkg : k + g.natDegree ≤ n := by omega
  refine ⟨fun x hx ↦ ?_, fun a ↦ ?_⟩
  · rcases mem_cyclicCodeOfGenPoly.mp hx with ⟨q, hq⟩
    by_cases hg0 : g = 0
    · exact ⟨0, codewordToPoly_injective (by
        rw [codewordToPoly_vecMul_polycyclicGeneratorMatrix hkg, hq, hg0, mul_zero, zero_mul])⟩
    · by_cases hq0 : q = 0
      · have hx0 : x = 0 := codewordToPoly_injective (by simp [hq, hq0])
        exact ⟨0, by rw [Matrix.zero_vecMul, hx0]⟩
      · have hdeg_x := degree_codewordToPoly_lt x
        rw [hq, Polynomial.degree_eq_natDegree (mul_ne_zero hg0 hq0),
          Polynomial.natDegree_mul hg0 hq0, Nat.cast_lt] at hdeg_x
        have hq_deg : q.degree < (k : WithBot ℕ) := by
          rw [Polynomial.degree_eq_natDegree hq0, Nat.cast_lt]; omega
        exact ⟨polyToCodeword k q, codewordToPoly_injective (by
          rw [codewordToPoly_vecMul_polycyclicGeneratorMatrix hkg,
            codewordToPoly_polyToCodeword_of_degree_lt hq_deg, mul_comm, hq])⟩
  · rw [mem_cyclicCodeOfGenPoly, codewordToPoly_vecMul_polycyclicGeneratorMatrix hkg]
    exact dvd_mul_left g (codewordToPoly a)

/-- Over a field `F`, whenever `g ≠ 0` and `k + g.natDegree ≤ n`, the rows of
`polycyclicGeneratorMatrix F n k g` are `F`-linearly independent. -/
theorem linearIndependent_row_polycyclicGeneratorMatrix {F : Type*} [Field F] {n k : ℕ}
    {g : F[X]} (hg0 : g ≠ 0) (hk : k + g.natDegree ≤ n) :
    LinearIndependent F (polycyclicGeneratorMatrix F n k g).row := by
  rw [Fintype.linearIndependent_iff]; intro a ha
  have hvec : a ᵥ* polycyclicGeneratorMatrix F n k g = 0 := by rw [Matrix.vecMul_eq_sum]; exact ha
  have hpoly : codewordToPoly a * g = 0 := by
    rw [← codewordToPoly_vecMul_polycyclicGeneratorMatrix hk, hvec, map_zero]
  have ha0 : codewordToPoly a = 0 := (mul_eq_zero.mp hpoly).resolve_right hg0
  exact congrFun (codewordToPoly_injective (ha0.trans (map_zero codewordToPoly).symm))

/-- Fixed-associate generator-matrix characterization over a field `F` (`n ≠ 0`). -/
theorem isPolycyclicCode_iff_exists_polycyclicGeneratorMatrix {F : Type*} [Field F]
    {n : ℕ} [NeZero n] (v : Fin n → F) (C : LinearCode F (Fin n)) :
    IsPolycyclicCode v C ↔ ∃ (k : ℕ) (g : F[X]),
      g.Monic ∧ g ∣ X ^ n - codewordToPoly v ∧ k = n - g.natDegree ∧
        C.IsGeneratorMatrix (polycyclicGeneratorMatrix F n k g) := by
  constructor
  · intro hC
    obtain ⟨g, ⟨hg_mon, hg_dvd, rfl⟩, -⟩ := existsUnique_monic_dvd_cyclicCodeOfGenPoly_eq hC
    have hgn : g.natDegree ≤ n := natDegree_X_pow_sub_codewordToPoly v ▸
      Polynomial.natDegree_le_of_dvd hg_dvd (monic_X_pow_sub_codewordToPoly v).ne_zero
    exact ⟨n - g.natDegree, g, hg_mon, hg_dvd, rfl,
      isGeneratorMatrix_polycyclicGeneratorMatrix hgn rfl⟩
  · rintro ⟨k, g, _, hg_dvd, hk, hG⟩
    have hgn : g.natDegree ≤ n := natDegree_X_pow_sub_codewordToPoly v ▸
      Polynomial.natDegree_le_of_dvd hg_dvd (monic_X_pow_sub_codewordToPoly v).ne_zero
    have hG' := isGeneratorMatrix_polycyclicGeneratorMatrix hgn hk
    rw [LinearCode.isGeneratorMatrix_def] at hG hG'; rw [← hG, hG']
    exact isPolycyclicCode_cyclicCodeOfGenPoly hg_dvd

/-- Existential-associate generator-matrix characterization over a field `F` (`n ≠ 0`). -/
theorem exists_isPolycyclicCode_iff_exists_polycyclicGeneratorMatrix {F : Type*} [Field F]
    {n : ℕ} [NeZero n] (C : LinearCode F (Fin n)) :
    (∃ v : Fin n → F, IsPolycyclicCode v C) ↔ ∃ (k : ℕ) (g : F[X]),
      g.Monic ∧ g.natDegree ≤ n ∧ k = n - g.natDegree ∧
        C.IsGeneratorMatrix (polycyclicGeneratorMatrix F n k g) := by
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨k, g, hg_mon, hg_dvd, hk, hG⟩ :=
      (isPolycyclicCode_iff_exists_polycyclicGeneratorMatrix v C).mp hv
    exact ⟨k, g, hg_mon, natDegree_X_pow_sub_codewordToPoly v ▸
      Polynomial.natDegree_le_of_dvd hg_dvd (monic_X_pow_sub_codewordToPoly v).ne_zero, hk, hG⟩
  · rintro ⟨k, g, hg_mon, hgn, hk, hG⟩
    set r : F[X] := (X ^ n : F[X]) %ₘ g
    have hr_deg : r.degree < (n : WithBot ℕ) := by
      rcases Nat.eq_zero_or_pos g.natDegree with hg0 | _
      · obtain rfl : g = 1 := Polynomial.eq_one_of_monic_natDegree_zero hg_mon hg0; simp [r]
      · exact (Polynomial.degree_modByMonic_lt (X ^ n : F[X]) hg_mon).trans_le
          (by rw [Polynomial.degree_eq_natDegree hg_mon.ne_zero]; exact Nat.cast_le.mpr hgn)
    let v : Fin n → F := polyToCodeword n r
    have hg_dvd : g ∣ X ^ n - codewordToPoly v := by
      rw [codewordToPoly_polyToCodeword_of_degree_lt hr_deg]
      exact ⟨(X ^ n : F[X]) /ₘ g,
        (eq_sub_of_add_eq' (Polynomial.modByMonic_add_div (X ^ n : F[X]) g)).symm⟩
    exact ⟨v, (isPolycyclicCode_iff_exists_polycyclicGeneratorMatrix v C).mpr
      ⟨k, g, hg_mon, hg_dvd, hk, hG⟩⟩

end PolycyclicGeneratorMatrix

end Coding
