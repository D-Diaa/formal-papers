module

public import PaperLib.Algebra.KTheory.Determinant.LocalEuclidean
public import PaperLib.Algebra.KTheory.RelativeSpecial.ExactSequence
public import PaperLib.RingTheory.UnimodularRow.KrullStableRank
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.RingTheory.DedekindDomain.Dvr

/-!
# Dedekind Stable Range, Suslin Normality, Surjective $K_1$ Stability, and Hopf $K_2$

Following Bass, Milnor, and Serre (1967, Publ. Math. Inst. Hautes Etudes Sci. 33, 59-137) and
Milnor (1971, Introduction to Algebraic K-Theory, Princeton Univ. Press), we establish Bass stable
range $\mathrm{sr}(R) \le 2$ for Dedekind domains and $S$-integer localizations $\mathcal{O}_F[1/S]$
of arbitrary number fields, Suslin-Vaserstein normality and relative commutator generation for
unstable elementary subgroups ($n \ge 3$), surjective and bijective stabilization onto $K_1(R)$,
Milnor-Steinberg-Kervaire universal central closure of $\mathrm{St}(R)$ with Hopf's homology
formula for $K_2(R)$, closed ground producers, and sharpness theorems at
$\mathrm{sr}(\mathbb{Z}) = 2$ and $n = 2$.
-/

@[expose] public section

open PaperLib.Algebra.KTheory
noncomputable section

open Matrix (GeneralLinearGroup SpecialLinearGroup)
open scoped Matrix commutatorElement

namespace AlgebraicKTheory

/-! ### 1. Bass Stable Range $\mathrm{sr}(R) \le 2$ for Dedekind Rings and $S$-Integers -/
section DedekindStableRange

/-- Every Dedekind domain `R` has Krull dimension at most `1`. -/
theorem ringKrullDim_le_one_of_isDedekindDomain (R : Type*) [CommRing R] [IsDedekindDomain R] :
    ringKrullDim R ≤ (1 : ℕ) :=
  (Order.krullDimLE_iff 1 (PrimeSpectrum R)).mp inferInstance
/-- **Bass Stable Range Bound for Dedekind Domains** (Bass-Milnor-Serre 1967, §1). -/
theorem hasStableRange_two_of_isDedekindDomain (R : Type*) [CommRing R] [IsDedekindDomain R] :
    Ring.HasStableRange 2 R :=
  Ring.hasStableRange_succ_of_ringKrullDim_le R 1 (ringKrullDim_le_one_of_isDedekindDomain R)
/-- Every Dedekind domain `R` has Bass stable rank at most `2`. -/
theorem bassStableRank_le_two_of_isDedekindDomain (R : Type*) [CommRing R] [IsDedekindDomain R] :
    Ring.bassStableRank R ≤ 2 :=
  (Ring.bassStableRank_le_two_iff (R := R)).mpr (hasStableRange_two_of_isDedekindDomain R)
/-- If a Dedekind domain `R` does not have Bass stable range `1`, its Bass stable rank is `2`. -/
theorem bassStableRank_eq_two_of_isDedekindDomain_of_not_hasStableRange_one (R : Type*)
    [CommRing R] [IsDedekindDomain R] (hnot1 : ¬ Ring.HasStableRange 1 R) :
    Ring.bassStableRank R = 2 :=
  (Ring.bassStableRank_eq_natCast_iff_of_pos (R := R) (d := 2) (by omega)).mpr
    ⟨hasStableRange_two_of_isDedekindDomain R, hnot1⟩
/-- **Localization Permanence for Dedekind Stable Range**: any localization `A` of a Dedekind
domain `R` at any submonoid `S : Submonoid R` satisfies `Ring.HasStableRange 2 A`. -/
theorem hasStableRange_two_of_isLocalization_isDedekindDomain (R : Type*) [CommRing R]
    [IsDedekindDomain R] (S : Submonoid R) (A : Type*) [CommRing A] [Algebra R A]
    [IsLocalization S A] : Ring.HasStableRange 2 A := by
  by_cases h0 : (0 : R) ∈ S
  · have hsr0 : Ring.HasStableRange 0 A :=
      (Ring.hasStableRange_zero_iff (R := A)).mpr (IsLocalization.subsingleton h0)
    exact Ring.HasStableRange.mono (R := A) (by omega : 0 ≤ 2)
  · have hS : S ≤ nonZeroDivisors R := fun _ hs ↦
      mem_nonZeroDivisors_iff_ne_zero.mpr fun hs0 ↦ h0 (hs0 ▸ hs)
    have hdom : IsDomain (Localization S) := IsLocalization.isDomain_localization hS
    have hDed : IsDedekindDomain (Localization S) :=
      IsLocalization.isDedekindDomain R hS (Localization S)
    have hSR : Ring.HasStableRange 2 (Localization S) :=
      hasStableRange_two_of_isDedekindDomain (Localization S)
    exact Ring.HasStableRange.of_ringEquiv
      (IsLocalization.algEquiv S (Localization S) A).toRingEquiv
/-- Every localization `A` of a Dedekind domain `R` satisfies `Ring.bassStableRank A ≤ 2`. -/
theorem bassStableRank_le_two_of_isLocalization_isDedekindDomain (R : Type*) [CommRing R]
    [IsDedekindDomain R] (S : Submonoid R) (A : Type*) [CommRing A] [Algebra R A]
    [IsLocalization S A] : Ring.bassStableRank A ≤ 2 :=
  (Ring.bassStableRank_le_two_iff (R := A)).mpr
    (hasStableRange_two_of_isLocalization_isDedekindDomain R S A)
/-- For every number field `F`, `Ring.HasStableRange 2 (NumberField.RingOfIntegers F)` holds. -/
theorem hasStableRange_two_ringOfIntegers (F : Type*) [Field F] [NumberField F] :
    Ring.HasStableRange 2 (NumberField.RingOfIntegers F) :=
  hasStableRange_two_of_isDedekindDomain (NumberField.RingOfIntegers F)
/-- For every number field `F`, `Ring.bassStableRank (NumberField.RingOfIntegers F) ≤ 2`. -/
theorem bassStableRank_ringOfIntegers_le_two (F : Type*) [Field F] [NumberField F] :
    Ring.bassStableRank (NumberField.RingOfIntegers F) ≤ 2 :=
  bassStableRank_le_two_of_isDedekindDomain (NumberField.RingOfIntegers F)
/-- **Bass Stable Range Theorem for $S$-Integer Rings** (Bass-Milnor-Serre 1967, §1). -/
theorem hasStableRange_two_sIntegerLocalization (F : Type*) [Field F] [NumberField F]
    (S : Submonoid (NumberField.RingOfIntegers F)) :
    Ring.HasStableRange 2 (Localization S) :=
  hasStableRange_two_of_isLocalization_isDedekindDomain
    (NumberField.RingOfIntegers F) S (Localization S)
/-- For any number field `F` and `S : Submonoid (NumberField.RingOfIntegers F)`,
`Ring.bassStableRank (Localization S) ≤ 2`. -/
theorem bassStableRank_sIntegerLocalization_le_two (F : Type*) [Field F] [NumberField F]
    (S : Submonoid (NumberField.RingOfIntegers F)) :
    Ring.bassStableRank (Localization S) ≤ 2 :=
  (Ring.bassStableRank_le_two_iff (R := Localization S)).mpr
    (hasStableRange_two_sIntegerLocalization F S)
/-- Over any Dedekind domain `R`, every right-unimodular row of length `m ≥ 3` is elementarily
row-equivalent to the first standard basis row. -/
theorem elementaryRowEquiv_single_of_isDedekindDomain {R : Type*} [CommRing R] [IsDedekindDomain R]
    {m : ℕ} (hm : 3 ≤ m) {v : Fin m → R} (hv : Matrix.IsRightUnimodularRow R v) :
    Matrix.ElementaryRowEquiv R v (Pi.single ⟨0, Nat.lt_of_lt_of_le (Nat.succ_pos 2) hm⟩ 1) := by
  have hm0 : NeZero m := ⟨by omega⟩
  have hSR : Ring.HasStableRange 2 R := hasStableRange_two_of_isDedekindDomain R
  simpa using Matrix.elementaryRowEquiv_single_of_hasStableRange
    (R := R) (d := 2) (by omega) hm (Matrix.isRightUnimodularRow_iff_isUnimodular.mp hv)
/-- Over any $S$-integer localization `Localization S` of a number field `F`, every
right-unimodular row of length `m ≥ 3` is elementarily row-equivalent to the first standard basis
row. -/
theorem elementaryRowEquiv_single_sIntegerLocalization (F : Type*) [Field F] [NumberField F]
    (S : Submonoid (NumberField.RingOfIntegers F)) {m : ℕ} (hm : 3 ≤ m)
    {v : Fin m → Localization S} (hv : Matrix.IsRightUnimodularRow (Localization S) v) :
    Matrix.ElementaryRowEquiv (Localization S) v
      (Pi.single ⟨0, Nat.lt_of_lt_of_le (Nat.succ_pos 2) hm⟩ 1) := by
  have hm0 : NeZero m := ⟨by omega⟩
  have hSR : Ring.HasStableRange 2 (Localization S) := hasStableRange_two_sIntegerLocalization F S
  simpa using Matrix.elementaryRowEquiv_single_of_hasStableRange
    (R := Localization S) (d := 2) (by omega) hm
    (Matrix.isRightUnimodularRow_iff_isUnimodular.mp hv)
end DedekindStableRange

/-! ### 2. Suslin-Vaserstein Normality of $E_n(R)$ and $E_n(R, I)$ ($n \ge 3$) -/
section SuslinNormality
variable {R : Type*} [CommRing R]
private abbrev GLn (n : ℕ) (S : Type*) [CommRing S] := GeneralLinearGroup (Fin n) S
private abbrev Mat (n : ℕ) (S : Type*) := Matrix (Fin n) (Fin n) S
private def outerMatrix {n : ℕ} (u v : Fin n → R) : Mat n R := Matrix.of fun i j ↦ u i * v j
private lemma outerMatrix_mul_outerMatrix {n : ℕ} (u₁ v₁ u₂ v₂ : Fin n → R) :
    outerMatrix u₁ v₁ * outerMatrix u₂ v₂ = (v₁ ⬝ᵥ u₂) • outerMatrix u₁ v₂ := by
  ext i j
  simp only [Matrix.mul_apply, outerMatrix, Matrix.of_apply, Matrix.smul_apply, dotProduct,
    smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma outerMatrix_add_left {n : ℕ} (u₁ u₂ v : Fin n → R) :
    outerMatrix (u₁ + u₂) v = outerMatrix u₁ v + outerMatrix u₂ v := by
  ext i j
  simp only [outerMatrix, Matrix.of_apply, Pi.add_apply, Matrix.add_apply]
  ring
private lemma outerMatrix_add_right {n : ℕ} (u v₁ v₂ : Fin n → R) :
    outerMatrix u (v₁ + v₂) = outerMatrix u v₁ + outerMatrix u v₂ := by
  ext i j
  simp only [outerMatrix, Matrix.of_apply, Pi.add_apply, Matrix.add_apply]
  ring
private def oneAddOuterGL {n : ℕ} {u v : Fin n → R} (huv : v ⬝ᵥ u = 0) : GLn n R :=
  ⟨1 + outerMatrix u v, 1 - outerMatrix u v,
    by rw [mul_sub, mul_one, add_mul, one_mul, outerMatrix_mul_outerMatrix, huv, zero_smul,
        add_zero, add_sub_cancel_right],
    by rw [sub_mul, one_mul, mul_add, mul_one, outerMatrix_mul_outerMatrix, huv, zero_smul,
        add_zero, add_sub_cancel_right]⟩
private lemma oneAddOuterGL_zero_left {n : ℕ} (v : Fin n → R) :
    oneAddOuterGL (dotProduct_zero v) = 1 := by
  ext i j
  simp [oneAddOuterGL, outerMatrix]
private lemma oneAddOuterGL_mul_left {n : ℕ} {u₁ u₂ v : Fin n → R}
    (h₁ : v ⬝ᵥ u₁ = 0) (h₂ : v ⬝ᵥ u₂ = 0) :
    oneAddOuterGL h₁ * oneAddOuterGL h₂ =
      oneAddOuterGL (by rw [dotProduct_add, h₁, h₂, add_zero] : v ⬝ᵥ (u₁ + u₂) = 0) := by
  ext i j
  have hprod : (1 + outerMatrix u₁ v) * (1 + outerMatrix u₂ v) = 1 + outerMatrix (u₁ + u₂) v := by
    rw [mul_add, mul_one, add_mul, one_mul, outerMatrix_mul_outerMatrix, h₂, zero_smul, add_zero,
      outerMatrix_add_left, add_assoc]
  exact congrFun (congrFun hprod i) j
private lemma oneAddOuterGL_mul_right {n : ℕ} {u v₁ v₂ : Fin n → R}
    (h₁ : v₁ ⬝ᵥ u = 0) (h₂ : v₂ ⬝ᵥ u = 0) :
    oneAddOuterGL h₁ * oneAddOuterGL h₂ =
      oneAddOuterGL (by rw [add_dotProduct, h₁, h₂, add_zero] : (v₁ + v₂) ⬝ᵥ u = 0) := by
  ext i j
  have hprod : (1 + outerMatrix u v₁) * (1 + outerMatrix u v₂) = 1 + outerMatrix u (v₁ + v₂) := by
    rw [mul_add, mul_one, add_mul, one_mul, outerMatrix_mul_outerMatrix, h₁, zero_smul, add_zero,
      outerMatrix_add_right, add_assoc]
  exact congrFun (congrFun hprod i) j
private lemma single_mul_single_eq_zero {n : ℕ} {i j k l : Fin n} (hjk : j ≠ k) (a b : R) :
    (Matrix.single i j a : Mat n R) * Matrix.single k l b = 0 := by
  ext r s
  simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun t _ ↦ ?_
  rcases eq_or_ne j t with rfl | htj
  · simp [hjk.symm]
  · simp [htj]
private lemma mul_single_mul_apply {n : ℕ} (A B : Mat n R) (i j p q : Fin n) (r : R) :
    (A * Matrix.single i j r * B) p q = A p i * r * B j q := by
  rw [Matrix.mul_apply, Finset.sum_eq_single j (fun x _ hxj ↦ by
      have h0 : (A * Matrix.single i j r) p x = 0 := by
        rw [Matrix.mul_apply]
        exact Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm hxj]
      rw [h0, zero_mul]) (fun hj ↦ False.elim (hj (Finset.mem_univ j))),
    Matrix.mul_apply, Finset.sum_eq_single i (fun _ _ hxi ↦ by simp [Ne.symm hxi])
    (fun hi ↦ False.elim (hi (Finset.mem_univ i)))]
  simp
private lemma two_transvection_col_eq {n : ℕ} {p q m : Fin n} (hpq : p ≠ q)
    (hpm : p ≠ m) (hqm : q ≠ m) (xp xq : R)
    (hxm : (Pi.single m (1 : R)) ⬝ᵥ (xp • Pi.single p 1 + xq • Pi.single q 1) = 0) :
    TauCeti.transvectionUnit hpm xp * TauCeti.transvectionUnit hqm xq = oneAddOuterGL hxm := by
  ext i j
  simp only [Units.val_mul, TauCeti.coe_transvectionUnit_eq_one_add_single, oneAddOuterGL]
  have hmul : (1 + Matrix.single p m xp) * (1 + Matrix.single q m xq) =
      (1 : Mat n R) + Matrix.single p m xp + Matrix.single q m xq := by
    rw [mul_add, mul_one, add_mul, one_mul, single_mul_single_eq_zero hqm.symm xp xq, add_zero]
  rw [congrFun (congrFun hmul i) j]
  simp only [Matrix.add_apply, Matrix.single_apply, outerMatrix, Matrix.of_apply, Pi.add_apply,
    Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  rcases eq_or_ne j m with rfl | hjm
  · rcases eq_or_ne i p with rfl | hip
    · simp [hpq, hpq.symm]
    · rcases eq_or_ne i q with rfl | hiq
      · simp [hpq, hpq.symm]
      · simp [hip, hiq, Ne.symm hip, Ne.symm hiq]
  · simp [hjm, Ne.symm hjm]
private lemma two_transvection_row_eq {n : ℕ} {p q m : Fin n} (hpq : p ≠ q)
    (hmp : m ≠ p) (hmq : m ≠ q) (yp yq : R)
    (hym : (yp • Pi.single p (1 : R) + yq • Pi.single q 1) ⬝ᵥ (Pi.single m 1) = 0) :
    TauCeti.transvectionUnit hmp yp * TauCeti.transvectionUnit hmq yq = oneAddOuterGL hym := by
  ext i j
  simp only [Units.val_mul, TauCeti.coe_transvectionUnit_eq_one_add_single, oneAddOuterGL]
  have hmul : (1 + Matrix.single m p yp) * (1 + Matrix.single m q yq) =
      (1 : Mat n R) + Matrix.single m p yp + Matrix.single m q yq := by
    rw [mul_add, mul_one, add_mul, one_mul, single_mul_single_eq_zero hmp.symm yp yq, add_zero]
  rw [congrFun (congrFun hmul i) j]
  simp only [Matrix.add_apply, Matrix.single_apply, outerMatrix, Matrix.of_apply, Pi.add_apply,
    Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  rcases eq_or_ne i m with rfl | him
  · rcases eq_or_ne j p with rfl | hjp
    · simp [hpq, hpq.symm]
    · rcases eq_or_ne j q with rfl | hjq
      · simp [hpq, hpq.symm]
      · simp [hjp, hjq, Ne.symm hjp, Ne.symm hjq]
  · simp [him, Ne.symm him]
private lemma conj_transvectionUnit_eq_oneAddOuterGL {n : ℕ} (g : GLn n R) {i j : Fin n}
    (hij : i ≠ j) (r : R) :
    ∃ huv : (fun k ↦ ((g⁻¹ : GLn n R) : Mat n R) j k) ⬝ᵥ (fun k ↦ r * (g : Mat n R) k i) = 0,
      g * TauCeti.transvectionUnit hij r * g⁻¹ = oneAddOuterGL huv := by
  let G : Mat n R := g
  let Ginv : Mat n R := (g⁻¹ : GLn n R)
  have huv : (fun k ↦ Ginv j k) ⬝ᵥ (fun k ↦ r * G k i) = 0 := by
    have hmul : (Ginv * G) j i = 0 := by rw [Units.inv_mul g, Matrix.one_apply_ne hij.symm]
    rw [Matrix.mul_apply] at hmul
    have hpull : (∑ k : Fin n, Ginv j k * (r * G k i)) = r * ∑ k : Fin n, Ginv j k * G k i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    simpa [dotProduct, hmul] using hpull
  refine ⟨huv, ?_⟩
  ext p q
  simp only [Units.val_mul, TauCeti.coe_transvectionUnit_eq_one_add_single, oneAddOuterGL]
  have hmat : G * (1 + Matrix.single i j r) * Ginv = 1 + G * Matrix.single i j r * Ginv := by
    rw [mul_add, mul_one, add_mul, Units.mul_inv g]
  rw [congrFun (congrFun hmat p) q, Matrix.add_apply, Matrix.add_apply,
    mul_single_mul_apply G Ginv i j p q r, outerMatrix, Matrix.of_apply]
  ring
private lemma vaserstein_three_index_commutator {n : ℕ} {p q m : Fin n}
    (hpq : p ≠ q) (hpm : p ≠ m) (hqm : q ≠ m) (xp xq yp yq : R) :
    let x : Fin n → R := xp • Pi.single p 1 + xq • Pi.single q 1
    let y : Fin n → R := yp • Pi.single p 1 + yq • Pi.single q 1
    ∀ hyx : y ⬝ᵥ x = 0, oneAddOuterGL hyx =
      ⁅TauCeti.transvectionUnit hpm xp * TauCeti.transvectionUnit hqm xq,
        TauCeti.transvectionUnit hpm.symm yp * TauCeti.transvectionUnit hqm.symm yq⁆ := by
  intro x y hyx
  let em : Fin n → R := Pi.single m 1
  have hxm : em ⬝ᵥ x = 0 := by simp [em, x, hpm, hqm]
  have hym : y ⬝ᵥ em = 0 := by simp [em, y, hpm.symm, hqm.symm]
  have hmm : em ⬝ᵥ em = 1 := by simp [em]
  rw [commutatorElement_def, two_transvection_col_eq hpq hpm hqm xp xq hxm,
    two_transvection_row_eq hpq hpm.symm hqm.symm yp yq hym]
  ext a b
  change (1 + outerMatrix x y) a b =
    ((1 + outerMatrix x em) * (1 + outerMatrix em y) *
      (1 - outerMatrix x em) * (1 - outerMatrix em y)) a b
  have h12 : (1 + outerMatrix x em) * (1 + outerMatrix em y) =
      1 + outerMatrix x em + outerMatrix em y + outerMatrix x y := by
    rw [mul_add, mul_one, add_mul, one_mul, outerMatrix_mul_outerMatrix, hmm, one_smul]
    abel
  have h123 : (1 + outerMatrix x em + outerMatrix em y + outerMatrix x y) *
      (1 - outerMatrix x em) = 1 + outerMatrix em y + outerMatrix x y := by
    rw [mul_sub, mul_one, add_mul, add_mul, add_mul, one_mul, outerMatrix_mul_outerMatrix,
      outerMatrix_mul_outerMatrix, outerMatrix_mul_outerMatrix, hxm, hyx]
    simp only [zero_smul, add_zero]
    abel
  have h1234 : (1 + outerMatrix em y + outerMatrix x y) * (1 - outerMatrix em y) =
      1 + outerMatrix x y := by
    rw [mul_sub, mul_one, add_mul, add_mul, one_mul, outerMatrix_mul_outerMatrix,
      outerMatrix_mul_outerMatrix, hym]
    simp only [zero_smul, add_zero]
    abel
  rw [h12, h123, h1234]
private lemma oneAddOuterGL_single_right_mem_relativeElementary {n : ℕ} {I : Ideal R}
    {p q l : Fin n} (hpq : p ≠ q) (hpl : p ≠ l) (hql : q ≠ l) {xp xq : R}
    (hxp : xp ∈ I) (hxq : xq ∈ I) (c : R) :
    let x : Fin n → R := xp • Pi.single p 1 + xq • Pi.single q 1
    let z : Fin n → R := c • Pi.single l 1
    ∀ hzx : z ⬝ᵥ x =
      0, oneAddOuterGL hzx ∈ PaperLib.Algebra.KTheory.relativeElementarySubgroup n R I := by
  intro x z hzx
  have hlz : (Pi.single l (1 : R)) ⬝ᵥ ((xp * c) • Pi.single p 1 + (xq * c) • Pi.single q 1) = 0 :=
    by simp [hpl, hql]
  have heq : oneAddOuterGL hzx = oneAddOuterGL hlz := by
    ext i j
    simp only [oneAddOuterGL, Matrix.add_apply, outerMatrix, Matrix.of_apply, x, z, Pi.add_apply,
      Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    rcases eq_or_ne j l with rfl | hjl
    · simp only [↓reduceIte, mul_one]
      ring
    · simp [hjl]
  rw [heq, ← two_transvection_col_eq hpq hpl hql (xp * c) (xq * c) hlz]
  exact mul_mem
    (PaperLib.Algebra.KTheory.transvectionUnit_mem_relativeElementarySubgroup hpl
      (I.mul_mem_right c hxp))
    (PaperLib.Algebra.KTheory.transvectionUnit_mem_relativeElementarySubgroup hql
      (I.mul_mem_right c hxq))
private lemma exists_third_index {n : ℕ} (hn : 3 ≤ n) (p q : Fin n) :
    ∃ m : Fin n, p ≠ m ∧ q ≠ m := by
  by_contra hnone
  push Not at hnone
  have huniv : (Finset.univ : Finset (Fin n)) ⊆ {p, q} := fun m _ ↦ by
    rw [Finset.mem_insert, Finset.mem_singleton]
    exact if hpm : p = m then Or.inl hpm.symm else Or.inr (hnone m hpm).symm
  have hcard := (Finset.card_le_card huniv).trans (Finset.card_insert_le p {q})
  rw [Finset.card_univ, Fintype.card_fin, Finset.card_singleton] at hcard
  omega
private lemma koszul_oneAddOuterGL_mem_relativeElementary {n : ℕ} {I : Ideal R} (hn : 3 ≤ n)
    {p q : Fin n} (hpq : p ≠ q) (v : Fin n → R) {c : R} (hc : c ∈ I) :
    let x : Fin n → R := (-c * v q) • Pi.single p 1 + (c * v p) • Pi.single q 1
    ∀ hvx : v ⬝ᵥ x =
      0, oneAddOuterGL hvx ∈ PaperLib.Algebra.KTheory.relativeElementarySubgroup n R I := by
  intro x hvx
  obtain ⟨m, hpm, hqm⟩ := exists_third_index hn p q
  let y : Fin n → R := v p • Pi.single p 1 + v q • Pi.single q 1
  have hyx : y ⬝ᵥ x = 0 := by
    simp only [y, x, dotProduct_add, dotProduct_smul, dotProduct_single, Pi.add_apply,
      Pi.smul_apply, Pi.single_eq_same, Pi.single_eq_of_ne hpq, Pi.single_eq_of_ne hpq.symm,
      smul_eq_mul, mul_one, mul_zero, add_zero, zero_add]
    ring
  have hxp_mem : -c * v q ∈ I := (neg_mul c (v q)) ▸ I.neg_mem (I.mul_mem_right (v q) hc)
  have hxq_mem : c * v p ∈ I := I.mul_mem_right (v p) hc
  have hy_mem : oneAddOuterGL hyx ∈ PaperLib.Algebra.KTheory.relativeElementarySubgroup n R I := by
    rw [vaserstein_three_index_commutator hpq hpm hqm (-c * v q) (c * v p) (v p) (v q) hyx]
    set A := TauCeti.transvectionUnit hpm (-c * v q) * TauCeti.transvectionUnit hqm (c * v p)
    set B := TauCeti.transvectionUnit hpm.symm (v p) * TauCeti.transvectionUnit hqm.symm (v q)
    have hA_rel := mul_mem
      (PaperLib.Algebra.KTheory.transvectionUnit_mem_relativeElementarySubgroup hpm hxp_mem)
      (PaperLib.Algebra.KTheory.transvectionUnit_mem_relativeElementarySubgroup hqm hxq_mem)
    have hB_elem := mul_mem (TauCeti.transvectionUnit_mem_elementarySubgroup hpm.symm (v p))
      (TauCeti.transvectionUnit_mem_elementarySubgroup hqm.symm (v q))
    have hcomm : ⁅A, B⁆ = A * (B * A⁻¹ * B⁻¹) := by
      rw [commutatorElement_def]
      group
    exact hcomm ▸ mul_mem hA_rel
      (PaperLib.Algebra.KTheory.conj_mem_relativeElementarySubgroup hB_elem (inv_mem hA_rel))
  let zf : Fin n → Fin n → R := fun l ↦ if p ≠ l ∧ q ≠ l then v l • Pi.single l 1 else 0
  have hzf_mem : ∀ F : Finset (Fin n), ∃ hFx : (∑ l ∈ F, zf l) ⬝ᵥ x = 0,
      oneAddOuterGL hFx ∈ PaperLib.Algebra.KTheory.relativeElementarySubgroup n R I := fun F ↦ by
    induction F using Finset.cons_induction with
    | empty =>
      have h0 : oneAddOuterGL (by simp : (0 : Fin n → R) ⬝ᵥ x = 0) = 1 := by
        ext i j
        simp [oneAddOuterGL, outerMatrix]
      exact ⟨by simp, by simp [Finset.sum_empty, h0]⟩
    | cons l F _ ih =>
      obtain ⟨hFx, hF_mem⟩ := ih
      by_cases hcond : p ≠ l ∧ q ≠ l
      · have hzf_eq : zf l = v l • Pi.single l 1 := by simp [zf, hcond]
        have hlx0 : (v l • Pi.single l (1 : R)) ⬝ᵥ x = 0 := by simp [x, hcond.1.symm, hcond.2.symm]
        have hlx : zf l ⬝ᵥ x = 0 := hzf_eq ▸ hlx0
        have hl_mem0 := oneAddOuterGL_single_right_mem_relativeElementary hpq hcond.1 hcond.2
          hxp_mem hxq_mem (v l) hlx0
        have hl_eq : oneAddOuterGL hlx = oneAddOuterGL hlx0 := by
          ext i j
          simp [oneAddOuterGL, outerMatrix, hzf_eq]
        refine ⟨by rw [Finset.sum_cons, add_dotProduct, hlx, hFx, add_zero], ?_⟩
        simpa only [Finset.sum_cons] using
          (oneAddOuterGL_mul_right hlx hFx) ▸ mul_mem (hl_eq ▸ hl_mem0) hF_mem
      · have hl0 : zf l = 0 := by simp [zf, hcond]
        exact ⟨by simp [hl0, hFx], by simpa [Finset.sum_cons, hl0] using hF_mem⟩
  obtain ⟨hSx, hS_mem⟩ := hzf_mem Finset.univ
  have hv_split : y + ∑ l : Fin n, zf l = v := by
    ext k
    have hz_eval : ∀ l : Fin n, zf l k = if l = k then if p ≠ l ∧ q ≠ l then v l else 0 else 0 :=
      fun l ↦ by
        by_cases hc : p ≠ l ∧ q ≠ l
        · simp [zf, hc, Pi.single_apply, eq_comm]
        · simp [zf, hc]
    simp only [y, Pi.add_apply, Finset.sum_apply, hz_eval, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rcases eq_or_ne p k with rfl | hpk
    · simp [hpq, hpq.symm]
    · rcases eq_or_ne q k with rfl | hqk
      · simp [hpq, hpq.symm]
      · simp [hpk, hqk, Ne.symm hpk, Ne.symm hqk]
  have heq : oneAddOuterGL hvx = oneAddOuterGL hyx * oneAddOuterGL hSx := by
    ext i j
    rw [oneAddOuterGL_mul_right hyx hSx]
    simp only [oneAddOuterGL, hv_split]
  exact heq ▸ mul_mem hy_mem hS_mem
private lemma oneAddOuterGL_mem_relativeElementary_of_unimodular {n : ℕ} {I : Ideal R}
    (hn : 3 ≤ n) {u v c : Fin n → R} (hvc : v ⬝ᵥ c = 1) (huv : v ⬝ᵥ u = 0)
    (huI : ∀ k : Fin n, u k ∈ I) :
    oneAddOuterGL huv ∈ PaperLib.Algebra.KTheory.relativeElementarySubgroup n R I := by
  let w : Fin n → Fin n → Fin n → R := fun p q ↦
    if p < q then (-(c p * u q - c q * u p) * v q) • Pi.single p 1 +
      ((c p * u q - c q * u p) * v p) • Pi.single q 1 else 0
  have hw_orth : ∀ p q : Fin n, v ⬝ᵥ w p q = 0 := fun p q ↦ by
    by_cases hpq : p < q
    · simp only [w, hpq, ↓reduceIte, dotProduct_add, dotProduct_smul, dotProduct_single,
        smul_eq_mul, mul_one]
      ring
    · simp [w, hpq]
  have hw_mem : ∀ p q : Fin n,
      oneAddOuterGL (hw_orth p q) ∈ PaperLib.Algebra.KTheory.relativeElementarySubgroup n R I :=
        fun p q ↦ by
    by_cases hpq : p < q
    · have hβI := I.sub_mem (I.mul_mem_left (c p) (huI q)) (I.mul_mem_left (c q) (huI p))
      have hmem := koszul_oneAddOuterGL_mem_relativeElementary hn (ne_of_lt hpq) v hβI
      simpa only [w, hpq, ↓reduceIte] using
        hmem (by simpa only [w, hpq, ↓reduceIte] using hw_orth p q)
    · have h0 : oneAddOuterGL (hw_orth p q) = 1 := by
        ext i j
        simp [oneAddOuterGL, outerMatrix, w, hpq]
      exact h0 ▸ one_mem _
  have hsum_mem : ∀ (f : Fin n → Fin n → R) (S : Finset (Fin n)),
      (∀ a ∈ S, ∃ ha : v ⬝ᵥ f a = 0,
        oneAddOuterGL ha ∈ PaperLib.Algebra.KTheory.relativeElementarySubgroup n R I) →
      ∃ hS : v ⬝ᵥ (∑ a ∈ S, f a) = 0,
        oneAddOuterGL hS ∈ PaperLib.Algebra.KTheory.relativeElementarySubgroup n R I :=
          fun f S hf ↦ by
    induction S using Finset.cons_induction with
    | empty => exact ⟨by simp, by simp [Finset.sum_empty, oneAddOuterGL_zero_left]⟩
    | cons a S _ ih =>
      obtain ⟨ha0, ha_mem⟩ := hf a (Finset.mem_cons_self a S)
      obtain ⟨hS0, hS_mem⟩ := ih (fun b hb ↦ hf b (Finset.mem_cons_of_mem hb))
      refine ⟨by rw [Finset.sum_cons, dotProduct_add, ha0, hS0, add_zero], ?_⟩
      simpa only [Finset.sum_cons] using (oneAddOuterGL_mul_left ha0 hS0) ▸ mul_mem ha_mem hS_mem
  obtain ⟨houter, houter_mem⟩ := hsum_mem (fun p ↦ ∑ q : Fin n, w p q) Finset.univ fun p _ ↦
    hsum_mem (w p) Finset.univ fun q _ ↦ ⟨hw_orth p q, hw_mem p q⟩
  have hsum_eq : (∑ p : Fin n, ∑ q : Fin n, w p q) = u := by
    ext k
    simp only [Finset.sum_apply]
    have hw_eval : ∀ p q : Fin n, w p q k =
        (if p = k then if p < q then -(c p * u q - c q * u p) * v q else 0 else 0) +
          (if q = k then if p < q then (c p * u q - c q * u p) * v p else 0 else 0) := fun p q ↦ by
      by_cases hpq : p < q
      · simp [w, hpq, Pi.single_apply, eq_comm]
      · simp [w, hpq]
    simp_rw [hw_eval, Finset.sum_add_distrib]
    have hleft : (∑ p : Fin n, ∑ q : Fin n,
        if p = k then if p < q then -(c p * u q - c q * u p) * v q else 0 else 0) =
        ∑ q : Fin n, if k < q then -(c k * u q - c q * u k) * v q else 0 := by
      rw [Finset.sum_eq_single k (fun p _ hpk ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hpk])
        (fun hk ↦ False.elim (hk (Finset.mem_univ k)))]
      simp
    have hright : (∑ p : Fin n, ∑ q : Fin n,
        if q = k then if p < q then (c p * u q - c q * u p) * v p else 0 else 0) =
        ∑ p : Fin n, if p < k then (c p * u k - c k * u p) * v p else 0 := by
      rw [Finset.sum_comm, Finset.sum_eq_single k
        (fun q _ hqk ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hqk])
        (fun hk ↦ False.elim (hk (Finset.mem_univ k)))]
      simp
    rw [hleft, hright, ← Finset.sum_add_distrib]
    have hterm : ∀ p : Fin n,
        (if k < p then -(c k * u p - c p * u k) * v p else 0) +
          (if p < k then (c p * u k - c k * u p) * v p else 0) =
        (c p * u k - c k * u p) * v p := fun p ↦ by
      rcases lt_trichotomy p k with hlt | rfl | hgt
      · simp [hlt, not_lt_of_gt hlt]
      · simp
      · simp only [hgt, not_lt_of_gt hgt, ↓reduceIte, add_zero]
        ring
    simp_rw [hterm]
    have hlin : (∑ p : Fin n, (c p * u k - c k * u p) * v p) = u k * (v ⬝ᵥ c) - c k * (v ⬝ᵥ u) := by
      simp only [dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hlin, hvc, huv]
    ring
  have heq : oneAddOuterGL huv = oneAddOuterGL houter := by
    ext i j
    simp only [oneAddOuterGL, hsum_eq]
  exact heq ▸ houter_mem

/-- For `n ≥ 3`, conjugating `transvectionUnit hij a` (`a ∈ I`) by any `g : GL_n(R)` stays inside
`PaperLib.Algebra.KTheory.relativeElementarySubgroup n R I`. -/
theorem conj_transvectionUnit_mem_relativeElementarySubgroup {n : ℕ} {I : Ideal R} (hn : 3 ≤ n)
    (g : GeneralLinearGroup (Fin n) R) {i j : Fin n} (hij : i ≠ j) {a : R} (ha : a ∈ I) :
    g * TauCeti.transvectionUnit hij a * g⁻¹ ∈
      PaperLib.Algebra.KTheory.relativeElementarySubgroup n R I := by
  obtain ⟨huv, hconj⟩ := conj_transvectionUnit_eq_oneAddOuterGL g hij a
  rw [hconj]
  have hvc : (fun k ↦ ((g⁻¹ : GLn n R) : Mat n R) j k) ⬝ᵥ (fun k ↦ (g : Mat n R) k j) = 1 := by
    have hmul : (((g⁻¹ : GLn n R) : Mat n R) * (g : Mat n R)) j j = 1 := by
      rw [Units.inv_mul g, Matrix.one_apply_eq]
    simpa [Matrix.mul_apply, dotProduct] using hmul
  exact oneAddOuterGL_mem_relativeElementary_of_unimodular hn hvc huv (fun _ ↦ I.mul_mem_right _ ha)
/-- For `n ≥ 3`, conjugating any elementary transvection by any `g` stays inside `E_n(R)`. -/
theorem conj_transvectionUnit_mem_elementarySubgroup {n : ℕ} (hn : 3 ≤ n)
    (g : GeneralLinearGroup (Fin n) R) {i j : Fin n} (hij : i ≠ j) (a : R) :
    g * TauCeti.transvectionUnit hij a * g⁻¹ ∈ TauCeti.elementarySubgroup (Fin n) R :=
  PaperLib.Algebra.KTheory.relativeElementarySubgroup_le_elementarySubgroup n R ⊤
    (conj_transvectionUnit_mem_relativeElementarySubgroup hn g hij Submodule.mem_top)
/-- **Suslin's Normality Theorem**: `E_n(R)` is normal in `GL_n(R)` for `3 ≤ n`. -/
theorem elementarySubgroup_normal_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    (TauCeti.elementarySubgroup (Fin n) R).Normal where
  conj_mem x hx g := by
    rw [TauCeti.elementarySubgroup_def] at hx
    induction hx using Subgroup.closure_induction with
    | mem _ hy =>
      rcases hy with ⟨i, j, hij, a, rfl⟩
      exact conj_transvectionUnit_mem_elementarySubgroup hn g hij a
    | one => simp
    | mul y z _ _ ihy ihz =>
      exact (show g * (y * z) * g⁻¹ = (g * y * g⁻¹) * (g * z * g⁻¹) by group) ▸ mul_mem ihy ihz
    | inv y _ ihy =>
      exact (show g * y⁻¹ * g⁻¹ = (g * y * g⁻¹)⁻¹ by group) ▸ inv_mem ihy
/-- For `n ≥ 3`, the normal core of `TauCeti.elementarySubgroup (Fin n) R` coincides with itself. -/
theorem normalCore_elementarySubgroup_eq_self {n : ℕ} (hn : 3 ≤ n) :
    (TauCeti.elementarySubgroup (Fin n) R).normalCore = TauCeti.elementarySubgroup (Fin n) R :=
  @Subgroup.normalCore_eq_self (GeneralLinearGroup (Fin n) R) _
    (TauCeti.elementarySubgroup (Fin n) R) (elementarySubgroup_normal_of_three_le hn)
/-- **Suslin's Relative Normality Theorem**: `E_n(R, I)` is normal in `GL_n(R)` for `3 ≤ n`. -/
theorem relativeElementarySubgroup_normal_of_three_le {n : ℕ} (I : Ideal R) (hn : 3 ≤ n) :
    (PaperLib.Algebra.KTheory.relativeElementarySubgroup n R I).Normal where
  conj_mem x hx g := by
    rw [PaperLib.Algebra.KTheory.relativeElementarySubgroup_def] at hx
    induction hx using Subgroup.closure_induction with
    | mem _ hy =>
      rcases hy with ⟨e, he, i, j, hij, a, ha, rfl⟩
      have hrew : g * (e * TauCeti.transvectionUnit hij a * e⁻¹) * g⁻¹ =
          (g * e * g⁻¹) * (g * TauCeti.transvectionUnit hij a * g⁻¹) * (g * e * g⁻¹)⁻¹ := by group
      exact hrew ▸ PaperLib.Algebra.KTheory.conj_mem_relativeElementarySubgroup
        ((elementarySubgroup_normal_of_three_le hn).conj_mem e he g)
        (conj_transvectionUnit_mem_relativeElementarySubgroup hn g hij ha)
    | one => simp
    | mul y z _ _ ihy ihz =>
      exact (show g * (y * z) * g⁻¹ = (g * y * g⁻¹) * (g * z * g⁻¹) by group) ▸ mul_mem ihy ihz
    | inv y _ ihy =>
      exact (show g * y⁻¹ * g⁻¹ = (g * y * g⁻¹)⁻¹ by group) ▸ inv_mem ihy
/-- **Perfection of Unstable Elementary Subgroups ($n \ge 3$)**: `⁅E_n(R), E_n(R)⁆ = E_n(R)`. -/
theorem commutator_elementarySubgroup_eq_self_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    ⁅TauCeti.elementarySubgroup (Fin n) R, TauCeti.elementarySubgroup (Fin n) R⁆ =
      TauCeti.elementarySubgroup (Fin n) R :=
  TauCeti.commutator_elementarySubgroup_self (by simpa using hn)
/-- **Relative Elementary Commutator Identity ($n \ge 3$)** (Bass-Milnor-Serre 1967, Prop. 1.5). -/
theorem commutator_relativeElementarySubgroup_eq_self_of_three_le {n : ℕ} (I : Ideal R)
    (hn : 3 ≤ n) :
    ⁅PaperLib.Algebra.KTheory.relativeElementarySubgroup n R I,
      TauCeti.elementarySubgroup (Fin n) R⁆ =
      PaperLib.Algebra.KTheory.relativeElementarySubgroup n R I := by
  apply le_antisymm
  · rw [Subgroup.commutator_le]
    intro x hx e he
    have hcomm : ⁅x, e⁆ = x * (e * x⁻¹ * e⁻¹) := by
      rw [commutatorElement_def]
      group
    exact hcomm ▸ mul_mem hx
      (PaperLib.Algebra.KTheory.conj_mem_relativeElementarySubgroup he (inv_mem hx))
  · rw [PaperLib.Algebra.KTheory.relativeElementarySubgroup_le_iff]
    intro e he i k hik a ha
    obtain ⟨j, hij, hkj⟩ := exists_third_index hn i k
    have hjk : j ≠ k := hkj.symm
    have hchevalley : TauCeti.transvectionUnit hik a =
        ⁅TauCeti.transvectionUnit hij a, TauCeti.transvectionUnit hjk 1⁆ := by
      simpa [mul_one] using (TauCeti.commutatorElement_transvectionUnit hij hjk hik a 1).symm
    have hconj : e * TauCeti.transvectionUnit hik a * e⁻¹ =
        ⁅e * TauCeti.transvectionUnit hij a * e⁻¹, e * TauCeti.transvectionUnit hjk 1 * e⁻¹⁆ := by
      rw [hchevalley, commutatorElement_def]
      group
    exact hconj ▸ Subgroup.commutator_mem_commutator
      (PaperLib.Algebra.KTheory.conj_mem_relativeElementarySubgroup he
        (PaperLib.Algebra.KTheory.transvectionUnit_mem_relativeElementarySubgroup hij ha))
      (mul_mem (mul_mem he (TauCeti.transvectionUnit_mem_elementarySubgroup hjk 1)) (inv_mem he))

end SuslinNormality

/-! ### 3. Matrix Rank Reduction and Surjective / Bijective $K_1$ Stability -/

section SurjectiveStability

variable {R : Type*} [CommRing R]

private lemma mul_left_transvection_apply {n : ℕ} {i j : Fin n} (hij : i ≠ j) (c : R)
    (M : Mat n R) (r s : Fin n) : ((TauCeti.transvectionUnit hij c : Mat n R) * M) r s =
      M r s + if r = i then c * M j s else 0 := by
  rw [TauCeti.coe_transvectionUnit_eq_one_add_single, add_mul, one_mul, Matrix.add_apply,
    Matrix.mul_apply]
  congr 1
  rcases eq_or_ne r i with rfl | hri
  · rw [Finset.sum_eq_single j (fun _ _ hlj ↦ by simp [Ne.symm hlj])
      (fun hj ↦ False.elim (hj (Finset.mem_univ j)))]
    simp
  · simp only [hri, ↓reduceIte]
    exact Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm hri]
private lemma exists_clear_last_col_elementary {m : ℕ} (h : GLn (m + 1) R)
    (hlast : ∀ j : Fin (m + 1), (h : Mat (m + 1) R) (Fin.last m) j =
      if j = Fin.last m then 1 else 0) :
    ∃ e₂ ∈ TauCeti.elementarySubgroup (Fin (m + 1)) R,
      (∀ j : Fin (m + 1), ((e₂ * h : GLn (m + 1) R) : Mat (m + 1) R) (Fin.last m) j =
        if j = Fin.last m then 1 else 0) ∧
      (∀ i : Fin m, ((e₂ * h : GLn (m + 1) R) : Mat (m + 1) R) i.castSucc (Fin.last m) = 0) := by
  have hind : ∀ F : Finset (Fin m), ∃ e₂ ∈ TauCeti.elementarySubgroup (Fin (m + 1)) R,
      (∀ j : Fin (m + 1), ((e₂ * h : GLn (m + 1) R) : Mat (m + 1) R) (Fin.last m) j =
        if j = Fin.last m then 1 else 0) ∧
      (∀ i : Fin m, ((e₂ * h : GLn (m + 1) R) : Mat (m + 1) R) i.castSucc (Fin.last m) =
        if i ∈ F then 0 else (h : Mat (m + 1) R) i.castSucc (Fin.last m)) := fun F ↦ by
    induction F using Finset.cons_induction with
    | empty => exact ⟨1, one_mem _, fun j ↦ by simp [hlast j], fun i ↦ by simp⟩
    | cons k F _ ih =>
      obtain ⟨eF, heF, hrowF, hcolF⟩ := ih
      let c : R := -(((eF * h : GLn (m + 1) R) : Mat (m + 1) R) k.castSucc (Fin.last m))
      have hklast : k.castSucc ≠ Fin.last m := Fin.castSucc_ne_last k
      refine ⟨TauCeti.transvectionUnit hklast c * eF,
        mul_mem (TauCeti.transvectionUnit_mem_elementarySubgroup hklast c) heF, ?_, ?_⟩
      · intro j
        rw [mul_assoc, Units.val_mul, mul_left_transvection_apply hklast c _ (Fin.last m) j]
        simp only [hklast.symm, ↓reduceIte, add_zero, hrowF j]
      · intro i
        rw [mul_assoc, Units.val_mul,
          mul_left_transvection_apply hklast c _ i.castSucc (Fin.last m)]
        rcases eq_or_ne i k with rfl | hik
        · simp [c, hrowF (Fin.last m)]
        · simp [show i.castSucc ≠ k.castSucc from fun hcs ↦ hik (Fin.castSucc_inj.mp hcs),
            hik, hcolF i]
  obtain ⟨e₂, he₂, hrow, hcol⟩ := hind Finset.univ
  exact ⟨e₂, he₂, hrow, fun i ↦ by simpa using hcol i⟩

/-- **One-Step Matrix Rank Reduction under $\mathrm{sr}(R) \le 2$** ($m \ge 2$). -/
theorem exists_stabilizeGL_succ_mul_elementary_of_hasStableRange_two
    [Ring.HasStableRange 2 R] {m : ℕ} (hm : 2 ≤ m) (g : GeneralLinearGroup (Fin (m + 1)) R) :
    ∃ u : GeneralLinearGroup (Fin m) R, ∃ e ∈ TauCeti.elementarySubgroup (Fin (m + 1)) R,
      g = TauCeti.stabilizeGL R (Nat.le_succ m) u * e := by
  have hnt : Nontrivial (Fin (m + 1)) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩⟩
  let lastRow : Fin (m + 1) → R := fun j ↦ (g : Mat (m + 1) R) (Fin.last m) j
  have hunimod : Module.IsUnimodular R lastRow := by
    rw [← Matrix.isRightUnimodularRow_iff_isUnimodular, Matrix.isRightUnimodularRow_iff]
    refine ⟨fun j ↦ ((g⁻¹ : GLn (m + 1) R) : Mat (m + 1) R) j (Fin.last m), ?_⟩
    have hmul : ((g : Mat (m + 1) R) * ((g⁻¹ : GLn (m + 1) R) : Mat (m + 1) R))
        (Fin.last m) (Fin.last m) = 1 := by rw [Units.mul_inv g, Matrix.one_apply_eq]
    simpa [Matrix.mul_apply, dotProduct, lastRow] using hmul
  have heq_last := (Matrix.elementaryRowEquiv_single_of_hasStableRange (R := R) (d := 2) (by omega)
    (by omega) hunimod).trans
    (Matrix.elementaryRowEquiv_single_of_isUnit (Fin.last m) (j₀ := (0 : Fin (m + 1))) (by simp))
  obtain ⟨e₁, he₁, hvec⟩ := Matrix.elementaryRowEquiv_iff.mp heq_last
  let h : GLn (m + 1) R := g * e₁
  have hlast : ∀ j : Fin (m + 1), (h : Mat (m + 1) R) (Fin.last m) j =
      if j = Fin.last m then 1 else 0 := fun j ↦ by
    have hvj := congrFun hvec j
    simp only [Matrix.vecMul, dotProduct, lastRow, Pi.single_apply] at hvj
    simpa [h, Units.val_mul, Matrix.mul_apply, eq_comm] using hvj
  obtain ⟨e₂, he₂, hrow, hcol⟩ := exists_clear_last_col_elementary h hlast
  let k : GLn (m + 1) R := e₂ * h
  let U : Mat m R := Matrix.of fun i j ↦ (k : Mat (m + 1) R) i.castSucc j.castSucc
  let V : Mat m R :=
    Matrix.of fun i j ↦ ((k⁻¹ : GLn (m + 1) R) : Mat (m + 1) R) i.castSucc j.castSucc
  have hUV : U * V = 1 := by
    ext i j
    have hkk : ((k : Mat (m + 1) R) * ((k⁻¹ : GLn (m + 1) R) : Mat (m + 1) R))
        i.castSucc j.castSucc = (1 : Mat (m + 1) R) i.castSucc j.castSucc := by rw [Units.mul_inv k]
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc, hcol i, zero_mul, add_zero] at hkk
    simpa [U, V, Matrix.mul_apply, Matrix.one_apply, Fin.castSucc_inj] using hkk
  have hVU : V * U = 1 := by
    ext i j
    have hkk : (((k⁻¹ : GLn (m + 1) R) : Mat (m + 1) R) * (k : Mat (m + 1) R))
        i.castSucc j.castSucc = (1 : Mat (m + 1) R) i.castSucc j.castSucc := by rw [Units.inv_mul k]
    have hj0 : (k : Mat (m + 1) R) (Fin.last m) j.castSucc = 0 := by
      rw [hrow j.castSucc]
      simp [Fin.castSucc_ne_last j]
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc, hj0, mul_zero, add_zero] at hkk
    simpa [U, V, Matrix.mul_apply, Matrix.one_apply, Fin.castSucc_inj] using hkk
  let u : GLn m R := ⟨U, V, hUV, hVU⟩
  let s : GLn (m + 1) R := TauCeti.stabilizeGL R (Nat.le_succ m) u
  have hs_eq : e₂ * (g * e₁) = s := by
    ext i j
    change (k : Mat (m + 1) R) i j = _
    rw [TauCeti.coe_stabilizeGL_apply]
    refine Fin.lastCases (motive := fun i ↦ (k : Mat (m + 1) R) i j =
        if hij : (i : ℕ) < m ∧ (j : ℕ) < m then u ⟨i, hij.1⟩ ⟨j, hij.2⟩
        else (1 : Mat (m + 1) R) i j) ?_ (fun i₀ ↦ ?_) i
    · simp only [Fin.val_last, lt_self_iff_false, false_and, ↓reduceDIte, Matrix.one_apply, eq_comm]
      exact (hrow j).symm
    · refine Fin.lastCases (motive := fun j ↦ (k : Mat (m + 1) R) i₀.castSucc j =
          if hij : (i₀.castSucc : ℕ) < m ∧ (j : ℕ) < m then u ⟨i₀.castSucc, hij.1⟩ ⟨j, hij.2⟩
          else (1 : Mat (m + 1) R) i₀.castSucc j) ?_ (fun j₀ ↦ ?_) j
      · simp only [Fin.val_last, lt_self_iff_false, and_false, ↓reduceDIte,
          Matrix.one_apply_ne (Fin.castSucc_ne_last i₀)]
        exact hcol i₀
      · simp only [Fin.val_castSucc, i₀.isLt, j₀.isLt, and_self, ↓reduceDIte]
        rfl
  have hg_decomp : g = s * ((s⁻¹ * e₂⁻¹ * s) * e₁⁻¹) := by
    rw [eq_mul_inv_of_mul_eq (eq_inv_mul_of_mul_eq hs_eq)]
    group
  exact ⟨u, (s⁻¹ * e₂⁻¹ * s) * e₁⁻¹, mul_mem
    ((elementarySubgroup_normal_of_three_le (R := R) (n := m + 1) (by omega)).conj_mem
      e₂⁻¹ (inv_mem he₂) s⁻¹) (inv_mem he₁), hg_decomp⟩
/-- **Iterated Matrix Rank Reduction to $\mathrm{GL}_2(R)$** (Bass-Milnor-Serre 1967, §1). -/
theorem exists_stabilizeGL_two_mul_elementary_of_hasStableRange_two
    [Ring.HasStableRange 2 R] {n : ℕ} (hn : 2 ≤ n) (g : GeneralLinearGroup (Fin n) R) :
    ∃ u : GeneralLinearGroup (Fin 2) R, ∃ e ∈ TauCeti.elementarySubgroup (Fin n) R,
      g = TauCeti.stabilizeGL R hn u * e := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 2 := ⟨n - 2, by omega⟩
  induction k with
  | zero => exact ⟨g, 1, one_mem _, by simp⟩
  | succ k ih =>
    obtain ⟨g', e₁, he₁, hg⟩ :=
      exists_stabilizeGL_succ_mul_elementary_of_hasStableRange_two (R := R) (by omega) g
    obtain ⟨u, e₀, he₀, hg'⟩ := ih (by omega) g'
    have he₀_stab := TauCeti.map_stabilizeGL_elementarySubgroup_le (Nat.le_succ (k + 2))
      ⟨e₀, he₀, rfl⟩
    refine ⟨u, TauCeti.stabilizeGL R (Nat.le_succ (k + 2)) e₀ * e₁, mul_mem he₀_stab he₁, ?_⟩
    rw [hg, hg', map_mul, TauCeti.stabilizeGL_stabilizeGL, mul_assoc]
/-- **Surjective $K_1$ Stability at Rank $2$** under `Ring.HasStableRange 2 R`. -/
theorem algebraicK1_mk_two_surjective_of_hasStableRange_two [Ring.HasStableRange 2 R] :
    Function.Surjective (TauCeti.AlgebraicK1.mk R 2) := fun x ↦ by
  obtain ⟨m, v, rfl⟩ := TauCeti.AlgebraicK1.exists_mk x
  obtain ⟨u, e, he, hg⟩ := exists_stabilizeGL_two_mul_elementary_of_hasStableRange_two
    (le_max_right m 2) (TauCeti.stabilizeGL R (le_max_left m 2) v)
  refine ⟨u, ?_⟩
  rw [← TauCeti.AlgebraicK1.mk_stabilizeGL (le_max_left m 2) v, hg, map_mul,
    TauCeti.AlgebraicK1.mk_stabilizeGL,
    TauCeti.AlgebraicK1.mk_eq_one_of_mem_elementarySubgroup he, mul_one]
/-- **Surjective $K_1$ Stability ($n \ge 2$)** under `Ring.HasStableRange 2 R`. -/
theorem algebraicK1_mk_surjective_of_hasStableRange_two [Ring.HasStableRange 2 R] {n : ℕ}
    (hn : 2 ≤ n) : Function.Surjective (TauCeti.AlgebraicK1.mk R n) := fun x ↦ by
  obtain ⟨u, rfl⟩ := algebraicK1_mk_two_surjective_of_hasStableRange_two (R := R) x
  exact ⟨TauCeti.stabilizeGL R hn u, TauCeti.AlgebraicK1.mk_stabilizeGL hn u⟩
/-- **Surjective $SK_1$ Stability ($n \ge 2$)** under `Ring.HasStableRange 2 R`. -/
theorem specialK1_mkSL_surjective_of_hasStableRange_two [Ring.HasStableRange 2 R] {n : ℕ}
    (hn : 2 ≤ n) : Function.Surjective (PaperLib.Algebra.KTheory.SpecialK1.mkSL (R := R) n) :=
      fun x ↦ by
  obtain ⟨g, hg⟩ := algebraicK1_mk_surjective_of_hasStableRange_two (R := R) hn x.1
  have hdet : GeneralLinearGroup.det g = 1 := by
    rw [← PaperLib.Algebra.KTheory.AlgebraicK1.det_mk n g, hg,
      PaperLib.Algebra.KTheory.mem_specialK1_iff.mp x.2]
  let A : SpecialLinearGroup (Fin n) R :=
    ⟨(g : Mat n R), by rw [← GeneralLinearGroup.val_det_apply, hdet, Units.val_one]⟩
  refine ⟨A, Subtype.ext ?_⟩
  rw [PaperLib.Algebra.KTheory.SpecialK1.coe_mkSL, (Units.ext rfl : A.toGL = g), hg]

end SurjectiveStability

/-- Over any Dedekind domain `R` and `n ≥ 2`, `TauCeti.AlgebraicK1.mk R n` is surjective. -/
theorem algebraicK1_mk_surjective_of_isDedekindDomain (R : Type*) [CommRing R]
    [IsDedekindDomain R] {n : ℕ} (hn : 2 ≤ n) :
    Function.Surjective (TauCeti.AlgebraicK1.mk R n) := by
  have hSR : Ring.HasStableRange 2 R := hasStableRange_two_of_isDedekindDomain R
  exact algebraicK1_mk_surjective_of_hasStableRange_two hn
/-- Over any $S$-integer localization `Localization S` of a number field `F` and `n ≥ 2`,
`TauCeti.AlgebraicK1.mk (Localization S) n` is surjective. -/
theorem algebraicK1_mk_surjective_sIntegerLocalization (F : Type*) [Field F] [NumberField F]
    (S : Submonoid (NumberField.RingOfIntegers F)) {n : ℕ} (hn : 2 ≤ n) :
    Function.Surjective (TauCeti.AlgebraicK1.mk (Localization S) n) := by
  have hSR : Ring.HasStableRange 2 (Localization S) := hasStableRange_two_sIntegerLocalization F S
  exact algebraicK1_mk_surjective_of_hasStableRange_two hn
/-- Stabilization homomorphism from `GL_n(R) ⧸ (E_n(R)).normalCore` to `AlgebraicK1 R`. -/
def unstableQuotientToK1 (R : Type*) [CommRing R] (n : ℕ) :
    (GeneralLinearGroup (Fin n) R ⧸ (TauCeti.elementarySubgroup (Fin n) R).normalCore) →*
      TauCeti.AlgebraicK1 R :=
  QuotientGroup.lift (TauCeti.elementarySubgroup (Fin n) R).normalCore
    (TauCeti.AlgebraicK1.mk R n) fun _ hg ↦
      TauCeti.AlgebraicK1.mk_eq_one_of_mem_elementarySubgroup
        ((TauCeti.elementarySubgroup (Fin n) R).normalCore_le hg)
/-- Evaluation of `unstableQuotientToK1` on a quotient class. -/
@[scoped simp] theorem unstableQuotientToK1_mk (R : Type*) [CommRing R] (n : ℕ)
    (g : GeneralLinearGroup (Fin n) R) :
    unstableQuotientToK1 R n
      (g : GeneralLinearGroup (Fin n) R ⧸ (TauCeti.elementarySubgroup (Fin n) R).normalCore) =
      TauCeti.AlgebraicK1.mk R n g := rfl
/-- Determinant homomorphism descending from `GL_n(R) ⧸ (E_n(R)).normalCore` to `Rˣ`. -/
def unstableQuotientDet (R : Type*) [CommRing R] (n : ℕ) :
    (GeneralLinearGroup (Fin n) R ⧸ (TauCeti.elementarySubgroup (Fin n) R).normalCore) →* Rˣ :=
  QuotientGroup.lift (TauCeti.elementarySubgroup (Fin n) R).normalCore
    GeneralLinearGroup.det fun _ hg ↦
      TauCeti.elementarySubgroup_le_iff
        (H := (GeneralLinearGroup.det (n := Fin n) (R := R)).ker).mpr
        (fun _ _ hij c ↦ TauCeti.det_transvectionUnit hij c)
        ((TauCeti.elementarySubgroup (Fin n) R).normalCore_le hg)
/-- Evaluation of `unstableQuotientDet` on a quotient class. -/
@[scoped simp] theorem unstableQuotientDet_mk (R : Type*) [CommRing R] (n : ℕ)
    (g : GeneralLinearGroup (Fin n) R) :
    unstableQuotientDet R n
      (g : GeneralLinearGroup (Fin n) R ⧸ (TauCeti.elementarySubgroup (Fin n) R).normalCore) =
      GeneralLinearGroup.det g := rfl
/-- Compatibility of `AlgebraicK1.det` with `unstableQuotientToK1` and `unstableQuotientDet`. -/
theorem det_comp_unstableQuotientToK1 (R : Type*) [CommRing R] (n : ℕ) :
    (PaperLib.Algebra.KTheory.AlgebraicK1.det R).comp (unstableQuotientToK1 R n) =
      unstableQuotientDet R n := by
  refine MonoidHom.ext fun x ↦ ?_
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective _ x
  simp [unstableQuotientDet_mk, PaperLib.Algebra.KTheory.AlgebraicK1.det_mk]
/-- For `n ≥ 3`, `g` maps to `1` in `GL_n(R) ⧸ (E_n(R)).normalCore` iff `g ∈ E_n(R)`. -/
theorem unstableQuotient_mk_eq_one_iff_of_three_le {R : Type*} [CommRing R] {n : ℕ} (hn : 3 ≤ n)
    (g : GeneralLinearGroup (Fin n) R) :
    QuotientGroup.mk' (TauCeti.elementarySubgroup (Fin n) R).normalCore g = 1 ↔
      g ∈ TauCeti.elementarySubgroup (Fin n) R := by
  rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, normalCore_elementarySubgroup_eq_self hn]
/-- Surjectivity of `unstableQuotientToK1 R n` for `n ≥ 2` under `Ring.HasStableRange 2 R`. -/
theorem unstableQuotientToK1_surjective_of_hasStableRange_two {R : Type*} [CommRing R]
    [Ring.HasStableRange 2 R] {n : ℕ} (hn : 2 ≤ n) :
    Function.Surjective (unstableQuotientToK1 R n) := fun x ↦ by
  obtain ⟨g, rfl⟩ := algebraicK1_mk_surjective_of_hasStableRange_two (R := R) hn x
  exact ⟨g, unstableQuotientToK1_mk R n g⟩
/-- Over a commutative $\mathrm{GE}_2$-ring of stable range at most `2`, every determinant-one
matrix of arbitrary rank `n` belongs to `TauCeti.elementarySubgroup (Fin n) R`. -/
theorem mem_elementarySubgroup_of_det_eq_one_of_hasStableRange_two_of_isGE2Ring {R : Type*}
    [CommRing R] [Ring.HasStableRange 2 R] [Ring.IsGE2Ring R] {n : ℕ}
    {g : GeneralLinearGroup (Fin n) R} (hdet : GeneralLinearGroup.det g = 1) :
    g ∈ TauCeti.elementarySubgroup (Fin n) R := by
  rcases n with _ | _ | k
  · exact (Units.ext (Matrix.ext fun i ↦ Fin.elim0 i) : g = 1) ▸ one_mem _
  · have h1 : g = 1 := by
      have hd := congrArg Units.val hdet
      ext i j
      fin_cases i
      fin_cases j
      simpa [GeneralLinearGroup.val_det_apply] using hd
    exact h1 ▸ one_mem _
  · have hn : 2 ≤ k + 2 := by omega
    obtain ⟨u, e, he, rfl⟩ :=
      exists_stabilizeGL_two_mul_elementary_of_hasStableRange_two (R := R) hn g
    have he_det : GeneralLinearGroup.det e = 1 :=
      TauCeti.elementarySubgroup_le_iff
        (H := (GeneralLinearGroup.det (n := Fin (k + 2)) (R := R)).ker).mpr
        (fun _ _ hij c ↦ TauCeti.det_transvectionUnit hij c) he
    have hu_det : GeneralLinearGroup.det u = 1 := by
      simpa [TauCeti.det_stabilizeGL, he_det] using hdet
    let A : SpecialLinearGroup (Fin 2) R :=
      ⟨(u : Mat 2 R), by rw [← GeneralLinearGroup.val_det_apply, hu_det, Units.val_one]⟩
    have hu_elem : u ∈ TauCeti.elementarySubgroup (Fin 2) R :=
      (Units.ext rfl : A.toGL = u) ▸ (Ring.isGE2Ring_iff (R := R)).mp inferInstance A
    exact mul_mem (TauCeti.map_stabilizeGL_elementarySubgroup_le hn ⟨u, hu_elem, rfl⟩) he
/-- Over a commutative $\mathrm{GE}_2$-ring of stable range at most `2`, `SpecialK1 R` is
trivial. -/
theorem subsingleton_specialK1_of_hasStableRange_two_of_isGE2Ring (R : Type*) [CommRing R]
    [Ring.HasStableRange 2 R] [Ring.IsGE2Ring R]
      : Subsingleton (PaperLib.Algebra.KTheory.SpecialK1 R) := by
  have hall : ∀ x : PaperLib.Algebra.KTheory.SpecialK1 R, x = 1 := fun x ↦ by
    obtain ⟨n, _, A, rfl⟩ := PaperLib.Algebra.KTheory.SpecialK1.exists_mkSL_of_two_le x
    apply Subtype.ext
    rw [PaperLib.Algebra.KTheory.SpecialK1.coe_mkSL, Subgroup.coe_one]
    exact TauCeti.AlgebraicK1.mk_eq_one_of_mem_elementarySubgroup
      (mem_elementarySubgroup_of_det_eq_one_of_hasStableRange_two_of_isGE2Ring
        (SpecialLinearGroup.coeToGL_det A))
  exact ⟨fun x y ↦ (hall x).trans (hall y).symm⟩
/-- **Bijective Unstable-to-Units Stabilization ($n \ge 3$)** over $\mathrm{GE}_2$-rings with
`Ring.HasStableRange 2 R`. -/
def unstableQuotientEquivUnitsOfGE2 (R : Type*) [CommRing R] [Ring.HasStableRange 2 R]
    [Ring.IsGE2Ring R] {n : ℕ} (hn : 3 ≤ n) :
    (GeneralLinearGroup (Fin n) R ⧸ (TauCeti.elementarySubgroup (Fin n) R).normalCore) ≃* Rˣ :=
  MonoidHom.toMulEquiv (unstableQuotientDet R n)
    ((QuotientGroup.mk' (TauCeti.elementarySubgroup (Fin n) R).normalCore).comp
      ((TauCeti.stabilizeGL R (by omega : 1 ≤ n)).comp (PaperLib.Algebra.KTheory.glOfUnits R)))
    (MonoidHom.ext fun x ↦ by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective _ x
      simp only [MonoidHom.comp_apply, QuotientGroup.mk'_apply, unstableQuotientDet_mk,
        MonoidHom.id_apply]
      rw [QuotientGroup.eq, normalCore_elementarySubgroup_eq_self hn]
      refine mem_elementarySubgroup_of_det_eq_one_of_hasStableRange_two_of_isGE2Ring ?_
      rw [map_mul, map_inv, TauCeti.det_stabilizeGL, PaperLib.Algebra.KTheory.det_glOfUnits,
        inv_mul_cancel])
    (MonoidHom.ext fun u ↦ by
      simp [unstableQuotientDet_mk, TauCeti.det_stabilizeGL,
        PaperLib.Algebra.KTheory.det_glOfUnits])
/-- **Bijective Unstable-to-$K_1$ Stabilization ($n \ge 3$)** over $\mathrm{GE}_2$-rings with
`Ring.HasStableRange 2 R`. -/
def unstableQuotientEquivK1OfGE2 (R : Type*) [CommRing R] [Ring.HasStableRange 2 R]
    [Ring.IsGE2Ring R] {n : ℕ} (hn : 3 ≤ n) :
    (GeneralLinearGroup (Fin n) R ⧸ (TauCeti.elementarySubgroup (Fin n) R).normalCore) ≃*
      TauCeti.AlgebraicK1 R :=
  let hsub : Subsingleton (PaperLib.Algebra.KTheory.SpecialK1 R) :=
    subsingleton_specialK1_of_hasStableRange_two_of_isGE2Ring R
  (unstableQuotientEquivUnitsOfGE2 R hn).trans
    (@TauCeti.AlgebraicK1.detEquivOfSubsingletonSpecialK1 R _ hsub).symm
/-- `unstableQuotientEquivK1OfGE2` agrees pointwise with `unstableQuotientToK1`. -/
@[scoped simp] theorem unstableQuotientEquivK1OfGE2_apply (R : Type*) [CommRing R]
    [Ring.HasStableRange 2 R] [Ring.IsGE2Ring R] {n : ℕ} (hn : 3 ≤ n)
    (x : GeneralLinearGroup (Fin n) R ⧸ (TauCeti.elementarySubgroup (Fin n) R).normalCore) :
    unstableQuotientEquivK1OfGE2 R hn x = unstableQuotientToK1 R n x := by
  have hsub : Subsingleton (PaperLib.Algebra.KTheory.SpecialK1 R) :=
    subsingleton_specialK1_of_hasStableRange_two_of_isGE2Ring R
  apply (TauCeti.AlgebraicK1.detEquivOfSubsingletonSpecialK1 R).injective
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective _ x
  have hlhs : TauCeti.AlgebraicK1.detEquivOfSubsingletonSpecialK1 R
      (unstableQuotientEquivK1OfGE2 R hn
        (QuotientGroup.mk' (TauCeti.elementarySubgroup (Fin n) R).normalCore g)) =
      GeneralLinearGroup.det g := by
    simp [unstableQuotientEquivK1OfGE2, unstableQuotientEquivUnitsOfGE2, unstableQuotientDet_mk]
  exact hlhs.trans (PaperLib.Algebra.KTheory.AlgebraicK1.det_mk n g).symm

/-! ### 4. Universal Central Extension and Hopf Presentation of $K_2(R)$ -/

section UniversalCentralHopf

/-- Canonical surjective homomorphism from `SteinbergGroup R` onto `E(R)`. -/
def steinbergToElementary (R : Type*) [Ring R] :
    SteinbergGroup R →* TauCeti.StableGeneralLinearGroup.elementarySubgroup R :=
  (PaperLib.Algebra.KTheory.SteinbergGroup.toStableGL R).codRestrict
    (TauCeti.StableGeneralLinearGroup.elementarySubgroup R) fun x ↦ by
      rw [← PaperLib.Algebra.KTheory.SteinbergGroup.range_toStableGL]
      exact ⟨x, rfl⟩
/-- Coercing `steinbergToElementary R x` recovers `SteinbergGroup.toStableGL R x`. -/
@[scoped simp] theorem coe_steinbergToElementary_apply (R : Type*) [Ring R]
    (x : PaperLib.Algebra.KTheory.SteinbergGroup R) :
    (steinbergToElementary R x : TauCeti.StableGeneralLinearGroup R) =
      PaperLib.Algebra.KTheory.SteinbergGroup.toStableGL R x := rfl
/-- `steinbergToElementary R` is surjective. -/
theorem steinbergToElementary_surjective (R : Type*) [Ring R] :
    Function.Surjective (steinbergToElementary R) := by
  rintro ⟨y, hy⟩
  rw [← PaperLib.Algebra.KTheory.SteinbergGroup.range_toStableGL] at hy
  obtain ⟨x, rfl⟩ := hy
  exact ⟨x, Subtype.ext rfl⟩
/-- `(steinbergToElementary R).ker` equals `(SteinbergGroup.toStableGL R).ker`. -/
theorem ker_steinbergToElementary (R : Type*) [Ring R] :
    (steinbergToElementary R).ker = (PaperLib.Algebra.KTheory.SteinbergGroup.toStableGL R).ker := by
  ext x
  simp [MonoidHom.mem_ker, Subtype.ext_iff]
/-- By Milnor's centrality theorem, `(steinbergToElementary R).ker = Z(SteinbergGroup R)`. -/
theorem ker_steinbergToElementary_eq_center (R : Type*) [Ring R] :
    (steinbergToElementary R).ker = Subgroup.center (PaperLib.Algebra.KTheory.SteinbergGroup R) :=
  (ker_steinbergToElementary R).trans (SteinbergGroup.ker_toStableGL_eq_center R)
/-- Canonical central-quotient isomorphism `St(R) ⧸ Z(St(R)) ≃* E(R)`. -/
def steinbergQuotientCenterEquiv (R : Type*) [Ring R] :
    (SteinbergGroup R ⧸ Subgroup.center (SteinbergGroup R)) ≃*
      TauCeti.StableGeneralLinearGroup.elementarySubgroup R :=
  (QuotientGroup.quotientMulEquivOfEq (ker_steinbergToElementary_eq_center R).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (steinbergToElementary R)
      (steinbergToElementary_surjective R))
/-- Any group homomorphism out of `P` with `commutator P = ⊤` into a `CommGroup` is trivial. -/
theorem hom_eq_one_of_commutator_eq_top {P A : Type*} [Group P] [CommGroup A]
    (hP : commutator P = ⊤) (φ : P →* A) : φ = 1 := by
  ext x
  have hle : commutator P ≤ φ.ker := Subgroup.commutator_le.mpr fun _ _ _ _ ↦ by
    rw [MonoidHom.mem_ker, map_commutatorElement]
    exact commutatorElement_eq_one_iff_commute.mpr (Commute.all _ _)
  exact hle (hP ▸ Subgroup.mem_top x)
/-- Every homomorphism from `SteinbergGroup R` into a commutative group `A` is trivial. -/
theorem steinbergGroup_hom_eq_one {R A : Type*} [Ring R] [CommGroup A]
    (φ : PaperLib.Algebra.KTheory.SteinbergGroup R →* A) : φ = 1 :=
  hom_eq_one_of_commutator_eq_top (PaperLib.Algebra.KTheory.SteinbergGroup.commutator_eq_top R) φ
/-- Uniqueness of central-extension liftings from any perfect group `P` (`commutator P = ⊤`). -/
theorem central_lift_unique_of_commutator_eq_top {P G Q : Type*} [Group P] [Group G] [Group Q]
    (hP : commutator P = ⊤) {π : G →* Q} (hker : π.ker ≤ Subgroup.center G)
    {f₁ f₂ : P →* G} (hcomp : π.comp f₁ = π.comp f₂) : f₁ = f₂ := by
  have hmem : ∀ x : P, f₁ x * (f₂ x)⁻¹ ∈ Subgroup.center G := fun x ↦ hker <| by
    rw [MonoidHom.mem_ker, map_mul, map_inv]
    have hx := DFunLike.congr_fun hcomp x
    simp only [MonoidHom.comp_apply] at hx
    rw [hx, mul_inv_cancel]
  let δ : P →* Subgroup.center G :=
    { toFun := fun x ↦ ⟨f₁ x * (f₂ x)⁻¹, hmem x⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun x y ↦ Subtype.ext <| by
        simp only [Subgroup.coe_mul, map_mul]
        have hc := (Subgroup.mem_center_iff.mp (hmem y) (f₂ x)⁻¹).symm
        calc
          f₁ x * f₁ y * (f₂ x * f₂ y)⁻¹ = f₁ x * ((f₁ y * (f₂ y)⁻¹) * (f₂ x)⁻¹) := by group
          _ = f₁ x * ((f₂ x)⁻¹ * (f₁ y * (f₂ y)⁻¹)) := by rw [hc]
          _ = f₁ x * (f₂ x)⁻¹ * (f₁ y * (f₂ y)⁻¹) := by group }
  have hle : commutator P ≤ δ.ker := Subgroup.commutator_le.mpr fun a _ b _ ↦ by
    rw [MonoidHom.mem_ker, map_commutatorElement]
    exact Subtype.ext (commutatorElement_eq_one_iff_commute.mpr
      (Subgroup.mem_center_iff.mp (hmem b) _))
  ext x
  exact mul_inv_eq_one.mp (congrArg Subtype.val (hle (hP ▸ Subgroup.mem_top x)))
/-- **Central Extension Uniqueness for `SteinbergGroup R`** (Milnor 1971, Lemma 5.3). -/
theorem steinbergGroup_central_lift_unique {R G Q : Type*} [Ring R] [Group G] [Group Q]
    {π : G →* Q} (hker : π.ker ≤ Subgroup.center G)
    {f₁ f₂ : SteinbergGroup R →* G} (hcomp : π.comp f₁ = π.comp f₂) : f₁ = f₂ :=
  central_lift_unique_of_commutator_eq_top (SteinbergGroup.commutator_eq_top R) hker hcomp

private lemma commutator_eq_of_central_ker {G H : Type*} [Group G] [Group H] {π : G →* H}
    (hker : π.ker ≤ Subgroup.center G) {g₁ g₁' g₂ g₂' : G}
    (h₁ : π g₁ = π g₁') (h₂ : π g₂ = π g₂') : ⁅g₁, g₂⁆ = ⁅g₁', g₂'⁆ := by
  set z₁ : G := g₁'⁻¹ * g₁
  set z₂ : G := g₂'⁻¹ * g₂
  have hz₁ : z₁ ∈ Subgroup.center G := hker (by simp [z₁, MonoidHom.mem_ker, h₁])
  have hz₂ : z₂ ∈ Subgroup.center G := hker (by simp [z₂, MonoidHom.mem_ker, h₂])
  have hc₁ : z₁ * (g₂' * z₂) = (g₂' * z₂) * z₁ := (Subgroup.mem_center_iff.mp hz₁ _).symm
  have hc₂ : z₂ * g₁'⁻¹ = g₁'⁻¹ * z₂ := (Subgroup.mem_center_iff.mp hz₂ _).symm
  calc
    ⁅g₁, g₂⁆ = g₁' * (z₁ * (g₂' * z₂)) * z₁⁻¹ * g₁'⁻¹ * (g₂' * z₂)⁻¹ := by
      rw [show g₁ = g₁' * z₁ by simp [z₁], show g₂ = g₂' * z₂ by simp [z₂], commutatorElement_def]
      group
    _ = g₁' * g₂' * (z₂ * g₁'⁻¹) * z₂⁻¹ * g₂'⁻¹ := by
      rw [hc₁]
      group
    _ = ⁅g₁', g₂'⁆ := by
      rw [hc₂, commutatorElement_def]
      group
private def centralCommLift {G H : Type*} [Group G] [Group H] {π : G →* H}
    (hπ : Function.Surjective π) (x y : H) : G :=
  ⁅Classical.choose (hπ x), Classical.choose (hπ y)⁆
private lemma centralCommLift_eq {G H : Type*} [Group G] [Group H] {π : G →* H}
    (hπ : Function.Surjective π) (hker : π.ker ≤ Subgroup.center G) {x y : H} {g₁ g₂ : G}
    (hg₁ : π g₁ = x) (hg₂ : π g₂ = y) : centralCommLift hπ x y = ⁅g₁, g₂⁆ :=
  commutator_eq_of_central_ker hker
    ((Classical.choose_spec (hπ x)).trans hg₁.symm)
    ((Classical.choose_spec (hπ y)).trans hg₂.symm)
private lemma commute_lifts_of_steinberg_ne {R G : Type*} [Ring R] [Group G]
    {π : G →* PaperLib.Algebra.KTheory.SteinbergGroup R} (hπ : Function.Surjective π)
    (hker : π.ker ≤ Subgroup.center G) {p q u v : ℕ} (hpq : p ≠ q) (huv : u ≠ v)
    (hqu : q ≠ u) (hpv : p ≠ v) {s t : R} {g₁ g₂ : G}
    (hg₁ : π g₁ = PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hpq s)
    (hg₂ : π g₂ = PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen huv t) : Commute g₁ g₂ := by
  let m : ℕ := max (max p q) (max u v) + 1
  have hpm : p ≠ m := by omega
  have hmq : m ≠ q := by omega
  obtain ⟨a, ha⟩ := hπ (PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hpm s)
  obtain ⟨b, hb⟩ := hπ (PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hmq 1)
  have hca : π (g₂ * a * g₂⁻¹) = π a := by
    rw [map_mul, map_mul, map_inv, hg₂, ha]
    exact mul_inv_eq_iff_eq_mul.mpr
      (IndexedSteinbergGroup.commute_gen huv hpm hpv.symm (by omega) t s).eq
  have hcb : π (g₂ * b * g₂⁻¹) = π b := by
    rw [map_mul, map_mul, map_inv, hg₂, hb]
    exact mul_inv_eq_iff_eq_mul.mpr
      (IndexedSteinbergGroup.commute_gen huv hmq (by omega) hqu.symm t 1).eq
  have hconj : g₂ * ⁅a, b⁆ * g₂⁻¹ = ⁅a, b⁆ := by
    have hsplit : g₂ * ⁅a, b⁆ * g₂⁻¹ = ⁅g₂ * a * g₂⁻¹, g₂ * b * g₂⁻¹⁆ := by
      simp only [commutatorElement_def]
      group
    exact hsplit.trans (commutator_eq_of_central_ker hker hca hcb)
  have hc_ab : Commute ⁅a, b⁆ g₂ :=
    show ⁅a, b⁆ * g₂ = g₂ * ⁅a, b⁆ from (mul_inv_eq_iff_eq_mul.mp hconj).symm
  have hab_img : π ⁅a, b⁆ = π g₁ := by
    rw [map_commutatorElement, ha, hb,
      IndexedSteinbergGroup.commutatorElement_gen hpm hmq hpq, mul_one, hg₁]
  have hz : ⁅a, b⁆⁻¹ * g₁ ∈ Subgroup.center G :=
    hker (by rw [MonoidHom.mem_ker, map_mul, map_inv, hab_img, inv_mul_cancel])
  rw [show g₁ = ⁅a, b⁆ * (⁅a, b⁆⁻¹ * g₁) by group]
  exact hc_ab.mul_left ((Subgroup.mem_center_iff.mp hz g₂).symm)
private lemma commutator_assoc_of_commute {G : Type*} [Group G] {a b c : G}
    (hac : Commute a c) (hdb : Commute ⁅a, b⁆ b) (hdcb : Commute ⁅⁅a, b⁆, c⁆ b) :
    ⁅a, ⁅b, c⁆⁆ = ⁅⁅a, b⁆, c⁆ := by
  set d : G := ⁅a, b⁆
  have hab : a * b * a⁻¹ = d * b := by simp [d, commutatorElement_def]
  have hab_inv : a * b⁻¹ * a⁻¹ = b⁻¹ * d⁻¹ :=
    (show a * b⁻¹ * a⁻¹ = (a * b * a⁻¹)⁻¹ by group).trans
      ((congrArg Inv.inv hab).trans (by group))
  have hmid : (d * b) * c * (b⁻¹ * d⁻¹) * c⁻¹ = b * (d * c * d⁻¹) * b⁻¹ * c⁻¹ := by
    rw [hdb.eq, hdb.inv_left.inv_right.symm.eq]
    group
  have hsplit : a * ⁅b, c⁆ * a⁻¹ =
      (a * b * a⁻¹) * (a * c * a⁻¹) * (a * b⁻¹ * a⁻¹) * (a * c⁻¹ * a⁻¹) := by
    simp only [commutatorElement_def]
    group
  have hconj : a * ⁅b, c⁆ * a⁻¹ = ⁅d, c⁆ * ⁅b, c⁆ := by
    calc
      a * ⁅b, c⁆ * a⁻¹ = (d * b) * c * (b⁻¹ * d⁻¹) * c⁻¹ := by
        rw [hsplit, hab, mul_inv_eq_iff_eq_mul.mpr hac.eq, hab_inv,
          mul_inv_eq_iff_eq_mul.mpr hac.inv_right.eq]
      _ = b * (⁅d, c⁆ * c) * b⁻¹ * c⁻¹ := by
        rw [hmid, show d * c * d⁻¹ = ⁅d, c⁆ * c by simp [commutatorElement_def]]
      _ = (⁅d, c⁆ * b) * c * b⁻¹ * c⁻¹ := by
        rw [show b * (⁅d, c⁆ * c) = (b * ⁅d, c⁆) * c by group, hdcb.symm.eq]
      _ = ⁅d, c⁆ * ⁅b, c⁆ := by
        rw [commutatorElement_def b c]
        group
  rw [commutatorElement_def a ⁅b, c⁆, hconj, mul_inv_cancel_right]
private lemma centralCommLift_chevalley_four {R G : Type*} [Ring R] [Group G]
    {π : G →* PaperLib.Algebra.KTheory.SteinbergGroup R} (hπ : Function.Surjective π)
    (hker : π.ker ≤ Subgroup.center G) {i j k l : ℕ}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (hil : i ≠ l) (hjl : j ≠ l) (hlk : l ≠ k)
    (r s : R) :
    centralCommLift hπ (PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hij r)
      (PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hjk s) =
    centralCommLift hπ (PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hil (r * s))
      (PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hlk 1) := by
  obtain ⟨a, ha⟩ := hπ (PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hij r)
  obtain ⟨b, hb⟩ := hπ (PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hjl s)
  obtain ⟨c, hc⟩ := hπ (PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hlk 1)
  have hbc : π ⁅b, c⁆ = PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hjk s := by
    rw [map_commutatorElement, hb, hc,
      PaperLib.Algebra.KTheory.IndexedSteinbergGroup.commutatorElement_gen hjl hlk hjk, mul_one]
  have hab : π ⁅a, b⁆ = PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hil (r * s) := by
    rw [map_commutatorElement, ha, hb,
      PaperLib.Algebra.KTheory.IndexedSteinbergGroup.commutatorElement_gen hij hjl hil]
  have habc : π ⁅⁅a, b⁆, c⁆ = PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hik (r * s) := by
    rw [map_commutatorElement, hab, hc,
      PaperLib.Algebra.KTheory.IndexedSteinbergGroup.commutatorElement_gen hil hlk hik, mul_one]
  rw [centralCommLift_eq hπ hker ha hbc, centralCommLift_eq hπ hker hab hc]
  exact commutator_assoc_of_commute
    (commute_lifts_of_steinberg_ne hπ hker hij hlk hjl hik ha hc)
    (commute_lifts_of_steinberg_ne hπ hker hil hjl hjl.symm hil hab hb)
    (commute_lifts_of_steinberg_ne hπ hker hik hjl hjk.symm hil habc hb)
/-- **Milnor-Steinberg-Kervaire Central Closure Theorem** (Milnor 1971, Theorem 5.10). -/
theorem steinbergGroup_existsUnique_central_section {R G : Type*} [Ring R] [Group G]
    {π : G →* PaperLib.Algebra.KTheory.SteinbergGroup R} (hπ : Function.Surjective π)
    (hker : π.ker ≤ Subgroup.center G) :
    ∃! s : SteinbergGroup R →* G, π.comp s = MonoidHom.id (SteinbergGroup R) := by
  let x : ∀ {i j : ℕ}, i ≠ j → R → G := fun {i j} _ r ↦
    centralCommLift hπ
      (PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen (by omega : i ≠ max i j + 1) r)
      (PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen (by omega : max i j + 1 ≠ j) 1)
  have hx_map : ∀ {i j : ℕ} (hij : i ≠ j) (r : R),
      π (x hij r) = PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hij r := fun hij r ↦ by
    dsimp only [x, centralCommLift]
    rw [map_commutatorElement, Classical.choose_spec (hπ _), Classical.choose_spec (hπ _),
      PaperLib.Algebra.KTheory.IndexedSteinbergGroup.commutatorElement_gen _ _ hij, mul_one]
  have h_comm : ∀ {i j k l : ℕ} (hij : i ≠ j) (hkl : k ≠ l),
      j ≠ k → i ≠ l → ∀ (r s : R), Commute (x hij r) (x hkl s) := fun hij hkl hjk hil r s ↦
    commute_lifts_of_steinberg_ne hπ hker hij hkl hjk hil (hx_map hij r) (hx_map hkl s)
  have h_add : ∀ {i j : ℕ} (hij : i ≠ j) (r s : R), x hij r * x hij s = x hij (r + s) :=
      fun {i j} hij r s ↦ by
    let k : ℕ := max i j + 1
    have hik : i ≠ k := by omega
    have hkj : k ≠ j := by omega
    obtain ⟨ar, har⟩ := hπ (PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hik r)
    obtain ⟨as, has⟩ := hπ (PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hik s)
    obtain ⟨b, hb⟩ := hπ (PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hkj 1)
    have hars : π (ar * as) = PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hik (r + s) := by
      rw [map_mul, har, has, PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen_mul_gen]
    have hc_ar_xs :=
      commute_lifts_of_steinberg_ne hπ hker hik hij hik.symm hij har (hx_map hij s)
    calc
      x hij r * x hij s = (ar * x hij s * ar⁻¹) * x hij r := by
        rw [(h_comm hij hij hij.symm hij s r).symm.eq, mul_inv_eq_iff_eq_mul.mpr hc_ar_xs.eq]
      _ = (ar * ⁅as, b⁆ * ar⁻¹) * ⁅ar, b⁆ := by
        rw [show x hij s = ⁅as, b⁆ from centralCommLift_eq hπ hker has hb,
          show x hij r = ⁅ar, b⁆ from centralCommLift_eq hπ hker har hb]
      _ = ⁅ar * as, b⁆ := by
        simp only [commutatorElement_def]
        group
      _ = x hij (r + s) := (centralCommLift_eq hπ hker hars hb).symm
  have h_chevalley : ∀ {i j k : ℕ} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (r s : R),
      ⁅x hij r, x hjk s⁆ = x hik (r * s) := fun {i j k} hij hjk hik r s ↦ by
    let m : ℕ := max i k + 1
    let l : ℕ := max (max i j) (max k m) + 1
    have hstep1 := centralCommLift_chevalley_four hπ hker hij hjk hik
      (by omega : i ≠ l) (by omega : j ≠ l) (by omega : l ≠ k) r s
    have hstep2 := centralCommLift_chevalley_four hπ hker (by omega : i ≠ m) (by omega : m ≠ k)
      hik (by omega : i ≠ l) (by omega : m ≠ l) (by omega : l ≠ k) (r * s) 1
    rw [mul_one] at hstep2
    exact (centralCommLift_eq hπ hker (hx_map hij r) (hx_map hjk s)).symm.trans
      (hstep1.trans hstep2.symm)
  let s := PaperLib.Algebra.KTheory.IndexedSteinbergGroup.lift x h_add h_comm h_chevalley
  have hs_comp : π.comp s = MonoidHom.id (PaperLib.Algebra.KTheory.SteinbergGroup R) :=
    PaperLib.Algebra.KTheory.IndexedSteinbergGroup.hom_ext fun hij r ↦ by
      simp [s, PaperLib.Algebra.KTheory.IndexedSteinbergGroup.lift_gen, hx_map]
  exact ⟨s, hs_comp, fun _ hs' ↦ steinbergGroup_central_lift_unique hker (hs'.trans hs_comp.symm)⟩
/-- Canonical lift `FreeGroup α →* SteinbergGroup R` of `π : FreeGroup α →* E(R)`. -/
def freeLiftToSteinberg {R α : Type*} [Ring R]
    (π : FreeGroup α →* TauCeti.StableGeneralLinearGroup.elementarySubgroup R) :
    FreeGroup α →* PaperLib.Algebra.KTheory.SteinbergGroup R :=
  FreeGroup.lift fun a ↦ Classical.choose (steinbergToElementary_surjective R (π (FreeGroup.of a)))
/-- `steinbergToElementary R` composed with `freeLiftToSteinberg π` equals `π`. -/
theorem steinbergToElementary_comp_freeLiftToSteinberg {R α : Type*} [Ring R]
    (π : FreeGroup α →* TauCeti.StableGeneralLinearGroup.elementarySubgroup R) :
    (steinbergToElementary R).comp (freeLiftToSteinberg π) = π :=
  FreeGroup.ext_hom _ _ fun a ↦ by
    simp [freeLiftToSteinberg, Classical.choose_spec (steinbergToElementary_surjective R _)]
/-- Canonical Hopf evaluation homomorphism `(commutator (FreeGroup α) ⊓ π.ker) →* AlgebraicK2 R`. -/
def hopfToAlgebraicK2 {R α : Type*} [Ring R]
    (π : FreeGroup α →* TauCeti.StableGeneralLinearGroup.elementarySubgroup R) :
    ↥(commutator (FreeGroup α) ⊓ π.ker) →* PaperLib.Algebra.KTheory.AlgebraicK2 R :=
  ⟨⟨fun w ↦ ⟨freeLiftToSteinberg π w.1, by
      rw [← ker_steinbergToElementary, MonoidHom.mem_ker, ← MonoidHom.comp_apply,
        steinbergToElementary_comp_freeLiftToSteinberg]
      exact w.2.2⟩, Subtype.ext (map_one _)⟩, fun u v ↦ Subtype.ext (map_mul _ u.1 v.1)⟩

private lemma hopf_surjective_and_ker {R α : Type*} [Ring R]
    {π : FreeGroup α →* TauCeti.StableGeneralLinearGroup.elementarySubgroup R}
    (hπ : Function.Surjective π) :
    Function.Surjective (hopfToAlgebraicK2 π) ∧
      (hopfToAlgebraicK2 π).ker =
        ⁅(⊤ : Subgroup (FreeGroup α)), π.ker⁆.subgroupOf (commutator (FreeGroup α) ⊓ π.ker) := by
  let N : Subgroup (FreeGroup α) := π.ker
  let M : Subgroup (FreeGroup α) := ⁅(⊤ : Subgroup (FreeGroup α)), N⁆
  have hMN : M ≤ N := Subgroup.commutator_le.mpr fun _ _ _ hn ↦ by
    rw [MonoidHom.mem_ker] at hn ⊢
    rw [map_commutatorElement, hn, commutatorElement_one_right]
  let Q := FreeGroup α ⧸ M
  let q : FreeGroup α →* Q := QuotientGroup.mk' M
  have hq_surj : Function.Surjective q := QuotientGroup.mk'_surjective M
  have hq_comm : (commutator (FreeGroup α)).map q = commutator Q := by
    rw [commutator_def, Subgroup.map_commutator, Subgroup.map_top_of_surjective q hq_surj,
      ← commutator_def]
  let πQ : Q →* TauCeti.StableGeneralLinearGroup.elementarySubgroup R :=
    QuotientGroup.lift M π fun _ hw ↦ hMN hw
  have hπQ_ker : πQ.ker ≤ Subgroup.center Q := fun x hx ↦ by
    obtain ⟨n, rfl⟩ := hq_surj x
    refine Subgroup.mem_center_iff.mpr fun y ↦ ?_
    obtain ⟨f, rfl⟩ := hq_surj y
    refine (commutatorElement_eq_one_iff_commute.mp ?_).eq
    rw [← map_commutatorElement, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top f) hx
  let G : Subgroup Q := commutator Q
  let πG : G →* TauCeti.StableGeneralLinearGroup.elementarySubgroup R := πQ.comp G.subtype
  have hπG_ker : πG.ker ≤ Subgroup.center G := fun _ hg ↦
    Subgroup.mem_center_iff.mpr fun h ↦ Subtype.ext (Subgroup.mem_center_iff.mp (hπQ_ker hg) h.1)
  let p : FreeGroup α →* PaperLib.Algebra.KTheory.SteinbergGroup R := freeLiftToSteinberg π
  have hp_comp := steinbergToElementary_comp_freeLiftToSteinberg π
  have hMp : M ≤ p.ker := Subgroup.commutator_le.mpr fun f _ n hn ↦ by
    have hpn : p n ∈ Subgroup.center (PaperLib.Algebra.KTheory.SteinbergGroup R) := by
      rw [← ker_steinbergToElementary_eq_center, MonoidHom.mem_ker, ← MonoidHom.comp_apply, hp_comp]
      exact hn
    rw [MonoidHom.mem_ker, map_commutatorElement]
    exact commutatorElement_eq_one_iff_commute.mpr (Subgroup.mem_center_iff.mp hpn (p f))
  let φ : G →* SteinbergGroup R := (QuotientGroup.lift M p fun _ hw ↦ hMp hw).comp G.subtype
  have hφ_comp : (steinbergToElementary R).comp φ = πG := MonoidHom.ext fun g ↦ by
    obtain ⟨w, hw⟩ := hq_surj g.1
    simp only [MonoidHom.comp_apply, φ, πG, Subgroup.coe_subtype, ← hw]
    exact DFunLike.congr_fun hp_comp w
  have hφ_ker : φ.ker ≤ Subgroup.center G := fun _ hg ↦ hπG_ker <| by
    rw [MonoidHom.mem_ker, ← hφ_comp, MonoidHom.comp_apply, MonoidHom.mem_ker.mp hg, map_one]
  have hφ_surj : Function.Surjective φ := by
    rw [← MonoidHom.range_eq_top, eq_top_iff, ← SteinbergGroup.commutator_eq_top R,
      commutator_def, Subgroup.commutator_le]
    intro u _ v _
    obtain ⟨w₁, hw₁⟩ := hπ (steinbergToElementary R u)
    obtain ⟨w₂, hw₂⟩ := hπ (steinbergToElementary R v)
    have hp₁ : steinbergToElementary R (p w₁) = steinbergToElementary R u := by
      rw [← MonoidHom.comp_apply, hp_comp, hw₁]
    have hp₂ : steinbergToElementary R (p w₂) = steinbergToElementary R v := by
      rw [← MonoidHom.comp_apply, hp_comp, hw₂]
    rw [commutator_eq_of_central_ker (ker_steinbergToElementary_eq_center R).le hp₁.symm hp₂.symm,
      ← map_commutatorElement p w₁ w₂]
    refine ⟨⟨q ⁅w₁, w₂⁆, ?_⟩, rfl⟩
    change q ⁅w₁, w₂⁆ ∈ ⁅(⊤ : Subgroup Q), ⊤⁆
    rw [map_commutatorElement]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  obtain ⟨s, hs_right, _⟩ := steinbergGroup_existsUnique_central_section hφ_surj hφ_ker
  have hφs : ∀ y : SteinbergGroup R, φ (s y) = y := fun y ↦ DFunLike.congr_fun hs_right y
  have hπG_surj : Function.Surjective πG := fun e ↦ by
    have he : e ∈ commutator (TauCeti.StableGeneralLinearGroup.elementarySubgroup R) :=
      (SteinbergGroup.isPerfect_elementarySubgroup R).commutator_eq_top ▸ Subgroup.mem_top e
    have hπQ_surj : Function.Surjective πQ := fun y ↦ by
      obtain ⟨w, rfl⟩ := hπ y
      exact ⟨q w, rfl⟩
    have hmap_comm : (commutator Q).map πQ =
        commutator (TauCeti.StableGeneralLinearGroup.elementarySubgroup R) := by
      rw [commutator_def, Subgroup.map_commutator, Subgroup.map_top_of_surjective πQ hπQ_surj,
        ← commutator_def]
    rw [← hmap_comm] at he
    rcases he with ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  have hG_perf : commutator G = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨x, hx⟩ _
    have hsub : G ≤ (commutator G).map G.subtype := by
      change commutator Q ≤ (commutator G).map G.subtype
      rw [commutator_def, Subgroup.commutator_le]
      intro u _ v _
      obtain ⟨g₁, hg₁⟩ := hπG_surj (πQ u)
      obtain ⟨g₂, hg₂⟩ := hπG_surj (πQ v)
      rw [commutator_eq_of_central_ker hπQ_ker hg₁.symm hg₂.symm]
      exact ⟨⁅g₁, g₂⁆, by
        rw [commutator_def]
        exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _), rfl⟩
    obtain ⟨c, hc, hce⟩ := hsub hx
    exact (Subtype.ext hce : c = ⟨x, hx⟩) ▸ hc
  have hs_left : s.comp φ = MonoidHom.id G :=
    central_lift_unique_of_commutator_eq_top hG_perf hφ_ker
      (by rw [← MonoidHom.comp_assoc, hs_right, MonoidHom.id_comp, MonoidHom.comp_id])
  have hφ_inj : Function.Injective φ := fun g₁ g₂ h ↦
    (DFunLike.congr_fun hs_left g₁).symm.trans
      ((congrArg s h).trans (DFunLike.congr_fun hs_left g₂))
  refine ⟨fun z ↦ ?_, ?_⟩
  · let g : G := s z.1
    rcases (hq_comm.symm ▸ g.2 : g.1 ∈ (commutator (FreeGroup α)).map q) with ⟨w, hw_comm, hw_q⟩
    have hw_ker : w ∈ N := by
      change πQ (q w) = 1
      rw [hw_q]
      change πG g = 1
      rw [← hφ_comp, MonoidHom.comp_apply, hφs z.1, ← MonoidHom.mem_ker, ker_steinbergToElementary]
      exact z.2
    refine ⟨⟨w, hw_comm, hw_ker⟩, Subtype.ext ?_⟩
    change φ ⟨q w, hw_q ▸ g.2⟩ = z.1
    rw [show (⟨q w, hw_q ▸ g.2⟩ : G) = g from Subtype.ext hw_q]
    exact hφs z.1
  · ext w
    rw [MonoidHom.mem_ker, Subtype.ext_iff, Subgroup.mem_subgroupOf]
    have hqw_mem : q w.1 ∈ G := show q w.1 ∈ commutator Q from hq_comm ▸ ⟨w.1, w.2.1, rfl⟩
    change φ ⟨q w.1, hqw_mem⟩ = 1 ↔ w.1 ∈ M
    rw [← map_one φ, hφ_inj.eq_iff, Subtype.ext_iff]
    exact QuotientGroup.eq_one_iff w.1

/-- Surjectivity of `hopfToAlgebraicK2 π` for any surjective free presentation `π` of `E(R)`. -/
theorem hopfToAlgebraicK2_surjective {R α : Type*} [Ring R]
    {π : FreeGroup α →* TauCeti.StableGeneralLinearGroup.elementarySubgroup R}
    (hπ : Function.Surjective π) : Function.Surjective (hopfToAlgebraicK2 π) :=
  (hopf_surjective_and_ker hπ).1
/-- Kernel characterization `(hopfToAlgebraicK2 π).ker = [FreeGroup α, π.ker]`. -/
theorem ker_hopfToAlgebraicK2 {R α : Type*} [Ring R]
    {π : FreeGroup α →* TauCeti.StableGeneralLinearGroup.elementarySubgroup R}
    (hπ : Function.Surjective π) :
    (hopfToAlgebraicK2 π).ker =
      ⁅(⊤ : Subgroup (FreeGroup α)), π.ker⁆.subgroupOf (commutator (FreeGroup α) ⊓ π.ker) :=
  (hopf_surjective_and_ker hπ).2
/-- **Hopf's Presentation Theorem for $K_2(R)$** (Milnor 1971, Theorem 5.7 & Corollary 5.8). -/
def algebraicK2HopfEquiv {R α : Type*} [Ring R]
    {π : FreeGroup α →* TauCeti.StableGeneralLinearGroup.elementarySubgroup R}
    (hπ : Function.Surjective π) :
    (↥(commutator (FreeGroup α) ⊓ π.ker) ⧸
      (⁅(⊤ : Subgroup (FreeGroup α)), π.ker⁆.subgroupOf (commutator (FreeGroup α) ⊓ π.ker))) ≃*
      PaperLib.Algebra.KTheory.AlgebraicK2 R :=
  (QuotientGroup.quotientMulEquivOfEq (ker_hopfToAlgebraicK2 hπ).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (hopfToAlgebraicK2 π)
      (hopfToAlgebraicK2_surjective hπ))
/-- Relative central congruence-kernel link for `RelativeSpecialK1.connectingHom R I`. -/
theorem mem_ker_connectingHom_iff_mem_range_map {R : Type*} [CommRing R] (I : Ideal R)
    (z : PaperLib.Algebra.KTheory.AlgebraicK2 (R ⧸ I)) :
    z ∈ (PaperLib.Algebra.KTheory.RelativeSpecialK1.connectingHom R I).ker ↔
      z ∈ (PaperLib.Algebra.KTheory.AlgebraicK2.map (Ideal.Quotient.mk I)).range :=
  PaperLib.Algebra.KTheory.RelativeSpecialK1.exact_map_connectingHom R I z

end UniversalCentralHopf

/-! ### 5. Ground Producers and Sharpness Theorems -/
section GroundProducersAndSharpness
/-- Closed ground unstable $K_1$ class over `ℤ` at rank `3` representing `-1 ∈ ℤˣ`. -/
def unstableClassIntNegOne :
    GeneralLinearGroup (Fin 3) ℤ ⧸ (TauCeti.elementarySubgroup (Fin 3) ℤ).normalCore :=
  QuotientGroup.mk' (TauCeti.elementarySubgroup (Fin 3) ℤ).normalCore
    (TauCeti.stabilizeGL ℤ (by decide : 1 ≤ 3) (PaperLib.Algebra.KTheory.glOfUnits ℤ (-1)))
/-- Determinant evaluation of `unstableClassIntNegOne`. -/
@[scoped simp] theorem unstableQuotientDet_unstableClassIntNegOne :
    unstableQuotientDet ℤ 3 unstableClassIntNegOne = -1 := by
  rw [unstableClassIntNegOne, QuotientGroup.mk'_apply, unstableQuotientDet_mk,
    TauCeti.det_stabilizeGL, PaperLib.Algebra.KTheory.det_glOfUnits]
/-- `unstableClassIntNegOne` is nontrivial in `GL_3(ℤ) / E_3(ℤ)`. -/
theorem unstableClassIntNegOne_ne_one : unstableClassIntNegOne ≠ 1 := fun h1 ↦ by
  have hd := congrArg (unstableQuotientDet ℤ 3) h1
  rw [unstableQuotientDet_unstableClassIntNegOne, map_one] at hd
  exact absurd hd (by decide)
/-- The imaginary unit `i = ⟨0, 1⟩` as an explicit unit in `GaussianIntˣ`. -/
def gaussianImaginaryUnit : GaussianIntˣ := ⟨⟨0, 1⟩, ⟨0, -1⟩, by decide, by decide⟩
/-- Closed ground unstable $K_1$ class over `GaussianInt` at rank `3` representing `i`. -/
def unstableClassGaussianImaginary :
    GeneralLinearGroup (Fin 3) GaussianInt ⧸
      (TauCeti.elementarySubgroup (Fin 3) GaussianInt).normalCore :=
  QuotientGroup.mk' (TauCeti.elementarySubgroup (Fin 3) GaussianInt).normalCore
    (TauCeti.stabilizeGL GaussianInt (by decide : 1 ≤ 3)
      (PaperLib.Algebra.KTheory.glOfUnits GaussianInt gaussianImaginaryUnit))
/-- Determinant evaluation of `unstableClassGaussianImaginary`. -/
@[scoped simp] theorem unstableQuotientDet_unstableClassGaussianImaginary :
    unstableQuotientDet GaussianInt 3 unstableClassGaussianImaginary = gaussianImaginaryUnit := by
  rw [unstableClassGaussianImaginary, QuotientGroup.mk'_apply, unstableQuotientDet_mk,
    TauCeti.det_stabilizeGL, PaperLib.Algebra.KTheory.det_glOfUnits]
/-- `unstableClassGaussianImaginary` is nontrivial in `GL_3(ℤ[i]) / E_3(ℤ[i])`. -/
theorem unstableClassGaussianImaginary_ne_one : unstableClassGaussianImaginary ≠ 1 := fun h1 ↦ by
  have hd := congrArg (fun u : GaussianIntˣ ↦ u.val.im)
    (congrArg (unstableQuotientDet GaussianInt 3) h1)
  rw [unstableQuotientDet_unstableClassGaussianImaginary, map_one] at hd
  exact absurd hd (by decide)
/-- The inverted integer `6` as a closed unit of `Localization.Away (6 : ℤ)`. -/
def sixUnitAway : (Localization.Away (6 : ℤ))ˣ :=
  (IsLocalization.map_units (Localization.Away (6 : ℤ)) ⟨6, Submonoid.mem_powers (6 : ℤ)⟩).unit
/-- Closed ground unstable $K_1$ class over `ℤ[1/6]` (`Localization.Away (6 : ℤ)`). -/
def unstableClassSixInv :
    GeneralLinearGroup (Fin 3) (Localization.Away (6 : ℤ)) ⧸
      (TauCeti.elementarySubgroup (Fin 3) (Localization.Away (6 : ℤ))).normalCore :=
  QuotientGroup.mk' (TauCeti.elementarySubgroup (Fin 3) (Localization.Away (6 : ℤ))).normalCore
    (TauCeti.stabilizeGL (Localization.Away (6 : ℤ)) (by decide : 1 ≤ 3)
      (PaperLib.Algebra.KTheory.glOfUnits (Localization.Away (6 : ℤ)) sixUnitAway))
/-- Determinant evaluation of `unstableClassSixInv`. -/
@[scoped simp] theorem unstableQuotientDet_unstableClassSixInv :
    unstableQuotientDet (Localization.Away (6 : ℤ)) 3 unstableClassSixInv = sixUnitAway := by
  rw [unstableClassSixInv, QuotientGroup.mk'_apply, unstableQuotientDet_mk,
    TauCeti.det_stabilizeGL, PaperLib.Algebra.KTheory.det_glOfUnits]
/-- `unstableClassSixInv` is nontrivial in `GL_3(ℤ[1/6]) / E_3(ℤ[1/6])`. -/
theorem unstableClassSixInv_ne_one : unstableClassSixInv ≠ 1 := by
  intro h1
  have hd := congrArg Units.val
    (congrArg (unstableQuotientDet (Localization.Away (6 : ℤ)) 3) h1)
  rw [unstableQuotientDet_unstableClassSixInv, map_one, Units.val_one,
    show (sixUnitAway : Localization.Away (6 : ℤ)) =
      algebraMap ℤ (Localization.Away (6 : ℤ)) 6 from IsUnit.unit_spec _] at hd
  have hinj : Function.Injective (algebraMap ℤ (Localization.Away (6 : ℤ))) :=
    IsLocalization.injective (Localization.Away (6 : ℤ)) (M := Submonoid.powers (6 : ℤ)) <| by
      rintro x ⟨k, rfl⟩
      exact mem_nonZeroDivisors_iff_ne_zero.mpr (pow_ne_zero k (by decide))
  have h6 : (6 : ℤ) = 1 := hinj (hd.trans (map_one _).symm)
  omega
/-- Unimodular integer pair `(3, 7) ∈ ℤ²` establishing `¬ Ring.HasStableRange 1 ℤ`. -/
def intThreeSevenRow : Fin 2 → ℤ := ![3, 7]
/-- The row `(3, 7)` is unimodular over `ℤ` (`3 * (-2) + 7 * 1 = 1`). -/
theorem isRightUnimodularRow_intThreeSevenRow :
    Matrix.IsRightUnimodularRow ℤ intThreeSevenRow :=
  Matrix.isRightUnimodularRow_iff.mpr ⟨![-2, 1], by decide⟩
/-- **Sharpness of $\mathrm{sr}(\mathbb{Z}) \le 2$**: for all `t : ℤ`, `¬ IsUnit (3 + t * 7)`. -/
theorem not_isUnit_three_add_mul_seven (t : ℤ) : ¬ IsUnit ((3 : ℤ) + t * 7) := by
  rw [Int.isUnit_iff]
  omega
/-- Direct proof from `(3, 7)` that `ℤ` does not satisfy `Ring.HasStableRange 1 ℤ`. -/
theorem not_hasStableRange_one_int_of_three_seven : ¬ Ring.HasStableRange 1 ℤ := by
  intro hSR
  obtain ⟨y, u, hu⟩ := (Ring.hasStableRange_iff (d := 1) (R := ℤ)).mp hSR
    (fun _ ↦ (3 : ℤ)) (fun _ ↦ (-2 : ℤ)) 7 1 (by decide)
  rw [dotProduct, Fin.sum_univ_one] at hu
  exact not_isUnit_three_add_mul_seven (y 0) (IsUnit.of_mul_eq_one (u 0) (by linarith))
/-- Exact Bass stable rank `Ring.bassStableRank ℤ = 2`. -/
theorem bassStableRank_int_eq_two : Ring.bassStableRank ℤ = 2 :=
  bassStableRank_eq_two_of_isDedekindDomain_of_not_hasStableRange_one ℤ
    not_hasStableRange_one_int_of_three_seven

private def glTwoZModTwoPerm : GLn 2 (ZMod 2) →* Equiv.Perm {v : Fin 2 → ZMod 2 // v ≠ 0} where
  toFun g :=
    { toFun := fun v ↦ ⟨(g : Mat 2 (ZMod 2)) *ᵥ v.1, fun h0 ↦ v.2 <| by
        simpa [Matrix.mulVec_mulVec] using
          congrArg (fun w ↦ ((g⁻¹ : GLn 2 (ZMod 2)) : Mat 2 (ZMod 2)) *ᵥ w) h0⟩
      invFun := fun v ↦ ⟨((g⁻¹ : GLn 2 (ZMod 2)) : Mat 2 (ZMod 2)) *ᵥ v.1, fun h0 ↦ v.2 <| by
        simpa [Matrix.mulVec_mulVec] using congrArg (fun w ↦ (g : Mat 2 (ZMod 2)) *ᵥ w) h0⟩
      left_inv := fun v ↦ Subtype.ext (by simp [Matrix.mulVec_mulVec])
      right_inv := fun v ↦ Subtype.ext (by simp [Matrix.mulVec_mulVec]) }
  map_one' := Equiv.Perm.ext fun _ ↦ Subtype.ext (by simp)
  map_mul' g h := Equiv.Perm.ext fun _ ↦ Subtype.ext (by simp [Matrix.mulVec_mulVec])
private def glTwoZModTwoSign : GLn 2 (ZMod 2) →* ℤˣ := Equiv.Perm.sign.comp glTwoZModTwoPerm
private def tMatZModTwo : GLn 2 (ZMod 2) :=
  ⟨Matrix.of ![![1, 1], ![0, 1]], Matrix.of ![![1, 1], ![0, 1]], by decide, by decide⟩
private lemma glTwoZModTwoSign_tMatZModTwo : glTwoZModTwoSign tMatZModTwo = -1 := by decide
private lemma commutator_ne_self_of_hom_ne_one {G A : Type*} [Group G] [CommGroup A]
    (H : Subgroup G) (φ : G →* A) {t : G} (ht : t ∈ H) (hφt : φ t ≠ 1) : ⁅H, H⁆ ≠ H := fun heq ↦ by
  have hle : ⁅H, H⁆ ≤ φ.ker := Subgroup.commutator_le.mpr fun _ _ _ _ ↦ by
    rw [MonoidHom.mem_ker, map_commutatorElement]
    exact commutatorElement_eq_one_iff_commute.mpr (Commute.all _ _)
  exact hφt (hle (heq.symm ▸ ht))
private lemma ext_fin_two {α : Type*} {M N : Mat 2 α} (h00 : M 0 0 = N 0 0) (h01 : M 0 1 = N 0 1)
    (h10 : M 1 0 = N 1 0) (h11 : M 1 1 = N 1 1) : M = N := by
  ext i j
  fin_cases i
  · fin_cases j
    · exact h00
    · exact h01
  · fin_cases j
    · exact h10
    · exact h11
/-- **Sharpness of Rank $n \ge 3$ for Elementary Perfection (Mod $2$)**:
`⁅E_2(ZMod 2), E_2(ZMod 2)⁆ ≠ E_2(ZMod 2)`. -/
theorem commutator_elementarySubgroup_fin_two_zmod_two_ne_self :
    ⁅TauCeti.elementarySubgroup (Fin 2) (ZMod 2),
      TauCeti.elementarySubgroup (Fin 2) (ZMod 2)⁆ ≠
      TauCeti.elementarySubgroup (Fin 2) (ZMod 2) := by
  refine commutator_ne_self_of_hom_ne_one _ glTwoZModTwoSign
    (TauCeti.transvectionUnit_mem_elementarySubgroup (by decide : (0 : Fin 2) ≠ 1) 1) ?_
  have heq : TauCeti.transvectionUnit (by decide : (0 : Fin 2) ≠ 1) (1 : ZMod 2) = tMatZModTwo :=
    Units.ext (by
      rw [TauCeti.coe_transvectionUnit_eq_one_add_single]
      exact ext_fin_two (by decide) (by decide) (by decide) (by decide))
  rw [heq, glTwoZModTwoSign_tMatZModTwo]
  decide
/-- **Sharpness of Rank $n \ge 3$ for Elementary Perfection over $\mathbb{Z}$**:
`⁅E_2(ℤ), E_2(ℤ)⁆ ≠ E_2(ℤ)`. -/
theorem commutator_elementarySubgroup_fin_two_int_ne_self :
    ⁅TauCeti.elementarySubgroup (Fin 2) ℤ, TauCeti.elementarySubgroup (Fin 2) ℤ⁆ ≠
      TauCeti.elementarySubgroup (Fin 2) ℤ := by
  let mapMod2 : GLn 2 ℤ →* GLn 2 (ZMod 2) :=
    Units.map ((Int.castRingHom (ZMod 2)).mapMatrix (m := Fin 2)).toMonoidHom
  refine commutator_ne_self_of_hom_ne_one _ (glTwoZModTwoSign.comp mapMod2)
    (TauCeti.transvectionUnit_mem_elementarySubgroup (by decide : (0 : Fin 2) ≠ 1) (1 : ℤ)) ?_
  have hmap : mapMod2 (TauCeti.transvectionUnit (by decide : (0 : Fin 2) ≠ 1) (1 : ℤ)) =
      tMatZModTwo := Units.ext (by
    rw [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, RingHom.mapMatrix_apply,
      TauCeti.coe_transvectionUnit_eq_one_add_single]
    exact ext_fin_two (by decide) (by decide) (by decide) (by decide))
  change glTwoZModTwoSign (mapMod2 _) ≠ 1
  rw [hmap, glTwoZModTwoSign_tMatZModTwo]
  decide

end GroundProducersAndSharpness

end AlgebraicKTheory
