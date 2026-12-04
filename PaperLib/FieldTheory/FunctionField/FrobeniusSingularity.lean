module

public import PaperLib.FieldTheory.FunctionField.FrobeniusBasis

import Mathlib.LinearAlgebra.Matrix.Block
import TauCeti.FieldTheory.FunctionField.Frobenius
import TauCeti.FieldTheory.FunctionField.Place.Filtration
import TauCeti.LinearAlgebra.Dimension.Tower
import TauCeti.LinearAlgebra.Matrix.SmithNormalForm.Diagonal

/-!
# Frobenius Derivations, Master Local Recurrence, and Stöhr's Inequality

Let `F / K` be a regular algebraic function field of one variable over a field `K` of prime
characteristic `p`, and let `P : Place K F` be a place of `F / K`. Building on the Frobenius
power bases and local Frobenius generators of
`PaperLib.FieldTheory.FunctionField.FrobeniusBasis`,
this module constructs the canonical Frobenius derivation `D_w : Derivation F_1 F F` attached to
any `w ∉ F_1`, proves the characteristic-`p` power-basis determinant formula, derives Stöhr's
master local recurrence
`2 · Δ(P) = 2 p · Δ(P_1) + (p - 1) deg(P_1) ord_{P_1}(D_{w_1}(w^p))`,
and deduces the rapid-decrease inequality `p · Δ(P_1) ≤ Δ(P)`, vanishing for `p^n > Δ(P)`, and
Stöhr's divisibility relation `(p - 1) deg(P_1) ∣ 2 · Δ(P)`.

## Main declarations

* `FunctionField.D_eq_zero_iff_mem_frobeniusPullback_one`,
  `FunctionField.transcendental_and_isSeparable_adjoin_of_notMem_frobeniusPullback_one`,
  `FunctionField.pow_notMem_frobeniusPullback_succ`: kernel of the universal Kähler differential
  and separating/iterated non-membership properties of `w ∉ F_1`.
* `FunctionField.frobeniusDerivation`, `FunctionField.frobeniusDerivation_self`,
  `FunctionField.apply_eq_frobeniusDerivation_mul`, `FunctionField.frobeniusDerivation_ne_zero`,
  `FunctionField.coe_frobeniusDerivation_pow_eq_pow`,
  `FunctionField.frobeniusDerivation_apply_eq_derivativeOfSeparating`,
  `FunctionField.frobeniusDerivation_apply_eq_mul_derivativeOfSeparating`: the canonical
  `F_1`-derivation `D_w`, chain rule, Frobenius equivariance, and comparison with `dz / dt`.
* `TauCeti.Place.two_mul_frobSingularityDegree_eq_and_ord_nonneg`,
  `TauCeti.Place.ord_frobeniusDerivation_pow_nonneg`,
  `TauCeti.Place.two_mul_frobSingularityDegree_eq`,
  `TauCeti.Place.mul_frobSingularityDegree_restrictFrob_one_le`,
  `TauCeti.Place.frobSingularityDegree_restrictFrob_eq_zero_of_lt`,
  `TauCeti.Place.mul_degree_restrictFrob_one_dvd_two_mul_frobSingularityDegree`: Stöhr's master
  local recurrence, rapid-decrease inequality `p · Δ(P_1) ≤ Δ(P)`, vanishing bound, and
  divisibility `(p - 1) · deg(P_1) ∣ 2 · Δ(P)`.

## References

* K.-O. Stöhr, *On singular primes in function fields*, Arch. Math. (Basel) 50 (1988), 156–163.
-/

public section

noncomputable section

open Module KaehlerDifferential TauCeti
open scoped IntermediateField

/-! ### 3. Master local recurrence, Stöhr's inequality, and divisibility -/

namespace FunctionField

section FrobeniusDerivation

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable (p : ℕ) [Fact p.Prime] [CharP F p]

private theorem derivation_eq_zero_of_mem_frobeniusPullback_one (δ : Derivation K F F)
    {y : F} (hy : y ∈ frobeniusPullback K F p 1) : δ y = 0 := by
  let Z : Subfield F :=
    { carrier := {z : F | δ z = 0}
      zero_mem' := by simp, one_mem' := by simp
      add_mem' := fun ha hb ↦ by simp_all, neg_mem' := fun ha ↦ by simp_all
      mul_mem' := fun ha hb ↦ by simp_all [Derivation.leibniz]
      inv_mem' := fun a ha ↦ by simp_all [Derivation.leibniz_inv] }
  let kerδ : IntermediateField K F := Z.toIntermediateField fun c ↦ δ.map_algebraMap c
  have hle : frobeniusPullback K F p 1 ≤ kerδ := by
    rw [frobeniusPullback_def, IntermediateField.adjoin_le_iff]
    rintro _ ⟨z, rfl⟩
    change δ (z ^ p ^ 1) = 0
    rw [pow_one, Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul F,
      CharP.cast_eq_zero, zero_smul]
  exact hle hy

private theorem mul_derivation_pow_eq (δ : Derivation K F F) (t : F) (hδt : δ t = 1) (n : ℕ) :
    t * δ (t ^ n) = (n : F) * t ^ n := by
  cases n with
  | zero => simp
  | succ n =>
    rw [Derivation.leibniz_pow, hδt, smul_eq_mul, mul_one, ← Nat.cast_smul_eq_nsmul F,
      smul_eq_mul, Nat.add_sub_cancel]
    ring

/-- In a geometrically reduced function field `F / K` of prime characteristic `p`, the kernel of
the universal Kähler differential `D K F` is the first Frobenius pullback `F_1 = K · F^p`. -/
theorem D_eq_zero_iff_mem_frobeniusPullback_one [Algebra.IsGeometricallyReduced K F]
    (hF : IsFunctionField K F) {y : F} :
    D K F y = 0 ↔ y ∈ frobeniusPullback K F p 1 := by
  obtain ⟨t, ht, hsep⟩ := hF.exists_transcendental_and_isSeparable_adjoin_of_isGeometricallyReduced
  let _ := hsep
  let δ := derivativeOfSeparating ht
  have ht_not : t ∉ frobeniusPullback K F p 1 := fun htF₁ ↦
    zero_ne_one ((derivation_eq_zero_of_mem_frobeniusPullback_one p δ htF₁).symm.trans
      (derivativeOfSeparating_self ht))
  rw [← derivativeOfSeparating_smul_D ht y, smul_eq_zero]
  refine ⟨fun h ↦ ?_, fun hy ↦ Or.inl (derivation_eq_zero_of_mem_frobeniusPullback_one p δ hy)⟩
  have hδy : δ y = 0 := h.resolve_right (D_ne_zero_of_separating ht)
  let b := frobeniusPowerBasis p hF ht_not
  have hy_sum : y = ∑ j : Fin p, (b.repr y j : F) * t ^ (j : ℕ) := by
    conv_lhs => rw [← b.sum_repr y]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [frobeniusPowerBasis_apply, Algebra.smul_def, IntermediateField.algebraMap_apply]
  have hlin0 :
      ∑ j : Fin p, (((j : ℕ) : frobeniusPullback K F p 1) * b.repr y j) • b j = 0 := by
    have hmul0 : t * δ y = 0 := by rw [hδy, mul_zero]
    rw [hy_sum, map_sum, Finset.mul_sum] at hmul0
    refine Eq.trans (Finset.sum_congr rfl fun j _ ↦ ?_) hmul0
    have hterm : t * δ ((b.repr y j : F) * t ^ (j : ℕ)) =
        ((j : ℕ) : F) * (b.repr y j : F) * t ^ (j : ℕ) := by
      rw [δ.leibniz, derivation_eq_zero_of_mem_frobeniusPullback_one p δ (b.repr y j).2,
        smul_eq_mul, smul_eq_mul, mul_zero, add_zero, ← mul_assoc, mul_comm t _, mul_assoc,
        mul_derivation_pow_eq δ t (derivativeOfSeparating_self ht) (j : ℕ)]
      ring
    rw [hterm]
    dsimp only [b]
    rw [frobeniusPowerBasis_apply, Algebra.smul_def, IntermediateField.algebraMap_apply,
      MulMemClass.coe_mul]
    push_cast
    ring
  have hcoord (j : Fin p) (hj : (j : ℕ) ≠ 0) : b.repr y j = 0 := by
    have hj_mul := linearIndependent_iff'.mp b.linearIndependent Finset.univ _ hlin0 j
      (Finset.mem_univ j)
    have hj_ne : ((j : ℕ) : frobeniusPullback K F p 1) ≠ 0 := by
      rw [Ne, CharP.cast_eq_zero_iff _ p]
      exact Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hj) j.2
    exact (mul_eq_zero.mp hj_mul).resolve_left hj_ne
  rw [hy_sum, Finset.sum_eq_single ⟨0, (Fact.out : p.Prime).pos⟩]
  · simp only [pow_zero, mul_one]
    exact (b.repr y ⟨0, (Fact.out : p.Prime).pos⟩).2
  · intro j _ hj0
    have h0 : b.repr y j = 0 := hcoord j fun h ↦ hj0 (Fin.ext h)
    simp [h0]
  · intro h; exact False.elim (h (Finset.mem_univ _))

/-- Every element `w ∈ F` outside `F_1 = K · F^p` is transcendental over `K` and separating for
`F / K`. -/
theorem transcendental_and_isSeparable_adjoin_of_notMem_frobeniusPullback_one
    [Algebra.IsGeometricallyReduced K F] (hF : IsFunctionField K F) {w : F}
    (hw : w ∉ frobeniusPullback K F p 1) :
    Transcendental K w ∧ Algebra.IsSeparable K⟮w⟯ F := by
  obtain ⟨t, ht, hsep⟩ := hF.exists_transcendental_and_isSeparable_adjoin_of_isGeometricallyReduced
  let _ := hsep
  have _ := hF.essFiniteType
  have _ : Algebra.Transcendental K F := trdeg_ne_zero_iff.mp (hF.trdeg_eq_one ▸ one_ne_zero)
  exact transcendental_and_isSeparable_adjoin_of_D_ne_zero
    (finrank_kaehlerDifferential_eq_one_of_separating ht)
    ((D_eq_zero_iff_mem_frobeniusPullback_one p hF).not.mpr hw)

/-- If `w ∉ F_1`, then `w ^ p ^ m ∉ F_{m + 1}` for every `m : ℕ`. -/
theorem pow_notMem_frobeniusPullback_succ [Algebra.IsGeometricallyReduced K F]
    (hF : IsFunctionField K F) {w : F} (hw : w ∉ frobeniusPullback K F p 1) (m : ℕ) :
    w ^ p ^ m ∉ frobeniusPullback K F p (m + 1) := by
  induction m with
  | zero => simpa using hw
  | succ m ih =>
    set Fm := frobeniusPullback K F p m
    let u : Fm := ⟨w ^ p ^ m, pow_mem_frobeniusPullback K F p m w⟩
    have hu : u ∉ frobeniusPullback K Fm p 1 := fun hu1 ↦ by
      have hmem : (u : F) ∈ (frobeniusPullback K Fm p 1).map Fm.val := ⟨u, hu1, rfl⟩
      rw [map_val_frobeniusPullback p m 1] at hmem
      exact ih hmem
    have hup := pow_notMem_frobeniusPullback_two p (isFunctionField_frobeniusPullback p hF m) hu
    intro hmem2
    have hmap : ((u ^ p : Fm) : F) ∈ (frobeniusPullback K Fm p 2).map Fm.val := by
      rw [map_val_frobeniusPullback p m 2]
      have hpow : ((u ^ p : Fm) : F) = w ^ p ^ (m + 1) := by
        change (w ^ p ^ m) ^ p = w ^ p ^ (m + 1)
        rw [← pow_mul, ← pow_succ]
      rwa [hpow]
    obtain ⟨v, hv, hvu⟩ := hmap
    exact hup ((Subtype.ext hvu : v = u ^ p) ▸ hv)

/-- The canonical `F_1`-derivation `D_w : Derivation F_1 F F` with `D_w w = 1` attached to any
`w ∉ F_1 = K · F^p`. -/
def frobeniusDerivation [Algebra.IsGeometricallyReduced K F] (hF : IsFunctionField K F) {w : F}
    (hw : w ∉ frobeniusPullback K F p 1) :
    Derivation (frobeniusPullback K F p 1) F F :=
  let hsep := transcendental_and_isSeparable_adjoin_of_notMem_frobeniusPullback_one p hF hw
  let _ := hsep.2
  let δ := derivativeOfSeparating hsep.1
  { toFun := δ
    map_add' := δ.map_add
    map_smul' := fun c z ↦ by
      change δ ((c : F) * z) = (c : F) * δ z
      rw [δ.leibniz, derivation_eq_zero_of_mem_frobeniusPullback_one p δ c.2, smul_zero, add_zero,
        smul_eq_mul]
    map_one_eq_zero' := δ.map_one_eq_zero
    leibniz' := δ.leibniz }

@[simp]
theorem frobeniusDerivation_self [Algebra.IsGeometricallyReduced K F] (hF : IsFunctionField K F)
    {w : F} (hw : w ∉ frobeniusPullback K F p 1) :
    frobeniusDerivation p hF hw w = 1 := by
  let _ := (transcendental_and_isSeparable_adjoin_of_notMem_frobeniusPullback_one p hF hw).2
  exact derivativeOfSeparating_self
    (transcendental_and_isSeparable_adjoin_of_notMem_frobeniusPullback_one p hF hw).1

/-- Chain rule between two Frobenius derivations: `D_w z = D_w x * D_x z`. -/
theorem apply_eq_frobeniusDerivation_mul [Algebra.IsGeometricallyReduced K F]
    (hF : IsFunctionField K F) {w x : F} (hw : w ∉ frobeniusPullback K F p 1)
    (hx : x ∉ frobeniusPullback K F p 1) (z : F) :
    frobeniusDerivation p hF hw z =
      frobeniusDerivation p hF hw x * frobeniusDerivation p hF hx z := by
  let hwx := transcendental_and_isSeparable_adjoin_of_notMem_frobeniusPullback_one p hF hx
  let _ := hwx.2
  have h := ((frobeniusDerivation p hF hw).restrictScalars K).apply_eq_derivativeOfSeparating_smul
    hwx.1 z
  rw [Derivation.restrictScalars_apply, Derivation.restrictScalars_apply, smul_eq_mul,
    mul_comm] at h
  exact h

/-- For `w, x ∉ F_1`, `D_w x ≠ 0`. -/
theorem frobeniusDerivation_ne_zero [Algebra.IsGeometricallyReduced K F]
    (hF : IsFunctionField K F) {w x : F} (hw : w ∉ frobeniusPullback K F p 1)
    (hx : x ∉ frobeniusPullback K F p 1) :
    frobeniusDerivation p hF hw x ≠ 0 := by
  intro h0
  have h1 := apply_eq_frobeniusDerivation_mul p hF hw hx w
  rw [frobeniusDerivation_self, h0, zero_mul] at h1
  exact one_ne_zero h1

private theorem finset_sum_pow_char {ι R : Type*} [CommRing R] [CharP R p]
    (s : Finset ι) (g : ι → R) : (∑ i ∈ s, g i) ^ p = ∑ i ∈ s, g i ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [(Fact.out : p.Prime).ne_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_pow_char, ih]

private theorem natCast_pow_char {R : Type*} [CommRing R] [CharP R p] (n : ℕ) :
    (n : R) ^ p = (n : R) := by
  induction n with
  | zero => simp [(Fact.out : p.Prime).ne_zero]
  | succ n ih => push_cast; rw [add_pow_char, one_pow, ih]

/-- Comparison of `frobeniusDerivation` with `derivativeOfSeparating` at the same generator. -/
theorem frobeniusDerivation_apply_eq_derivativeOfSeparating
    [Algebra.IsGeometricallyReduced K F] (hF : IsFunctionField K F) {w : F}
    (hw : w ∉ frobeniusPullback K F p 1) (ht : Transcendental K w)
    [Algebra.IsSeparable K⟮w⟯ F] (z : F) :
    frobeniusDerivation p hF hw z = derivativeOfSeparating ht z := by
  have h1 := ((frobeniusDerivation p hF hw).restrictScalars K).apply_eq_derivativeOfSeparating_smul
    ht z
  rw [Derivation.restrictScalars_apply, Derivation.restrictScalars_apply,
    frobeniusDerivation_self, smul_eq_mul, mul_one] at h1
  exact h1

/-- Comparison of `frobeniusDerivation` with `derivativeOfSeparating` at another separating
element `t`: `D_w z = D_w t * dz / dt`. -/
theorem frobeniusDerivation_apply_eq_mul_derivativeOfSeparating
    [Algebra.IsGeometricallyReduced K F] (hF : IsFunctionField K F) {w t : F}
    (hw : w ∉ frobeniusPullback K F p 1) (ht : Transcendental K t)
    [Algebra.IsSeparable K⟮t⟯ F] (z : F) :
    frobeniusDerivation p hF hw z =
      frobeniusDerivation p hF hw t * derivativeOfSeparating ht z := by
  have h1 := ((frobeniusDerivation p hF hw).restrictScalars K).apply_eq_derivativeOfSeparating_smul
    ht z
  rw [Derivation.restrictScalars_apply, Derivation.restrictScalars_apply, smul_eq_mul,
    mul_comm] at h1
  exact h1

/-- Frobenius equivariance of `frobeniusDerivation`: for `w ∉ F_1` and any `z ∈ F`,
`D_{w^p}(z^p) = (D_w z)^p` inside `F`. -/
theorem coe_frobeniusDerivation_pow_eq_pow [Algebra.IsGeometricallyReduced K F]
    (hF : IsFunctionField K F) {w : F} (hw : w ∉ frobeniusPullback K F p 1)
    (hw_p : (⟨w ^ p, by simpa only [pow_one] using pow_mem_frobeniusPullback K F p 1 w⟩ :
      frobeniusPullback K F p 1) ∉ frobeniusPullback K (frobeniusPullback K F p 1) p 1)
    (z : F) :
    ((frobeniusDerivation p (isFunctionField_frobeniusPullback p hF 1) hw_p
        ⟨z ^ p, by simpa only [pow_one] using pow_mem_frobeniusPullback K F p 1 z⟩ :
        frobeniusPullback K F p 1) : F) =
      (frobeniusDerivation p hF hw z) ^ p := by
  let F₁ := frobeniusPullback K F p 1
  let wp : F₁ := ⟨w ^ p, by simpa only [pow_one] using pow_mem_frobeniusPullback K F p 1 w⟩
  let b := frobeniusPowerBasis p hF hw
  have hz : z = ∑ j : Fin p, (b.repr z j : F) * w ^ (j : ℕ) := by
    conv_lhs => rw [← b.sum_repr z]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [frobeniusPowerBasis_apply, Algebra.smul_def, IntermediateField.algebraMap_apply]
  have hzp : (⟨z ^ p, by simpa only [pow_one] using pow_mem_frobeniusPullback K F p 1 z⟩ : F₁) =
      ∑ j : Fin p, (b.repr z j) ^ p * wp ^ (j : ℕ) := by
    apply Subtype.ext
    push_cast
    conv_lhs => rw [hz, finset_sum_pow_char p]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_pow, pow_right_comm]
  let Dw := frobeniusDerivation p hF hw
  let Dwp := frobeniusDerivation p (isFunctionField_frobeniusPullback p hF 1) hw_p
  have hDw_z : Dw z = ∑ j : Fin p, (b.repr z j : F) * Dw (w ^ (j : ℕ)) := by
    conv_lhs => rw [hz]; rw [map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      simpa only [Algebra.smul_def, IntermediateField.algebraMap_apply] using
        Dw.map_smul (b.repr z j) (w ^ (j : ℕ))
  rw [hzp, map_sum, AddSubmonoidClass.coe_finsetSum, hDw_z, finset_sum_pow_char p]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hbp : (b.repr z j) ^ p ∈ frobeniusPullback K F₁ p 1 := by
    simpa only [pow_one] using pow_mem_frobeniusPullback K F₁ p 1 (b.repr z j)
  have hsmul : Dwp ((b.repr z j) ^ p * wp ^ (j : ℕ)) =
      (b.repr z j) ^ p * Dwp (wp ^ (j : ℕ)) := by
    simpa only [Algebra.smul_def, IntermediateField.algebraMap_apply] using
      Dwp.map_smul ⟨(b.repr z j) ^ p, hbp⟩ (wp ^ (j : ℕ))
  rw [hsmul, MulMemClass.coe_mul, mul_pow]
  congr 1
  rcases Nat.eq_zero_or_pos (j : ℕ) with hj0 | hj_pos
  · simp [hj0, (Fact.out : p.Prime).ne_zero]
  · rw [Derivation.leibniz_pow, Derivation.leibniz_pow, frobeniusDerivation_self,
      frobeniusDerivation_self, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
      ← Nat.cast_smul_eq_nsmul F₁, ← Nat.cast_smul_eq_nsmul F, smul_eq_mul, smul_eq_mul]
    push_cast
    rw [mul_pow, pow_right_comm w _ p]
    congr 1
    exact (natCast_pow_char p (j : ℕ)).symm

private theorem derivation_natCast {R A : Type*} [CommSemiring R] [CommSemiring A]
    [Algebra R A] (D : Derivation R A A) (m : ℕ) : D (m : A) = 0 := by
  induction m with
  | zero => simp
  | succ m ih => push_cast; rw [map_add, ih, D.map_one_eq_zero, add_zero]

private theorem iterate_derivation_pow {R A : Type*} [CommSemiring R] [CommSemiring A]
    [Algebra R A] (D : Derivation R A A) {u : A} (hu : D u = 1) (k n : ℕ) :
    (D^[k]) (u ^ n) = (Nat.descFactorial n k : A) * u ^ (n - k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, D.leibniz, derivation_natCast, smul_zero, add_zero,
      smul_eq_mul, Derivation.leibniz_pow, hu, smul_eq_mul, mul_one,
      ← Nat.cast_smul_eq_nsmul A, smul_eq_mul, Nat.descFactorial_succ, Nat.sub_sub,
      Nat.add_comm k 1]
    push_cast
    ring

private def frobeniusDerCoeff {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (D : Derivation R A A) (c : A) : ℕ → ℕ → A
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | k + 1, 0 => D (frobeniusDerCoeff D c k 0)
  | k + 1, m + 1 => D (frobeniusDerCoeff D c k (m + 1)) + frobeniusDerCoeff D c k m * c

/-- **Characteristic-`p` power-basis determinant identity**: for `w, x ∉ F_1`, the transition
matrix `M_{i, j} = coeff_i(x^j)` expressing `1, x, …, x^{p-1}` in the `F_1`-basis
`1, w, …, w^{p-1}` has determinant `(M.det : F) = (D_w x) ^ (p * (p - 1) / 2)`. -/
private theorem det_frobeniusPowerBasis_repr_pow [Algebra.IsGeometricallyReduced K F]
    (hF : IsFunctionField K F) {w x : F} (hw : w ∉ frobeniusPullback K F p 1)
    (hx : x ∉ frobeniusPullback K F p 1) :
    ((Matrix.of fun i j : Fin p ↦ (frobeniusPowerBasis p hF hw).repr (x ^ (j : ℕ)) i).det : F) =
      (frobeniusDerivation p hF hw x) ^ (p * (p - 1) / 2) := by
  classical
  let F₁ := frobeniusPullback K F p 1
  let b := frobeniusPowerBasis p hF hw
  let M : Matrix (Fin p) (Fin p) F₁ := Matrix.of fun i j ↦ b.repr (x ^ (j : ℕ)) i
  let ME : Matrix (Fin p) (Fin p) F := M.map (algebraMap F₁ F)
  let Dw := frobeniusDerivation p hF hw
  let Dx := frobeniusDerivation p hF hx
  let c : F := Dw x
  let α := frobeniusDerCoeff Dw c
  have hα_gt : ∀ k m, k < m → α k m = 0 := by
    intro k
    induction k with
    | zero =>
      rintro (_ | m) hm
      · omega
      · simp only [α, frobeniusDerCoeff]
    | succ k ih =>
      rintro (_ | m) hm
      · omega
      · simp only [α, frobeniusDerCoeff, ih (m + 1) (by omega), ih m (by omega),
          map_zero, zero_mul, add_zero]
  have hα_diag : ∀ k, α k k = c ^ k := by
    intro k
    induction k with
    | zero => simp only [α, frobeniusDerCoeff, pow_zero]
    | succ k ih =>
      simp only [α, frobeniusDerCoeff, hα_gt k (k + 1) (by omega), map_zero, zero_add, ih,
        pow_succ]
  have hα_iter : ∀ k (z : F), (Dw^[k]) z = ∑ m ∈ Finset.range (k + 1), α k m * (Dx^[m]) z := by
    intro k
    induction k with
    | zero =>
      intro z
      rw [Function.iterate_zero, id_eq, zero_add, Finset.range_one, Finset.sum_singleton,
        Function.iterate_zero, id_eq]
      simp [α, frobeniusDerCoeff]
    | succ k ih =>
      intro z
      rw [Function.iterate_succ_apply', ih z, map_sum]
      have hstep (m : ℕ) :
          Dw (α k m * (Dx^[m]) z) = Dw (α k m) * (Dx^[m]) z + (α k m * c) * (Dx^[m + 1]) z := by
        rw [Dw.leibniz, smul_eq_mul, smul_eq_mul, apply_eq_frobeniusDerivation_mul p hF hw hx,
          ← Function.iterate_succ_apply' Dx m z]
        change _ = Dw (α k m) * (Dx^[m]) z + (α k m * Dw x) * (Dx^[m + 1]) z
        ring
      simp_rw [hstep, Finset.sum_add_distrib]
      have h1 : ∑ m ∈ Finset.range (k + 1), Dw (α k m) * (Dx^[m]) z =
          ∑ m ∈ Finset.range (k + 2), Dw (α k m) * (Dx^[m]) z := by
        rw [Finset.sum_range_succ (fun m ↦ Dw (α k m) * (Dx^[m]) z) (k + 1),
          hα_gt k (k + 1) (by omega), map_zero, zero_mul, add_zero]
      rw [h1, Finset.sum_range_succ' (fun m ↦ Dw (α k m) * (Dx^[m]) z),
        Finset.sum_range_succ' (fun m ↦ α (k + 1) m * (Dx^[m]) z), add_right_comm,
        ← Finset.sum_add_distrib]
      refine congrArg (· + _) (Finset.sum_congr rfl fun m _ ↦ ?_)
      simp only [α, frobeniusDerCoeff]
      ring
  let Uw : Matrix (Fin p) (Fin p) F := Matrix.of fun k i ↦ (Dw^[k]) (w ^ (i : ℕ))
  let Ux : Matrix (Fin p) (Fin p) F := Matrix.of fun k j ↦ (Dx^[k]) (x ^ (j : ℕ))
  let Lmat : Matrix (Fin p) (Fin p) F := Matrix.of fun k m ↦ α k m
  have hUw_up : Uw.IsUpperTriangular := fun k i hki ↦ by
    change (Dw^[k]) (w ^ (i : ℕ)) = 0
    rw [iterate_derivation_pow Dw (frobeniusDerivation_self p hF hw),
      Nat.descFactorial_eq_zero_iff_lt.mpr (show (i : ℕ) < (k : ℕ) from hki),
      Nat.cast_zero, zero_mul]
  have hUx_up : Ux.IsUpperTriangular := fun k j hkj ↦ by
    change (Dx^[k]) (x ^ (j : ℕ)) = 0
    rw [iterate_derivation_pow Dx (frobeniusDerivation_self p hF hx),
      Nat.descFactorial_eq_zero_iff_lt.mpr (show (j : ℕ) < (k : ℕ) from hkj),
      Nat.cast_zero, zero_mul]
  have hL_low : Lmat.IsLowerTriangular := fun k m hkm ↦ hα_gt k m hkm
  have hUw_det : Uw.det = ∏ k : Fin p, ((k : ℕ).factorial : F) := by
    rw [Matrix.det_of_isUpperTriangular hUw_up]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    change (Dw^[k]) (w ^ (k : ℕ)) = _
    rw [iterate_derivation_pow Dw (frobeniusDerivation_self p hF hw), Nat.descFactorial_self,
      Nat.sub_self, pow_zero, mul_one]
  have hUx_det : Ux.det = Uw.det := by
    rw [Matrix.det_of_isUpperTriangular hUx_up, hUw_det]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    change (Dx^[k]) (x ^ (k : ℕ)) = _
    rw [iterate_derivation_pow Dx (frobeniusDerivation_self p hF hx), Nat.descFactorial_self,
      Nat.sub_self, pow_zero, mul_one]
  have hUw_ne : Uw.det ≠ 0 := by
    rw [hUw_det, Finset.prod_ne_zero_iff]
    intro k _
    have hfac : ∀ m : ℕ, m < p → (m.factorial : F) ≠ 0 := fun m hm ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Nat.factorial_succ, Nat.cast_mul]
        refine mul_ne_zero ?_ (ih (by omega))
        rw [Ne, CharP.cast_eq_zero_iff _ p]
        exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos m) hm
    exact hfac k.1 k.2
  have hL_det : Lmat.det = c ^ (p * (p - 1) / 2) := by
    rw [Matrix.det_of_isLowerTriangular Lmat hL_low]
    have hd : (∏ k : Fin p, Lmat k k) = ∏ k : Fin p, c ^ (k : ℕ) :=
      Finset.prod_congr rfl fun k _ ↦ hα_diag k
    rw [hd, Finset.prod_pow_eq_pow_sum, Fin.sum_univ_eq_sum_range (fun k ↦ k), Finset.sum_range_id]
  have hDw_lin : ∀ k (u : F₁) (z : F), (Dw^[k]) ((u : F) * z) = (u : F) * (Dw^[k]) z := by
    intro k u
    induction k with
    | zero => intro z; simp
    | succ k ih =>
      intro z
      rw [Function.iterate_succ_apply', ih z, Function.iterate_succ_apply']
      simpa only [Algebra.smul_def, IntermediateField.algebraMap_apply] using Dw.map_smul u _
  have hmat_eq : Uw * ME = Lmat * Ux := by
    ext k j
    simp only [Matrix.mul_apply, Uw, ME, Lmat, Ux, Matrix.of_apply, Matrix.map_apply,
      IntermediateField.algebraMap_apply]
    have hlhs : ∑ i : Fin p, (Dw^[k]) (w ^ (i : ℕ)) * (M i j : F) = (Dw^[k]) (x ^ (j : ℕ)) := by
      have hxj : x ^ (j : ℕ) = ∑ i : Fin p, (M i j : F) * w ^ (i : ℕ) := by
        conv_lhs => rw [← b.sum_repr (x ^ (j : ℕ))]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp [M]
        rw [frobeniusPowerBasis_apply, Algebra.smul_def, IntermediateField.algebraMap_apply]
      have hmap_sum : ∀ n (g : Fin p → F),
          (Dw^[n]) (∑ i : Fin p, g i) = ∑ i : Fin p, (Dw^[n]) (g i) := by
        intro n
        induction n with
        | zero => intro g; simp
        | succ n ihn =>
          intro g
          rw [Function.iterate_succ_apply', ihn, map_sum]
          simp [Function.iterate_succ_apply']
      rw [hxj, hmap_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hDw_lin, mul_comm]
    have hrhs : ∑ m : Fin p, α k m * (Dx^[m]) (x ^ (j : ℕ)) = (Dw^[k]) (x ^ (j : ℕ)) := by
      rw [Fin.sum_univ_eq_sum_range (fun m ↦ α k m * (Dx^[m]) (x ^ (j : ℕ))), hα_iter]
      exact (Finset.sum_subset (Finset.range_mono (by omega : k + 1 ≤ p)) fun m _ hm ↦ by
        rw [Finset.mem_range, not_lt] at hm
        rw [hα_gt k m (by omega), zero_mul]).symm
    exact hlhs.trans hrhs.symm
  have hdet := congrArg Matrix.det hmat_eq
  rw [Matrix.det_mul, Matrix.det_mul, hUx_det, hL_det, mul_comm Uw.det ME.det] at hdet
  have hME : ME.det = c ^ (p * (p - 1) / 2) := mul_right_cancel₀ hUw_ne hdet
  have hcast : (M.det : F) = ME.det := RingHom.map_det (algebraMap F₁ F) M
  exact hcast.trans hME

end FrobeniusDerivation

end FunctionField

namespace TauCeti.Place

open FunctionField

section Recurrence

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

private theorem ord_coe_eq_zero_of_isUnit {Q : Place K F} {u : Q.integers} (hu : IsUnit u) :
    Q.ord (u : F) = 0 := by
  obtain ⟨v, hv⟩ := hu
  have h1 : (v.val : F) * (v.inv : F) = 1 := congrArg Subtype.val v.val_inv
  have hv0 : (v.val : F) ≠ 0 := left_ne_zero_of_mul_eq_one h1
  have hi0 : (v.inv : F) ≠ 0 := right_ne_zero_of_mul_eq_one h1
  have hord := congrArg Q.ord h1
  rw [Q.ord_mul hv0 hi0, Q.ord_one] at hord
  have hge1 := Q.mem_integers_iff_ord_nonneg.mp v.val.2
  have hge2 := Q.mem_integers_iff_ord_nonneg.mp v.inv.2
  have heq : (v.val : F) = (u : F) := congrArg Subtype.val hv
  rw [← heq]
  omega

private theorem finrank_quotient_ideal_span (hF : IsFunctionField K F) (Q : Place K F)
    {d : Q.integers} (hd : d ≠ 0) :
    Module.finrank K (↥Q.integers ⧸ (Ideal.span {d}).restrictScalars K) =
      (Q.ord (d : F)).toNat * Q.degree := by
  have hdF : (d : F) ≠ 0 := fun h ↦ hd (Subtype.ext h)
  have hd_nn : 0 ≤ Q.ord (d : F) := Q.mem_integers_iff_ord_nonneg.mp d.2
  set m : ℕ := (Q.ord (d : F)).toNat
  have hm_eq : (m : ℤ) = Q.ord (d : F) := Int.toNat_of_nonneg hd_nn
  let eTop : ↥Q.integers ≃ₗ[K] ↥(Q.filtration 0) :=
    { toFun := fun a ↦ ⟨a.1, Q.mem_filtration_zero_iff.mpr a.2⟩
      invFun := fun a ↦ ⟨a.1, Q.mem_filtration_zero_iff.mp a.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun c a ↦ Subtype.ext <| by
        change ((c • a : Q.integers) : F) = c • (a : F)
        rw [Algebra.smul_def, Algebra.smul_def]; rfl }
  have hmem (a : Q.integers) :
      a ∈ Ideal.span {d} ↔ (a : F) ∈ Q.filtration (0 + (m : ℤ)) := by
    rw [Ideal.mem_span_singleton, zero_add]
    constructor
    · rintro ⟨y, rfl⟩
      rcases eq_or_ne y 0 with rfl | hy0
      · simp
      · have hyF : (y : F) ≠ 0 := fun h ↦ hy0 (Subtype.ext h)
        rw [MulMemClass.coe_mul, Q.mem_filtration_iff_le_ord (mul_ne_zero hdF hyF),
          Q.ord_mul hdF hyF, hm_eq]
        have := Q.mem_integers_iff_ord_nonneg.mp y.2
        omega
    · intro ha
      rcases eq_or_ne (a : F) 0 with ha0 | ha0
      · exact ⟨0, Subtype.ext (by simp [ha0])⟩
      · rw [Q.mem_filtration_iff_le_ord ha0, hm_eq] at ha
        have hdiv : (a : F) / (d : F) ∈ Q.integers := by
          rw [Q.mem_integers_iff_ord_nonneg, Q.ord_div ha0 hdF]; omega
        exact ⟨⟨(a : F) / (d : F), hdiv⟩, Subtype.ext (mul_div_cancel₀ _ hdF).symm⟩
  have _ := Q.finiteDimensional_residueField hF
  have hmap : ((Ideal.span {d}).restrictScalars K).map eTop.toLinearMap =
      (Q.filtration (0 + (m : ℤ))).submoduleOf (Q.filtration 0) := by
    ext ⟨x, hx⟩
    simp only [Submodule.mem_map, Submodule.restrictScalars_mem, Submodule.submoduleOf,
      Submodule.mem_comap, eTop]
    constructor
    · rintro ⟨a, ha, hax⟩
      have hax' : a.1 = x := congrArg Subtype.val hax
      change x ∈ Q.filtration (0 + (m : ℤ))
      rw [← hax']
      exact (hmem a).mp ha
    · intro hxF
      exact ⟨⟨x, Q.mem_filtration_zero_iff.mp hx⟩,
        (hmem ⟨x, Q.mem_filtration_zero_iff.mp hx⟩).mpr hxF, rfl⟩
  exact (Submodule.Quotient.equiv _ _ eTop hmap).finrank_eq.trans
    (Q.finrank_quotient_filtration_add 0 m)

private theorem finrank_quotient_range_mulVecLin {n : ℕ} (hF : IsFunctionField K F)
    (Q : Place K F) (M : Matrix (Fin n) (Fin n) Q.integers) (hdet : M.det ≠ 0) :
    Module.finrank K ((Fin n → Q.integers) ⧸ (LinearMap.range M.mulVecLin).restrictScalars K) =
      Q.degree * (Q.ord (M.det : F)).toNat := by
  classical
  obtain ⟨U, V, d, hU, hV, hdiag⟩ := Matrix.exists_mul_mul_eq_diagonal M
  let eU : (Fin n → Q.integers) ≃ₗ[Q.integers] (Fin n → Q.integers) :=
    LinearEquiv.ofLinearMap U.mulVecLin U⁻¹.mulVecLin
      (LinearMap.ext fun z ↦ by
        simp only [LinearMap.comp_apply, LinearMap.id_apply, Matrix.mulVecLin_apply,
          Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hU, Matrix.one_mulVec])
      (LinearMap.ext fun z ↦ by
        simp only [LinearMap.comp_apply, LinearMap.id_apply, Matrix.mulVecLin_apply,
          Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hU, Matrix.one_mulVec])
  let eV : (Fin n → Q.integers) ≃ₗ[Q.integers] (Fin n → Q.integers) :=
    LinearEquiv.ofLinearMap V.mulVecLin V⁻¹.mulVecLin
      (LinearMap.ext fun z ↦ by
        simp only [LinearMap.comp_apply, LinearMap.id_apply, Matrix.mulVecLin_apply,
          Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hV, Matrix.one_mulVec])
      (LinearMap.ext fun z ↦ by
        simp only [LinearMap.comp_apply, LinearMap.id_apply, Matrix.mulVecLin_apply,
          Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hV, Matrix.one_mulVec])
  have hmap_range : Submodule.map (eU.restrictScalars K).toLinearMap
      ((LinearMap.range M.mulVecLin).restrictScalars K) =
      (LinearMap.range (Matrix.diagonal d).mulVecLin).restrictScalars K := by
    ext y
    simp only [Submodule.mem_map, Submodule.restrictScalars_mem, LinearMap.mem_range]
    constructor
    · rintro ⟨w, ⟨z, rfl⟩, rfl⟩
      refine ⟨eV.symm z, ?_⟩
      have hv : V.mulVec (eV.symm z) = z := eV.apply_symm_apply z
      change (Matrix.diagonal d).mulVec (eV.symm z) = U.mulVec (M.mulVec z)
      rw [← hdiag, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hv]
    · rintro ⟨z, rfl⟩
      refine ⟨M.mulVec (V.mulVec z), ⟨V.mulVec z, rfl⟩, ?_⟩
      change U.mulVec (M.mulVec (V.mulVec z)) = (Matrix.diagonal d).mulVec z
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hdiag]
  have heq1 : Module.finrank K
      ((Fin n → Q.integers) ⧸ (LinearMap.range M.mulVecLin).restrictScalars K) =
      Module.finrank K
        ((Fin n → Q.integers) ⧸
          (LinearMap.range (Matrix.diagonal d).mulVecLin).restrictScalars K) :=
    (Submodule.Quotient.equiv _ _ (eU.restrictScalars K) hmap_range).finrank_eq
  have hrange_pi : (LinearMap.range (Matrix.diagonal d).mulVecLin).restrictScalars K =
      Submodule.pi Set.univ fun i : Fin n ↦ (Ideal.span {d i}).restrictScalars K := by
    ext v
    simp only [Submodule.restrictScalars_mem, LinearMap.mem_range, Submodule.mem_pi, Set.mem_univ,
      forall_const, Ideal.mem_span_singleton]
    constructor
    · rintro ⟨z, rfl⟩ i
      exact ⟨z i, by rw [Matrix.mulVecLin_apply, Matrix.mulVec_diagonal, mul_comm]⟩
    · intro h
      choose z hz using h
      exact ⟨z, funext fun i ↦ by
        rw [Matrix.mulVecLin_apply, Matrix.mulVec_diagonal]; exact (hz i).symm⟩
  have hdet_diag := congrArg Matrix.det hdiag
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal] at hdet_diag
  have hprod_ne : (∏ i : Fin n, d i) ≠ 0 := by
    rw [← hdet_diag]
    exact mul_ne_zero (mul_ne_zero hU.ne_zero hdet) hV.ne_zero
  have hd_ne : ∀ i : Fin n, d i ≠ 0 := fun i ↦
    (Finset.prod_ne_zero_iff.mp hprod_ne) i (Finset.mem_univ i)
  have _ := Q.finiteDimensional_residueField hF
  have hfin_i (i : Fin n) :
      FiniteDimensional K (↥Q.integers ⧸ (Ideal.span {d i}).restrictScalars K) := by
    rcases eq_or_ne (Q.ord (d i : F)).toNat 0 with h0 | hpos
    · have hd1 : Q.ord (d i : F) = 0 := by
        have := Q.mem_integers_iff_ord_nonneg.mp (d i).2; omega
      have hu : IsUnit (d i) := by
        by_contra hnu
        have hmem : (d i : F) ∈ Q.filtration 1 :=
          (Q.mem_maximalIdeal_pow_iff_coe_mem_filtration 1 (d i)).mp (by simpa using hnu)
        rw [Q.mem_filtration_iff_le_ord (fun h ↦ hd_ne i (Subtype.ext h))] at hmem
        omega
      have htop : (Ideal.span {d i}).restrictScalars K = ⊤ := by
        ext x; simp [Ideal.span_singleton_eq_top.mpr hu]
      have _ : Subsingleton (↥Q.integers ⧸ (Ideal.span {d i}).restrictScalars K) :=
        Submodule.Quotient.subsingleton_iff.mpr htop
      exact inferInstance
    · exact Module.finite_of_finrank_pos (by
        rw [finrank_quotient_ideal_span hF Q (hd_ne i)]
        exact Nat.mul_pos (Nat.pos_of_ne_zero hpos) (Q.one_le_degree_of_isFunctionField hF))
  rw [heq1, hrange_pi, (Submodule.quotientPi (show ∀ i : Fin n, Submodule K Q.integers from
      fun i ↦ (Ideal.span {d i}).restrictScalars K)).finrank_eq, Module.finrank_pi_fintype]
  simp_rw [finrank_quotient_ideal_span hF Q (hd_ne _), ← Finset.sum_mul, mul_comm _ Q.degree]
  congr 1
  have hdetF : ((U.det * M.det * V.det : Q.integers) : F) = ((∏ i : Fin n, d i : Q.integers) : F) :=
    congrArg Subtype.val hdet_diag
  have hM0 : (M.det : F) ≠ 0 := fun h ↦ hdet (Subtype.ext h)
  have hU0 : (U.det : F) ≠ 0 := fun h ↦ hU.ne_zero (Subtype.ext h)
  have hV0 : (V.det : F) ≠ 0 := fun h ↦ hV.ne_zero (Subtype.ext h)
  have hord_lhs : Q.ord ((U.det * M.det * V.det : Q.integers) : F) = Q.ord (M.det : F) := by
    push_cast
    rw [Q.ord_mul (mul_ne_zero hU0 hM0) hV0, Q.ord_mul hU0 hM0,
      ord_coe_eq_zero_of_isUnit hU, ord_coe_eq_zero_of_isUnit hV, zero_add, add_zero]
  have hord_rhs : Q.ord ((∏ i : Fin n, d i : Q.integers) : F) =
      ∑ i : Fin n, Q.ord (d i : F) := by
    have hcoe : ((∏ i : Fin n, d i : Q.integers) : F) = ∏ i : Fin n, (d i : F) := by push_cast; rfl
    rw [hcoe]
    have hprod_ord : ∀ (s : Finset (Fin n)),
        Q.ord (∏ i ∈ s, (d i : F)) = ∑ i ∈ s, Q.ord (d i : F) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        have haF : (d a : F) ≠ 0 := fun h ↦ hd_ne a (Subtype.ext h)
        have hsF : (∏ i ∈ s, (d i : F)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ h ↦
          hd_ne i (Subtype.ext h)
        rw [Finset.prod_insert ha, Finset.sum_insert ha, Q.ord_mul haF hsF, ih]
    exact hprod_ord Finset.univ
  have hord_eq : Q.ord (M.det : F) = ∑ i : Fin n, Q.ord (d i : F) :=
    hord_lhs.symm.trans ((congrArg Q.ord hdetF).trans hord_rhs)
  have hM_nn : 0 ≤ Q.ord (M.det : F) := Q.mem_integers_iff_ord_nonneg.mp M.det.2
  have hd_nn : ∀ i : Fin n, 0 ≤ Q.ord (d i : F) := fun i ↦ Q.mem_integers_iff_ord_nonneg.mp (d i).2
  zify
  rw [Int.toNat_of_nonneg hM_nn, hord_eq]
  exact Finset.sum_congr rfl fun i _ ↦ Int.toNat_of_nonneg (hd_nn i)

variable (p : ℕ) [Fact p.Prime] [CharP K p] [CharP F p]

omit [CharP K p] in
private theorem pow_mem_restrictFrob_one_integers (P : Place K F) {w : F}
    (hw : w ∈ P.integers) :
    (⟨w ^ p, by simpa only [pow_one] using pow_mem_frobeniusPullback K F p 1 w⟩ :
      frobeniusPullback K F p 1) ∈ (P.restrictFrob p 1).integers := by
  rw [restrictFrob_def, mem_integers_restrict_iff]
  exact Subring.pow_mem _ hw p

omit [CharP K p] in
private theorem pow_one_notMem_frobeniusPullback_two [Algebra.IsGeometricallyReduced K F]
    (hF : IsFunctionField K F) {w : F} (hw : w ∉ frobeniusPullback K F p 1) :
    (⟨w ^ p, by simpa only [pow_one] using pow_mem_frobeniusPullback K F p 1 w⟩ :
      frobeniusPullback K F p 1) ∉ frobeniusPullback K (frobeniusPullback K F p 1) p 1 := by
  intro hx2
  have hmap : w ^ p ∈
      (frobeniusPullback K (frobeniusPullback K F p 1) p 1).map
        (frobeniusPullback K F p 1).val := ⟨_, hx2, rfl⟩
  rw [map_val_frobeniusPullback p 1 1] at hmap
  exact pow_notMem_frobeniusPullback_two p hF hw hmap

omit [CharP K p] in
private def frobeniusGeneratorSubmodule [Algebra.IsGeometricallyReduced K F]
    (hF : IsFunctionField K F) (P : Place K F) {w : F}
    (hw : P.IsLocalFrobeniusGenerator p w) :
    Submodule K (frobeniusPullback K F p 1) :=
  let bx := frobeniusPowerBasis p (isFunctionField_frobeniusPullback p hF 1)
    (pow_one_notMem_frobeniusPullback_two p hF hw.notMem)
  (Submodule.pi Set.univ fun _ : Fin p ↦
    ((P.restrictFrob p 1).restrictFrob p 1).filtration 0).comap
      ((bx.equivFun).restrictScalars K).toLinearMap

omit [CharP K p] in
private theorem frobeniusGeneratorSubmodule_le_filtration_zero (hF : IsFunctionField K F)
    [Algebra.IsGeometricallyReduced K F] (P : Place K F) {w : F}
    (hw : P.IsLocalFrobeniusGenerator p w) :
    frobeniusGeneratorSubmodule p hF P hw ≤ (P.restrictFrob p 1).filtration 0 := by
  let F₁ := frobeniusPullback K F p 1
  let P₁ := P.restrictFrob p 1
  let F₂ := frobeniusPullback K F₁ p 1
  let P₂ := P₁.restrictFrob p 1
  let x : F₁ := ⟨w ^ p, by simpa only [pow_one] using pow_mem_frobeniusPullback K F p 1 w⟩
  have hx_int : x ∈ P₁.integers := pow_mem_restrictFrob_one_integers p P hw.mem_integers
  let bx := frobeniusPowerBasis p (isFunctionField_frobeniusPullback p hF 1)
    (pow_one_notMem_frobeniusPullback_two p hF hw.notMem)
  intro u hu
  change u ∈ (Submodule.pi Set.univ fun _ : Fin p ↦ P₂.filtration 0).comap
    ((bx.equivFun).restrictScalars K).toLinearMap at hu
  rw [Submodule.mem_comap, Submodule.mem_pi] at hu
  rw [P₁.mem_filtration_zero_iff, ← bx.sum_repr u]
  refine Subring.sum_mem _ fun j _ ↦ ?_
  rw [frobeniusPowerBasis_apply, Algebra.smul_def, IntermediateField.algebraMap_apply]
  have hj : (bx.repr u j : F₁) ∈ P₁.integers :=
    (mem_integers_restrict_iff K F₂ P₁ _).mp
      (P₂.mem_filtration_zero_iff.mp (hu j (Set.mem_univ j)))
  exact mul_mem hj (Subring.pow_mem _ hx_int (j : ℕ))

omit [CharP K p] in
private theorem frobeniusSpanIntegers_eq_comap_pi (hF : IsFunctionField K F)
    [Algebra.IsGeometricallyReduced K F] (P : Place K F) {w : F}
    (hw : P.IsLocalFrobeniusGenerator p w) :
    let P₁ := P.restrictFrob p 1
    let hF₁ := isFunctionField_frobeniusPullback p hF 1
    let bx := frobeniusPowerBasis p hF₁ (pow_one_notMem_frobeniusPullback_two p hF hw.notMem)
    P.frobeniusSpanIntegers p =
      (Submodule.pi Set.univ fun _ : Fin p ↦ P₁.frobeniusSpanIntegers p).comap
        ((bx.equivFun).restrictScalars K).toLinearMap := by
  intro P₁ hF₁ bx
  let F₁ := frobeniusPullback K F p 1
  let F₂ := frobeniusPullback K F₁ p 1
  apply le_antisymm
  · rw [frobeniusSpanIntegers_def, Submodule.span_le]
    rintro u ⟨z, hz, hzu⟩
    obtain ⟨a, ha, hza⟩ := hw.exists_repr p hz
    let v : Fin p → F₂ := fun j ↦
      ⟨(a j) ^ p, by simpa only [pow_one] using pow_mem_frobeniusPullback K F₁ p 1 (a j)⟩
    have hu_eq : u = bx.equivFun.symm v := by
      apply Subtype.ext
      rw [hzu, hza, finset_sum_pow_char p, Basis.equivFun_symm_apply,
        AddSubmonoidClass.coe_finsetSum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [frobeniusPowerBasis_apply, Algebra.smul_def, IntermediateField.algebraMap_apply,
        MulMemClass.coe_mul, SubmonoidClass.coe_pow, mul_pow, pow_right_comm]
      rfl
    rw [SetLike.mem_coe, Submodule.mem_comap, Submodule.mem_pi]
    intro j _
    have hj : bx.equivFun u j = v j :=
      congrFun ((congrArg bx.equivFun hu_eq).trans (bx.equivFun.apply_symm_apply v)) j
    change bx.equivFun u j ∈ P₁.frobeniusSpanIntegers p
    rw [hj]
    exact pow_mem_frobeniusSpanIntegers p P₁ (ha j)
  · intro u hu
    rw [Submodule.mem_comap, Submodule.mem_pi] at hu
    rw [← bx.sum_repr u]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    have huj : bx.equivFun u j ∈ P₁.frobeniusSpanIntegers p := hu j (Set.mem_univ j)
    change bx.repr u j ∈ P₁.frobeniusSpanIntegers p at huj
    rw [frobeniusSpanIntegers_def] at huj
    let Ssub : Submodule K F₂ :=
      { carrier := {v : F₂ | v • bx j ∈ P.frobeniusSpanIntegers p}
        zero_mem' := by simp
        add_mem' := fun {a b} ha hb ↦ by
          change (a + b) • bx j ∈ P.frobeniusSpanIntegers p
          rw [add_smul]; exact Submodule.add_mem _ ha hb
        smul_mem' := fun c₀ {a} ha ↦ by
          change (c₀ • a) • bx j ∈ P.frobeniusSpanIntegers p
          have hcs : (c₀ • a) • bx j = c₀ • (a • bx j) := by
            rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, map_mul,
              ← IsScalarTower.algebraMap_apply K F₂ F₁, mul_assoc]
          rw [hcs]; exact Submodule.smul_mem _ c₀ ha }
    have hle : Submodule.span K {x : F₂ | ∃ z ∈ P₁.integers, (x : F₁) = z ^ p} ≤ Ssub := by
      rw [Submodule.span_le]
      rintro v ⟨z₁, hz₁, hvz⟩
      change v • bx j ∈ P.frobeniusSpanIntegers p
      have hzw : (z₁ : F) * w ^ (j : ℕ) ∈ P.integers :=
        mul_mem ((mem_integers_restrict_iff K F₁ P z₁).mp hz₁)
          (Subring.pow_mem _ hw.mem_integers (j : ℕ))
      have hcoe : ((v • bx j : F₁) : F) = ((z₁ : F) * w ^ (j : ℕ)) ^ p := by
        rw [Algebra.smul_def, IntermediateField.algebraMap_apply, frobeniusPowerBasis_apply,
          MulMemClass.coe_mul, hvz, SubmonoidClass.coe_pow, SubmonoidClass.coe_pow,
          mul_pow, pow_right_comm]
      have hveq : v • bx j = ⟨((z₁ : F) * w ^ (j : ℕ)) ^ p,
          by simpa only [pow_one] using pow_mem_frobeniusPullback K F p 1 _⟩ :=
        Subtype.ext hcoe
      rw [hveq]
      exact pow_mem_frobeniusSpanIntegers p P hzw
    exact hle huj

private theorem finrank_frobeniusGeneratorSubmodule_quotient (hF : IsFunctionField K F)
    (hex : IsIntegrallyClosedIn K F) [Algebra.IsGeometricallyReduced K F]
    (P : Place K F) {w : F} (hw : P.IsLocalFrobeniusGenerator p w) :
    let Msub := frobeniusGeneratorSubmodule p hF P hw
    P.frobeniusSpanIntegers p ≤ Msub ∧
      Module.finrank K (↥Msub ⧸ (P.frobeniusSpanIntegers p).submoduleOf Msub) =
        p * (P.restrictFrob p 1).frobSingularityDegree p := by
  intro Msub
  let F₁ := frobeniusPullback K F p 1
  let P₁ := P.restrictFrob p 1
  let F₂ := frobeniusPullback K F₁ p 1
  let P₂ := P₁.restrictFrob p 1
  have hF₁ := isFunctionField_frobeniusPullback p hF 1
  let bx := frobeniusPowerBasis p hF₁ (pow_one_notMem_frobeniusPullback_two p hF hw.notMem)
  have hMsub_def : Msub =
      (Submodule.pi Set.univ fun _ : Fin p ↦ P₂.filtration 0).comap
        ((bx.equivFun).restrictScalars K).toLinearMap := by rfl
  have hR0_eq := frobeniusSpanIntegers_eq_comap_pi p hF P hw
  have hR0_le : P.frobeniusSpanIntegers p ≤ Msub := by
    rw [hR0_eq, hMsub_def]; intro u hu
    rw [Submodule.mem_comap, Submodule.mem_pi] at hu ⊢
    exact fun j hj ↦ frobeniusSpanIntegers_le_filtration_zero p P₁ (hu j hj)
  refine ⟨hR0_le, ?_⟩
  let eM : ↥Msub ≃ₗ[K] (Fin p → ↥(P₂.filtration 0)) :=
    { toFun := fun u j ↦ ⟨bx.repr u.1 j, by
        have hu2 := u.2
        change u.1 ∈ (Submodule.pi Set.univ fun _ : Fin p ↦ P₂.filtration 0).comap
          ((bx.equivFun).restrictScalars K).toLinearMap at hu2
        exact Submodule.mem_pi.mp (Submodule.mem_comap.mp hu2) j (Set.mem_univ j)⟩
      invFun := fun f ↦ ⟨bx.equivFun.symm (fun j ↦ (f j).1), by
        rw [hMsub_def, Submodule.mem_comap, Submodule.mem_pi]
        intro j _; change bx.equivFun (bx.equivFun.symm _) j ∈ P₂.filtration 0
        rw [LinearEquiv.apply_symm_apply]; exact (f j).2⟩
      left_inv := fun u ↦ Subtype.ext (bx.equivFun.symm_apply_apply u.1)
      right_inv := fun f ↦ funext fun j ↦ Subtype.ext
        (congrFun (bx.equivFun.apply_symm_apply _) j)
      map_add' := fun _ _ ↦ funext fun _ ↦ Subtype.ext (by simp)
      map_smul' := fun c₀ u ↦ funext fun j ↦ Subtype.ext (by
        have hsmul : bx.repr (c₀ • u.1) j = c₀ • bx.repr u.1 j :=
          congrArg (fun f ↦ f j) (((bx.repr).restrictScalars K).map_smul c₀ u.1)
        exact hsmul) }
  have heM_sub : Submodule.map eM.toLinearMap ((P.frobeniusSpanIntegers p).submoduleOf Msub) =
      Submodule.pi Set.univ fun _ : Fin p ↦
        (P₁.frobeniusSpanIntegers p).submoduleOf (P₂.filtration 0) := by
    ext f
    simp only [Submodule.mem_map, Submodule.submoduleOf, Submodule.mem_comap, Submodule.mem_pi,
      Set.mem_univ, forall_const]
    constructor
    · rintro ⟨u, huR, rfl⟩ j
      rw [hR0_eq, Submodule.mem_comap, Submodule.mem_pi] at huR
      exact huR j (Set.mem_univ j)
    · intro hf
      refine ⟨eM.symm f, ?_, eM.apply_symm_apply f⟩
      rw [hR0_eq, Submodule.mem_comap, Submodule.mem_pi]
      intro j _
      have hj : (eM (eM.symm f) j).1 = (f j).1 := congrArg (fun g ↦ (g j).1) (eM.apply_symm_apply f)
      change (eM (eM.symm f) j).1 ∈ P₁.frobeniusSpanIntegers p
      rw [hj]; exact hf j
  have _ : Module.Finite K
      (↥(P₂.filtration 0) ⧸ (P₁.frobeniusSpanIntegers p).submoduleOf (P₂.filtration 0)) :=
    finiteDimensional_quotient_frobeniusSpanIntegers p hF₁
      (isIntegrallyClosedIn_frobeniusPullback p hex 1) P₁
  have _ : Module.Free K
      (↥(P₂.filtration 0) ⧸ (P₁.frobeniusSpanIntegers p).submoduleOf (P₂.filtration 0)) :=
    .of_basis (Basis.ofVectorSpace K _)
  have hfin_P₁ := frobSingularityDegree_eq_finrank p hF₁ P₁
  calc Module.finrank K (↥Msub ⧸ (P.frobeniusSpanIntegers p).submoduleOf Msub)
      = Module.finrank K ((Fin p → ↥(P₂.filtration 0)) ⧸
          Submodule.pi Set.univ fun _ : Fin p ↦
            (P₁.frobeniusSpanIntegers p).submoduleOf (P₂.filtration 0)) :=
        (Submodule.Quotient.equiv _ _ eM heM_sub).finrank_eq
    _ = Module.finrank K (Fin p →
          ↥(P₂.filtration 0) ⧸ (P₁.frobeniusSpanIntegers p).submoduleOf (P₂.filtration 0)) :=
        (Submodule.quotientPi (show ∀ _ : Fin p, Submodule K (P₂.filtration 0) from
          fun _ ↦ (P₁.frobeniusSpanIntegers p).submoduleOf (P₂.filtration 0))).finrank_eq
    _ = ∑ _ : Fin p, Module.finrank K
          (↥(P₂.filtration 0) ⧸ (P₁.frobeniusSpanIntegers p).submoduleOf (P₂.filtration 0)) :=
        Module.finrank_pi_fintype (R := K)
    _ = p * P₁.frobSingularityDegree p := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, ← hfin_P₁]

omit p [Fact p.Prime] [CharP K p] [CharP F p] in
private theorem finrank_quotient_submoduleOf_tower {V : Type*} [AddCommGroup V] [Module K V]
    {A B C : Submodule K V} (hAB : A ≤ B) (hBC : B ≤ C)
    [Module.Finite K (↥C ⧸ A.submoduleOf C)] :
    Module.finrank K (↥C ⧸ A.submoduleOf C) =
      Module.finrank K (↥B ⧸ A.submoduleOf B) + Module.finrank K (↥C ⧸ B.submoduleOf C) := by
  have hrank := rank_quotient_submoduleOf_tower (R := K) hAB hBC
  have hlt_tot : Module.rank K (↥C ⧸ A.submoduleOf C) < Cardinal.aleph0 :=
    Module.rank_lt_aleph0 _ _
  rw [hrank] at hlt_tot
  have hlt1 : Module.rank K (↥B ⧸ A.submoduleOf B) < Cardinal.aleph0 :=
    lt_of_le_of_lt le_self_add hlt_tot
  have hlt2 : Module.rank K (↥C ⧸ B.submoduleOf C) < Cardinal.aleph0 :=
    lt_of_le_of_lt le_add_self hlt_tot
  have _ : Module.Free K (↥B ⧸ A.submoduleOf B) := .of_basis (Basis.ofVectorSpace K _)
  have _ : Module.Free K (↥C ⧸ B.submoduleOf C) := .of_basis (Basis.ofVectorSpace K _)
  simp only [Module.finrank]
  rw [hrank, Cardinal.toNat_add hlt1 hlt2]

private theorem frobSingularityDegree_eq_finrank_add_mul (hF : IsFunctionField K F)
    (hex : IsIntegrallyClosedIn K F) [Algebra.IsGeometricallyReduced K F]
    (P : Place K F) {w : F} (hw : P.IsLocalFrobeniusGenerator p w) :
    let Msub := frobeniusGeneratorSubmodule p hF P hw
    P.frobeniusSpanIntegers p ≤ Msub ∧ Msub ≤ (P.restrictFrob p 1).filtration 0 ∧
      P.frobSingularityDegree p =
        Module.finrank K
          (↥((P.restrictFrob p 1).filtration 0) ⧸
            Msub.submoduleOf ((P.restrictFrob p 1).filtration 0)) +
          p * (P.restrictFrob p 1).frobSingularityDegree p := by
  intro Msub
  obtain ⟨hR0_le, hfin_mid⟩ := finrank_frobeniusGeneratorSubmodule_quotient p hF hex P hw
  have hM_le : Msub ≤ (P.restrictFrob p 1).filtration 0 :=
    frobeniusGeneratorSubmodule_le_filtration_zero p hF P hw
  have _ := finiteDimensional_quotient_frobeniusSpanIntegers p hF hex P
  have hfin_P := frobSingularityDegree_eq_finrank p hF P
  have hfin_eq := finrank_quotient_submoduleOf_tower hR0_le hM_le
  refine ⟨hR0_le, hM_le, ?_⟩
  rw [hfin_P, hfin_eq, hfin_mid, add_comm]

omit [CharP K p] in
private def frobeniusGeneratorMat [Algebra.IsGeometricallyReduced K F]
    (hF : IsFunctionField K F) (P : Place K F) {w : F} (hw : P.IsLocalFrobeniusGenerator p w)
    {w₁ : frobeniusPullback K F p 1} (hw₁ : (P.restrictFrob p 1).IsLocalFrobeniusGenerator p w₁) :
    Matrix (Fin p) (Fin p) ((P.restrictFrob p 1).restrictFrob p 1).integers :=
  let hF₁ := isFunctionField_frobeniusPullback p hF 1
  let x : frobeniusPullback K F p 1 :=
    ⟨w ^ p, by simpa only [pow_one] using pow_mem_frobeniusPullback K F p 1 w⟩
  let bw₁ := frobeniusPowerBasis p hF₁ hw₁.notMem
  Matrix.of fun i j ↦
    ⟨bw₁.repr (x ^ (j : ℕ)) i,
      (hw₁.mem_integers_iff_forall_repr_mem p hF₁ _).mp
        (Subring.pow_mem _ (pow_mem_restrictFrob_one_integers p P hw.mem_integers) (j : ℕ)) i⟩

omit [CharP K p] in
private theorem coe_frobeniusGeneratorMat_apply [Algebra.IsGeometricallyReduced K F]
    (hF : IsFunctionField K F) (P : Place K F) {w : F} (hw : P.IsLocalFrobeniusGenerator p w)
    {w₁ : frobeniusPullback K F p 1} (hw₁ : (P.restrictFrob p 1).IsLocalFrobeniusGenerator p w₁)
    (i j : Fin p) :
    ((frobeniusGeneratorMat p hF P hw hw₁ i j :
        ((P.restrictFrob p 1).restrictFrob p 1).integers) :
        frobeniusPullback K (frobeniusPullback K F p 1) p 1) =
      (frobeniusPowerBasis p (isFunctionField_frobeniusPullback p hF 1) hw₁.notMem).repr
        ((⟨w ^ p, by simpa only [pow_one] using pow_mem_frobeniusPullback K F p 1 w⟩ :
          frobeniusPullback K F p 1) ^ (j : ℕ)) i :=
  rfl

omit [CharP K p] in
private theorem det_frobeniusGeneratorMat (hF : IsFunctionField K F)
    [Algebra.IsGeometricallyReduced K F] (P : Place K F) {w : F}
    (hw : P.IsLocalFrobeniusGenerator p w) {w₁ : frobeniusPullback K F p 1}
    (hw₁ : (P.restrictFrob p 1).IsLocalFrobeniusGenerator p w₁) :
    let F₁ := frobeniusPullback K F p 1
    let hF₁ := isFunctionField_frobeniusPullback p hF 1
    let x : F₁ := ⟨w ^ p, by simpa only [pow_one] using pow_mem_frobeniusPullback K F p 1 w⟩
    let mat := frobeniusGeneratorMat p hF P hw hw₁
    ((mat.det : frobeniusPullback K F₁ p 1) : F₁) =
        (frobeniusDerivation p hF₁ hw₁.notMem x) ^ (p * (p - 1) / 2) ∧
      mat.det ≠ 0 := by
  intro F₁ hF₁ x mat
  let P₁ := P.restrictFrob p 1
  let P₂ := P₁.restrictFrob p 1
  let bw₁ := frobeniusPowerBasis p hF₁ hw₁.notMem
  let hx_not := pow_one_notMem_frobeniusPullback_two p hF hw.notMem
  have hdet_val : ((mat.det : frobeniusPullback K F₁ p 1) : F₁) =
      (frobeniusDerivation p hF₁ hw₁.notMem x) ^ (p * (p - 1) / 2) := by
    have hmat_map : (algebraMap P₂.integers F₁).mapMatrix mat =
        (algebraMap (frobeniusPullback K F₁ p 1) F₁).mapMatrix
          (Matrix.of fun i j : Fin p ↦ bw₁.repr (x ^ (j : ℕ)) i) :=
      Matrix.ext fun i j ↦
        congrArg (algebraMap (frobeniusPullback K F₁ p 1) F₁)
          (coe_frobeniusGeneratorMat_apply p hF P hw hw₁ i j)
    have h1 : ((mat.det : frobeniusPullback K F₁ p 1) : F₁) =
        ((Matrix.of fun i j : Fin p ↦ bw₁.repr (x ^ (j : ℕ)) i).det : F₁) := by
      calc ((mat.det : frobeniusPullback K F₁ p 1) : F₁)
          = algebraMap P₂.integers F₁ mat.det := rfl
        _ = ((algebraMap P₂.integers F₁).mapMatrix mat).det :=
            RingHom.map_det (algebraMap P₂.integers F₁) mat
        _ = ((algebraMap (frobeniusPullback K F₁ p 1) F₁).mapMatrix
              (Matrix.of fun i j : Fin p ↦ bw₁.repr (x ^ (j : ℕ)) i)).det := by rw [hmat_map]
        _ = ((Matrix.of fun i j : Fin p ↦ bw₁.repr (x ^ (j : ℕ)) i).det : F₁) :=
            (RingHom.map_det (algebraMap (frobeniusPullback K F₁ p 1) F₁) _).symm
    rw [h1]
    exact det_frobeniusPowerBasis_repr_pow p hF₁ hw₁.notMem hx_not
  refine ⟨hdet_val, fun h0 ↦ ?_⟩
  have : ((mat.det : frobeniusPullback K F₁ p 1) : F₁) = 0 := by simp [h0]
  rw [hdet_val] at this
  exact pow_ne_zero _ (frobeniusDerivation_ne_zero p hF₁ hw₁.notMem hx_not) this

omit [CharP K p] in
private def filtrationZeroEquivFrob [Algebra.IsGeometricallyReduced K F]
    (hF : IsFunctionField K F) (P : Place K F) {w₁ : frobeniusPullback K F p 1}
    (hw₁ : (P.restrictFrob p 1).IsLocalFrobeniusGenerator p w₁) :
    ↥((P.restrictFrob p 1).filtration 0) ≃ₗ[K]
      (Fin p → ((P.restrictFrob p 1).restrictFrob p 1).integers) :=
  let F₁ := frobeniusPullback K F p 1
  let P₁ := P.restrictFrob p 1
  let P₂ := P₁.restrictFrob p 1
  let hF₁ := isFunctionField_frobeniusPullback p hF 1
  let bw₁ := frobeniusPowerBasis p hF₁ hw₁.notMem
  { toFun := fun u i ↦ ⟨bw₁.repr u.1 i,
      (hw₁.mem_integers_iff_forall_repr_mem p hF₁ u.1).mp (P₁.mem_filtration_zero_iff.mp u.2) i⟩
    invFun := fun f ↦ ⟨bw₁.equivFun.symm (fun i ↦ (f i).1),
      P₁.mem_filtration_zero_iff.mpr
        ((hw₁.mem_integers_iff_forall_repr_mem p hF₁ _).mpr fun i ↦ by
        change bw₁.equivFun (bw₁.equivFun.symm _) i ∈ P₂.integers
        rw [LinearEquiv.apply_symm_apply]; exact (f i).2)⟩
    left_inv := fun u ↦ Subtype.ext (bw₁.equivFun.symm_apply_apply u.1)
    right_inv := fun f ↦ funext fun i ↦ Subtype.ext (congrFun (bw₁.equivFun.apply_symm_apply _) i)
    map_add' := fun _ _ ↦ funext fun _ ↦ Subtype.ext (by simp)
    map_smul' := fun c₀ u ↦ funext fun i ↦ Subtype.ext (by
      have hsmul : bw₁.repr (c₀ • u.1) i = c₀ • bw₁.repr u.1 i :=
        congrArg (fun f ↦ f i) (((bw₁.repr).restrictScalars K).map_smul c₀ u.1)
      change bw₁.repr (c₀ • u.1) i =
        algebraMap K (frobeniusPullback K F₁ p 1) c₀ * bw₁.repr u.1 i
      rw [hsmul, Algebra.smul_def]) }

omit [CharP K p] in
private theorem map_filtrationZeroEquivFrob_Msub (hF : IsFunctionField K F)
    [Algebra.IsGeometricallyReduced K F] (P : Place K F) {w : F}
    (hw : P.IsLocalFrobeniusGenerator p w) {w₁ : frobeniusPullback K F p 1}
    (hw₁ : (P.restrictFrob p 1).IsLocalFrobeniusGenerator p w₁) :
    let P₁ := P.restrictFrob p 1
    let mat := frobeniusGeneratorMat p hF P hw hw₁
    Submodule.map (filtrationZeroEquivFrob p hF P hw₁).toLinearMap
        ((frobeniusGeneratorSubmodule p hF P hw).submoduleOf (P₁.filtration 0)) =
      (LinearMap.range mat.mulVecLin).restrictScalars K := by
  intro P₁ mat
  let F₁ := frobeniusPullback K F p 1
  let P₂ := P₁.restrictFrob p 1
  have hF₁ := isFunctionField_frobeniusPullback p hF 1
  let x : F₁ := ⟨w ^ p, by simpa only [pow_one] using pow_mem_frobeniusPullback K F p 1 w⟩
  let bw₁ := frobeniusPowerBasis p hF₁ hw₁.notMem
  let bx := frobeniusPowerBasis p hF₁ (pow_one_notMem_frobeniusPullback_two p hF hw.notMem)
  let eP₁ := filtrationZeroEquivFrob p hF P hw₁
  change Submodule.map eP₁.toLinearMap
      ((frobeniusGeneratorSubmodule p hF P hw).submoduleOf (P₁.filtration 0)) =
    (LinearMap.range mat.mulVecLin).restrictScalars K
  ext f
  simp only [Submodule.mem_map, Submodule.submoduleOf, Submodule.mem_comap,
    Submodule.restrictScalars_mem, LinearMap.mem_range]
  constructor
  · rintro ⟨⟨u, hu₀⟩, huM, hfeq⟩
    change u ∈ (Submodule.pi Set.univ fun _ : Fin p ↦ P₂.filtration 0).comap
      ((bx.equivFun).restrictScalars K).toLinearMap at huM
    rw [Submodule.mem_comap, Submodule.mem_pi] at huM
    have huM' (j : Fin p) : bx.repr u j ∈ P₂.filtration 0 := huM j (Set.mem_univ j)
    refine ⟨fun j ↦ ⟨bx.repr u j, P₂.mem_filtration_zero_iff.mp (huM' j)⟩,
      funext fun i ↦ Subtype.ext ?_⟩
    have heP₁_i : ((eP₁.toLinearMap ⟨u, hu₀⟩ i : P₂.integers) : frobeniusPullback K F₁ p 1) =
        bw₁.repr u i := rfl
    have hmat_ij (j : Fin p) :
        ((mat i j : P₂.integers) : frobeniusPullback K F₁ p 1) = bw₁.repr (x ^ (j : ℕ)) i :=
      coe_frobeniusGeneratorMat_apply p hF P hw hw₁ i j
    rw [← hfeq, heP₁_i]
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
      AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul]
    have hu_sum : u = ∑ j : Fin p, bx.repr u j • x ^ (j : ℕ) := by
      conv_lhs => rw [← bx.sum_repr u]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [frobeniusPowerBasis_apply]
    conv_rhs => rw [hu_sum]
    rw [map_sum, Finsupp.finsetSum_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [hmat_ij j, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
  · rintro ⟨a, hfeq⟩
    let u : F₁ := bx.equivFun.symm fun j ↦ (a j : frobeniusPullback K F₁ p 1)
    have huM : u ∈ frobeniusGeneratorSubmodule p hF P hw := by
      change u ∈ (Submodule.pi Set.univ fun _ : Fin p ↦ P₂.filtration 0).comap
        ((bx.equivFun).restrictScalars K).toLinearMap
      rw [Submodule.mem_comap, Submodule.mem_pi]
      intro j _
      change bx.equivFun (bx.equivFun.symm _) j ∈ P₂.filtration 0
      rw [LinearEquiv.apply_symm_apply]
      exact P₂.mem_filtration_zero_iff.mpr (a j).2
    have hu0 : u ∈ P₁.filtration 0 :=
      frobeniusGeneratorSubmodule_le_filtration_zero p hF P hw huM
    refine ⟨⟨u, hu0⟩, huM, funext fun i ↦ Subtype.ext ?_⟩
    have hu_sum : u = ∑ j : Fin p, (a j : frobeniusPullback K F₁ p 1) • x ^ (j : ℕ) := by
      dsimp only [u]
      rw [Basis.equivFun_symm_apply]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [frobeniusPowerBasis_apply]
    have heP₁_i : ((eP₁.toLinearMap ⟨u, hu0⟩ i : P₂.integers) : frobeniusPullback K F₁ p 1) =
        bw₁.repr u i := rfl
    have hmat_ij (j : Fin p) :
        ((mat i j : P₂.integers) : frobeniusPullback K F₁ p 1) = bw₁.repr (x ^ (j : ℕ)) i :=
      coe_frobeniusGeneratorMat_apply p hF P hw hw₁ i j
    rw [← hfeq, heP₁_i]
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
      AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul]
    conv_lhs => rw [hu_sum]
    rw [map_sum, Finsupp.finsetSum_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [hmat_ij j, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]

omit [CharP K p] in
private theorem finrank_filtration_zero_quotient_Msub (hF : IsFunctionField K F)
    [Algebra.IsGeometricallyReduced K F] (P : Place K F) {w : F}
    (hw : P.IsLocalFrobeniusGenerator p w) {w₁ : frobeniusPullback K F p 1}
    (hw₁ : (P.restrictFrob p 1).IsLocalFrobeniusGenerator p w₁) :
    let F₁ := frobeniusPullback K F p 1
    let P₁ := P.restrictFrob p 1
    let P₂ := P₁.restrictFrob p 1
    let mat := frobeniusGeneratorMat p hF P hw hw₁
    mat.det ≠ 0 ∧
      Module.finrank K
        (↥(P₁.filtration 0) ⧸
          (frobeniusGeneratorSubmodule p hF P hw).submoduleOf (P₁.filtration 0)) =
        P₂.degree * (P₂.ord (mat.det : frobeniusPullback K F₁ p 1)).toNat := by
  intro F₁ P₁ P₂ mat
  obtain ⟨_, hdet_ne⟩ := det_frobeniusGeneratorMat p hF P hw hw₁
  refine ⟨hdet_ne, ?_⟩
  have hmap_M := map_filtrationZeroEquivFrob_Msub p hF P hw hw₁
  exact (Submodule.Quotient.equiv _ _ (filtrationZeroEquivFrob p hF P hw₁) hmap_M).finrank_eq.trans
    (finrank_quotient_range_mulVecLin (isFunctionField_frobeniusPullback p
      (isFunctionField_frobeniusPullback p hF 1) 1) P₂ mat hdet_ne)

/-- **Master local recurrence for `Δ(P)`** (`[St88, Cor. 2.4]`): if `w` is a local Frobenius
generator at `P` and `w₁` is a local Frobenius generator at `P_1 = P|_{F_1}`, then
`0 ≤ ord_{P_1}(D_{w_1}(w^p))` and
`2 * Δ(P) = 2 * p * Δ(P_1) + (p - 1) * deg(P_1) * ord_{P_1}(D_{w_1}(w^p))`. -/
theorem two_mul_frobSingularityDegree_eq_and_ord_nonneg (hF : IsFunctionField K F)
    (hex : IsIntegrallyClosedIn K F) [Algebra.IsGeometricallyReduced K F]
    {P : Place K F} {w : F} (hw : P.IsLocalFrobeniusGenerator p w)
    {w₁ : frobeniusPullback K F p 1} (hw₁ : (P.restrictFrob p 1).IsLocalFrobeniusGenerator p w₁) :
    let x : frobeniusPullback K F p 1 :=
      ⟨w ^ p, by simpa only [pow_one] using pow_mem_frobeniusPullback K F p 1 w⟩
    let c := frobeniusDerivation p (isFunctionField_frobeniusPullback p hF 1) hw₁.notMem x
    0 ≤ (P.restrictFrob p 1).ord c ∧
      2 * (P.frobSingularityDegree p : ℤ) =
        2 * (p : ℤ) * ((P.restrictFrob p 1).frobSingularityDegree p : ℤ) +
          ((p : ℤ) - 1) * ((P.restrictFrob p 1).degree : ℤ) * (P.restrictFrob p 1).ord c := by
  intro x c
  let F₁ := frobeniusPullback K F p 1
  let P₁ := P.restrictFrob p 1
  let F₂ := frobeniusPullback K F₁ p 1
  let P₂ := P₁.restrictFrob p 1
  have hF₁ := isFunctionField_frobeniusPullback p hF 1
  have hF₂ := isFunctionField_frobeniusPullback p hF₁ 1
  let mat := frobeniusGeneratorMat p hF P hw hw₁
  obtain ⟨_, hdecomp⟩ := (frobSingularityDegree_eq_finrank_add_mul p hF hex P hw).2
  obtain ⟨_, htop_dim⟩ := finrank_filtration_zero_quotient_Msub p hF P hw hw₁
  obtain ⟨hdet_val, _⟩ := det_frobeniusGeneratorMat p hF P hw hw₁
  have hord_det := ord_algebraMap_restrict K F₂ P₁ (mat.det : F₂)
  change P₁.ord ((mat.det : F₂) : F₁) = (ramificationIdx F₂ P₁ : ℤ) * P₂.ord (mat.det : F₂)
    at hord_det
  rw [hdet_val, P₁.ord_pow] at hord_det
  have hdet_nn : 0 ≤ P₂.ord (mat.det : F₂) := P₂.mem_integers_iff_ord_nonneg.mp mat.det.2
  have _ : FiniteDimensional F₂ F₁ := finiteDimensional_frobeniusPullback p hF₁ 1
  have he_pos : (0 : ℤ) < (ramificationIdx F₂ P₁ : ℤ) := by
    exact_mod_cast ramificationIdx_pos F₂ P₁
  have hk_pos : 0 < p * (p - 1) / 2 := by
    have hp2 := (Fact.out : p.Prime).two_le
    obtain ⟨m, hm⟩ := even_iff_two_dvd.mp (Nat.even_mul_pred_self p)
    have hm_pos : 0 < m := by
      have : 0 < p * (p - 1) := Nat.mul_pos (by omega) (by omega)
      omega
    rw [hm, Nat.mul_div_cancel_left _ (by omega)]
    exact hm_pos
  have hc_nn : 0 ≤ P₁.ord c := by
    have hk_z : (0 : ℤ) < ((p * (p - 1) / 2 : ℕ) : ℤ) := by exact_mod_cast hk_pos
    nlinarith
  have h2k : 2 * (p * (p - 1) / 2) = p * (p - 1) :=
    Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_pred_self p))
  have hfund := ramificationIdx_mul_relativeDegree_eq_finrank_of_isPurelyInseparable K F₂ hF₂ P₁
  rw [finrank_frobeniusPullback_one p hF₁] at hfund
  have hdeg_rel : P₁.degree = P₂.degree * relativeDegree K F₂ P₁ :=
    degree_eq_degree_restrict_mul_relativeDegree K F₂ P₁
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have hkey : 2 * (P₂.degree : ℤ) * P₂.ord (mat.det : F₂) =
      ((p : ℤ) - 1) * (P₁.degree : ℤ) * P₁.ord c := by
    apply mul_left_cancel₀ (ne_of_gt he_pos)
    have h2k_z : (2 : ℤ) * ((p * (p - 1) / 2 : ℕ) : ℤ) = (p : ℤ) * ((p : ℤ) - 1) := by
      have hcast : ((2 * (p * (p - 1) / 2) : ℕ) : ℤ) = ((p * (p - 1) : ℕ) : ℤ) :=
        congrArg Nat.cast h2k
      rwa [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_sub hp1] at hcast
    have hfund_z : (ramificationIdx F₂ P₁ : ℤ) * (relativeDegree K F₂ P₁ : ℤ) = (p : ℤ) := by
      exact_mod_cast hfund
    have hdeg_z : (P₁.degree : ℤ) = (P₂.degree : ℤ) * (relativeDegree K F₂ P₁ : ℤ) := by
      exact_mod_cast hdeg_rel
    calc (ramificationIdx F₂ P₁ : ℤ) * (2 * (P₂.degree : ℤ) * P₂.ord (mat.det : F₂))
        = 2 * (P₂.degree : ℤ) * ((ramificationIdx F₂ P₁ : ℤ) * P₂.ord (mat.det : F₂)) := by ring
      _ = 2 * (P₂.degree : ℤ) * (((p * (p - 1) / 2 : ℕ) : ℤ) * P₁.ord c) := by rw [← hord_det]
      _ = (P₂.degree : ℤ) * ((2 : ℤ) * ((p * (p - 1) / 2 : ℕ) : ℤ)) * P₁.ord c := by ring
      _ = (P₂.degree : ℤ) * ((p : ℤ) * ((p : ℤ) - 1)) * P₁.ord c := by rw [h2k_z]
      _ = (P₂.degree : ℤ) * (((ramificationIdx F₂ P₁ : ℤ) * (relativeDegree K F₂ P₁ : ℤ)) *
            ((p : ℤ) - 1)) * P₁.ord c := by rw [← hfund_z]
      _ = (ramificationIdx F₂ P₁ : ℤ) *
            (((p : ℤ) - 1) * ((P₂.degree : ℤ) * (relativeDegree K F₂ P₁ : ℤ)) * P₁.ord c) := by
          ring
      _ = (ramificationIdx F₂ P₁ : ℤ) * (((p : ℤ) - 1) * (P₁.degree : ℤ) * P₁.ord c) := by
          rw [← hdeg_z]
  refine ⟨hc_nn, ?_⟩
  have hdecomp_z : (P.frobSingularityDegree p : ℤ) =
      (P₂.degree : ℤ) * P₂.ord (mat.det : F₂) + (p : ℤ) * (P₁.frobSingularityDegree p : ℤ) := by
    have hz : ((P.frobSingularityDegree p : ℕ) : ℤ) =
        ((P₂.degree * (P₂.ord (mat.det : F₂)).toNat + p * P₁.frobSingularityDegree p : ℕ) : ℤ) :=
      congrArg Nat.cast (hdecomp.trans (congrArg (· + _) htop_dim))
    rwa [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Int.toNat_of_nonneg hdet_nn] at hz
  linarith

/-- Nonnegativity of `ord_{P_1}(D_{w_1}(w^p))` for local Frobenius generators `w, w₁`. -/
theorem ord_frobeniusDerivation_pow_nonneg (hF : IsFunctionField K F)
    (hex : IsIntegrallyClosedIn K F) [Algebra.IsGeometricallyReduced K F]
    {P : Place K F} {w : F} (hw : P.IsLocalFrobeniusGenerator p w)
    {w₁ : frobeniusPullback K F p 1} (hw₁ : (P.restrictFrob p 1).IsLocalFrobeniusGenerator p w₁) :
    0 ≤ (P.restrictFrob p 1).ord
      (frobeniusDerivation p (isFunctionField_frobeniusPullback p hF 1) hw₁.notMem
        ⟨w ^ p, by simpa only [pow_one] using pow_mem_frobeniusPullback K F p 1 w⟩) :=
  (two_mul_frobSingularityDegree_eq_and_ord_nonneg p hF hex hw hw₁).1

/-- **Master local recurrence for `Δ(P)`** (`[St88, Cor. 2.4]`). -/
theorem two_mul_frobSingularityDegree_eq (hF : IsFunctionField K F)
    (hex : IsIntegrallyClosedIn K F) [Algebra.IsGeometricallyReduced K F]
    {P : Place K F} {w : F} (hw : P.IsLocalFrobeniusGenerator p w)
    {w₁ : frobeniusPullback K F p 1} (hw₁ : (P.restrictFrob p 1).IsLocalFrobeniusGenerator p w₁) :
    2 * (P.frobSingularityDegree p : ℤ) =
      2 * (p : ℤ) * ((P.restrictFrob p 1).frobSingularityDegree p : ℤ) +
        ((p : ℤ) - 1) * ((P.restrictFrob p 1).degree : ℤ) *
          (P.restrictFrob p 1).ord
            (frobeniusDerivation p (isFunctionField_frobeniusPullback p hF 1) hw₁.notMem
              ⟨w ^ p, by simpa only [pow_one] using pow_mem_frobeniusPullback K F p 1 w⟩) :=
  (two_mul_frobSingularityDegree_eq_and_ord_nonneg p hF hex hw hw₁).2

/-- **Stöhr's rapid-decrease inequality** (`[St88, Cor. 2.4]`): for every place `P` of a regular
function field `F / K` in prime characteristic `p`, `p * Δ(P_1) ≤ Δ(P)`. -/
theorem mul_frobSingularityDegree_restrictFrob_one_le (hF : IsFunctionField K F)
    (hex : IsIntegrallyClosedIn K F) [Algebra.IsGeometricallyReduced K F] (P : Place K F) :
    p * (P.restrictFrob p 1).frobSingularityDegree p ≤ P.frobSingularityDegree p := by
  obtain ⟨w, hw⟩ := exists_isLocalFrobeniusGenerator p hF P
  obtain ⟨w₁, hw₁⟩ := exists_isLocalFrobeniusGenerator p (isFunctionField_frobeniusPullback p hF 1)
    (P.restrictFrob p 1)
  obtain ⟨hc_nn, hrec⟩ := two_mul_frobSingularityDegree_eq_and_ord_nonneg p hF hex hw hw₁
  have hp1 : (1 : ℤ) ≤ (p : ℤ) := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hdeg_nn : (0 : ℤ) ≤ ((P.restrictFrob p 1).degree : ℤ) := Nat.cast_nonneg _
  have hterm : 0 ≤ ((p : ℤ) - 1) * ((P.restrictFrob p 1).degree : ℤ) *
      (P.restrictFrob p 1).ord
        (frobeniusDerivation p (isFunctionField_frobeniusPullback p hF 1) hw₁.notMem
          ⟨w ^ p, by simpa only [pow_one] using pow_mem_frobeniusPullback K F p 1 w⟩) :=
    mul_nonneg (mul_nonneg (by omega) hdeg_nn) hc_nn
  have h2 : (2 : ℤ) * ((p : ℤ) * ((P.restrictFrob p 1).frobSingularityDegree p : ℤ)) ≤
      2 * (P.frobSingularityDegree p : ℤ) := by linarith
  exact_mod_cast Int.le_of_mul_le_mul_left h2 (by omega : (0 : ℤ) < 2)

/-- If `Δ(P) < p ^ n`, then `Δ(P_n) = 0`. -/
theorem frobSingularityDegree_restrictFrob_eq_zero_of_lt (hF : IsFunctionField K F)
    (hex : IsIntegrallyClosedIn K F) [Algebra.IsGeometricallyReduced K F] {P : Place K F} {n : ℕ}
    (h : P.frobSingularityDegree p < p ^ n) :
    (P.restrictFrob p n).frobSingularityDegree p = 0 := by
  have hle : p ^ n * (P.restrictFrob p n).frobSingularityDegree p ≤ P.frobSingularityDegree p := by
    clear h
    induction n with
    | zero =>
      let e0 : frobeniusPullback K F p 0 ≃ₐ[K] F :=
        { toFun := Subtype.val
          invFun := fun z ↦ ⟨z, by rw [frobeniusPullback_zero]; trivial⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
          map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }
      have hmap0 : (P.restrictFrob p 0).map e0 = P := integers_injective <| by
        ext z; rw [mem_integers_map_iff, restrictFrob_def, mem_integers_restrict_iff]; rfl
      rw [pow_zero, one_mul,
        ← frobSingularityDegree_map p (isFunctionField_frobeniusPullback p hF 0)
          e0 (P.restrictFrob p 0), hmap0]
    | succ n ih =>
      have hstep := mul_frobSingularityDegree_restrictFrob_one_le p
        (isFunctionField_frobeniusPullback p hF n)
        (isIntegrallyClosedIn_frobeniusPullback p hex n) (P.restrictFrob p n)
      rw [frobSingularityDegree_restrictFrob_restrictFrob p hF P n 1] at hstep
      calc p ^ (n + 1) * (P.restrictFrob p (n + 1)).frobSingularityDegree p
          = p ^ n * (p * (P.restrictFrob p (n + 1)).frobSingularityDegree p) := by ring
        _ ≤ p ^ n * (P.restrictFrob p n).frobSingularityDegree p := Nat.mul_le_mul_left _ hstep
        _ ≤ P.frobSingularityDegree p := ih
  rcases eq_or_ne ((P.restrictFrob p n).frobSingularityDegree p) 0 with h0 | hne
  · exact h0
  · exfalso
    have hge : p ^ n * 1 ≤ p ^ n * (P.restrictFrob p n).frobSingularityDegree p :=
      Nat.mul_le_mul_left _ (Nat.pos_of_ne_zero hne)
    omega

/-- **Stöhr's divisibility relation** (`[St88, Prop. 3.5]`): `(p - 1) * deg(P_1)` divides
`2 * Δ(P)` for every place `P` of a regular function field `F / K` in prime characteristic `p`. -/
theorem mul_degree_restrictFrob_one_dvd_two_mul_frobSingularityDegree
    [Algebra.IsGeometricallyReduced K F] (hF : IsFunctionField K F)
    (hex : IsIntegrallyClosedIn K F) (P : Place K F) :
    ((p - 1) * (P.restrictFrob p 1).degree) ∣ 2 * P.frobSingularityDegree p := by
  suffices hmain : ∀ (D : ℕ) {F' : Type _} [Field F'] [Algebra K F'] [CharP F' p]
      [Algebra.IsGeometricallyReduced K F'],
      IsFunctionField K F' → IsIntegrallyClosedIn K F' →
      ∀ P' : Place K F', P'.frobSingularityDegree p ≤ D →
      ((p - 1) * (P'.restrictFrob p 1).degree) ∣ 2 * P'.frobSingularityDegree p from
    hmain (P.frobSingularityDegree p) hF hex P le_rfl
  intro D
  induction D using Nat.strong_induction_on with
  | ind D ih =>
    intro F' _ _ _ _ hF' hex' P' hPD
    let F₁ := frobeniusPullback K F' p 1
    let P₁ := P'.restrictFrob p 1
    let F₂ := frobeniusPullback K F₁ p 1
    let P₂ := P₁.restrictFrob p 1
    have hF₁ := isFunctionField_frobeniusPullback p hF' 1
    have hF₂ := isFunctionField_frobeniusPullback p hF₁ 1
    have hex₁ := isIntegrallyClosedIn_frobeniusPullback p hex' 1
    obtain ⟨w, hw⟩ := exists_isLocalFrobeniusGenerator p hF' P'
    obtain ⟨w₁, hw₁⟩ := exists_isLocalFrobeniusGenerator p hF₁ P₁
    obtain ⟨hc_nn, hrec⟩ := two_mul_frobSingularityDegree_eq_and_ord_nonneg p hF' hex' hw hw₁
    have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
    have hrec_nat : 2 * P'.frobSingularityDegree p =
        2 * p * P₁.frobSingularityDegree p +
          (p - 1) * P₁.degree *
            (P₁.ord (frobeniusDerivation p hF₁ hw₁.notMem
              ⟨w ^ p, by
                simpa only [pow_one] using pow_mem_frobeniusPullback K F' p 1 w⟩)).toNat := by
      zify [hp1]
      rwa [Int.toNat_of_nonneg hc_nn]
    rw [hrec_nat]
    refine Nat.dvd_add ?_ (dvd_mul_right ((p - 1) * P₁.degree) _)
    rcases eq_or_ne (P₁.frobSingularityDegree p) 0 with h0 | hpos
    · rw [h0, mul_zero]; exact dvd_zero _
    · have hle := mul_frobSingularityDegree_restrictFrob_one_le p hF' hex' P'
      have hp2 := (Fact.out : p.Prime).two_le
      have hlt : P₁.frobSingularityDegree p < D := by
        have hp1_pos : 0 < P₁.frobSingularityDegree p := Nat.pos_of_ne_zero hpos
        nlinarith
      have hdvd₁ := ih (P₁.frobSingularityDegree p) hlt hF₁ hex₁ P₁ le_rfl
      have _ : FiniteDimensional F₂ F₁ := finiteDimensional_frobeniusPullback p hF₁ 1
      have hfund := ramificationIdx_mul_relativeDegree_eq_finrank_of_isPurelyInseparable K F₂ hF₂ P₁
      rw [finrank_frobeniusPullback_one p hF₁] at hfund
      have hdeg : P₁.degree = P₂.degree * relativeDegree K F₂ P₁ :=
        degree_eq_degree_restrict_mul_relativeDegree K F₂ P₁
      obtain ⟨k, hk⟩ := hdvd₁
      refine ⟨ramificationIdx F₂ P₁ * k, ?_⟩
      calc 2 * p * P₁.frobSingularityDegree p
          = p * (2 * P₁.frobSingularityDegree p) := by ring
        _ = p * ((p - 1) * P₂.degree * k) := by rw [hk]
        _ = (ramificationIdx F₂ P₁ * relativeDegree K F₂ P₁) * ((p - 1) * P₂.degree * k) := by
            rw [hfund]
        _ = (p - 1) * (P₂.degree * relativeDegree K F₂ P₁) * (ramificationIdx F₂ P₁ * k) := by ring
        _ = (p - 1) * P₁.degree * (ramificationIdx F₂ P₁ * k) := by rw [← hdeg]

end Recurrence

end TauCeti.Place

