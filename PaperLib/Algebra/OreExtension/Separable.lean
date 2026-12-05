module

public import PaperLib.Algebra.OreExtension.TwoSidedQuotient
public import PaperLib.RingTheory.Etale.SeparableExtension
public import PaperLib.RingTheory.TwoSidedIdeal.Prime
public import Mathlib.Algebra.Ring.Aut

import Mathlib.Order.Interval.Finset.Nat

/-!
# Separability and Automorphism-Type Structure of Two-Sided Monic Ore Quotients

Over an arbitrary unital ring `B` and ring automorphism `ρ : B ≃+* B`, this module develops:

1. **Miyashita's separability theorem** (`isSeparable_twoSidedQuotient_iff`) for any right
   `ρ`-derivation `D` and two-sided monic `f : RightOreExtension ρ D`.
2. **Automorphism-type criterion and semiprime theorem** (`D = 0`): Ikehata's right-coefficient
   characterization (`isTwoSidedMonic_iff_zero_derivation`) and semiprime fixed-center theorem
   (`mem_center_fixed_of_isSemiprimeRing`).
3. **Induced automorphism `tildeRho`, twisted centralizers `twistedCentralizer`, fixed centralizer
   `fixedCentralizerSubring`, and trace-Horner map `autoTrace`** (`autoTrace_eq_sum_horner`).
4. **Automorphism-type derivation classification**: `bDerivation_ext_of_gen`,
   `bDerivation_gen_mem_twistedCentralizer`, `autoTrace_bDerivation_gen`, and
   `exists_bDerivation_gen_eq_of_autoTrace_eq_zero`.

## Main declarations

- `TauCeti.OreExtension.isSeparable_twoSidedQuotient_iff`
- `TauCeti.OreExtension.isTwoSidedMonic_iff_zero_derivation`,
  `TauCeti.OreExtension.mem_center_fixed_of_isSemiprimeRing`
- `TauCeti.OreExtension.tildeRho`, `TauCeti.OreExtension.twistedCentralizer`,
  `TauCeti.OreExtension.fixedCentralizerSubring`, `TauCeti.OreExtension.autoTrace`,
  `TauCeti.OreExtension.autoTrace_eq_sum_horner`,
  `TauCeti.OreExtension.autoTrace_mem_fixedCentralizerSubring`
- `TauCeti.OreExtension.bDerivation_ext_of_gen`,
  `TauCeti.OreExtension.bDerivation_gen_mem_twistedCentralizer`,
  `TauCeti.OreExtension.autoTrace_bDerivation_gen`,
  `TauCeti.OreExtension.exists_bDerivation_gen_eq_of_autoTrace_eq_zero`
-/

@[expose] public section

noncomputable section

open MulOpposite

namespace TauCeti.OreExtension

/-! ### 1. Miyashita's separability theorem for two-sided monic Ore quotients -/

section Miyashita

variable {B : Type*} [Ring B]

private theorem extTensor_tmul_finsetSum_left {A : Type*} [Ring A] (ι : B →+* A) {α : Type*}
    (s : Finset α) (u : α → A) (v : A) :
    PaperLib.RingExtension.ExtTensor.tmul ι (∑ i ∈ s, u i) v =
      ∑ i ∈ s, PaperLib.RingExtension.ExtTensor.tmul ι (u i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, PaperLib.RingExtension.ExtTensor.add_tmul, ih]

private theorem extTensor_tmul_finsetSum_right {A : Type*} [Ring A] (ι : B →+* A) {α : Type*}
    (s : Finset α) (u : A) (v : α → A) :
    PaperLib.RingExtension.ExtTensor.tmul ι u (∑ i ∈ s, v i) =
      ∑ i ∈ s, PaperLib.RingExtension.ExtTensor.tmul ι u (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, PaperLib.RingExtension.ExtTensor.tmul_add, ih]

variable [Algebra ℤ B] {ρ : B ≃+* B} {D : RightSigmaDerivation ρ}

/-- A two-sided quotient by a monic polynomial of degree `0` is subsingleton. -/
theorem subsingleton_twoSidedQuotient_of_natDegree_eq_zero {f : RightOreExtension ρ D}
    (hf : f.Monic) (h0 : f.natDegree = 0) : Subsingleton (TwoSidedQuotient f) := by
  have hf1 : f = 1 := by
    have hsum := eq_sum_X_pow_mul_C_rightCoeff f
    rwa [h0, Finset.sum_range_one, pow_zero, one_mul, ← h0, hf.rightCoeff_natDegree, C_one] at hsum
  exact subsingleton_of_zero_eq_one (by rw [← map_one (quotMk f), ← hf1, quotMk_self])

private def hornerCoord {f : RightOreExtension ρ D} (hf : IsTwoSidedMonic f)
    (hm : 0 < f.natDegree) (j : Fin f.natDegree) :
    PaperLib.RingExtension.ExtTensor (baseHom f) →ₗ[ℤ] TwoSidedQuotient f :=
  PaperLib.RingExtension.ExtTensor.lift (baseHom f)
    { toFun := fun u ↦
        { toFun := fun v ↦ baseHom f (topRightCoeff hf hm (gen f ^ (j : ℕ) * u)) * v
          map_zero' := mul_zero _, map_add' := fun _ _ ↦ mul_add _ _ _ }
      map_zero' := by
        ext v; dsimp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddMonoidHom.zero_apply]
        rw [mul_zero, map_zero, map_zero, zero_mul]
      map_add' := fun _ _ ↦ by
        ext v; dsimp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddMonoidHom.add_apply]
        rw [mul_add, map_add, map_add, add_mul] }
    fun u v c ↦ by
      change baseHom f (topRightCoeff hf hm (gen f ^ (j : ℕ) * (u * baseHom f c))) * v =
        baseHom f (topRightCoeff hf hm (gen f ^ (j : ℕ) * u)) * (baseHom f c * v)
      rw [← mul_assoc (gen f ^ (j : ℕ)), topRightCoeff_mul_baseHom, map_mul, mul_assoc]

private theorem hornerCoord_tmul {f : RightOreExtension ρ D} (hf : IsTwoSidedMonic f)
    (hm : 0 < f.natDegree) (j : Fin f.natDegree) (u v : TwoSidedQuotient f) :
    hornerCoord hf hm j (PaperLib.RingExtension.ExtTensor.tmul (baseHom f) u v) =
      baseHom f (topRightCoeff hf hm (gen f ^ (j : ℕ) * u)) * v :=
  PaperLib.RingExtension.ExtTensor.lift_tmul (baseHom f) _ _ u v

private theorem hornerCoord_op_smul {f : RightOreExtension ρ D} (hf : IsTwoSidedMonic f)
    (hm : 0 < f.natDegree) (j : Fin f.natDegree) (a : TwoSidedQuotient f)
    (z : PaperLib.RingExtension.ExtTensor (baseHom f)) :
    hornerCoord hf hm j (op a • z) = hornerCoord hf hm j z * a := by
  induction z using PaperLib.RingExtension.ExtTensor.induction_on with
  | tmul u v =>
    rw [PaperLib.RingExtension.ExtTensor.op_smul_tmul, hornerCoord_tmul, hornerCoord_tmul,
      mul_assoc]
  | add x y hx hy => rw [smul_add, map_add, map_add, add_mul, hx, hy]

private theorem extTensor_eq_sum_hornerElem_tmul_hornerCoord {f : RightOreExtension ρ D}
    (hf : IsTwoSidedMonic f) (hm : 0 < f.natDegree)
    (z : PaperLib.RingExtension.ExtTensor (baseHom f)) :
    z = ∑ j : Fin f.natDegree,
      PaperLib.RingExtension.ExtTensor.tmul (baseHom f)
        (hornerElem f (j : ℕ)) (hornerCoord hf hm j z) := by
  induction z using PaperLib.RingExtension.ExtTensor.induction_on with
  | tmul u v =>
    conv_lhs => rw [eq_sum_hornerElem_mul_topRightCoeff hf hm u]
    rw [extTensor_tmul_finsetSum_left]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [hornerCoord_tmul, PaperLib.RingExtension.ExtTensor.tmul_mul_base]
  | add x y hx hy =>
    conv_lhs => rw [hx, hy]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_add, PaperLib.RingExtension.ExtTensor.tmul_add]

private theorem hornerCoord_zero_smul {f : RightOreExtension ρ D} (hf : IsTwoSidedMonic f)
    (hm : 0 < f.natDegree) (a : TwoSidedQuotient f)
    (z : PaperLib.RingExtension.ExtTensor (baseHom f)) :
    hornerCoord hf hm ⟨0, hm⟩ (a • z) =
      ∑ k : Fin f.natDegree,
        baseHom f (topRightCoeff hf hm (a * hornerElem f (k : ℕ))) * hornerCoord hf hm k z := by
  conv_lhs => rw [extTensor_eq_sum_hornerElem_tmul_hornerCoord hf hm z]
  rw [Finset.smul_sum, map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [PaperLib.RingExtension.ExtTensor.smul_tmul, hornerCoord_tmul, pow_zero, one_mul]

/-- **Miyashita's separability theorem**: for any right `ρ`-derivation `D` and two-sided monic
polynomial `f : RightOreExtension ρ D`, the ring extension `baseHom f : B →+* TwoSidedQuotient f`
is separable if and only if there exists `h : TwoSidedQuotient f` satisfying
`baseHom f (ρ^[f.natDegree - 1] α) * h = h * baseHom f α` for all `α : B` and
`∑ j ∈ Finset.range f.natDegree, hornerElem f j * h * gen f ^ j = 1`. -/
theorem isSeparable_twoSidedQuotient_iff {f : RightOreExtension ρ D} (hf : IsTwoSidedMonic f) :
    PaperLib.RingExtension.IsSeparable (baseHom f) ↔
      ∃ h : TwoSidedQuotient f,
        (∀ α : B, baseHom f ((ρ : B → B)^[f.natDegree - 1] α) * h = h * baseHom f α) ∧
        ∑ j ∈ Finset.range f.natDegree, hornerElem f j * h * gen f ^ j = 1 := by
  rw [PaperLib.RingExtension.isSeparable_iff]
  by_cases hm : f.natDegree = 0
  · have : Subsingleton (TwoSidedQuotient f) :=
      subsingleton_twoSidedQuotient_of_natDegree_eq_zero hf.monic hm
    exact ⟨fun _ ↦ ⟨0, fun _ ↦ Subsingleton.elim _ _, Subsingleton.elim _ _⟩, fun _ ↦
      ⟨0, (PaperLib.RingExtension.isSeparabilityElement_iff _ _).mpr
        ⟨(map_zero _).trans (Subsingleton.elim _ _), fun _ ↦ by simp⟩⟩⟩
  · have hpos : 0 < f.natDegree := Nat.pos_of_ne_zero hm
    constructor
    · rintro ⟨e, he⟩
      obtain ⟨hmul, hcomm⟩ := (PaperLib.RingExtension.isSeparabilityElement_iff _ _).mp he
      let h : TwoSidedQuotient f := hornerCoord hf hpos ⟨0, hpos⟩ e
      have hcoord : ∀ i : Fin f.natDegree,
          hornerCoord hf hpos i e = h * gen f ^ (i : ℕ) := fun i ↦ by
        have h1 := congrArg (hornerCoord hf hpos ⟨0, hpos⟩) (hcomm (gen f ^ (i : ℕ)))
        rw [hornerCoord_zero_smul, hornerCoord_op_smul] at h1
        rw [← h1, Finset.sum_eq_single i
          (fun k _ hki ↦ by
            simp [topRightCoeff_gen_pow_mul_hornerElem hf hpos i.isLt k.isLt,
              show (i : ℕ) ≠ (k : ℕ) from fun heq ↦ hki (Fin.ext heq.symm)])
          (fun hi ↦ absurd (Finset.mem_univ i) hi),
          topRightCoeff_gen_pow_mul_hornerElem hf hpos i.isLt i.isLt]
        simp
      refine ⟨h, fun α ↦ ?_, ?_⟩
      · have h1 := congrArg (hornerCoord hf hpos ⟨0, hpos⟩) (hcomm (baseHom f α))
        rw [hornerCoord_zero_smul, hornerCoord_op_smul] at h1
        rw [← h1, Finset.sum_eq_single ⟨0, hpos⟩
          (fun k _ hk0 ↦ by
            have h0 : topRightCoeff hf hpos (hornerElem f (k : ℕ)) = 0 := by
              simpa [pow_zero, one_mul,
                show (0 : ℕ) ≠ (k : ℕ) from fun heq ↦ hk0 (Fin.ext heq.symm)] using
                topRightCoeff_gen_pow_mul_hornerElem hf hpos hpos k.isLt
            rw [topRightCoeff_baseHom_mul, h0, mul_zero, map_zero, zero_mul])
          (fun hmem ↦ absurd (Finset.mem_univ _) hmem), topRightCoeff_baseHom_mul]
        have h01 : topRightCoeff hf hpos (hornerElem f 0) = 1 := by
          simpa [pow_zero, one_mul] using topRightCoeff_gen_pow_mul_hornerElem hf hpos hpos hpos
        rw [h01, mul_one]
      · have he' := congrArg (PaperLib.RingExtension.extMul (baseHom f))
          (extTensor_eq_sum_hornerElem_tmul_hornerCoord hf hpos e)
        rw [hmul, map_sum] at he'
        rw [← Fin.sum_univ_eq_sum_range (fun j ↦ hornerElem f j * h * gen f ^ j), he']
        exact Finset.sum_congr rfl fun j _ ↦ by
          rw [PaperLib.RingExtension.extMul_tmul, hcoord j, mul_assoc]
    · rintro ⟨h, hh, hsum⟩
      refine ⟨∑ k : Fin f.natDegree,
          PaperLib.RingExtension.ExtTensor.tmul (baseHom f)
            (hornerElem f (k : ℕ)) (h * gen f ^ (k : ℕ)),
        (PaperLib.RingExtension.isSeparabilityElement_iff _ _).mpr ⟨?_, fun a ↦ ?_⟩⟩
      · simp only [map_sum, PaperLib.RingExtension.extMul_tmul]
        rw [← hsum, ← Fin.sum_univ_eq_sum_range (fun j ↦ hornerElem f j * h * gen f ^ j)]
        exact Finset.sum_congr rfl fun k _ ↦ (mul_assoc _ _ _).symm
      · simp only [Finset.smul_sum, PaperLib.RingExtension.ExtTensor.smul_tmul,
          PaperLib.RingExtension.ExtTensor.op_smul_tmul]
        trans ∑ k : Fin f.natDegree, ∑ j : Fin f.natDegree,
            PaperLib.RingExtension.ExtTensor.tmul (baseHom f) (hornerElem f (j : ℕ))
              (baseHom f (topRightCoeff hf hpos ((gen f ^ (j : ℕ) * a) * hornerElem f (k : ℕ))) *
                h * gen f ^ (k : ℕ))
        · refine Finset.sum_congr rfl fun k _ ↦ ?_
          conv_lhs => rw [eq_sum_hornerElem_mul_topRightCoeff hf hpos (a * hornerElem f (k : ℕ))]
          rw [extTensor_tmul_finsetSum_left]
          exact Finset.sum_congr rfl fun j _ ↦ by
            rw [PaperLib.RingExtension.ExtTensor.tmul_mul_base, mul_assoc (gen f ^ (j : ℕ)),
              mul_assoc (baseHom f _)]
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← extTensor_tmul_finsetSum_right,
            sum_baseHom_topRightCoeff_mul_hornerElem_mul_gen_pow hf hpos hh
              (gen f ^ (j : ℕ) * a), mul_assoc]

end Miyashita

/-! ### 2. Automorphism type: Ikehata's Lemma 1.3 and Corollary 1.5 -/

section AutomorphismTwoSided

variable {B : Type*} [Ring B] [Algebra ℤ B] {ρ : B ≃+* B}

omit [Algebra ℤ B] in
private theorem iterate_apply_iterate_symm' (ρ : B ≃+* B) :
    ∀ n a, (ρ : B → B)^[n] ((ρ.symm : B → B)^[n] a) = a
  | 0, _ => rfl
  | n + 1, a => by
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply', ρ.apply_symm_apply,
      iterate_apply_iterate_symm' ρ n a]

private theorem natDegree_mul_left_of_monic {D : RightSigmaDerivation ρ}
    {f q : RightOreExtension ρ D} (hf : f.Monic) (hq : q ≠ 0) :
    (f * q).natDegree = f.natDegree + q.natDegree := by
  refine le_antisymm (natDegree_mul_le f q) (le_natDegree_of_ne_zero ?_)
  rw [coeff_mul_degree_add_degree, monic_iff.mp hf, one_mul]
  intro h0
  exact hq (leadingCoeff_eq_zero.mp <|
    ((leftTwist_bijective ρ).injective.iterate f.natDegree).eq_iff.mp
      (h0.trans (iterate_map_zero (leftTwist ρ) f.natDegree).symm))

private theorem rightCoeff_sum_X_pow_mul_C (m : ℕ) (c : ℕ → B) (n : ℕ) :
    rightCoeff (∑ i ∈ Finset.range m, (X : RightOreExtension ρ 0) ^ i * C (c i)) n =
      if n < m then c n else 0 := by
  rw [rightCoeff_finsetSum]
  split_ifs with hn
  · rw [Finset.sum_eq_single n (fun i _ hin ↦ by rw [rightCoeff_X_pow_mul_C]; simp [hin])
      (fun h ↦ absurd (Finset.mem_range.mpr hn) h), rightCoeff_X_pow_mul_C]; simp
  · exact Finset.sum_eq_zero fun i hi ↦ by
      have := Finset.mem_range.mp hi
      rw [rightCoeff_X_pow_mul_C]; simp [show i ≠ n by omega]

private theorem rightCoeff_C_mul_zero (α : B) (p : RightOreExtension ρ 0) (n : ℕ) :
    rightCoeff (C α * p) n = (ρ : B → B)^[n] α * rightCoeff p n := by
  conv_lhs => rw [eq_sum_X_pow_mul_C_rightCoeff p, Finset.mul_sum]
  have h : ∑ i ∈ Finset.range (p.natDegree + 1), C α * (X ^ i * C (rightCoeff p i)) =
      ∑ i ∈ Finset.range (p.natDegree + 1), X ^ i * C ((ρ : B → B)^[i] α * rightCoeff p i) :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [← mul_assoc, RightOreExtension.C_mul_X_pow_zero, mul_assoc, ← C_mul]
  rw [h, rightCoeff_sum_X_pow_mul_C]
  split_ifs with hn
  · rfl
  · rw [rightCoeff_eq_zero_of_natDegree_lt (by omega), mul_zero]

private theorem rightCoeff_sum_X_pow_succ_mul_C (m : ℕ) (c : ℕ → B) (n : ℕ) :
    rightCoeff (∑ i ∈ Finset.range m, (X : RightOreExtension ρ 0) ^ (i + 1) * C (c i)) n =
      if n = 0 then 0 else if n - 1 < m then c (n - 1) else 0 := by
  rw [rightCoeff_finsetSum]
  cases n with
  | zero => exact Finset.sum_eq_zero fun i _ ↦ by rw [rightCoeff_X_pow_mul_C]; simp
  | succ k =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    split_ifs with hk
    · rw [Finset.sum_eq_single k (fun i _ hik ↦ by rw [rightCoeff_X_pow_mul_C]; simp [hik])
        (fun h ↦ absurd (Finset.mem_range.mpr hk) h), rightCoeff_X_pow_mul_C]; simp
    · exact Finset.sum_eq_zero fun i hi ↦ by
        have := Finset.mem_range.mp hi
        rw [rightCoeff_X_pow_mul_C]; simp [show i ≠ k by omega]

private theorem rightCoeff_X_mul_zero (p : RightOreExtension ρ 0) (n : ℕ) :
    rightCoeff (X * p) n = if n = 0 then 0 else rightCoeff p (n - 1) := by
  conv_lhs => rw [eq_sum_X_pow_mul_C_rightCoeff p, Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun i _ ↦ by rw [← mul_assoc, ← pow_succ']),
    rightCoeff_sum_X_pow_succ_mul_C]
  split_ifs with h1 h2 <;> try rfl
  exact (rightCoeff_eq_zero_of_natDegree_lt (by omega)).symm

private theorem rightCoeff_mul_X_zero (p : RightOreExtension ρ 0) (n : ℕ) :
    rightCoeff (p * X) n = if n = 0 then 0 else ρ (rightCoeff p (n - 1)) := by
  conv_lhs => rw [eq_sum_X_pow_mul_C_rightCoeff p, Finset.sum_mul]
  rw [Finset.sum_congr rfl (fun i _ ↦ by
      rw [mul_assoc, RightOreExtension.C_mul_X_zero, ← mul_assoc, ← pow_succ]),
    rightCoeff_sum_X_pow_succ_mul_C]
  split_ifs with h1 h2 <;> try rfl
  rw [rightCoeff_eq_zero_of_natDegree_lt (by omega), map_zero]

/-- **Ikehata's characterization of two-sided monic automorphism-type skew polynomials**:
a monic polynomial `f : RightOreExtension ρ 0` is two-sided monic if and only if its right
coefficients `a_j = rightCoeff f j` satisfy:
1. `α * a_j = a_j * ρ^[deg f - j] α` for all `α : B` and `j < deg f`;
2. `ρ a_j - a_j = a_{j+1} * (ρ a_{deg f - 1} - a_{deg f - 1})` for all `j + 1 < deg f`;
3. `a_0 * (ρ a_{deg f - 1} - a_{deg f - 1}) = 0`. -/
theorem isTwoSidedMonic_iff_zero_derivation {f : RightOreExtension ρ 0} (hf : f.Monic) :
    IsTwoSidedMonic f ↔
      (∀ (α : B) (j : ℕ), j < f.natDegree →
        α * rightCoeff f j = rightCoeff f j * (ρ : B → B)^[f.natDegree - j] α) ∧
      (∀ j : ℕ, j + 1 < f.natDegree →
        ρ (rightCoeff f j) - rightCoeff f j =
          rightCoeff f (j + 1) * (ρ (rightCoeff f (f.natDegree - 1)) -
            rightCoeff f (f.natDegree - 1))) ∧
      rightCoeff f 0 * (ρ (rightCoeff f (f.natDegree - 1)) -
        rightCoeff f (f.natDegree - 1)) = 0 := by
  set m := f.natDegree
  set u := ρ (rightCoeff f (m - 1)) - rightCoeff f (m - 1)
  have hrcm : rightCoeff f m = 1 := hf.rightCoeff_natDegree
  constructor
  · intro hts
    have h1 : ∀ (α : B) (j : ℕ), j < m →
        α * rightCoeff f j = rightCoeff f j * (ρ : B → B)^[m - j] α := fun α j hj ↦ by
      obtain ⟨q, hq⟩ := (hts.2 (C ((ρ.symm : B → B)^[j] α))).1
      have hq0 : q.natDegree = 0 := by
        by_contra hne
        have hle : (C ((ρ.symm : B → B)^[j] α) * f).natDegree ≤ m :=
          (natDegree_mul_le _ _).trans (by rw [natDegree_C, zero_add])
        rw [hq, natDegree_mul_left_of_monic hf (fun h ↦ hne (by rw [h, natDegree_zero]))] at hle
        omega
      have hqC : q = C (rightCoeff q 0) := by
        have hs := eq_sum_X_pow_mul_C_rightCoeff q
        rwa [hq0, Finset.sum_range_one, pow_zero, one_mul] at hs
      have hqm : rightCoeff q 0 = (ρ : B → B)^[m - j] α := by
        have hm' := congrArg (fun p ↦ rightCoeff p m) hq
        rw [hqC, rightCoeff_C_mul_zero, rightCoeff_mul_C, hrcm, mul_one, one_mul,
          show m = (m - j) + j by omega, Function.iterate_add_apply,
          iterate_apply_iterate_symm'] at hm'
        exact hm'.symm
      have hj' := congrArg (fun p ↦ rightCoeff p j) hq
      rwa [hqC, hqm, rightCoeff_C_mul_zero, rightCoeff_mul_C, iterate_apply_iterate_symm'] at hj'
    by_cases hm0 : m = 0
    · refine ⟨h1, fun _ hj ↦ by omega, ?_⟩
      have hrc0 : rightCoeff f 0 = 1 := hm0 ▸ hrcm
      simp [u, m, hm0, hrc0]
    · obtain ⟨q, hq⟩ := (hts.2 X).1
      have hq1 : q.natDegree ≤ 1 := by
        by_cases hq0 : q = 0
        · simp [hq0]
        · have hXdeg : (X : RightOreExtension ρ 0).natDegree ≤ 1 := by
            rw [X_eq_monomial]; exact natDegree_monomial_le 1 1
          have hle : (X * f).natDegree ≤ 1 + m :=
            (natDegree_mul_le X f).trans (add_le_add hXdeg le_rfl)
          rw [hq, natDegree_mul_left_of_monic hf hq0] at hle; omega
      have hqexp : q = X * C (rightCoeff q 1) + C (rightCoeff q 0) := by
        have hs := eq_sum_X_pow_mul_C_rightCoeff_of_natDegree_lt (p := q) (m := 2) (by omega)
        rwa [Finset.sum_range_succ, Finset.sum_range_one, pow_zero, one_mul, pow_one,
          add_comm] at hs
      have hc1 : rightCoeff q 1 = 1 := by
        have h := congrArg (fun p ↦ rightCoeff p (m + 1)) hq
        rw [hqexp, mul_add, ← mul_assoc, rightCoeff_X_mul_zero, rightCoeff_add, rightCoeff_mul_C,
          rightCoeff_mul_X_zero, rightCoeff_mul_C,
          rightCoeff_eq_zero_of_natDegree_lt (show m < m + 1 by omega), zero_mul, add_zero] at h
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel] at h
        rw [hrcm, map_one, one_mul] at h; exact h.symm
      have hrc (n : ℕ) : (if n = 0 then 0 else rightCoeff f (n - 1)) =
          (if n = 0 then 0 else ρ (rightCoeff f (n - 1))) +
            rightCoeff f n * rightCoeff q 0 := by
        have h := congrArg (fun p ↦ rightCoeff p n) hq
        rwa [hqexp, hc1, C_one, mul_one, mul_add, rightCoeff_X_mul_zero, rightCoeff_add,
          rightCoeff_mul_X_zero, rightCoeff_mul_C] at h
      have hc0 : rightCoeff q 0 = -u := by
        have h := hrc m
        simp only [hm0, ↓reduceIte, hrcm, one_mul] at h
        rw [eq_sub_of_add_eq' h.symm]; simp [u]
      refine ⟨h1, fun j _ ↦ ?_, ?_⟩
      · have h := hrc (j + 1)
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
          hc0, mul_neg, ← sub_eq_add_neg] at h
        exact sub_eq_of_eq_add' (eq_add_of_sub_eq h.symm)
      · have h := hrc 0
        simp only [↓reduceIte, zero_add, hc0, mul_neg] at h
        exact neg_eq_zero.mp h.symm
  · rintro ⟨h1, h2, h3⟩
    have hCf : ∀ α : B, C α * f = f * C ((ρ : B → B)^[m] α) := fun α ↦ rightCoeff_ext fun j ↦ by
      rw [rightCoeff_C_mul_zero, rightCoeff_mul_C]
      rcases lt_trichotomy j m with hjm | rfl | hmj
      · have h := h1 ((ρ : B → B)^[j] α) j hjm
        rwa [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hjm)] at h
      · rw [hrcm, mul_one, one_mul]
      · rw [rightCoeff_eq_zero_of_natDegree_lt hmj, mul_zero, zero_mul]
    have hXf : X * f = f * (X - C u) := rightCoeff_ext fun n ↦ by
      rw [mul_sub, rightCoeff_X_mul_zero, rightCoeff_sub, rightCoeff_mul_X_zero, rightCoeff_mul_C]
      cases n with
      | zero => simp [h3]
      | succ k =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        rcases lt_trichotomy (k + 1) m with hkm | hkeq | hmk
        · rw [← h2 k hkm]; abel
        · rw [hkeq, hrcm, one_mul, show k = m - 1 by omega]; simp [u]
        · rcases eq_or_lt_of_le (show m ≤ k by omega) with rfl | hmk'
          · rw [hrcm, map_one, rightCoeff_eq_zero_of_natDegree_lt hmk, zero_mul, sub_zero]
          · rw [rightCoeff_eq_zero_of_natDegree_lt hmk', rightCoeff_eq_zero_of_natDegree_lt hmk,
              map_zero, zero_mul, sub_zero]
    refine isTwoSidedMonic_of_generators hf (fun α ↦ ⟨⟨C ((ρ : B → B)^[m] α), hCf α⟩,
      ⟨C ((ρ.symm : B → B)^[m] α), by rw [hCf, iterate_apply_iterate_symm']⟩⟩)
      ⟨⟨X - C u, hXf⟩, ⟨X + C ((ρ.symm : B → B)^[m] u), ?_⟩⟩
    rw [add_mul, hXf, hCf, iterate_apply_iterate_symm', mul_sub, sub_add_cancel]

/-- **Ikehata's semiprime fixed-center theorem**: over a semiprime ring `B`, every right
coefficient of a two-sided monic automorphism-type skew polynomial `f : RightOreExtension ρ 0`
is fixed by `ρ` and commutes with every element of the fixed subring `B^ρ`. -/
theorem mem_center_fixed_of_isSemiprimeRing [IsSemiprimeRing B] {f : RightOreExtension ρ 0}
    (hf : IsTwoSidedMonic f) :
    (∀ j : ℕ, ρ (rightCoeff f j) = rightCoeff f j) ∧
      (∀ (j : ℕ) (b : B), ρ b = b → b * rightCoeff f j = rightCoeff f j * b) := by
  obtain ⟨h1, h2, _⟩ := (isTwoSidedMonic_iff_zero_derivation hf.monic).mp hf
  have hsemi := isSemiprimeRing_iff_forall_mul_mul_eq_zero.mp ‹IsSemiprimeRing B›
  have hfix : ∀ j : ℕ, ρ (rightCoeff f j) = rightCoeff f j := by
    by_cases hm0 : f.natDegree = 0
    · intro j
      rcases eq_or_ne j 0 with rfl | hj
      · rw [show rightCoeff f 0 = 1 by simpa [hm0] using hf.monic.rightCoeff_natDegree, map_one]
      · rw [rightCoeff_eq_zero_of_natDegree_lt (by omega), map_zero]
    · set a := rightCoeff f (f.natDegree - 1)
      set u := ρ a - a
      have ha : ∀ α : B, α * a = a * ρ α := fun α ↦ by
        simpa [a, show f.natDegree - (f.natDegree - 1) = 1 by omega] using
          h1 α (f.natDegree - 1) (by omega)
      have hρa : ∀ α : B, α * ρ a = ρ a * ρ α := fun α ↦ by
        simpa only [map_mul, ρ.apply_symm_apply] using congrArg ρ (ha (ρ.symm α))
      have hu : ∀ α : B, α * u = u * ρ α := fun α ↦ by simp only [u, mul_sub, sub_mul, hρa α, ha α]
      have hau : a * u = 0 := by simp only [u, mul_sub, ← ha a, sub_self]
      have huρa : u * ρ a = 0 := by rw [← hu a, hau]
      have hua : u * a = 0 := hsemi (u * a) fun x ↦ by
        have hax : a * x = ρ.symm x * a := by
          have h := ha (ρ.symm x); rw [ρ.apply_symm_apply] at h; exact h.symm
        calc (u * a) * x * (u * a) = u * (a * x) * u * a := by simp only [mul_assoc]
          _ = u * ρ.symm x * (a * u) * a := by rw [hax]; simp only [mul_assoc]
          _ = 0 := by rw [hau, mul_zero, zero_mul]
      have hu2 : u * u = 0 := by simp only [u, mul_sub, huρa, hua, sub_self]
      have hu0 : u = 0 := hsemi u fun x ↦ by
        have hux : u * x = ρ.symm x * u := by
          have h := hu (ρ.symm x); rw [ρ.apply_symm_apply] at h; exact h.symm
        rw [hux, mul_assoc, hu2, mul_zero]
      intro j
      rcases lt_trichotomy (j + 1) f.natDegree with hj1 | hj2 | hj3
      · exact sub_eq_zero.mp (by rw [h2 j hj1, hu0, mul_zero])
      · exact sub_eq_zero.mp (show j = f.natDegree - 1 by omega ▸ hu0)
      · rcases eq_or_lt_of_le (show f.natDegree ≤ j by omega) with rfl | hj4
        · rw [hf.monic.rightCoeff_natDegree, map_one]
        · rw [rightCoeff_eq_zero_of_natDegree_lt hj4, map_zero]
  refine ⟨hfix, fun j b hb ↦ ?_⟩
  rcases lt_trichotomy j f.natDegree with hj | rfl | hj
  · rw [h1 b j hj, Function.iterate_fixed hb]
  · rw [hf.monic.rightCoeff_natDegree, mul_one, one_mul]
  · rw [rightCoeff_eq_zero_of_natDegree_lt hj, mul_zero, zero_mul]

end AutomorphismTwoSided

/-! ### 3. Induced automorphism `tildeRho`, twisted centralizers, and trace-Horner map -/

section AutomorphismTrace

variable {B : Type*} [Ring B] [Algebra ℤ B] {ρ : B ≃+* B}

/-- The ring automorphism of `RightOreExtension ρ 0` acting as `ρ` on coefficients, fixing `X`. -/
def mapAuto (ρ : B ≃+* B) : RightOreExtension ρ 0 ≃+* RightOreExtension ρ 0 :=
  let mk (σ : B ≃+* B) (hσ : ∀ a, ρ (σ a) = σ (ρ a)) :
      RightOreExtension ρ 0 →+* RightOreExtension ρ 0 :=
    lift (CRingHom.comp σ.toRingHom) X fun a ↦ by
      simp only [RingHom.coe_comp, Function.comp_apply, CRingHom_eq_C, leftTwist_apply,
        RightSigmaDerivation.toLeftSigmaDerivation_apply, RightSigmaDerivation.zero_apply,
        neg_zero, map_zero, add_zero]
      change X * C (σ a) = C (σ (ρ.symm a)) * X
      have h := RightOreExtension.C_mul_X_zero (ρ := ρ) (σ (ρ.symm a))
      rw [hσ, ρ.apply_symm_apply] at h; exact h.symm
  let fwd := mk ρ fun _ ↦ rfl
  let inv := mk ρ.symm fun a ↦ (ρ.symm_apply_eq.mpr (by rw [ρ.apply_symm_apply])).symm
  { toFun := fwd, invFun := inv, map_mul' := map_mul fwd, map_add' := map_add fwd
    left_inv := fun p ↦ by
      induction p using induction_on_mul with
      | C a => simp [fwd, inv, mk, CRingHom_eq_C]
      | X => simp [fwd, inv, mk]
      | add _ _ hp hq => rw [map_add, map_add, hp, hq]
      | mul _ _ hp hq => rw [map_mul, map_mul, hp, hq]
    right_inv := fun p ↦ by
      induction p using induction_on_mul with
      | C a => simp [fwd, inv, mk, CRingHom_eq_C]
      | X => simp [fwd, inv, mk]
      | add _ _ hp hq => rw [map_add, map_add, hp, hq]
      | mul _ _ hp hq => rw [map_mul, map_mul, hp, hq] }

@[simp, grind =] theorem mapAuto_C (a : B) : mapAuto ρ (C a) = C (ρ a) := by
  simp [mapAuto, CRingHom_eq_C]

@[simp, grind =] theorem mapAuto_X : mapAuto ρ X = X := by simp [mapAuto]

@[simp, grind =] theorem mapAuto_symm_C (a : B) : (mapAuto ρ).symm (C a) = C (ρ.symm a) := by
  simp [mapAuto, CRingHom_eq_C]

@[simp, grind =] theorem mapAuto_symm_X : (mapAuto ρ).symm X = X := by simp [mapAuto]

/-- `mapAuto ρ` applies `ρ` termwise to every right coefficient. -/
theorem rightCoeff_mapAuto (p : RightOreExtension ρ 0) (n : ℕ) :
    rightCoeff (mapAuto ρ p) n = ρ (rightCoeff p n) := by
  conv_lhs => rw [eq_sum_X_pow_mul_C_rightCoeff p, map_sum]
  have h : ∑ i ∈ Finset.range (p.natDegree + 1), mapAuto ρ (X ^ i * C (rightCoeff p i)) =
      ∑ i ∈ Finset.range (p.natDegree + 1), X ^ i * C (ρ (rightCoeff p i)) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [map_mul, map_pow, mapAuto_X, mapAuto_C]
  rw [h, rightCoeff_sum_X_pow_mul_C]
  split_ifs with hn
  · rfl
  · rw [rightCoeff_eq_zero_of_natDegree_lt (by omega), map_zero]

/-- Right multiplication by `X` satisfies `p * X = X * mapAuto ρ p` in `RightOreExtension ρ 0`. -/
theorem mul_X_eq_X_mul_mapAuto (p : RightOreExtension ρ 0) : p * X = X * mapAuto ρ p := by
  conv_lhs => rw [eq_sum_X_pow_mul_C_rightCoeff p]
  conv_rhs => rw [eq_sum_X_pow_mul_C_rightCoeff p]
  rw [Finset.sum_mul, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, map_pow, mapAuto_X, mapAuto_C, mul_assoc, RightOreExtension.C_mul_X_zero,
    ← mul_assoc, ← mul_assoc, ← pow_succ, ← pow_succ']

/-- A skew polynomial with `ρ`-invariant right coefficients is fixed by `mapAuto ρ`. -/
theorem mapAuto_eq_self {f : RightOreExtension ρ 0}
    (hfρ : ∀ j : ℕ, ρ (rightCoeff f j) = rightCoeff f j) : mapAuto ρ f = f :=
  rightCoeff_ext fun n ↦ by rw [rightCoeff_mapAuto, hfρ n]

/-- A skew polynomial with `ρ`-invariant right coefficients is fixed by `(mapAuto ρ).symm`. -/
theorem mapAuto_symm_eq_self {f : RightOreExtension ρ 0}
    (hfρ : ∀ j : ℕ, ρ (rightCoeff f j) = rightCoeff f j) : (mapAuto ρ).symm f = f := by
  conv_lhs => rw [← mapAuto_eq_self hfρ]
  exact (mapAuto ρ).symm_apply_apply f

/-- The induced ring automorphism `tildeRho` on `TwoSidedQuotient f` when every right coefficient
of `f : RightOreExtension ρ 0` is fixed by `ρ`. -/
def tildeRho (f : RightOreExtension ρ 0) (hfρ : ∀ j : ℕ, ρ (rightCoeff f j) = rightCoeff f j) :
    TwoSidedQuotient f ≃+* TwoSidedQuotient f :=
  let fwd := quotLift f ((quotMk f).comp (mapAuto ρ).toRingHom)
    (by change quotMk f (mapAuto ρ f) = 0; rw [mapAuto_eq_self hfρ, quotMk_self])
  let inv := quotLift f ((quotMk f).comp (mapAuto ρ).symm.toRingHom)
    (by change quotMk f ((mapAuto ρ).symm f) = 0; rw [mapAuto_symm_eq_self hfρ, quotMk_self])
  { toFun := fwd, invFun := inv, map_mul' := map_mul fwd, map_add' := map_add fwd
    left_inv := fun z ↦ by obtain ⟨p, rfl⟩ := quotMk_surjective f z; simp [fwd, inv]
    right_inv := fun z ↦ by obtain ⟨p, rfl⟩ := quotMk_surjective f z; simp [fwd, inv] }

section TildeRhoAPI

variable (f : RightOreExtension ρ 0) (hfρ : ∀ j : ℕ, ρ (rightCoeff f j) = rightCoeff f j)

@[simp, grind =] theorem tildeRho_quotMk (p : RightOreExtension ρ 0) :
    tildeRho f hfρ (quotMk f p) = quotMk f (mapAuto ρ p) := by simp [tildeRho]

@[simp, grind =] theorem tildeRho_baseHom (α : B) :
    tildeRho f hfρ (baseHom f α) = baseHom f (ρ α) := by
  rw [← quotMk_C, tildeRho_quotMk, mapAuto_C, quotMk_C]

@[simp, grind =] theorem tildeRho_gen : tildeRho f hfρ (gen f) = gen f := by
  rw [← quotMk_X, tildeRho_quotMk, mapAuto_X, quotMk_X]

@[simp, grind =] theorem tildeRho_symm_baseHom (α : B) :
    (tildeRho f hfρ).symm (baseHom f α) = baseHom f (ρ.symm α) :=
  (tildeRho f hfρ).symm_apply_eq.mpr (by rw [tildeRho_baseHom, ρ.apply_symm_apply])

@[simp, grind =] theorem tildeRho_symm_gen : (tildeRho f hfρ).symm (gen f) = gen f :=
  (tildeRho f hfρ).symm_apply_eq.mpr (tildeRho_gen f hfρ).symm

@[simp, grind =] theorem tildeRho_iterate_baseHom (n : ℕ) (α : B) :
    (tildeRho f hfρ : TwoSidedQuotient f → TwoSidedQuotient f)^[n] (baseHom f α) =
      baseHom f ((ρ : B → B)^[n] α) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, tildeRho_baseHom]

@[simp, grind =] theorem tildeRho_iterate_gen (n : ℕ) :
    (tildeRho f hfρ : TwoSidedQuotient f → TwoSidedQuotient f)^[n] (gen f) = gen f :=
  Function.iterate_fixed (tildeRho_gen f hfρ) n

/-- `tildeRho` acts termwise on finite sums `∑ j, gen f ^ e j * baseHom f (c j)`. -/
theorem tildeRho_sum_gen_pow_mul_baseHom {α : Type*} (s : Finset α) (e : α → ℕ) (c : α → B) :
    tildeRho f hfρ (∑ i ∈ s, gen f ^ e i * baseHom f (c i)) =
      ∑ i ∈ s, gen f ^ e i * baseHom f (ρ (c i)) := by
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_mul, map_pow, tildeRho_gen, tildeRho_baseHom]

/-- `h * gen f = gen f * tildeRho f hfρ h` for every `h : TwoSidedQuotient f`. -/
theorem mul_gen_eq_gen_mul_tildeRho (h : TwoSidedQuotient f) :
    h * gen f = gen f * tildeRho f hfρ h := by
  obtain ⟨p, rfl⟩ := quotMk_surjective f h
  rw [← quotMk_X, ← map_mul, mul_X_eq_X_mul_mapAuto, map_mul, quotMk_X, tildeRho_quotMk]

/-- Iterated skew commutation `h * gen f ^ k = gen f ^ k * (tildeRho f hfρ)^[k] h`. -/
theorem mul_gen_pow_eq_gen_pow_mul_iterate_tildeRho (h : TwoSidedQuotient f) (k : ℕ) :
    h * gen f ^ k =
      gen f ^ k * (tildeRho f hfρ : TwoSidedQuotient f → TwoSidedQuotient f)^[k] h := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← mul_assoc, ih, mul_assoc, mul_gen_eq_gen_mul_tildeRho, ← mul_assoc,
      ← pow_succ, Function.iterate_succ_apply']

/-- The inner commutator `h * gen f - gen f * h` factors as `gen f * (tildeRho f hfρ h - h)`. -/
theorem mul_gen_sub_gen_mul (h : TwoSidedQuotient f) :
    h * gen f - gen f * h = gen f * (tildeRho f hfρ h - h) := by
  rw [mul_gen_eq_gen_mul_tildeRho, mul_sub]

private theorem tildeRho_iterate_quotMk (k : ℕ) (p : RightOreExtension ρ 0) :
    (tildeRho f hfρ : TwoSidedQuotient f → TwoSidedQuotient f)^[k] (quotMk f p) =
      ∑ i ∈ Finset.range (p.natDegree + 1),
        gen f ^ i * baseHom f ((ρ : B → B)^[k] (rightCoeff p i)) := by
  induction k with
  | zero =>
    conv_lhs => rw [Function.iterate_zero_apply, eq_sum_X_pow_mul_C_rightCoeff p, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [map_mul, map_pow, quotMk_X, quotMk_C, Function.iterate_zero_apply]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, tildeRho_sum_gen_pow_mul_baseHom]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Function.iterate_succ_apply']

/-- If `ρ^[n] = id` on `B`, then `(tildeRho f hfρ)^[n] = id` on `TwoSidedQuotient f`. -/
theorem tildeRho_iterate_eq_id {n : ℕ} (hρn : ∀ α : B, (ρ : B → B)^[n] α = α)
    (h : TwoSidedQuotient f) :
    (tildeRho f hfρ : TwoSidedQuotient f → TwoSidedQuotient f)^[n] h = h := by
  obtain ⟨p, rfl⟩ := quotMk_surjective f h
  rw [tildeRho_iterate_quotMk]
  conv_rhs => rw [eq_sum_X_pow_mul_C_rightCoeff p, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hρn, map_mul, map_pow, quotMk_X, quotMk_C]

end TildeRhoAPI

/-- The `k`-th twisted centralizer `J_{ρ^k} = {h ∈ TwoSidedQuotient f | ∀ α, α h = h ρ^[k] α}`. -/
def twistedCentralizer (f : RightOreExtension ρ 0) (k : ℕ) : AddSubgroup (TwoSidedQuotient f) where
  carrier := {h : TwoSidedQuotient f |
    ∀ α : B, baseHom f α * h = h * baseHom f ((ρ : B → B)^[k] α)}
  zero_mem' α := by rw [mul_zero, zero_mul]
  add_mem' {a b} ha hb α := by rw [mul_add, add_mul, ha α, hb α]
  neg_mem' {a} ha α := by rw [mul_neg, neg_mul, ha α]

@[simp, grind =] theorem mem_twistedCentralizer_iff (f : RightOreExtension ρ 0) (k : ℕ)
    {h : TwoSidedQuotient f} :
    h ∈ twistedCentralizer f k ↔
      ∀ α : B, baseHom f α * h = h * baseHom f ((ρ : B → B)^[k] α) := Iff.rfl

/-- `twistedCentralizer f 0` coincides with
`PaperLib.RingExtension.centralizerSubring (baseHom f)`. -/
theorem mem_twistedCentralizer_zero_iff (f : RightOreExtension ρ 0) {h : TwoSidedQuotient f} :
    h ∈ twistedCentralizer f 0 ↔ h ∈ PaperLib.RingExtension.centralizerSubring (baseHom f) := by
  rw [mem_twistedCentralizer_iff, PaperLib.RingExtension.mem_centralizerSubring_iff]
  exact ⟨fun hh α ↦ (hh α).symm, fun hh α ↦ (hh α).symm⟩

/-- `gen f` lies in `twistedCentralizer f 1`. -/
theorem gen_mem_twistedCentralizer_one (f : RightOreExtension ρ 0) :
    gen f ∈ twistedCentralizer f 1 := fun α ↦ by simpa using baseHom_mul_gen f α

/-- `gen f ^ k` lies in `twistedCentralizer f k`. -/
theorem gen_pow_mem_twistedCentralizer (f : RightOreExtension ρ 0) (k : ℕ) :
    gen f ^ k ∈ twistedCentralizer f k := fun α ↦ by
  rw [← quotMk_C, ← quotMk_X, ← map_pow, ← map_mul, RightOreExtension.C_mul_X_pow_zero,
    map_mul, map_pow, quotMk_X, quotMk_C]

/-- The product of elements of `J_{ρ^j}` and `J_{ρ^k}` lies in `J_{ρ^{j + k}}`. -/
theorem mul_mem_twistedCentralizer {f : RightOreExtension ρ 0} {j k : ℕ}
    {h₁ h₂ : TwoSidedQuotient f} (h₁m : h₁ ∈ twistedCentralizer f j)
    (h₂m : h₂ ∈ twistedCentralizer f k) : h₁ * h₂ ∈ twistedCentralizer f (j + k) := fun α ↦ by
  rw [← mul_assoc, h₁m α, mul_assoc, h₂m, ← mul_assoc, ← Function.iterate_add_apply, add_comm]

/-- Left multiplication by `V_A(B)` stabilizes every `twistedCentralizer f k`. -/
theorem centralizer_mul_mem_twistedCentralizer {f : RightOreExtension ρ 0} {k : ℕ}
    {v h : TwoSidedQuotient f} (hv : v ∈ PaperLib.RingExtension.centralizerSubring (baseHom f))
    (hh : h ∈ twistedCentralizer f k) : v * h ∈ twistedCentralizer f k := by
  simpa using mul_mem_twistedCentralizer ((mem_twistedCentralizer_zero_iff f).mpr hv) hh

/-- Right multiplication by `V_A(B)` stabilizes every `twistedCentralizer f k`. -/
theorem mul_centralizer_mem_twistedCentralizer {f : RightOreExtension ρ 0} {k : ℕ}
    {h v : TwoSidedQuotient f} (hh : h ∈ twistedCentralizer f k)
    (hv : v ∈ PaperLib.RingExtension.centralizerSubring (baseHom f)) :
    h * v ∈ twistedCentralizer f k := by
  simpa using mul_mem_twistedCentralizer hh ((mem_twistedCentralizer_zero_iff f).mpr hv)

/-- `tildeRho` stabilizes every `twistedCentralizer f k`. -/
theorem tildeRho_mem_twistedCentralizer {f : RightOreExtension ρ 0}
    (hfρ : ∀ j : ℕ, ρ (rightCoeff f j) = rightCoeff f j) {k : ℕ} {h : TwoSidedQuotient f}
    (hh : h ∈ twistedCentralizer f k) : tildeRho f hfρ h ∈ twistedCentralizer f k := fun α ↦ by
  have h1 := congrArg (tildeRho f hfρ) (hh (ρ.symm α))
  rw [map_mul, map_mul, tildeRho_baseHom, tildeRho_baseHom, ρ.apply_symm_apply] at h1
  rwa [show ρ ((ρ : B → B)^[k] (ρ.symm α)) = (ρ : B → B)^[k] α by
    rw [← Function.iterate_succ_apply' (ρ : B → B) k, Function.iterate_succ_apply (ρ : B → B) k,
      ρ.apply_symm_apply]] at h1

/-- Every iterate `(tildeRho f hfρ)^[n]` stabilizes `twistedCentralizer f k`. -/
theorem tildeRho_iterate_mem_twistedCentralizer {f : RightOreExtension ρ 0}
    (hfρ : ∀ j : ℕ, ρ (rightCoeff f j) = rightCoeff f j) {k : ℕ} {h : TwoSidedQuotient f}
    (hh : h ∈ twistedCentralizer f k) (n : ℕ) :
    (tildeRho f hfρ : TwoSidedQuotient f → TwoSidedQuotient f)^[n] h ∈ twistedCentralizer f k := by
  induction n with
  | zero => exact hh
  | succ n ih => rw [Function.iterate_succ_apply']; exact tildeRho_mem_twistedCentralizer hfρ ih

/-- For a two-sided monic `f : RightOreExtension ρ 0`, `baseHom f (rightCoeff f j)` lies in
`twistedCentralizer f (f.natDegree - j)` for every `j ≤ f.natDegree`. -/
theorem baseHom_rightCoeff_mem_twistedCentralizer {f : RightOreExtension ρ 0}
    (hf : IsTwoSidedMonic f) {j : ℕ} (hj : j ≤ f.natDegree) :
    baseHom f (rightCoeff f j) ∈ twistedCentralizer f (f.natDegree - j) := by
  rcases eq_or_lt_of_le hj with rfl | hlt
  · intro α
    rw [hf.monic.rightCoeff_natDegree, map_one, Nat.sub_self, Function.iterate_zero_apply,
      mul_one, one_mul]
  · intro α; rw [← map_mul, ← map_mul]
    exact congrArg (baseHom f) (((isTwoSidedMonic_iff_zero_derivation hf.monic).mp hf).1 α j hlt)

/-- The fixed centralizer subring `V^{\tilde{ρ}} = {h ∈ V_A(B) | \tilde{ρ}(h) = h}`. -/
def fixedCentralizerSubring (f : RightOreExtension ρ 0)
    (hfρ : ∀ j : ℕ, ρ (rightCoeff f j) = rightCoeff f j) : Subring (TwoSidedQuotient f) where
  carrier := {h : TwoSidedQuotient f |
    h ∈ PaperLib.RingExtension.centralizerSubring (baseHom f) ∧ tildeRho f hfρ h = h}
  one_mem' := ⟨(PaperLib.RingExtension.centralizerSubring _).one_mem, map_one _⟩
  zero_mem' := ⟨(PaperLib.RingExtension.centralizerSubring _).zero_mem, map_zero _⟩
  mul_mem' ha hb :=
    ⟨(PaperLib.RingExtension.centralizerSubring _).mul_mem ha.1 hb.1, by rw [map_mul, ha.2, hb.2]⟩
  add_mem' ha hb :=
    ⟨(PaperLib.RingExtension.centralizerSubring _).add_mem ha.1 hb.1, by rw [map_add, ha.2, hb.2]⟩
  neg_mem' ha := ⟨(PaperLib.RingExtension.centralizerSubring _).neg_mem ha.1, by rw [map_neg, ha.2]⟩

@[simp, grind =] theorem mem_fixedCentralizerSubring_iff (f : RightOreExtension ρ 0)
    (hfρ : ∀ j : ℕ, ρ (rightCoeff f j) = rightCoeff f j) {h : TwoSidedQuotient f} :
    h ∈ fixedCentralizerSubring f hfρ ↔
      (∀ α : B, h * baseHom f α = baseHom f α * h) ∧ tildeRho f hfρ h = h := by
  change (h ∈ PaperLib.RingExtension.centralizerSubring (baseHom f) ∧ tildeRho f hfρ h = h) ↔ _
  rw [PaperLib.RingExtension.mem_centralizerSubring_iff]

/-- Every element of `fixedCentralizerSubring f hfρ` lies in the center of `TwoSidedQuotient f`. -/
theorem fixedCentralizerSubring_le_center (f : RightOreExtension ρ 0)
    (hfρ : ∀ j : ℕ, ρ (rightCoeff f j) = rightCoeff f j) :
    fixedCentralizerSubring f hfρ ≤ Subring.center (TwoSidedQuotient f) := fun v hv ↦ by
  obtain ⟨hvB, hvρ⟩ := (mem_fixedCentralizerSubring_iff f hfρ).mp hv
  rw [Subring.mem_center_iff]; intro a; obtain ⟨p, rfl⟩ := quotMk_surjective f a
  induction p using induction_on_mul with
  | C α => rw [quotMk_C]; exact (hvB α).symm
  | X => rw [quotMk_X, mul_gen_eq_gen_mul_tildeRho f hfρ v, hvρ]
  | add _ _ hp hq => rw [map_add, add_mul, mul_add, hp, hq]
  | mul _ _ hp hq => rw [map_mul, mul_assoc, hq, ← mul_assoc, hp, mul_assoc]

private theorem tildeRho_sum_range_succ {f : RightOreExtension ρ 0}
    (hfρ : ∀ j : ℕ, ρ (rightCoeff f j) = rightCoeff f j) (k : ℕ) (g : TwoSidedQuotient f) :
    tildeRho f hfρ (∑ j ∈ Finset.range (k + 1),
        (tildeRho f hfρ : TwoSidedQuotient f → TwoSidedQuotient f)^[j] g) + g =
      ∑ j ∈ Finset.range (k + 2),
        (tildeRho f hfρ : TwoSidedQuotient f → TwoSidedQuotient f)^[j] g := by
  conv_rhs => rw [Finset.sum_range_succ', Function.iterate_zero_apply]
  rw [map_sum]; congr 1
  exact Finset.sum_congr rfl fun j _ ↦ (Function.iterate_succ_apply' _ j _).symm

/-- The trace-Horner map `τ : TwoSidedQuotient f →+ TwoSidedQuotient f`, sending `h` to
`∑ k < deg f, gen f ^ k * (∑ j ≤ k, tildeRho^[j] h) * baseHom f (rightCoeff f (k + 1))`. -/
def autoTrace (f : RightOreExtension ρ 0) (hfρ : ∀ j : ℕ, ρ (rightCoeff f j) = rightCoeff f j) :
    TwoSidedQuotient f →+ TwoSidedQuotient f where
  toFun h := ∑ k ∈ Finset.range f.natDegree, gen f ^ k *
    (∑ j ∈ Finset.range (k + 1), (tildeRho f hfρ : TwoSidedQuotient f → TwoSidedQuotient f)^[j] h) *
    baseHom f (rightCoeff f (k + 1))
  map_zero' := Finset.sum_eq_zero fun k _ ↦ by
    rw [Finset.sum_eq_zero fun j _ ↦ Function.iterate_fixed (map_zero (tildeRho f hfρ)) j,
      mul_zero, zero_mul]
  map_add' h₁ h₂ := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by
      simp_rw [← RingAut.coe_pow (tildeRho f hfρ : RingAut (TwoSidedQuotient f)), map_add,
        Finset.sum_add_distrib, mul_add, add_mul]

theorem autoTrace_apply (f : RightOreExtension ρ 0)
    (hfρ : ∀ j : ℕ, ρ (rightCoeff f j) = rightCoeff f j) (h : TwoSidedQuotient f) :
    autoTrace f hfρ h = ∑ k ∈ Finset.range f.natDegree, gen f ^ k *
      (∑ j ∈ Finset.range (k + 1),
        (tildeRho f hfρ : TwoSidedQuotient f → TwoSidedQuotient f)^[j] h) *
      baseHom f (rightCoeff f (k + 1)) := rfl

/-- Left `V^{\tilde{ρ}}`-linearity of `autoTrace`. -/
theorem autoTrace_mul_left {f : RightOreExtension ρ 0}
    (hfρ : ∀ j : ℕ, ρ (rightCoeff f j) = rightCoeff f j) {v : TwoSidedQuotient f}
    (hv : v ∈ fixedCentralizerSubring f hfρ) (h : TwoSidedQuotient f) :
    autoTrace f hfρ (v * h) = v * autoTrace f hfρ h := by
  have hv_cent := Subring.mem_center_iff.mp (fixedCentralizerSubring_le_center f hfρ hv)
  rw [autoTrace_apply, autoTrace_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp_rw [← RingAut.coe_pow (tildeRho f hfρ : RingAut (TwoSidedQuotient f)), map_mul,
    RingAut.coe_pow, Function.iterate_fixed hv.2, ← Finset.mul_sum]
  rw [← mul_assoc (gen f ^ k), hv_cent (gen f ^ k), mul_assoc v, mul_assoc v]

/-- Right `V^{\tilde{ρ}}`-linearity of `autoTrace`. -/
theorem autoTrace_mul_right {f : RightOreExtension ρ 0}
    (hfρ : ∀ j : ℕ, ρ (rightCoeff f j) = rightCoeff f j) (h : TwoSidedQuotient f)
    {v : TwoSidedQuotient f} (hv : v ∈ fixedCentralizerSubring f hfρ) :
    autoTrace f hfρ (h * v) = autoTrace f hfρ h * v := by
  have hv_cent := Subring.mem_center_iff.mp (fixedCentralizerSubring_le_center f hfρ hv)
  rw [autoTrace_apply, autoTrace_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp_rw [← RingAut.coe_pow (tildeRho f hfρ : RingAut (TwoSidedQuotient f)), map_mul,
    RingAut.coe_pow, Function.iterate_fixed hv.2, ← Finset.sum_mul]
  rw [← mul_assoc (gen f ^ k), mul_assoc (gen f ^ k * _), ← hv_cent (baseHom f _), ← mul_assoc]

/-- For two-sided monic `f : RightOreExtension ρ 0`, `autoTrace` maps `J_ρ` into `J_{ρ^m}`. -/
theorem autoTrace_mem_twistedCentralizer {f : RightOreExtension ρ 0} (hf : IsTwoSidedMonic f)
    (hfρ : ∀ j : ℕ, ρ (rightCoeff f j) = rightCoeff f j) {h : TwoSidedQuotient f}
    (hh : h ∈ twistedCentralizer f 1) :
    autoTrace f hfρ h ∈ twistedCentralizer f f.natDegree := by
  rw [autoTrace_apply]; refine AddSubgroup.sum_mem _ fun k hk ↦ ?_
  have hkm : k < f.natDegree := Finset.mem_range.mp hk
  have hsum := AddSubgroup.sum_mem (twistedCentralizer f 1) fun j (_ : j ∈ Finset.range (k + 1)) ↦
    tildeRho_iterate_mem_twistedCentralizer hfρ hh j
  have hprod := mul_mem_twistedCentralizer
    (mul_mem_twistedCentralizer (gen_pow_mem_twistedCentralizer f k) hsum)
    (baseHom_rightCoeff_mem_twistedCentralizer hf (Nat.succ_le_of_lt hkm))
  rwa [show k + 1 + (f.natDegree - (k + 1)) = f.natDegree by omega] at hprod

private theorem tildeRho_iterate_mul_baseHom_rightCoeff {f : RightOreExtension ρ 0}
    (hf : IsTwoSidedMonic f) (hfρ : ∀ j : ℕ, ρ (rightCoeff f j) = rightCoeff f j)
    (hρm : ∀ α : B, (ρ : B → B)^[f.natDegree] α = α) {r : ℕ} (hr : r ≤ f.natDegree)
    (h : TwoSidedQuotient f) :
    (tildeRho f hfρ : TwoSidedQuotient f → TwoSidedQuotient f)^[r] h *
        baseHom f (rightCoeff f r) =
      baseHom f (rightCoeff f r) * h := by
  obtain ⟨p, rfl⟩ := quotMk_surjective f h
  rw [tildeRho_iterate_quotMk, Finset.sum_mul]
  conv_rhs => rw [eq_sum_X_pow_mul_C_rightCoeff p, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, map_pow, quotMk_X, quotMk_C, mul_assoc (gen f ^ i), ← map_mul,
    ← mul_assoc (baseHom f (rightCoeff f r)),
    gen_pow_mem_twistedCentralizer f i (rightCoeff f r), Function.iterate_fixed (hfρ r),
    mul_assoc (gen f ^ i), ← map_mul]
  congr 2
  rcases eq_or_lt_of_le hr with rfl | hlt
  · rw [hf.monic.rightCoeff_natDegree, mul_one, one_mul, hρm]
  · have h1 := ((isTwoSidedMonic_iff_zero_derivation hf.monic).mp hf).1
      ((ρ : B → B)^[r] (rightCoeff p i)) r hlt
    rwa [← Function.iterate_add_apply, Nat.sub_add_cancel hr, hρm] at h1

/-- When `ρ^[f.natDegree] = id`, `autoTrace` maps `J_ρ` into `V^{\tilde{ρ}}`. -/
theorem autoTrace_mem_fixedCentralizerSubring {f : RightOreExtension ρ 0}
    (hf : IsTwoSidedMonic f) (hfρ : ∀ j : ℕ, ρ (rightCoeff f j) = rightCoeff f j)
    (hρm : ∀ α : B, (ρ : B → B)^[f.natDegree] α = α) {h : TwoSidedQuotient f}
    (hh : h ∈ twistedCentralizer f 1) :
    autoTrace f hfρ h ∈ fixedCentralizerSubring f hfρ := by
  rw [mem_fixedCentralizerSubring_iff]
  refine ⟨fun α ↦ by
    have hm := autoTrace_mem_twistedCentralizer hf hfρ hh α; rw [hρm] at hm; exact hm.symm, ?_⟩
  rw [autoTrace_apply, map_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkm : k < f.natDegree := Finset.mem_range.mp hk
  rw [map_mul, map_mul, map_pow, tildeRho_gen, tildeRho_baseHom, hfρ (k + 1)]
  have htele := (tildeRho_sum_range_succ hfρ k h).trans (Finset.sum_range_succ _ (k + 1))
  have hlast : (tildeRho f hfρ : TwoSidedQuotient f → TwoSidedQuotient f)^[k + 1] h *
      baseHom f (rightCoeff f (k + 1)) = h * baseHom f (rightCoeff f (k + 1)) := by
    rw [tildeRho_iterate_mul_baseHom_rightCoeff hf hfρ hρm (Nat.succ_le_of_lt hkm) h,
      hh (rightCoeff f (k + 1)), Function.iterate_one, hfρ (k + 1)]
  have hshift := add_right_cancel (by
    simpa only [add_mul, hlast] using congrArg (· * baseHom f (rightCoeff f (k + 1))) htele)
  rw [mul_assoc (gen f ^ k), hshift, ← mul_assoc]

/-- **Horner-trace identity**: for `h ∈ twistedCentralizer f 1`, `autoTrace f hfρ h` equals the
Horner sum `∑ j ∈ Finset.range f.natDegree, hornerElem f j * h * gen f ^ j`. -/
theorem autoTrace_eq_sum_horner {f : RightOreExtension ρ 0}
    (hfρ : ∀ j : ℕ, ρ (rightCoeff f j) = rightCoeff f j) {h : TwoSidedQuotient f}
    (hh : h ∈ twistedCentralizer f 1) :
    autoTrace f hfρ h =
      ∑ j ∈ Finset.range f.natDegree, hornerElem f j * h * gen f ^ j := by
  let T : TwoSidedQuotient f → TwoSidedQuotient f := tildeRho f hfρ
  have hterm : ∀ j ∈ Finset.range f.natDegree,
      hornerElem f j * h * gen f ^ j =
        ∑ k ∈ Finset.Ico j f.natDegree, gen f ^ k * T^[j] h * baseHom f (rightCoeff f (k + 1)) := by
    intro j _
    rw [mul_assoc, mul_gen_pow_eq_gen_pow_mul_iterate_tildeRho f hfρ h j, ← mul_assoc,
      hornerElem_def, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_bij (fun r _ ↦ r - 1)
      (fun r hr ↦ by have := Finset.mem_Icc.mp hr; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
      (fun r₁ hr₁ r₂ hr₂ heq ↦ by
        have := (Finset.mem_Icc.mp hr₁).1; have := (Finset.mem_Icc.mp hr₂).1; omega)
      (fun k hk ↦ ⟨k + 1, by
        have := Finset.mem_Ico.mp hk; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
      fun r hr ↦ ?_
    have hr1 := (Finset.mem_Icc.mp hr).1
    have hcr : baseHom f (rightCoeff f r) * gen f ^ j = gen f ^ j * baseHom f (rightCoeff f r) := by
      simpa only [Function.iterate_fixed (hfρ r)] using
        gen_pow_mem_twistedCentralizer f j (rightCoeff f r)
    have hch : baseHom f (rightCoeff f r) * T^[j] h = T^[j] h * baseHom f (rightCoeff f r) := by
      simpa only [Function.iterate_one, hfρ r] using
        tildeRho_iterate_mem_twistedCentralizer hfρ hh j (rightCoeff f r)
    rw [mul_assoc (gen f ^ (r - j - 1)), hcr, ← mul_assoc, ← pow_add,
      show r - j - 1 + j = r - 1 by omega, mul_assoc (gen f ^ (r - 1)), hch, ← mul_assoc,
      show r - 1 + 1 = r by omega]
  rw [Finset.sum_congr rfl hterm, autoTrace_apply]
  rw [Finset.sum_congr rfl (fun k _ ↦ by rw [Finset.mul_sum, Finset.sum_mul]),
    Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩)
    (fun p hp ↦ by simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hp ⊢; omega)
    (fun p₁ _ p₂ _ heq ↦ by cases p₁; cases p₂; cases heq; rfl)
    (fun q hq ↦ ⟨⟨q.2, q.1⟩, by
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hq ⊢; omega, rfl⟩)
    fun _ _ ↦ rfl

end AutomorphismTrace

/-! ### 4. Automorphism-type derivation classification -/

section AutomorphismDerivations

variable {B : Type*} [Ring B] [Algebra ℤ B] {ρ : B ≃+* B}

/-- Two `B`-derivations on `TwoSidedQuotient f` agree as soon as they agree on `gen f`. -/
theorem bDerivation_ext_of_gen {D : RightSigmaDerivation ρ} {f : RightOreExtension ρ D}
    {δ₁ δ₂ : PaperLib.RingExtension.BDerivation (baseHom f)} (hgen : δ₁ (gen f) = δ₂ (gen f)) :
    δ₁ = δ₂ := by
  ext z; obtain ⟨p, rfl⟩ := quotMk_surjective f z
  induction p using induction_on_mul with
  | C α => rw [quotMk_C, δ₁.map_base, δ₂.map_base]
  | X => exact hgen
  | add _ _ hp hq => rw [map_add, δ₁.map_add, δ₂.map_add, hp, hq]
  | mul _ _ hp hq => rw [map_mul, δ₁.map_mul, δ₂.map_mul, hp, hq]

/-- For any `B`-derivation `δ` of `TwoSidedQuotient f` (`f : RightOreExtension ρ 0`), `δ (gen f)`
belongs to `twistedCentralizer f 1`. -/
theorem bDerivation_gen_mem_twistedCentralizer {f : RightOreExtension ρ 0}
    (δ : PaperLib.RingExtension.BDerivation (baseHom f)) :
    δ (gen f) ∈ twistedCentralizer f 1 := fun α ↦ by
  have h := congrArg δ (baseHom_mul_gen f α)
  simp only [RightSigmaDerivation.zero_apply, map_zero, add_zero, δ.map_base_mul,
    δ.map_mul_base] at h
  simpa only [Function.iterate_one] using h

/-- Power rule for `B`-derivations on `TwoSidedQuotient f` in terms of `tildeRho`. -/
theorem bDerivation_gen_pow_succ {f : RightOreExtension ρ 0}
    (hfρ : ∀ j : ℕ, ρ (rightCoeff f j) = rightCoeff f j)
    (δ : PaperLib.RingExtension.BDerivation (baseHom f)) (k : ℕ) :
    δ (gen f ^ (k + 1)) =
      gen f ^ k *
        ∑ j ∈ Finset.range (k + 1),
          (tildeRho f hfρ : TwoSidedQuotient f → TwoSidedQuotient f)^[j] (δ (gen f)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, δ.map_mul, ih, mul_assoc (gen f ^ k), mul_gen_eq_gen_mul_tildeRho f hfρ,
      ← mul_assoc, ← pow_succ, ← mul_add, tildeRho_sum_range_succ]

/-- Every `B`-derivation `δ` of `TwoSidedQuotient f` satisfies `autoTrace f hfρ (δ (gen f)) = 0`. -/
theorem autoTrace_bDerivation_gen {f : RightOreExtension ρ 0}
    (hfρ : ∀ j : ℕ, ρ (rightCoeff f j) = rightCoeff f j)
    (δ : PaperLib.RingExtension.BDerivation (baseHom f)) :
    autoTrace f hfρ (δ (gen f)) = 0 := by
  have h0 := congrArg (fun p ↦ δ (quotMk f p)) (eq_sum_X_pow_mul_C_rightCoeff f)
  rw [quotMk_self, map_zero, map_sum, map_sum, Finset.sum_range_succ', pow_zero, one_mul,
    quotMk_C, δ.map_base, add_zero] at h0
  rw [autoTrace_apply, h0]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [map_mul, map_pow, quotMk_X, quotMk_C, δ.map_mul_base, bDerivation_gen_pow_succ hfρ δ k]

private theorem liftDer_X_pow_succ {f : RightOreExtension ρ 0}
    (hfρ : ∀ j : ℕ, ρ (rightCoeff f j) = rightCoeff f j) (g : TwoSidedQuotient f)
    (hg : ∀ α : B, quotMk f (C α) * g = g * quotMk f (C (ρ α))) (k : ℕ) :
    liftDer (quotMk f) g hg (X ^ (k + 1)) =
      gen f ^ k *
        ∑ j ∈ Finset.range (k + 1),
          (tildeRho f hfρ : TwoSidedQuotient f → TwoSidedQuotient f)^[j] g := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, liftDer_mul, ih, liftDer_X, quotMk_X, map_pow, quotMk_X, mul_assoc (gen f ^ k),
      mul_gen_eq_gen_mul_tildeRho f hfρ, ← mul_assoc, ← pow_succ, ← mul_add,
      tildeRho_sum_range_succ]

/-- Conversely, every `g ∈ twistedCentralizer f 1` with `autoTrace f hfρ g = 0` is realized as
`δ (gen f)` for a `B`-derivation `δ` of `TwoSidedQuotient f`. -/
theorem exists_bDerivation_gen_eq_of_autoTrace_eq_zero {f : RightOreExtension ρ 0}
    (hfρ : ∀ j : ℕ, ρ (rightCoeff f j) = rightCoeff f j) {g : TwoSidedQuotient f}
    (hg : g ∈ twistedCentralizer f 1) (htau : autoTrace f hfρ g = 0) :
    ∃ δ : PaperLib.RingExtension.BDerivation (baseHom f), δ (gen f) = g := by
  have hgB : ∀ α : B, baseHom f α * g = g * baseHom f (ρ α) := fun α ↦ by
    simpa only [Function.iterate_one] using hg α
  have hf0 : liftDer (quotMk f) g (quotMk_C_mul_eq_of_baseHom f g hgB) f = 0 := by
    have h := congrArg (liftDer (quotMk f) g (quotMk_C_mul_eq_of_baseHom f g hgB))
      (eq_sum_X_pow_mul_C_rightCoeff f)
    rw [map_sum, Finset.sum_range_succ', pow_zero, one_mul, liftDer_C, add_zero] at h
    rw [h, ← htau, autoTrace_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [liftDer_mul, liftDer_C, mul_zero, add_zero, quotMk_C,
        liftDer_X_pow_succ hfρ g (quotMk_C_mul_eq_of_baseHom f g hgB) k]
  exact ⟨⟨quotLiftDer f g hgB hf0, quotLiftDer_mul f g hgB hf0, quotLiftDer_baseHom f g hgB hf0⟩,
    quotLiftDer_gen f g hgB hf0⟩

end AutomorphismDerivations

end TauCeti.OreExtension
