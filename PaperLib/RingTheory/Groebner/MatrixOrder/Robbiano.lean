module

public import PaperLib.RingTheory.Groebner.MatrixOrder.Basic

import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Module.LinearMap.Rat
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Robbiano's Matrix Representation Theorem

Every multiplicative monomial order on `Fin n →₀ ℕ` is represented by an invertible real matrix
`M : Matrix (Fin n) (Fin n) ℝ` via lexicographic comparison of `M *ᵥ a`, and every global
`MonomialOrder` on finitely many variables is represented by an invertible real matrix whose
columns each have strictly positive first nonzero entry (Robbiano's theorem):

1. Extending `lt` on `Fin n →₀ ℕ` to a strict positive cone `posZ` on `Fin n → ℤ` and `posQ` on
   `Fin n → ℚ` by clearing positive denominators.
2. Constructing on any nonzero subspace `K ≤ Fin n → ℚ` a positive basis order unit `e ∈ K` and
   a `ℚ`-linear Dedekind-cut functional `K →ₗ[ℚ] ℝ` mapping `e ↦ 1`, extended to a row vector
   vanishing on a disjoint subspace `C`.
3. Inductively extracting `ℝ`-linearly independent rows separating every nonzero `x : Fin n → ℚ`
   and completing them to an invertible matrix `M : Matrix (Fin n) (Fin n) ℝ`, proving
   `exists_matrix_isUnit_det_of_isMultiplicativeMonomialOrder`.
4. Packaging the canonical matrix `MonomialOrder.robbianoMatrix`, its determinant unitness, strict
   and weak comparison equivalences, global column-positivity, and finite-type representations
   (`MonomialOrder.exists_matrix_repr`, `MonomialOrder.exists_matrix_repr_of_finite`).
5. Concrete witnesses on `Fin 2` for `MonomialOrder.lex` (`exists_robbianoMatrix_lex_fin_two`) and
   non-global reversed lexicographic ordering (`exists_matrix_repr_rev_lex_fin_two`).

## Main declarations

- `exists_matrix_isUnit_det_of_isMultiplicativeMonomialOrder`
- `IsMultiplicativeMonomialOrder.exists_matrix_isUnit_det_of_finite`
- `IsGlobalMonomialOrder.exists_matrix_repr`
- `MonomialOrder.robbianoMatrix`, `MonomialOrder.isUnit_det_robbianoMatrix`,
  `MonomialOrder.robbianoMatrix_lt_iff`, `MonomialOrder.matrixMonomialLT_robbianoMatrix_iff`,
  `MonomialOrder.robbianoMatrix_le_iff`, `MonomialOrder.isGlobalMonomialOrder_robbianoMatrix`,
  `MonomialOrder.isMatrixColumnFirstNonzeroPos_robbianoMatrix`,
  `MonomialOrder.exists_matrix_repr`, `MonomialOrder.exists_matrix_repr_of_finite`
- `exists_robbianoMatrix_lex_fin_two`, `exists_matrix_repr_rev_lex_fin_two`
-/

open scoped MonomialOrder

/-! ### 1. Extending a multiplicative order to `Fin n → ℤ` and `Fin n → ℚ` -/

section OrderExtension

private lemma mult_lt_of_add_lt_add_right {σ : Type*} {lt : (σ →₀ ℕ) → (σ →₀ ℕ) → Prop}
    [IsMultiplicativeMonomialOrder lt] {a b c : σ →₀ ℕ} (h : lt (a + c) (b + c)) : lt a b := by
  rcases trichotomous_of lt a b with hab | rfl | hba
  · exact hab
  · exact absurd h (irrefl_of lt _)
  · exact absurd (IsMultiplicativeMonomialOrder.add_lt_add_right hba c) (asymm_of lt h)

private noncomputable def zPos {n : ℕ} (z : Fin n → ℤ) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i ↦ (z i).toNat

private noncomputable def zNeg {n : ℕ} (z : Fin n → ℤ) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i ↦ (-z i).toNat

private lemma zPos_sub_zNeg {n : ℕ} (z : Fin n → ℤ) (i : Fin n) :
    (zPos z i : ℤ) - (zNeg z i : ℤ) = z i := by
  simp only [zPos, zNeg, Finsupp.coe_equivFunOnFinite_symm]; omega

private def posZ {n : ℕ} (lt : (Fin n →₀ ℕ) → (Fin n →₀ ℕ) → Prop) (z : Fin n → ℤ) : Prop :=
  lt (zNeg z) (zPos z)

private lemma posZ_iff_of_sub_eq {n : ℕ} (lt : (Fin n →₀ ℕ) → (Fin n →₀ ℕ) → Prop)
    [IsMultiplicativeMonomialOrder lt] {z : Fin n → ℤ} {u v : Fin n →₀ ℕ}
    (huv : ∀ i, (u i : ℤ) - (v i : ℤ) = z i) : posZ lt z ↔ lt v u := by
  have heq : zPos z + v = u + zNeg z := by
    ext i; have hi := huv i; have hz := zPos_sub_zNeg z i; simp only [Finsupp.add_apply]; omega
  constructor <;> intro h
  · refine mult_lt_of_add_lt_add_right (c := zNeg z) ?_
    rw [← heq, add_comm (zPos z) v]
    exact IsMultiplicativeMonomialOrder.add_lt_add_left h v
  · refine mult_lt_of_add_lt_add_right (c := v) ?_
    rw [heq, add_comm (zNeg z) v]
    exact IsMultiplicativeMonomialOrder.add_lt_add_right h (zNeg z)

private lemma posZ_not_zero {n : ℕ} (lt : (Fin n →₀ ℕ) → (Fin n →₀ ℕ) → Prop)
    [IsMultiplicativeMonomialOrder lt] : ¬ posZ lt 0 := by
  rw [posZ_iff_of_sub_eq lt (u := 0) (v := 0) (fun _ ↦ by simp)]; exact irrefl_of lt 0

private lemma posZ_add {n : ℕ} {lt : (Fin n →₀ ℕ) → (Fin n →₀ ℕ) → Prop}
    [IsMultiplicativeMonomialOrder lt] {x y : Fin n → ℤ} (hx : posZ lt x) (hy : posZ lt y) :
    posZ lt (x + y) := by
  rw [posZ_iff_of_sub_eq lt (u := zPos x + zPos y) (v := zNeg x + zNeg y) (fun i ↦ by
    simp only [Finsupp.add_apply, Nat.cast_add, Pi.add_apply]
    have hx' := zPos_sub_zNeg x i; have hy' := zPos_sub_zNeg y i; omega)]
  exact IsMultiplicativeMonomialOrder.add_lt_add hx hy

private lemma posZ_nsmul_iff {n : ℕ} (lt : (Fin n →₀ ℕ) → (Fin n →₀ ℕ) → Prop)
    [IsMultiplicativeMonomialOrder lt] {k : ℕ} (hk : 0 < k) (z : Fin n → ℤ) :
    posZ lt (k • z) ↔ posZ lt z := by
  rw [posZ_iff_of_sub_eq lt (u := k • zPos z) (v := k • zNeg z) (fun i ↦ by
    simp only [Finsupp.smul_apply, smul_eq_mul, Nat.cast_mul, Pi.smul_apply, nsmul_eq_mul]
    rw [← zPos_sub_zNeg z i]; ring)]
  refine ⟨fun h ↦ ?_, fun h ↦ IsMultiplicativeMonomialOrder.nsmul_lt_nsmul_right h hk.ne'⟩
  rcases trichotomous_of lt (zNeg z) (zPos z) with hlt | heq | hgt
  · exact hlt
  · exact absurd (heq ▸ h) (irrefl_of lt _)
  · exact absurd (IsMultiplicativeMonomialOrder.nsmul_lt_nsmul_right hgt hk.ne') (asymm_of lt h)

private lemma posZ_trichotomy {n : ℕ} (lt : (Fin n →₀ ℕ) → (Fin n →₀ ℕ) → Prop)
    [IsMultiplicativeMonomialOrder lt] (z : Fin n → ℤ) :
    posZ lt z ∨ z = 0 ∨ posZ lt (-z) := by
  rcases trichotomous_of lt (zNeg z) (zPos z) with h | h | h
  · exact Or.inl h
  · refine Or.inr (Or.inl (funext fun i ↦ ?_))
    have heq : zNeg z i = zPos z i := congrArg (fun f : Fin n →₀ ℕ ↦ f i) h
    have hz := zPos_sub_zNeg z i; simp only [Pi.zero_apply]; omega
  · exact Or.inr (Or.inr ((posZ_iff_of_sub_eq lt (u := zNeg z) (v := zPos z) (fun i ↦ by
      simp only [Pi.neg_apply, ← zPos_sub_zNeg z i]; ring)).2 h))

private def clearDenom {n : ℕ} (q : Fin n → ℚ) : ℕ :=
  ∏ i : Fin n, (q i).den

private lemma clearDenom_pos {n : ℕ} (q : Fin n → ℚ) : 0 < clearDenom q :=
  Finset.prod_pos fun i _ ↦ (q i).den_pos

private def intLift {n : ℕ} (q : Fin n → ℚ) : Fin n → ℤ :=
  fun i ↦ (q i).num * ((clearDenom q / (q i).den : ℕ) : ℤ)

private lemma intLift_cast {n : ℕ} (q : Fin n → ℚ) (i : Fin n) :
    ((intLift q i : ℤ) : ℚ) = (clearDenom q : ℚ) * q i := by
  have hdvd : (q i).den ∣ clearDenom q := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  have hden0 : ((q i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (q i).den_pos.ne'
  have hmul : ((clearDenom q / (q i).den : ℕ) : ℚ) * ((q i).den : ℚ) = (clearDenom q : ℚ) := by
    exact_mod_cast Nat.div_mul_cancel hdvd
  simp only [intLift, Int.cast_mul, Int.cast_natCast]
  apply mul_right_cancel₀ hden0
  calc ((q i).num : ℚ) * ((clearDenom q / (q i).den : ℕ) : ℚ) * ((q i).den : ℚ)
      = ((q i).num : ℚ) * (((clearDenom q / (q i).den : ℕ) : ℚ) * ((q i).den : ℚ)) := by ring
    _ = ((q i).num : ℚ) * (clearDenom q : ℚ) := by rw [hmul]
    _ = (clearDenom q : ℚ) * (q i * ((q i).den : ℚ)) := by rw [Rat.mul_den_eq_num]; ring
    _ = (clearDenom q : ℚ) * q i * ((q i).den : ℚ) := by ring

private def posQ {n : ℕ} (lt : (Fin n →₀ ℕ) → (Fin n →₀ ℕ) → Prop) (q : Fin n → ℚ) : Prop :=
  posZ lt (intLift q)

private lemma posQ_iff_of_smul_eq {n : ℕ} (lt : (Fin n →₀ ℕ) → (Fin n →₀ ℕ) → Prop)
    [IsMultiplicativeMonomialOrder lt] {q : Fin n → ℚ} {d : ℕ} (hd : 0 < d) {v : Fin n → ℤ}
    (hv : ∀ i, (v i : ℚ) = (d : ℚ) * q i) : posQ lt q ↔ posZ lt v := by
  have heq : clearDenom q • v = d • intLift q := by
    ext i
    have hq : ((clearDenom q • v) i : ℚ) = ((d • intLift q) i : ℚ) := by
      simp only [Pi.smul_apply, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast, hv i, intLift_cast]
      ring
    exact Int.cast_injective hq
  rw [posQ, ← posZ_nsmul_iff lt hd (intLift q), ← heq, posZ_nsmul_iff lt (clearDenom_pos q) v]

private lemma posQ_not_zero {n : ℕ} (lt : (Fin n →₀ ℕ) → (Fin n →₀ ℕ) → Prop)
    [IsMultiplicativeMonomialOrder lt] : ¬ posQ lt 0 := by
  rw [posQ_iff_of_smul_eq lt one_pos (v := 0) (fun _ ↦ by simp)]; exact posZ_not_zero lt

private lemma posQ_add {n : ℕ} {lt : (Fin n →₀ ℕ) → (Fin n →₀ ℕ) → Prop}
    [IsMultiplicativeMonomialOrder lt] {x y : Fin n → ℚ} (hx : posQ lt x) (hy : posQ lt y) :
    posQ lt (x + y) := by
  let d₁ := clearDenom x
  let d₂ := clearDenom y
  have hd : 0 < d₁ * d₂ := mul_pos (clearDenom_pos x) (clearDenom_pos y)
  have hx' : posZ lt (d₂ • intLift x) := (posZ_nsmul_iff lt (clearDenom_pos y) _).2 hx
  have hy' : posZ lt (d₁ • intLift y) := (posZ_nsmul_iff lt (clearDenom_pos x) _).2 hy
  rw [posQ_iff_of_smul_eq lt hd (v := d₂ • intLift x + d₁ • intLift y) (fun i ↦ by
    have hx_i : ((intLift x i : ℤ) : ℚ) = (d₁ : ℚ) * x i := intLift_cast x i
    have hy_i : ((intLift y i : ℤ) : ℚ) = (d₂ : ℚ) * y i := intLift_cast y i
    simp only [Pi.add_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply, Int.cast_add,
      Int.cast_mul, Int.cast_natCast, hx_i, hy_i]
    push_cast; ring)]
  exact posZ_add hx' hy'

private lemma posQ_sum {n : ℕ} {lt : (Fin n →₀ ℕ) → (Fin n →₀ ℕ) → Prop}
    [IsMultiplicativeMonomialOrder lt] {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    {f : ι → Fin n → ℚ} (hf : ∀ i ∈ s, posQ lt (f i)) : posQ lt (∑ i ∈ s, f i) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simpa using hf i (Finset.mem_singleton_self i)
  | cons i s his hs' ih =>
    rw [Finset.sum_cons]
    exact posQ_add (hf i (Finset.mem_cons_self i s))
      (ih fun j hj ↦ hf j (Finset.mem_cons_of_mem hj))

private lemma posQ_smul_pos {n : ℕ} {lt : (Fin n →₀ ℕ) → (Fin n →₀ ℕ) → Prop}
    [IsMultiplicativeMonomialOrder lt] {c : ℚ} (hc : 0 < c) {x : Fin n → ℚ} (hx : posQ lt x) :
    posQ lt (c • x) := by
  have hc_num : 0 < c.num := Rat.num_pos.2 hc
  have hcast : ((c.num.toNat : ℕ) : ℚ) = (c.num : ℚ) := by
    exact_mod_cast Int.toNat_of_nonneg hc_num.le
  rw [posQ_iff_of_smul_eq lt (d := c.den * clearDenom x)
      (mul_pos c.den_pos (clearDenom_pos x)) (v := c.num.toNat • intLift x) (fun i ↦ by
    simp only [Pi.smul_apply, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast, intLift_cast,
      smul_eq_mul, hcast, ← Rat.mul_den_eq_num]
    push_cast; ring)]
  exact (posZ_nsmul_iff lt (Int.lt_toNat.2 hc_num) (intLift x)).2 hx

private lemma posQ_trichotomy {n : ℕ} (lt : (Fin n →₀ ℕ) → (Fin n →₀ ℕ) → Prop)
    [IsMultiplicativeMonomialOrder lt] (q : Fin n → ℚ) :
    posQ lt q ∨ q = 0 ∨ posQ lt (-q) := by
  have hneg : posQ lt (-q) ↔ posZ lt (-intLift q) :=
    posQ_iff_of_smul_eq lt (clearDenom_pos q) (v := -intLift q) (fun i ↦ by simp [intLift_cast])
  rcases posZ_trichotomy lt (intLift q) with h | h | h
  · exact Or.inl h
  · refine Or.inr (Or.inl (funext fun i ↦ ?_))
    have hi : ((intLift q i : ℤ) : ℚ) = 0 := by simp [congrFun h i]
    rw [intLift_cast] at hi
    exact (mul_eq_zero.1 hi).resolve_left (Nat.cast_ne_zero.2 (clearDenom_pos q).ne')
  · exact Or.inr (Or.inr (hneg.2 h))

private lemma posQ_asymm {n : ℕ} {lt : (Fin n →₀ ℕ) → (Fin n →₀ ℕ) → Prop}
    [IsMultiplicativeMonomialOrder lt] {q : Fin n → ℚ} (hq : posQ lt q) : ¬ posQ lt (-q) := by
  intro hnq; have h0 := posQ_add hq hnq; rw [add_neg_cancel] at h0; exact posQ_not_zero lt h0

private def leQ {n : ℕ} (lt : (Fin n →₀ ℕ) → (Fin n →₀ ℕ) → Prop) (x y : Fin n → ℚ) : Prop :=
  ¬ posQ lt (x - y)

private lemma not_posQ_add {n : ℕ} {lt : (Fin n →₀ ℕ) → (Fin n →₀ ℕ) → Prop}
    [IsMultiplicativeMonomialOrder lt] {u v : Fin n → ℚ} (hu : ¬ posQ lt u) (hv : ¬ posQ lt v) :
    ¬ posQ lt (u + v) := by
  intro huv
  rcases posQ_trichotomy lt u with hu' | rfl | hu'
  · exact hu hu'
  · rw [zero_add] at huv; exact hv huv
  · rcases posQ_trichotomy lt v with hv' | rfl | hv'
    · exact hv hv'
    · rw [add_zero] at huv; exact hu huv
    · exact posQ_asymm huv (neg_add u v ▸ posQ_add hu' hv')

private lemma leQ_add_leQ {n : ℕ} {lt : (Fin n →₀ ℕ) → (Fin n →₀ ℕ) → Prop}
    [IsMultiplicativeMonomialOrder lt] {x₁ y₁ x₂ y₂ : Fin n → ℚ}
    (h₁ : leQ lt x₁ y₁) (h₂ : leQ lt x₂ y₂) : leQ lt (x₁ + x₂) (y₁ + y₂) := by
  rw [leQ, show (x₁ + x₂) - (y₁ + y₂) = (x₁ - y₁) + (x₂ - y₂) by abel]
  exact not_posQ_add h₁ h₂

end OrderExtension

/-! ### 2. Order unit, Dedekind cut, and linear extension on a `ℚ`-subspace -/

section DedekindCut

private lemma exists_orderUnit_of_ne_bot {n : ℕ}
    (lt : (Fin n →₀ ℕ) → (Fin n →₀ ℕ) → Prop) [IsMultiplicativeMonomialOrder lt]
    (K : Submodule ℚ (Fin n → ℚ)) (hK : K ≠ ⊥) :
    ∃ e : K, posQ lt (e : Fin n → ℚ) ∧
      ∀ x : K, ∃ M : ℚ, 0 < M ∧
        posQ lt (M • (e : Fin n → ℚ) - (x : Fin n → ℚ)) ∧
        posQ lt ((x : Fin n → ℚ) - (-M) • (e : Fin n → ℚ)) := by
  classical
  have hd : 0 < Module.finrank ℚ K :=
    Module.finrank_pos_iff.2 (Submodule.nontrivial_iff_ne_bot.2 hK)
  let d := Module.finrank ℚ K
  let b := Module.finBasis ℚ K
  let v : Fin d → K := fun i ↦ if posQ lt (b i : Fin n → ℚ) then b i else -b i
  have hv_pos (i : Fin d) : posQ lt (v i : Fin n → ℚ) := by
    dsimp only [v]; split_ifs with h
    · exact h
    · rcases posQ_trichotomy lt (b i : Fin n → ℚ) with h' | hb0 | h'
      · exact absurd h' h
      · exact absurd (Subtype.ext hb0) (b.ne_zero i)
      · simpa using h'
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  let e : K := ∑ i : Fin d, v i
  refine ⟨e, by simpa [e] using posQ_sum Finset.univ hne fun i _ ↦ hv_pos i, fun x ↦ ?_⟩
  let c : Fin d → ℚ := fun i ↦ if posQ lt (b i : Fin n → ℚ) then b.repr x i else -(b.repr x i)
  have hx_eq : x = ∑ i : Fin d, c i • v i := by
    conv_lhs => rw [← b.sum_repr x]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; dsimp only [c, v]; split_ifs <;> simp
  let M : ℚ := (∑ i : Fin d, |c i|) + 1
  have hM : 0 < M :=
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ ↦ abs_nonneg (c i)) zero_lt_one
  have hbound (i : Fin d) : |c i| < M :=
    lt_of_le_of_lt (Finset.single_le_sum (fun j _ ↦ abs_nonneg (c j)) (Finset.mem_univ i))
      (lt_add_one _)
  refine ⟨M, hM, ?_, ?_⟩
  · have hsub : M • (e : Fin n → ℚ) - (x : Fin n → ℚ) =
        ∑ i : Fin d, (M - c i) • (v i : Fin n → ℚ) := by
      rw [hx_eq]; simp only [e, Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.smul_sum,
        ← Finset.sum_sub_distrib, sub_smul]
    rw [hsub]
    exact posQ_sum Finset.univ hne fun i _ ↦
      posQ_smul_pos (sub_pos.2 ((le_abs_self (c i)).trans_lt (hbound i))) (hv_pos i)
  · have hsub : (x : Fin n → ℚ) - (-M) • (e : Fin n → ℚ) =
        ∑ i : Fin d, (c i + M) • (v i : Fin n → ℚ) := by
      rw [hx_eq]; simp only [e, Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.smul_sum,
        ← Finset.sum_sub_distrib, neg_smul, sub_neg_eq_add, add_smul]
    rw [hsub]
    exact posQ_sum Finset.univ hne fun i _ ↦
      posQ_smul_pos (by linarith [neg_abs_le (c i), hbound i]) (hv_pos i)

private def cutSet {n : ℕ} (lt : (Fin n →₀ ℕ) → (Fin n →₀ ℕ) → Prop)
    (e x : Fin n → ℚ) : Set ℚ :=
  {q : ℚ | leQ lt (q • e) x}

private lemma mem_cutSet_of_le {n : ℕ} {lt : (Fin n →₀ ℕ) → (Fin n →₀ ℕ) → Prop}
    [IsMultiplicativeMonomialOrder lt] {e x : Fin n → ℚ} (he : posQ lt e)
    {q₁ q₂ : ℚ} (hq : q₁ ≤ q₂) (h2 : q₂ ∈ cutSet lt e x) : q₁ ∈ cutSet lt e x := by
  rcases hq.eq_or_lt with rfl | hlt
  · exact h2
  · intro h1
    have h12 : posQ lt (q₂ • e - x) := by
      rw [show q₂ • e - x = (q₁ • e - x) + (q₂ - q₁) • e by simp [sub_smul]]
      exact posQ_add h1 (posQ_smul_pos (sub_pos.2 hlt) he)
    exact h2 h12

private lemma exists_linearMap_of_ne_bot {n : ℕ}
    (lt : (Fin n →₀ ℕ) → (Fin n →₀ ℕ) → Prop) [IsMultiplicativeMonomialOrder lt]
    (K : Submodule ℚ (Fin n → ℚ)) (hK : K ≠ ⊥) :
    ∃ (e : K) (φ : K →ₗ[ℚ] ℝ),
      φ e = 1 ∧ ∀ x : K, posQ lt (x : Fin n → ℚ) → 0 ≤ φ x := by
  obtain ⟨e, he_pos, hbound⟩ := exists_orderUnit_of_ne_bot lt K hK
  have cut_ne (x : K) : ((Rat.cast : ℚ → ℝ) '' cutSet lt (e : Fin n → ℚ) x).Nonempty := by
    obtain ⟨M, _, _, hlow⟩ := hbound x
    refine ⟨((-M : ℚ) : ℝ), -M, fun hbad ↦ posQ_asymm hlow ?_, rfl⟩
    exact (show (-M) • (e : Fin n → ℚ) - x = -(x - (-M) • (e : Fin n → ℚ)) by abel) ▸ hbad
  have cut_bdd (x : K) : BddAbove ((Rat.cast : ℚ → ℝ) '' cutSet lt (e : Fin n → ℚ) x) := by
    obtain ⟨M, _, hM, _⟩ := hbound x
    refine ⟨(M : ℝ), ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    rw [Rat.cast_le]; by_contra hlt; push Not at hlt
    exact mem_cutSet_of_le he_pos hlt.le hq hM
  let f : K → ℝ := fun x ↦ sSup ((Rat.cast : ℚ → ℝ) '' cutSet lt (e : Fin n → ℚ) x)
  have f_le_of_notMem {x : K} {r : ℚ} (hr : r ∉ cutSet lt (e : Fin n → ℚ) x) : f x ≤ (r : ℝ) := by
    refine csSup_le (cut_ne x) ?_
    rintro _ ⟨q, hq, rfl⟩
    rw [Rat.cast_le]; by_contra hlt; push Not at hlt
    exact hr (mem_cutSet_of_le he_pos hlt.le hq)
  have f_add (x y : K) : f (x + y) = f x + f y := by
    refine le_antisymm ?_ ?_
    · by_contra hlt; push Not at hlt
      let ε := (f (x + y) - (f x + f y)) / 2
      have hε : 0 < ε := by dsimp only [ε]; linarith
      obtain ⟨r₁, hr₁l, hr₁u⟩ := exists_rat_btwn (lt_add_of_pos_right (f x) hε)
      obtain ⟨r₂, hr₂l, hr₂u⟩ := exists_rat_btwn (lt_add_of_pos_right (f y) hε)
      have hpos₁ : posQ lt (r₁ • (e : Fin n → ℚ) - x) :=
        not_not.1 fun hm ↦ not_lt_of_ge (le_csSup (cut_bdd x) ⟨r₁, hm, rfl⟩) hr₁l
      have hpos₂ : posQ lt (r₂ • (e : Fin n → ℚ) - y) :=
        not_not.1 fun hm ↦ not_lt_of_ge (le_csSup (cut_bdd y) ⟨r₂, hm, rfl⟩) hr₂l
      have hle := f_le_of_notMem (x := x + y) (r := r₁ + r₂) fun hm ↦ by
        apply hm
        rw [Submodule.coe_add, add_smul,
          show r₁ • (e : Fin n → ℚ) + r₂ • (e : Fin n → ℚ) - ((x : Fin n → ℚ) + y) =
            (r₁ • (e : Fin n → ℚ) - x) + (r₂ • (e : Fin n → ℚ) - y) by abel]
        exact posQ_add hpos₁ hpos₂
      rw [Rat.cast_add] at hle
      have h2ε : 2 * ε = f (x + y) - (f x + f y) := by dsimp only [ε]; ring
      linarith
    · have hfx : f x ≤ f (x + y) - f y := by
        refine csSup_le (cut_ne x) ?_
        rintro _ ⟨q₁, hq₁, rfl⟩
        rw [le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le]
        refine csSup_le (cut_ne y) ?_
        rintro _ ⟨q₂, hq₂, rfl⟩
        rw [le_sub_iff_add_le, add_comm, ← Rat.cast_add]
        refine le_csSup (cut_bdd (x + y)) ⟨q₁ + q₂, ?_, rfl⟩
        simpa only [cutSet, Set.mem_ofPred_eq, add_smul, Submodule.coe_add] using
          leQ_add_leQ hq₁ hq₂
      linarith
  let φAdd : K →+ ℝ :=
    { toFun := f
      map_zero' := by
        have hz : f 0 + f 0 = f 0 := by simpa using (f_add 0 0).symm
        linarith
      map_add' := f_add }
  refine ⟨e, φAdd.toRatLinearMap, ?_, fun x hx ↦ ?_⟩
  · change f e = 1
    refine le_antisymm (csSup_le (cut_ne e) ?_) (le_csSup (cut_bdd e) ⟨1, ?_, by simp⟩)
    · rintro _ ⟨q, hq, rfl⟩
      rw [← Rat.cast_one (α := ℝ), Rat.cast_le]; by_contra hlt; push Not at hlt
      apply hq; rw [show q • (e : Fin n → ℚ) - e = (q - 1) • (e : Fin n → ℚ) by simp [sub_smul]]
      exact posQ_smul_pos (sub_pos.2 hlt) he_pos
    · simp [cutSet, leQ, posQ_not_zero lt]
  · change 0 ≤ f x
    exact le_csSup (cut_bdd x) ⟨0, fun hneg ↦ posQ_asymm hx (by simpa using hneg), by simp⟩

private lemma exists_dotProduct_eq_and_disjoint_zero {n : ℕ}
    (K C : Submodule ℚ (Fin n → ℚ)) (hKC : Disjoint K C) (φ : K →ₗ[ℚ] ℝ) :
    ∃ r : Fin n → ℝ,
      (∀ (x : Fin n → ℚ) (hx : x ∈ K), dotProduct r (Rat.cast ∘ x) = φ ⟨x, hx⟩) ∧
      (∀ c ∈ C, dotProduct r (Rat.cast ∘ c) = 0) := by
  let f : K × C →ₗ[ℚ] ↥(K ⊔ C) :=
    { toFun := fun p ↦ ⟨p.1.1 + p.2.1, Submodule.add_mem _
        (Submodule.mem_sup_left p.1.2) (Submodule.mem_sup_right p.2.2)⟩
      map_add' := fun p q ↦ by ext; simp; abel
      map_smul' := fun a p ↦ by ext; simp [smul_add] }
  have hf_bij : Function.Bijective f := by
    refine ⟨fun p q hpq ↦ ?_, fun ⟨z, hz⟩ ↦ ?_⟩
    · have heq : (p.1 : Fin n → ℚ) + p.2 = q.1 + q.2 := congrArg Subtype.val hpq
      have hdiff : (p.1 : Fin n → ℚ) - q.1 = q.2 - p.2 := by
        rw [sub_eq_sub_iff_add_eq_add, heq, add_comm]
      have h0 : (p.1 : Fin n → ℚ) - q.1 = 0 := Submodule.disjoint_def.1 hKC _
        (Submodule.sub_mem _ p.1.2 q.1.2) (hdiff ▸ Submodule.sub_mem _ q.2.2 p.2.2)
      exact Prod.ext (Subtype.ext (sub_eq_zero.1 h0))
        (Subtype.ext (sub_eq_zero.1 (by rw [← hdiff, h0])).symm)
    · obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 hz
      exact ⟨(⟨x, hx⟩, ⟨y, hy⟩), rfl⟩
  let e := LinearEquiv.ofBijective f hf_bij
  let g : ↥(K ⊔ C) →ₗ[ℚ] ℝ := φ.comp (LinearMap.fst ℚ K C |>.comp e.symm.toLinearMap)
  obtain ⟨ψ, hψ⟩ := LinearMap.exists_extend g
  let r : Fin n → ℝ := fun j ↦ ψ (Pi.single j 1)
  have hψ_dot (x : Fin n → ℚ) : dotProduct r (Rat.cast ∘ x) = ψ x := by
    have hx : x = ∑ j : Fin n, x j • Pi.single j (1 : ℚ) := by
      ext i; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji.symm]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    conv_rhs => rw [hx, map_sum]
    simp only [map_smul, dotProduct, Function.comp_apply, r, Rat.smul_def]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  refine ⟨r, fun x hx ↦ ?_, fun c hc ↦ ?_⟩
  · rw [hψ_dot]
    have hxsup : x ∈ K ⊔ C := Submodule.mem_sup_left hx
    have heq : e.symm ⟨x, hxsup⟩ = (⟨x, hx⟩, 0) :=
      e.symm_apply_eq.2 (Subtype.ext (by change x = x + 0; simp))
    have hg : ψ x = g ⟨x, hxsup⟩ := congrArg (fun h : ↥(K ⊔ C) →ₗ[ℚ] ℝ ↦ h ⟨x, hxsup⟩) hψ
    rw [hg]; simp [g, heq]
  · rw [hψ_dot]
    have hcsup : c ∈ K ⊔ C := Submodule.mem_sup_right hc
    have heq : e.symm ⟨c, hcsup⟩ = (0, ⟨c, hc⟩) :=
      e.symm_apply_eq.2 (Subtype.ext (by change c = 0 + c; simp))
    have hg : ψ c = g ⟨c, hcsup⟩ := congrArg (fun h : ↥(K ⊔ C) →ₗ[ℚ] ℝ ↦ h ⟨c, hcsup⟩) hψ
    rw [hg]; simp [g, heq]

end DedekindCut

/-! ### 3. Inductive row extraction and invertible matrix completion -/

section RowExtraction

private lemma dotProduct_linearCombination_rat {n : ℕ} {ι : Type*} [Fintype ι]
    (a : ι → ℝ) (v : ι → Fin n → ℝ) (x : Fin n → ℚ) :
    dotProduct (∑ i : ι, a i • v i) (Rat.cast ∘ x) =
      ∑ i : ι, a i * dotProduct (v i) (Rat.cast ∘ x) := by
  simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma linearIndependent_cons_of_eval {n : ℕ} {m : ℕ} {r : Fin n → ℝ}
    {v : Fin m → Fin n → ℝ} (hv : LinearIndependent ℝ v)
    {e : Fin n → ℚ} (hre : dotProduct r (Rat.cast ∘ e) ≠ 0)
    (hve : ∀ i : Fin m, dotProduct (v i) (Rat.cast ∘ e) = 0) :
    LinearIndependent ℝ (Fin.cons r v) := by
  rw [Fintype.linearIndependent_iff] at hv ⊢
  intro g hg
  have hdot : dotProduct (∑ i : Fin (m + 1), g i • Fin.cons (α := fun _ ↦ Fin n → ℝ) r v i)
      (Rat.cast ∘ e) = 0 := by
    rw [hg, zero_dotProduct]
  rw [dotProduct_linearCombination_rat, Fin.sum_univ_succ] at hdot
  simp only [Fin.cons_zero, Fin.cons_succ, hve, mul_zero, Finset.sum_const_zero, add_zero] at hdot
  have hg0 : g 0 = 0 := (mul_eq_zero.1 hdot).resolve_right hre
  rw [Fin.sum_univ_succ, Fin.cons_zero, hg0, zero_smul, zero_add] at hg
  simp only [Fin.cons_succ] at hg
  have hgtail := hv (fun i ↦ g i.succ) hg
  intro i; cases i using Fin.cases with | zero => exact hg0 | succ j => exact hgtail j

private lemma exists_rows_of_submodule {n : ℕ}
    (lt : (Fin n →₀ ℕ) → (Fin n →₀ ℕ) → Prop) [IsMultiplicativeMonomialOrder lt] :
    ∀ d : ℕ, ∀ K C : Submodule ℚ (Fin n → ℚ),
      Module.finrank ℚ K = d → Disjoint K C →
      ∃ (m : ℕ) (v : Fin m → Fin n → ℝ),
        LinearIndependent ℝ v ∧
        (∀ i : Fin m, ∀ c ∈ C, dotProduct (v i) (Rat.cast ∘ c) = 0) ∧
        (∀ x ∈ K, posQ lt x →
          ∃ i : Fin m,
            (∀ j : Fin m, j < i → dotProduct (v j) (Rat.cast ∘ x) = 0) ∧
            0 < dotProduct (v i) (Rat.cast ∘ x)) := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro K C hd hKC
    by_cases hK : K = ⊥
    · refine ⟨0, Fin.elim0, linearIndependent_empty_type, fun i ↦ i.elim0, fun x hx hxpos ↦ ?_⟩
      rw [hK, Submodule.mem_bot] at hx; exact absurd (hx ▸ hxpos) (posQ_not_zero lt)
    · obtain ⟨e, φ, hφe, hφpos⟩ := exists_linearMap_of_ne_bot lt K hK
      obtain ⟨r, hrK, hrC⟩ := exists_dotProduct_eq_and_disjoint_zero K C hKC φ
      let K' : Submodule ℚ (Fin n → ℚ) := (LinearMap.ker φ).map K.subtype
      have hK'_le : K' ≤ K := Submodule.map_subtype_le K _
      have he_notMem : (e : Fin n → ℚ) ∉ K' := by
        rintro ⟨y, hyker, hy⟩
        have hker : φ y = 0 := LinearMap.mem_ker.1 hyker
        rw [Subtype.ext hy, hφe] at hker; exact one_ne_zero hker
      have hK'_lt : K' < K := lt_of_le_of_ne hK'_le fun heq ↦ by
        apply he_notMem; rw [heq]; exact e.2
      have hfinrank_lt : Module.finrank ℚ K' < d := by
        rw [← hd]; exact Submodule.finrank_lt_finrank_of_lt hK'_lt
      let C' : Submodule ℚ (Fin n → ℚ) := C ⊔ Submodule.span ℚ {(e : Fin n → ℚ)}
      have hK'C' : Disjoint K' C' := by
        rw [Submodule.disjoint_def]
        intro x hxK' hxC'
        obtain ⟨c, hcC, y, hy, rfl⟩ := Submodule.mem_sup.1 hxC'
        obtain ⟨q, rfl⟩ := Submodule.mem_span_singleton.1 hy
        have hcK : c ∈ K := by
          simpa using Submodule.sub_mem K (hK'_le hxK') (Submodule.smul_mem K q e.2)
        have hc0 : c = 0 := Submodule.disjoint_def.1 hKC c hcK hcC
        rw [hc0, zero_add] at hxK' ⊢
        obtain ⟨z, hzker, hz⟩ := hxK'
        have hze : z = q • e := Subtype.ext hz
        have hker : φ z = 0 := LinearMap.mem_ker.1 hzker
        rw [hze, map_smul, hφe, Rat.smul_def, mul_one, Rat.cast_eq_zero] at hker
        rw [hker, zero_smul]
      obtain ⟨m, v, hv_li, hv_C', hv_sep⟩ := ih (Module.finrank ℚ K') hfinrank_lt K' C' rfl hK'C'
      have hre : dotProduct r (Rat.cast ∘ (e : Fin n → ℚ)) ≠ 0 := by
        rw [hrK e.1 e.2, hφe]; exact one_ne_zero
      have hve (i : Fin m) : dotProduct (v i) (Rat.cast ∘ (e : Fin n → ℚ)) = 0 :=
        hv_C' i e.1 (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _)))
      refine ⟨m + 1, Fin.cons r v, linearIndependent_cons_of_eval hv_li hre hve, ?_, ?_⟩
      · intro i c hc
        cases i using Fin.cases with
        | zero => simpa using hrC c hc
        | succ j => simpa using hv_C' j c (Submodule.mem_sup_left hc)
      · intro x hx hxpos
        have hrx_nonneg : 0 ≤ dotProduct r (Rat.cast ∘ x) := by
          rw [hrK x hx]; exact hφpos ⟨x, hx⟩ hxpos
        rcases eq_or_lt_of_le hrx_nonneg with hrx0 | hrx_pos
        · have hxK' : x ∈ K' :=
            ⟨⟨x, hx⟩, LinearMap.mem_ker.2 (by rw [← hrK x hx, ← hrx0]), rfl⟩
          obtain ⟨i, hi_zero, hi_pos⟩ := hv_sep x hxK' hxpos
          refine ⟨i.succ, fun j hj ↦ ?_, by simpa using hi_pos⟩
          cases j using Fin.cases with
          | zero => simpa using hrx0.symm
          | succ j' => exact hi_zero j' (Fin.succ_lt_succ_iff.1 hj)
        · exact ⟨0, fun j hj ↦ absurd hj (Fin.not_lt_zero j), by simpa using hrx_pos⟩

private lemma exists_extend_rows_to_matrix {n : ℕ} :
    ∀ k : ℕ, ∀ (m : ℕ) (v : Fin m → Fin n → ℝ) (hmk : m + k = n),
      LinearIndependent ℝ v →
      ∃ M : Matrix (Fin n) (Fin n) ℝ,
        IsUnit M.det ∧ ∀ i : Fin m, M ⟨i.1, by omega⟩ = v i := by
  intro k
  induction k with
  | zero =>
    intro m v hm hv; subst hm
    exact ⟨Matrix.of v,
      (Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_row_iff_isUnit.1 hv),
      fun _ ↦ rfl⟩
  | succ k ih =>
    intro m v hmk hv
    have hlt : m < Module.finrank ℝ (Fin n → ℝ) := by rw [Module.finrank_fin_fun]; omega
    obtain ⟨w, hw⟩ := exists_linearIndependent_snoc_of_lt_finrank hv hlt
    obtain ⟨M, hdet, hM⟩ := ih (m + 1) (Fin.snoc v w) (by omega) hw
    exact ⟨M, hdet, fun i ↦ by simpa [Fin.snoc_castSucc] using hM i.castSucc⟩

/-- **Robbiano's Matrix Representation Theorem for multiplicative monomial orders.**
Every multiplicative monomial order on `Fin n →₀ ℕ` is induced via `matrixMonomialLT M` by an
invertible real matrix `M : Matrix (Fin n) (Fin n) ℝ`. -/
public theorem exists_matrix_isUnit_det_of_isMultiplicativeMonomialOrder {n : ℕ}
    (lt : (Fin n →₀ ℕ) → (Fin n →₀ ℕ) → Prop) [IsMultiplicativeMonomialOrder lt] :
    ∃ M : Matrix (Fin n) (Fin n) ℝ,
      IsUnit M.det ∧ ∀ a b : Fin n →₀ ℕ, lt a b ↔ matrixMonomialLT M a b := by
  obtain ⟨m, v, hv_li, -, hv_sep⟩ :=
    exists_rows_of_submodule lt (Module.finrank ℚ (⊤ : Submodule ℚ (Fin n → ℚ))) ⊤ ⊥ rfl
      disjoint_bot_right
  have hm_le : m ≤ n := by
    simpa [Fintype.card_fin, Module.finrank_fin_fun] using hv_li.fintype_card_le_finrank
  obtain ⟨M, hdet, hM⟩ := exists_extend_rows_to_matrix (n - m) m v (by omega) hv_li
  refine ⟨M, hdet, fun a b ↦ ?_⟩
  have hmulVec_sub (x y : Fin n →₀ ℕ) (i : Fin n) :
      M.mulVec (fun j ↦ (y j : ℝ)) i - M.mulVec (fun j ↦ (x j : ℝ)) i =
        dotProduct (M i) (Rat.cast ∘ fun j : Fin n ↦ ((y j : ℚ) - (x j : ℚ))) := by
    simp only [Matrix.mulVec, dotProduct, Function.comp_apply, Rat.cast_sub, Rat.cast_natCast,
      ← Finset.sum_sub_distrib, mul_sub]
  have hfwd : ∀ x y : Fin n →₀ ℕ, lt x y → matrixMonomialLT M x y := by
    intro x y hxy
    let q : Fin n → ℚ := fun j ↦ (y j : ℚ) - (x j : ℚ)
    have hq_pos : posQ lt q := by
      rw [posQ_iff_of_smul_eq lt one_pos (v := fun j ↦ (y j : ℤ) - (x j : ℤ))
        (fun j ↦ by simp [q])]
      exact (posZ_iff_of_sub_eq lt (u := y) (v := x) (fun _ ↦ rfl)).2 hxy
    obtain ⟨i, hi_zero, hi_pos⟩ := hv_sep q Submodule.mem_top hq_pos
    refine (matrixMonomialLT_iff_exists_row M x y).2 ⟨⟨i.1, by omega⟩, fun k hk ↦ ?_, ?_⟩
    · have hk_lt : k.1 < m := lt_trans hk i.2
      have hdiff := hmulVec_sub x y k
      rw [hM ⟨k.1, hk_lt⟩] at hdiff
      have h0 : dotProduct (v ⟨k.1, hk_lt⟩) (Rat.cast ∘ q) = 0 := hi_zero ⟨k.1, hk_lt⟩ hk
      change M.mulVec (fun j ↦ (y j : ℝ)) k - M.mulVec (fun j ↦ (x j : ℝ)) k =
        dotProduct (v ⟨k.1, hk_lt⟩) (Rat.cast ∘ q) at hdiff
      linarith
    · have hdiff := hmulVec_sub x y ⟨i.1, by omega⟩
      rw [hM i] at hdiff
      change M.mulVec (fun j ↦ (y j : ℝ)) ⟨i.1, by omega⟩ -
        M.mulVec (fun j ↦ (x j : ℝ)) ⟨i.1, by omega⟩ = dotProduct (v i) (Rat.cast ∘ q) at hdiff
      linarith
  refine ⟨hfwd a b, fun hMab ↦ ?_⟩
  have hMmult := isMultiplicativeMonomialOrder_matrixMonomialLT hdet
  rcases trichotomous_of lt a b with h | rfl | h
  · exact h
  · exact absurd hMab (irrefl_of (matrixMonomialLT M) _)
  · exact absurd (hfwd b a h) (asymm_of (matrixMonomialLT M) hMab)

/-- Any multiplicative monomial order on a finite variable type `σ` is represented, after
relabeling along some `e : σ ≃ Fin n`, by an invertible real matrix `M`. -/
public theorem IsMultiplicativeMonomialOrder.exists_matrix_isUnit_det_of_finite {σ : Type*}
    [Finite σ] (lt : (σ →₀ ℕ) → (σ →₀ ℕ) → Prop) [IsMultiplicativeMonomialOrder lt] :
    ∃ (n : ℕ) (e : σ ≃ Fin n) (M : Matrix (Fin n) (Fin n) ℝ),
      IsUnit M.det ∧
        ∀ a b : σ →₀ ℕ, lt a b ↔ matrixMonomialLT M (a.mapDomain e) (b.mapDomain e) := by
  classical
  cases nonempty_fintype σ
  let e : σ ≃ Fin (Fintype.card σ) := Fintype.equivFin σ
  let lt' : (Fin (Fintype.card σ) →₀ ℕ) → (Fin (Fintype.card σ) →₀ ℕ) → Prop :=
    fun a b ↦ lt (a.mapDomain e.symm) (b.mapDomain e.symm)
  have hlt'_sto : IsStrictTotalOrder (Fin (Fintype.card σ) →₀ ℕ) lt' :=
    InvImage.isStrictTotalOrder (Finsupp.mapDomain_injective e.symm.injective)
  have hlt'_mult : IsMultiplicativeMonomialOrder lt' :=
    { toIsStrictTotalOrder := hlt'_sto
      add_lt_add_right := fun {a b} h c ↦ by
        change lt ((a + c).mapDomain e.symm) ((b + c).mapDomain e.symm)
        rw [Finsupp.mapDomain_add, Finsupp.mapDomain_add]
        exact IsMultiplicativeMonomialOrder.add_lt_add_right (lt := lt) h (c.mapDomain e.symm) }
  obtain ⟨M, hdet, hM⟩ :=
    @exists_matrix_isUnit_det_of_isMultiplicativeMonomialOrder _ lt' hlt'_mult
  refine ⟨Fintype.card σ, e, M, hdet, fun a b ↦ ?_⟩
  have hback (c : σ →₀ ℕ) : (c.mapDomain e).mapDomain e.symm = c := by
    rw [← Finsupp.mapDomain_comp, Equiv.symm_comp_self, Finsupp.mapDomain_id]
  simpa only [lt', hback a, hback b] using hM (a.mapDomain e) (b.mapDomain e)

/-- Any global multiplicative monomial order on `Fin n →₀ ℕ` is represented by an invertible real
matrix whose columns each have strictly positive first nonzero entry. -/
public theorem IsGlobalMonomialOrder.exists_matrix_repr {n : ℕ}
    (lt : (Fin n →₀ ℕ) → (Fin n →₀ ℕ) → Prop) [IsGlobalMonomialOrder lt] :
    ∃ M : Matrix (Fin n) (Fin n) ℝ,
      IsUnit M.det ∧ IsMatrixColumnFirstNonzeroPos M ∧
        ∀ a b : Fin n →₀ ℕ, lt a b ↔ matrixMonomialLT M a b := by
  obtain ⟨M, hdet, hM⟩ := exists_matrix_isUnit_det_of_isMultiplicativeMonomialOrder lt
  have hglobal : IsGlobalMonomialOrder (matrixMonomialLT M) :=
    { toIsMultiplicativeMonomialOrder := isMultiplicativeMonomialOrder_matrixMonomialLT hdet
      zero_lt := fun a ha ↦ (hM 0 a).1 (IsGlobalMonomialOrder.zero_lt a ha) }
  exact ⟨M, hdet, (isGlobalMonomialOrder_matrixMonomialLT_iff hdet).1 hglobal, hM⟩

end RowExtraction

/-! ### 4. Global `MonomialOrder` Robbiano matrix API -/

namespace MonomialOrder

/-- A canonical invertible real matrix representing a global monomial order
`m : MonomialOrder (Fin n)` via `matrixMonomialLT`. -/
public noncomputable def robbianoMatrix {n : ℕ} (m : MonomialOrder (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  (exists_matrix_isUnit_det_of_isMultiplicativeMonomialOrder m.toLT).choose

/-- The representing matrix `m.robbianoMatrix` has unit determinant. -/
public theorem isUnit_det_robbianoMatrix {n : ℕ} (m : MonomialOrder (Fin n)) :
    IsUnit m.robbianoMatrix.det :=
  (exists_matrix_isUnit_det_of_isMultiplicativeMonomialOrder m.toLT).choose_spec.1

/-- Strict comparisons in `m` coincide with `matrixMonomialLT m.robbianoMatrix`. -/
public theorem robbianoMatrix_lt_iff {n : ℕ} (m : MonomialOrder (Fin n)) (a b : Fin n →₀ ℕ) :
    a ≺[m] b ↔ matrixMonomialLT m.robbianoMatrix a b :=
  (exists_matrix_isUnit_det_of_isMultiplicativeMonomialOrder m.toLT).choose_spec.2 a b

/-- `@[simp]` normal form rewriting `matrixMonomialLT m.robbianoMatrix a b` back to `a ≺[m] b`. -/
@[simp, grind =]
public lemma matrixMonomialLT_robbianoMatrix_iff {n : ℕ} (m : MonomialOrder (Fin n))
    (a b : Fin n →₀ ℕ) : matrixMonomialLT m.robbianoMatrix a b ↔ a ≺[m] b :=
  (m.robbianoMatrix_lt_iff a b).symm

/-- Weak comparisons in `m` coincide with equality or `matrixMonomialLT m.robbianoMatrix`. -/
public theorem robbianoMatrix_le_iff {n : ℕ} (m : MonomialOrder (Fin n)) (a b : Fin n →₀ ℕ) :
    a ≼[m] b ↔ a = b ∨ matrixMonomialLT m.robbianoMatrix a b := by
  rw [matrixMonomialLT_robbianoMatrix_iff, ← m.toSyn.injective.eq_iff, le_iff_eq_or_lt]

/-- The matrix order induced by `m.robbianoMatrix` is a global monomial order. -/
public theorem isGlobalMonomialOrder_robbianoMatrix {n : ℕ} (m : MonomialOrder (Fin n)) :
    IsGlobalMonomialOrder (matrixMonomialLT m.robbianoMatrix) where
  toIsMultiplicativeMonomialOrder :=
    isMultiplicativeMonomialOrder_matrixMonomialLT m.isUnit_det_robbianoMatrix
  zero_lt a ha := by
    rw [matrixMonomialLT_robbianoMatrix_iff]
    exact IsGlobalMonomialOrder.zero_lt (lt := m.toLT) a ha

/-- Every column of `m.robbianoMatrix` has a strictly positive first nonzero entry. -/
public theorem isMatrixColumnFirstNonzeroPos_robbianoMatrix {n : ℕ} (m : MonomialOrder (Fin n)) :
    IsMatrixColumnFirstNonzeroPos m.robbianoMatrix :=
  (isGlobalMonomialOrder_matrixMonomialLT_iff m.isUnit_det_robbianoMatrix).1
    m.isGlobalMonomialOrder_robbianoMatrix

/-- **Robbiano's Matrix Representation Theorem for global monomial orders.**
Every `m : MonomialOrder (Fin n)` is represented by an invertible real matrix whose columns each
have strictly positive first nonzero entry. -/
public theorem exists_matrix_repr {n : ℕ} (m : MonomialOrder (Fin n)) :
    ∃ M : Matrix (Fin n) (Fin n) ℝ,
      IsUnit M.det ∧ IsMatrixColumnFirstNonzeroPos M ∧
        ∀ a b : Fin n →₀ ℕ, a ≺[m] b ↔ matrixMonomialLT M a b :=
  ⟨m.robbianoMatrix, m.isUnit_det_robbianoMatrix, m.isMatrixColumnFirstNonzeroPos_robbianoMatrix,
    m.robbianoMatrix_lt_iff⟩

/-- **Robbiano's Matrix Representation Theorem on an arbitrary finite variable type.**
Every `m : MonomialOrder σ` with `[Finite σ]` is represented, after relabeling along an
equivalence `e : σ ≃ Fin n`, by an invertible real matrix whose columns each have strictly
positive first nonzero entry. -/
public theorem exists_matrix_repr_of_finite {σ : Type*} [Finite σ] (m : MonomialOrder σ) :
    ∃ (n : ℕ) (e : σ ≃ Fin n) (M : Matrix (Fin n) (Fin n) ℝ),
      IsUnit M.det ∧ IsMatrixColumnFirstNonzeroPos M ∧
        ∀ a b : σ →₀ ℕ, a ≺[m] b ↔ matrixMonomialLT M (a.mapDomain e) (b.mapDomain e) := by
  classical
  cases nonempty_fintype σ
  let e : σ ≃ Fin (Fintype.card σ) := Fintype.equivFin σ
  let m' : MonomialOrder (Fin (Fintype.card σ)) := m.comapEquiv e.symm
  refine ⟨Fintype.card σ, e, m'.robbianoMatrix, m'.isUnit_det_robbianoMatrix,
    m'.isMatrixColumnFirstNonzeroPos_robbianoMatrix, fun a b ↦ ?_⟩
  have hback (c : σ →₀ ℕ) : (c.mapDomain e).mapDomain e.symm = c := by
    rw [← Finsupp.mapDomain_comp, Equiv.symm_comp_self, Finsupp.mapDomain_id]
  rw [matrixMonomialLT_robbianoMatrix_iff, comapEquiv_lt_iff, hback a, hback b]

end MonomialOrder

/-! ### 5. Concrete witnesses on `Fin 2` -/

section Witnesses

/-- Concrete witness on `Fin 2`: `MonomialOrder.lex.robbianoMatrix` is invertible, has positive
first nonzero column entries, and faithfully reproduces `0 ≺[lex] single 0 1` and
`single 1 1 ≺[lex] single 0 1`. -/
public theorem exists_robbianoMatrix_lex_fin_two :
    let M := (MonomialOrder.lex (σ := Fin 2)).robbianoMatrix
    IsUnit M.det ∧ IsMatrixColumnFirstNonzeroPos M ∧
      matrixMonomialLT M 0 (Finsupp.single 0 1) ∧
      matrixMonomialLT M (Finsupp.single 1 1) (Finsupp.single 0 1) := by
  refine ⟨MonomialOrder.lex.isUnit_det_robbianoMatrix,
    MonomialOrder.lex.isMatrixColumnFirstNonzeroPos_robbianoMatrix, ?_, ?_⟩
  · rw [MonomialOrder.matrixMonomialLT_robbianoMatrix_iff, MonomialOrder.lex_lt_iff]
    exact ⟨0, fun j hj ↦ absurd hj (Fin.not_lt_zero j), by simp⟩
  · rw [MonomialOrder.matrixMonomialLT_robbianoMatrix_iff, MonomialOrder.lex_lt_iff]
    exact ⟨0, fun j hj ↦ absurd hj (Fin.not_lt_zero j), by simp⟩

/-- Non-global multiplicative witness on `Fin 2`: reversing `MonomialOrder.lex` produces a
multiplicative order represented by an invertible matrix failing `IsMatrixColumnFirstNonzeroPos`. -/
public theorem exists_matrix_repr_rev_lex_fin_two :
    let revLex : (Fin 2 →₀ ℕ) → (Fin 2 →₀ ℕ) → Prop :=
      fun a b ↦ b ≺[MonomialOrder.lex (σ := Fin 2)] a
    ∃ M : Matrix (Fin 2) (Fin 2) ℝ,
      IsUnit M.det ∧ ¬ IsMatrixColumnFirstNonzeroPos M ∧
        ∀ a b : Fin 2 →₀ ℕ, revLex a b ↔ matrixMonomialLT M a b := by
  let revLex : (Fin 2 →₀ ℕ) → (Fin 2 →₀ ℕ) → Prop :=
    fun a b ↦ b ≺[MonomialOrder.lex (σ := Fin 2)] a
  have hmult : IsMultiplicativeMonomialOrder revLex :=
    { irrefl := fun a ↦ lt_irrefl _
      trans := fun _ _ _ h₁ h₂ ↦ lt_trans h₂ h₁
      trichotomous := fun a b h₁ h₂ ↦
        (trichotomous_of (MonomialOrder.lex (σ := Fin 2)).toLT a b).elim
          (fun h ↦ absurd h h₂) fun h ↦ h.elim id fun h' ↦ absurd h' h₁
      add_lt_add_right := fun h c ↦
        IsMultiplicativeMonomialOrder.add_lt_add_right
          (lt := (MonomialOrder.lex (σ := Fin 2)).toLT) h c }
  obtain ⟨M, hdet, hM⟩ := exists_matrix_isUnit_det_of_isMultiplicativeMonomialOrder revLex
  refine ⟨M, hdet, ?_, hM⟩
  intro hpos
  have hglobal := (isGlobalMonomialOrder_matrixMonomialLT_iff hdet).2 hpos
  have hlt1 : revLex 0 (Finsupp.single 0 1) :=
    (hM 0 (Finsupp.single 0 1)).2 (hglobal.zero_lt _ (Finsupp.single_ne_zero.2 one_ne_zero))
  have hlt2 : (0 : Fin 2 →₀ ℕ) ≺[MonomialOrder.lex (σ := Fin 2)] Finsupp.single 0 1 :=
    IsGlobalMonomialOrder.zero_lt (lt := (MonomialOrder.lex (σ := Fin 2)).toLT) _
      (Finsupp.single_ne_zero.2 one_ne_zero)
  exact lt_asymm hlt1 hlt2

end Witnesses
