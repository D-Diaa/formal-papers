module

public import PaperLib.AlgebraicGeometry.ModuliCurveK3.CombCoordinateRing.CombRing
public import PaperLib.AlgebraicGeometry.ModuliCurveK3.CombCoordinateRing.ComponentRing
public import PaperLib.AlgebraicGeometry.ModuliCurveK3.CombCoordinateRing.GlobalSections

import Mathlib.Algebra.BigOperators.Field
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Birkhoff Splitting and Maximal Quadric Rank of Rational Combs

For an aligned nodal rational comb `C : RationalComb k r s` (`2 ≤ r`, `s : ℕ`), this module
constructs an explicit Birkhoff--Grothendieck basis `b : Fin (khoslaDegree r s) → combChart0 C`
with weights `birkhoffWeight r s` (`0`, `1^{r-1}`, `2^{(r-1)s}`, `3^s`), proving that `b` is a
free `k[t]`-basis of `combChart0 C`, that `t⁻¹^{w_i} b_i` is a free `k[t⁻¹]`-basis of
`combChart1 C`, that the structure constants satisfy `deg(c_{i,j,l}) ≤ w_i + w_j - w_l`, and that
the quadratic multiplication map on `combSections C 1` has maximal rank.

## Main declarations

* `AlgebraicGeometry.birkhoffWeight`, `AlgebraicGeometry.birkhoffWeight_zero`,
  `AlgebraicGeometry.birkhoffWeight_le_three`, `AlgebraicGeometry.birkhoffWeight_one_block`,
  `AlgebraicGeometry.birkhoffWeight_two_block`, `AlgebraicGeometry.birkhoffWeight_three_block`:
  the Birkhoff--Grothendieck weight profile `(0, 1^{r-1}, 2^{(r-1)s}, 3^s)` on `Fin d`.
* `AlgebraicGeometry.sum_birkhoffWeight`, `AlgebraicGeometry.card_birkhoffMonomials_eq`,
  `AlgebraicGeometry.birkhoffWeight_witness_two_one`: total weight `d + g - 1`, monomial count
  `n * d + 1 - g` for `n ≥ 3`, and the `(r, s) = (2, 1)` non-degeneracy witness.
* `AlgebraicGeometry.exists_comb_birkhoffBasis`: existence of a free `k[t]`-basis of
  `combChart0 C` and scaled free `k[t⁻¹]`-basis of `combChart1 C` with degree-bounded polynomial
  structure constants.
* `AlgebraicGeometry.combQuadricMulMap`, `AlgebraicGeometry.combQuadricMulMap_mem_combSections_two`,
  `AlgebraicGeometry.ker_combQuadricMulMap`, `AlgebraicGeometry.finrank_range_combQuadricMulMap_ge`:
  quadratic multiplication map into `combSections C 2`, kernel identification with `C.quadricKer`,
  and the maximal quadric rank lower bound over characteristic zero.
-/

@[expose] public section

open scoped BigOperators Polynomial

namespace AlgebraicGeometry
section BirkhoffSplitting

variable {k : Type*} [Field k] [IsAlgClosed k]

private theorem finset_sum_coeff {ι R : Type*} [Semiring R] (t : Finset ι)
    (f : ι → R[X]) (n : ℕ) :
    (∑ i ∈ t, f i).coeff n = ∑ i ∈ t, (f i).coeff n := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha _ => simp [Finset.sum_insert ha]

/-- The Birkhoff--Grothendieck splitting weights of `π_* 𝒪_{C₀}` on `ℙ¹`:
weight `0` (multiplicity `1`), weight `1` (multiplicity `r - 1`), weight `2`
(multiplicity `(r - 1) * s`), and weight `3` (multiplicity `s`). -/
def birkhoffWeight (r s : ℕ) (i : Fin (khoslaDegree r s)) : ℕ :=
  if i.val = 0 then 0
  else if i.val < r then 1
  else if i.val < r + (r - 1) * s then 2
  else 3

/-- The zeroth Birkhoff--Grothendieck basis element has weight `0`. -/
@[simp]
theorem birkhoffWeight_zero {r s : ℕ} (h : 0 < khoslaDegree r s) :
    birkhoffWeight r s ⟨0, h⟩ = 0 := by
  simp [birkhoffWeight]

/-- Every Birkhoff--Grothendieck splitting weight of a rational comb is at most `3`. -/
theorem birkhoffWeight_le_three {r s : ℕ} (i : Fin (khoslaDegree r s)) :
    birkhoffWeight r s i ≤ 3 := by
  dsimp only [birkhoffWeight]
  split_ifs <;> omega

/-- Indices `1, ..., r - 1` form the weight-`1` block of `birkhoffWeight r s`. -/
theorem birkhoffWeight_one_block {r s : ℕ} (j : Fin (r - 1))
    (hj : j.val + 1 < khoslaDegree r s) :
    birkhoffWeight r s ⟨j.val + 1, hj⟩ = 1 := by
  have := j.isLt
  dsimp only [birkhoffWeight]
  split_ifs <;> omega

/-- Indices `r, ..., r + (r - 1) * s - 1` form the weight-`2` block of `birkhoffWeight r s`
whenever `1 ≤ r`. -/
theorem birkhoffWeight_two_block {r s : ℕ} (j : Fin ((r - 1) * s))
    (hj : r + j.val < khoslaDegree r s) (hr : 1 ≤ r) :
    birkhoffWeight r s ⟨r + j.val, hj⟩ = 2 := by
  have := j.isLt
  dsimp only [birkhoffWeight]
  split_ifs <;> omega

/-- The final `s` indices `r + (r - 1) * s, ..., khoslaDegree r s - 1` form the weight-`3` block
of `birkhoffWeight r s` whenever `1 ≤ r`. -/
theorem birkhoffWeight_three_block {r s : ℕ} (j : Fin s)
    (hj : r + (r - 1) * s + j.val < khoslaDegree r s) (hr : 1 ≤ r) :
    birkhoffWeight r s ⟨r + (r - 1) * s + j.val, hj⟩ = 3 := by
  have := j.isLt
  dsimp only [birkhoffWeight]
  split_ifs <;> omega

/-- Sum of `birkhoffWeight r s` equals `d + g - 1`. -/
theorem sum_birkhoffWeight {r s : ℕ} (hr : 2 ≤ r) :
    ∑ i : Fin (khoslaDegree r s), birkhoffWeight r s i =
      khoslaDegree r s + khoslaGenus r s - 1 := by
  have hd : khoslaDegree r s = r * s + r := rfl
  have hg : khoslaGenus r s = r * s + s := rfl
  let S1 : Finset (Fin (khoslaDegree r s)) := Finset.univ.filter fun i ↦ 1 ≤ i.val ∧ i.val < r
  let S2 : Finset (Fin (khoslaDegree r s)) :=
    Finset.univ.filter fun i ↦ r ≤ i.val ∧ i.val < r + (r - 1) * s
  let S3 : Finset (Fin (khoslaDegree r s)) :=
    Finset.univ.filter fun i ↦ r + (r - 1) * s ≤ i.val
  have hsum : ∑ i : Fin (khoslaDegree r s), birkhoffWeight r s i =
      S1.card + 2 * S2.card + 3 * S3.card := by
    have hsplit : ∀ i : Fin (khoslaDegree r s),
        birkhoffWeight r s i =
          (if i ∈ S1 then 1 else 0) +
          (if i ∈ S2 then 2 else 0) +
          (if i ∈ S3 then 3 else 0) := fun i ↦ by
      simp only [birkhoffWeight, S1, S2, S3, Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs <;> omega
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
      Finset.sum_const, smul_eq_mul]
    ring
  have hcard1 : S1.card = r - 1 := by
    refine (Finset.card_bij (t := Finset.range (r - 1)) (fun i _ ↦ i.val - 1) ?_ ?_ ?_).trans
      (Finset.card_range _)
    · intro i hi
      simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact Finset.mem_range.mpr (by omega)
    · intro a ha b hb hab
      simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      exact Fin.ext (by omega)
    · intro m hm
      rw [Finset.mem_range] at hm
      refine ⟨⟨m + 1, by rw [hd]; have : 0 ≤ r * s := Nat.zero_le _; omega⟩, ?_, by
        dsimp only; omega⟩
      simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
  have hcard2 : S2.card = (r - 1) * s := by
    refine (Finset.card_bij (t := Finset.range ((r - 1) * s))
      (fun i _ ↦ i.val - r) ?_ ?_ ?_).trans (Finset.card_range _)
    · intro i hi
      simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact Finset.mem_range.mpr (by omega)
    · intro a ha b hb hab
      simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      exact Fin.ext (by omega)
    · intro m hm
      rw [Finset.mem_range] at hm
      have hbound : r + (r - 1) * s ≤ r * s + r := by
        have : (r - 1) * s ≤ r * s := Nat.mul_le_mul_right s (Nat.sub_le r 1)
        omega
      refine ⟨⟨r + m, by rw [hd]; omega⟩, ?_, by dsimp only; omega⟩
      simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
  have hcard3 : S3.card = s := by
    refine (Finset.card_bij (t := Finset.range s)
      (fun i _ ↦ i.val - (r + (r - 1) * s)) ?_ ?_ ?_).trans (Finset.card_range _)
    · intro i hi
      simp only [S3, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hi' : i.val < r * s + r := by simpa [hd] using i.isLt
      have hmul : (r - 1) * s + s = r * s := by
        rw [← add_one_mul, Nat.sub_add_cancel (by omega)]
      exact Finset.mem_range.mpr (by omega)
    · intro a ha b hb hab
      simp only [S3, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      exact Fin.ext (by omega)
    · intro m hm
      rw [Finset.mem_range] at hm
      have hmul : (r - 1) * s + s = r * s := by
        rw [← add_one_mul, Nat.sub_add_cancel (by omega)]
      refine ⟨⟨r + (r - 1) * s + m, by rw [hd]; omega⟩, ?_, by dsimp only; omega⟩
      simp only [S3, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
  rw [hsum, hcard1, hcard2, hcard3, hd, hg]
  have hmul : (r - 1) * s + s = r * s := by
    rw [← add_one_mul, Nat.sub_add_cancel (by omega)]
  omega

/-- Number of monomial pairs `(i, a)` with `birkhoffWeight r s i + a ≤ n` equals
`n * d + 1 - g` for all `n ≥ 3`. -/
theorem card_birkhoffMonomials_eq {r s n : ℕ} (hr : 2 ≤ r) (hn : 3 ≤ n) :
    Fintype.card {p : Fin (khoslaDegree r s) × Fin (n + 1) //
        birkhoffWeight r s p.1 + p.2.val ≤ n} =
      n * khoslaDegree r s + 1 - khoslaGenus r s := by
  classical
  have hcard : Fintype.card {p : Fin (khoslaDegree r s) × Fin (n + 1) //
        birkhoffWeight r s p.1 + p.2.val ≤ n} =
      ∑ i : Fin (khoslaDegree r s), (n + 1 - birkhoffWeight r s i) := by
    rw [Fintype.card_subtype]
    trans ∑ i : Fin (khoslaDegree r s),
        (Finset.univ.filter fun a : Fin (n + 1) ↦ birkhoffWeight r s i + a.val ≤ n).card
    · rw [← Finset.card_sigma]
      refine Finset.card_bij (fun p _ ↦ ⟨p.1, p.2⟩) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and]
        exact hp
      · intro p₁ _ p₂ _ h
        cases p₁; cases p₂; cases h; rfl
      · intro q hq
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hq
        exact ⟨(q.1, q.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩, rfl⟩
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hwi : birkhoffWeight r s i ≤ n := le_trans (birkhoffWeight_le_three i) hn
      refine (Finset.card_bij (t := Finset.range (n + 1 - birkhoffWeight r s i))
        (fun a _ ↦ a.val) ?_ ?_ ?_).trans (Finset.card_range _)
      · intro a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
        exact Finset.mem_range.mpr (by omega)
      · intro a _ b _ h; exact Fin.ext h
      · intro m hm
        rw [Finset.mem_range] at hm
        exact ⟨⟨m, by omega⟩, by simp; omega, rfl⟩
  rw [hcard]
  have hsum_add : (∑ i : Fin (khoslaDegree r s), (n + 1 - birkhoffWeight r s i)) +
      ∑ i : Fin (khoslaDegree r s), birkhoffWeight r s i =
      khoslaDegree r s * (n + 1) := by
    rw [← Finset.sum_add_distrib]
    trans ∑ _i : Fin (khoslaDegree r s), (n + 1)
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      have := birkhoffWeight_le_three i
      omega
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [sum_birkhoffWeight hr] at hsum_add
  have h1 : 1 ≤ khoslaDegree r s + khoslaGenus r s := by
    simp only [khoslaDegree_def, khoslaGenus_def]; nlinarith
  have h2 : khoslaGenus r s ≤ n * khoslaDegree r s + 1 := by
    simp only [khoslaDegree_def, khoslaGenus_def]
    have : s ≤ r * s := Nat.le_mul_of_pos_left s (by omega)
    nlinarith
  have h3 : khoslaDegree r s * (n + 1) = n * khoslaDegree r s + khoslaDegree r s := by ring
  omega

/-- Non-degeneracy witness at `(r, s) = (2, 1)` (where `khoslaDegree 2 1 = 4`): all four
Birkhoff weight blocks are inhabited, taking the four distinct values `0, 1, 2, 3` on `Fin 4`
with total sum `6`. -/
theorem birkhoffWeight_witness_two_one :
    khoslaDegree 2 1 = 4 ∧
      birkhoffWeight 2 1 ⟨0, by decide⟩ = 0 ∧
      birkhoffWeight 2 1 ⟨1, by decide⟩ = 1 ∧
      birkhoffWeight 2 1 ⟨2, by decide⟩ = 2 ∧
      birkhoffWeight 2 1 ⟨3, by decide⟩ = 3 ∧
      ∑ i : Fin (khoslaDegree 2 1), birkhoffWeight 2 1 i = 6 := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · simp [birkhoffWeight]
  · simp [birkhoffWeight]
  · simp [birkhoffWeight]
  · simp [birkhoffWeight]
  · rw [sum_birkhoffWeight (by omega)]
    rfl

/-- Auxiliary: write `Polynomial.aeval x p` as a sum over `Fin (M + 1)` when `p.natDegree ≤ M`. -/
private theorem aeval_eq_sum_fin {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (x : A) {M : ℕ} {p : R[X]} (hp : p.natDegree ≤ M) :
    Polynomial.aeval x p = ∑ a : Fin (M + 1), p.coeff a.val • x ^ a.val := by
  conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow' p (Nat.lt_succ_of_le hp)]
  rw [map_sum, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, Algebra.smul_def]

omit [IsAlgClosed k] in
/-- Choose a complementary subspace basis of size `finrank W - finrank U` for `U ≤ W`. -/
private theorem exists_compl_basis {V : Type*} [AddCommGroup V] [Module k V]
    {U W : Submodule k V} [FiniteDimensional k W] (hUW : U ≤ W) {m : ℕ}
    (hm : Module.finrank k W = Module.finrank k U + m) :
    ∃ v : Fin m → V, (∀ j, v j ∈ W) ∧ U ⊔ Submodule.span k (Set.range v) = W := by
  let U' : Submodule k W := U.comap W.subtype
  obtain ⟨Q', hQ'⟩ := Submodule.exists_isCompl U'
  have hU'_fin : Module.finrank k U' = Module.finrank k U := by
    have hmap : Submodule.map W.subtype U' = U := by
      rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.mpr hUW]
    rw [← hmap]
    exact (Submodule.equivMapOfInjective W.subtype Subtype.val_injective U').finrank_eq
  have hadd := Submodule.finrank_sup_add_finrank_inf_eq U' Q'
  rw [hQ'.sup_eq_top, hQ'.inf_eq_bot, finrank_top, finrank_bot, add_zero, hU'_fin] at hadd
  have hQ'_fin : Module.finrank k Q' = m := by omega
  let bQ : Module.Basis (Fin m) k Q' := Module.finBasisOfFinrankEq k Q' hQ'_fin
  refine ⟨fun j ↦ (bQ j).1.1, fun j ↦ (bQ j).1.2, ?_⟩
  refine le_antisymm
    (sup_le hUW (Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact (bQ j).1.2))) ?_
  intro x hx
  have hmem : (⟨x, hx⟩ : W) ∈ U' ⊔ Q' := by rw [hQ'.sup_eq_top]; trivial
  obtain ⟨u, hu, q, hq, huq⟩ := Submodule.mem_sup.mp hmem
  have hx_eq : x = u.1 + q.1 := (congrArg Subtype.val huq).symm
  rw [hx_eq]
  refine Submodule.add_mem_sup hu ?_
  have hq_span : (⟨q, hq⟩ : Q') = ∑ j : Fin m, (bQ.repr ⟨q, hq⟩) j • bQ j :=
    (bQ.sum_repr ⟨q, hq⟩).symm
  have hq_val : q.1 = ∑ j : Fin m, (bQ.repr ⟨q, hq⟩) j • (bQ j).1.1 := by
    have h1 := congrArg (W.subtype.comp Q'.subtype) hq_span
    simpa only [LinearMap.comp_apply, Submodule.coe_subtype, map_sum, map_smul] using h1
  rw [hq_val]
  exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- **Birkhoff--Grothendieck basis and structure constants of `RationalComb`**:
over an algebraically closed field `k`, for any `C : RationalComb k r s` (`2 ≤ r`, `s : ℕ`), there
exist a free `k[t]`-basis `b : Fin (khoslaDegree r s) → Fin (s + 1) → RatFunc k` of `combChart0 C`
with `b 0 = 1`, `b 1, ..., b (r - 1) = combCoord C 1, ..., combCoord C (r - 1)`,
`b i ∈ combSections C (birkhoffWeight r s i)`, whose scaled elements `combTInv C ^ (w i) * b i`
form a free `k[t⁻¹]`-basis of `combChart1 C`, together with polynomial structure constants
`c i j l : k[X]` of degree `≤ w i + w j - w l`. -/
theorem exists_comb_birkhoffBasis {r s : ℕ} (hr : 2 ≤ r) (C : RationalComb k r s) :
    let d := khoslaDegree r s
    let w := birkhoffWeight r s
    ∃ (b : Fin d → Fin (s + 1) → RatFunc k) (c : Fin d → Fin d → Fin d → k[X]),
      b ⟨0, by change 0 < khoslaDegree r s; rw [khoslaDegree_def]; nlinarith⟩ = 1 ∧
      (∀ j : Fin (r - 1),
        b ⟨j.val + 1, by
            change j.val + 1 < khoslaDegree r s
            rw [khoslaDegree_def]
            have := j.isLt
            have : 0 ≤ r * s := Nat.zero_le _
            omega⟩ =
          combCoord C ⟨j.val + 1, by have := j.isLt; omega⟩) ∧
      (∀ i : Fin d, b i ∈ combSections C (w i)) ∧
      (∀ (n : ℕ) (f : Fin (s + 1) → RatFunc k),
        f ∈ combSections C n ↔
          ∃! p : Fin d → k[X],
            (∀ i, (n < w i → p i = 0) ∧ (w i ≤ n → (p i).natDegree ≤ n - w i)) ∧
            f = ∑ i : Fin d, Polynomial.aeval (combT C) (p i) * b i) ∧
      (∀ f : Fin (s + 1) → RatFunc k,
        f ∈ combChart0 C ↔
          ∃! p : Fin d → k[X], f = ∑ i : Fin d, Polynomial.aeval (combT C) (p i) * b i) ∧
      (∀ g : Fin (s + 1) → RatFunc k,
        g ∈ combChart1 C ↔
          ∃! q : Fin d → k[X],
            g = ∑ i : Fin d, Polynomial.aeval (combTInv C) (q i) * (combTInv C ^ (w i) * b i)) ∧
      (∀ i j l : Fin d,
        (w i + w j < w l → c i j l = 0) ∧
        (w l ≤ w i + w j → (c i j l).natDegree ≤ w i + w j - w l)) ∧
      (∀ i j : Fin d,
        b i * b j = ∑ l : Fin d, Polynomial.aeval (combT C) (c i j l) * b l) := by
  intro d w
  have hd_eq : d = r * s + r := rfl
  have hg_eq : khoslaGenus r s = r * s + s := rfl
  have hmulT_inj : Function.Injective (LinearMap.mulLeft k (combT C)) := fun x y hxy ↦ by
    have h := congrArg (combTInv C * ·) hxy
    simpa [LinearMap.mulLeft_apply, ← mul_assoc] using h
  have hfin_sec : ∀ n, FiniteDimensional k (combSections C n) := finiteDimensional_combSections C
  let Tmap (n : ℕ) : Submodule k (Fin (s + 1) → RatFunc k) :=
    Submodule.map (LinearMap.mulLeft k (combT C)) (combSections C n)
  have hTmap_fin : ∀ n, Module.finrank k (Tmap n) = Module.finrank k (combSections C n) :=
    fun n ↦ (Submodule.equivMapOfInjective _ hmulT_inj (combSections C n)).finrank_eq.symm
  have hTmap_fd : ∀ n, FiniteDimensional k (Tmap n) := fun n ↦
    (Submodule.equivMapOfInjective _ hmulT_inj (combSections C n)).finiteDimensional
  have hsup_le : ∀ n, combSections C n ⊔ Tmap n ≤ combSections C (n + 1) := fun n ↦ by
    refine sup_le (combSections_mono C (Nat.le_succ n)) ?_
    rintro _ ⟨f, hf, rfl⟩
    exact combT_mul_mem_combSections C hf
  have hsup_fin : ∀ n, 1 ≤ n →
      Module.finrank k ↥(combSections C n ⊔ Tmap n) +
        Module.finrank k (combSections C (n - 1)) =
      2 * Module.finrank k (combSections C n) := fun n hn ↦ by
    let _ := hfin_sec n
    let _ := hTmap_fd n
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq (combSections C n) (Tmap n)
    rw [combSections_inf_mul_combT C hn, hTmap_fin (n - 1), hTmap_fin n] at hadd
    omega
  -- Weight 2 complement of `H⁰(1) + t H⁰(1)` inside `H⁰(2)`
  have hfin_U2 : Module.finrank k (combSections C 2) =
      Module.finrank k ↥(combSections C 1 ⊔ Tmap 1) + (r - 1) * s := by
    have h1 := hsup_fin 1 le_rfl
    rw [Nat.sub_self, finrank_combSections_zero, finrank_combSections_one] at h1
    rw [finrank_combSections_ge_two C hr (le_refl 2), khoslaDegree_def, khoslaGenus_def]
    have hmul : (r - 1) * s + s = r * s := by rw [← add_one_mul, Nat.sub_add_cancel (by omega)]
    omega
  let _ := hfin_sec 2
  obtain ⟨v2, hv2_mem, hv2_span⟩ := exists_compl_basis (hsup_le 1) hfin_U2
  -- Weight 3 complement of `H⁰(2) + t H⁰(2)` inside `H⁰(3)`
  have hfin_U3 : Module.finrank k (combSections C 3) =
      Module.finrank k ↥(combSections C 2 ⊔ Tmap 2) + s := by
    have h2 := hsup_fin 2 (by omega)
    rw [show 2 - 1 = 1 by rfl, finrank_combSections_one,
      finrank_combSections_ge_two C hr (le_refl 2)] at h2
    rw [finrank_combSections_ge_two C hr (by omega)]
    simp only [khoslaDegree_def, khoslaGenus_def] at h2 ⊢
    have hle2 : r * s + s ≤ 2 * (r * s + r) + 1 := by nlinarith
    have hle3 : r * s + s ≤ 3 * (r * s + r) + 1 := by nlinarith
    omega
  let _ := hfin_sec 3
  obtain ⟨v3, hv3_mem, hv3_span⟩ := exists_compl_basis (hsup_le 2) hfin_U3
  -- For `n ≥ 3`, `H⁰(n + 1) = H⁰(n) ⊔ t H⁰(n)`.
  have hgen_ge3 : ∀ n, 3 ≤ n → combSections C n ⊔ Tmap n = combSections C (n + 1) :=
    fun n hn ↦ by
    let _ := hfin_sec (n + 1)
    have hle := hsup_le n
    refine Submodule.eq_of_le_of_finrank_eq hle ?_
    have hstep := hsup_fin n (by omega)
    rw [finrank_combSections_ge_two C hr (by omega),
      finrank_combSections_ge_two C hr (by omega)] at hstep
    rw [finrank_combSections_ge_two C hr (by omega)]
    simp only [khoslaDegree_def, khoslaGenus_def] at hstep ⊢
    have h1 : r * s + s ≤ (n - 1) * (r * s + r) + 1 := by
      have : 2 ≤ n - 1 := by omega
      nlinarith
    have h2 : r * s + s ≤ n * (r * s + r) + 1 := by nlinarith
    have h3 : r * s + s ≤ (n + 1) * (r * s + r) + 1 := by nlinarith
    have hsub : (n - 1) * (r * s + r) + (r * s + r) = n * (r * s + r) := by
      rw [← add_one_mul, Nat.sub_add_cancel (by omega)]
    have hadd1 : (n + 1) * (r * s + r) = n * (r * s + r) + (r * s + r) := by ring
    omega
  -- Assemble the `d` basis elements `b : Fin d → Fin (s + 1) → RatFunc k`.
  let b : Fin d → Fin (s + 1) → RatFunc k := fun i ↦
    if h0 : i.val = 0 then 1
    else if h1 : i.val < r then combCoord C ⟨i.val, by omega⟩
    else if h2 : i.val < r + (r - 1) * s then v2 ⟨i.val - r, by omega⟩
    else v3 ⟨i.val - (r + (r - 1) * s), by
      have hi : i.val < r * s + r := by simpa [hd_eq] using i.isLt
      have hmul : (r - 1) * s + s = r * s := by rw [← add_one_mul, Nat.sub_add_cancel (by omega)]
      omega⟩
  have hb0 : b ⟨0, by rw [hd_eq]; nlinarith⟩ = 1 := by simp [b]
  have hb1 : ∀ j : Fin (r - 1),
      b ⟨j.val + 1, by
          change j.val + 1 < khoslaDegree r s
          rw [khoslaDegree_def]
          have := j.isLt
          have : 0 ≤ r * s := Nat.zero_le _
          omega⟩ =
        combCoord C ⟨j.val + 1, by have := j.isLt; omega⟩ := fun j ↦ by
    have hj := j.isLt
    have h1 : j.val + 1 < r := by omega
    simp [b, h1]
  have hb_mem : ∀ i : Fin d, b i ∈ combSections C (w i) := fun i ↦ by
    simp only [b, w, birkhoffWeight]
    split_ifs with h0 h1 h2
    · exact ⟨(combChart0 C).one_mem, by rw [pow_zero, one_mul]; exact (combChart1 C).one_mem⟩
    · exact combCoord_mem_combSections_one C ⟨i.val, by omega⟩
    · exact hv2_mem _
    · exact hv3_mem _
  -- Span of `{t^a * b i | w i + a ≤ n}` equals `combSections C n` for every `n`.
  let monSpan (n : ℕ) : Submodule k (Fin (s + 1) → RatFunc k) :=
    Submodule.span k (Set.range fun p : {p : Fin d × Fin (n + 1) // w p.1 + p.2.val ≤ n} ↦
      combT C ^ p.1.2.val * b p.1.1)
  have hmon_le : ∀ n, monSpan n ≤ combSections C n := fun n ↦ by
    rw [Submodule.span_le]
    rintro _ ⟨⟨⟨i, a⟩, hia⟩, rfl⟩
    dsimp only at hia
    have hpow : combT C ^ a.val ∈ combSections C a.val := by
      clear hia
      induction a.val with
      | zero =>
        exact ⟨(combChart0 C).one_mem,
          by rw [pow_zero, pow_zero, one_mul]; exact (combChart1 C).one_mem⟩
      | succ m ih =>
        rw [pow_succ']
        exact combT_mul_mem_combSections C ih
    have hmul : combT C ^ a.val * b i ∈ combSections C (a.val + w i) :=
      combSections_mul_mem C hpow (hb_mem i)
    exact combSections_mono C (by omega) hmul
  have hmon_mono : ∀ {m n}, m ≤ n → monSpan m ≤ monSpan n := fun {m n} hmn ↦ by
    rw [Submodule.span_le]
    rintro _ ⟨⟨⟨i, a⟩, hia⟩, rfl⟩
    dsimp only at hia
    exact Submodule.subset_span
      ⟨⟨⟨i, ⟨a.val, by have := a.isLt; omega⟩⟩, by dsimp only; omega⟩, rfl⟩
  have hmon_T : ∀ n, Submodule.map (LinearMap.mulLeft k (combT C)) (monSpan n) ≤
      monSpan (n + 1) := fun n ↦ by
    rw [Submodule.map_span_le]
    rintro _ ⟨⟨⟨i, a⟩, hia⟩, rfl⟩
    dsimp only at hia
    simp only [LinearMap.mulLeft_apply, ← mul_assoc, ← pow_succ']
    exact Submodule.subset_span
      ⟨⟨⟨i, ⟨a.val + 1, by have := a.isLt; omega⟩⟩, by dsimp only; omega⟩, rfl⟩
  have hmon_eq : ∀ n, monSpan n = combSections C n := by
    intro n
    refine le_antisymm (hmon_le n) ?_
    induction n with
    | zero =>
      let _ := hfin_sec 0
      let _ : FiniteDimensional k (monSpan 0) :=
        FiniteDimensional.of_injective (Submodule.inclusion (hmon_le 0))
          (Submodule.inclusion_injective (hmon_le 0))
      refine (Submodule.eq_of_le_of_finrank_eq (hmon_le 0) ?_).symm.le
      rw [finrank_combSections_zero]
      have h1_mem : (1 : Fin (s + 1) → RatFunc k) ∈ monSpan 0 := by
        refine Submodule.subset_span ⟨⟨⟨⟨0, by rw [hd_eq]; nlinarith⟩, 0⟩, ?_⟩, ?_⟩
        · simp [w]
        · simp [hb0]
      have hne : (1 : Fin (s + 1) → RatFunc k) ≠ 0 := by
        intro h; exact one_ne_zero (congrFun h 0)
      have hpos : 1 ≤ Module.finrank k (monSpan 0) :=
        Module.finrank_pos_iff_exists_ne_zero.mpr
          ⟨⟨1, h1_mem⟩, fun h ↦ hne (congrArg Subtype.val h)⟩
      have hle1 : Module.finrank k (monSpan 0) ≤ 1 := calc
        Module.finrank k (monSpan 0) ≤ Module.finrank k (combSections C 0) :=
          Submodule.finrank_mono (hmon_le 0)
        _ = 1 := finrank_combSections_zero C
      omega
    | succ m ih =>
      rcases m with _ | m
      · -- `n = 1`
        rw [combSections_one_eq_span, Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        by_cases hj0 : j.val = 0
        · have hj : j = 0 := Fin.ext hj0
          rw [hj, combCoord_zero]
          exact Submodule.subset_span ⟨⟨⟨⟨0, by rw [hd_eq]; nlinarith⟩, 0⟩, by
            simp [w]⟩, by simp [hb0]⟩
        · by_cases hjr : j.val = r
          · have hj : j = Fin.last r := Fin.ext hjr
            rw [hj]
            exact Submodule.subset_span
              ⟨⟨⟨⟨0, by rw [hd_eq]; nlinarith⟩, ⟨1, by omega⟩⟩, by simp [w]⟩,
                by simp [hb0, combT_def]⟩
          · have hjlt : j.val < r := by have := j.isLt; omega
            have hbi : b ⟨j.val, by rw [hd_eq]; nlinarith⟩ = combCoord C j := by
              have h := hb1 ⟨j.val - 1, by omega⟩
              dsimp only at h
              convert h using 2 <;> exact Fin.ext (by dsimp only; omega)
            refine Submodule.subset_span
              ⟨⟨⟨⟨j.val, by rw [hd_eq]; nlinarith⟩, 0⟩, ?_⟩, ?_⟩
            · simp only [Fin.val_zero, add_zero, w, birkhoffWeight, hj0, ↓reduceIte, hjlt]
              exact le_rfl
            · simp [hbi]
      · rcases m with _ | m
        · -- `n = 2`
          rw [← hv2_span]
          refine sup_le (sup_le (ih.trans (hmon_mono (by omega))) ?_) ?_
          · exact (Submodule.map_mono ih).trans (hmon_T 1)
          · rw [Submodule.span_le]
            rintro _ ⟨j, rfl⟩
            have hj := j.isLt
            have hidx : r + j.val < d := by
              have : (r - 1) * s ≤ r * s := Nat.mul_le_mul_right s (Nat.sub_le r 1)
              rw [hd_eq]; omega
            refine Submodule.subset_span ⟨⟨⟨⟨r + j.val, hidx⟩, 0⟩, ?_⟩, ?_⟩
            · simp only [Fin.val_zero, add_zero, w, birkhoffWeight_two_block j hidx (by omega)]
              exact le_rfl
            · simp only [Fin.val_zero, pow_zero, one_mul, b]
              split_ifs with h0 h1 h2
              · exfalso; exact absurd h0 (by omega)
              · exfalso; exact absurd h1 (by omega)
              · congr 1; exact Fin.ext (by simp)
              · exfalso; exact h2 (by omega)
        · rcases m with _ | m
          · -- `n = 3`
            rw [← hv3_span]
            refine sup_le (sup_le (ih.trans (hmon_mono (by omega))) ?_) ?_
            · exact (Submodule.map_mono ih).trans (hmon_T 2)
            · rw [Submodule.span_le]
              rintro _ ⟨j, rfl⟩
              have hj := j.isLt
              have hmul : (r - 1) * s + s = r * s := by
                rw [← add_one_mul, Nat.sub_add_cancel (by omega)]
              have hidx : r + (r - 1) * s + j.val < d := by rw [hd_eq]; omega
              refine Submodule.subset_span
                ⟨⟨⟨⟨r + (r - 1) * s + j.val, hidx⟩, 0⟩, ?_⟩, ?_⟩
              · simp only [Fin.val_zero, add_zero, w, birkhoffWeight_three_block j hidx (by omega)]
                exact le_rfl
              · simp only [Fin.val_zero, pow_zero, one_mul, b]
                split_ifs with h0 h1 h2
                · exfalso; exact absurd h0 (by omega)
                · exfalso; exact absurd h1 (by omega)
                · exfalso; exact absurd h2 (by omega)
                · congr 1; exact Fin.ext (by simp)
          · -- `n ≥ 4`
            rw [← hgen_ge3 (m + 3) (by omega)]
            exact sup_le (ih.trans (hmon_mono (by omega)))
              ((Submodule.map_mono ih).trans (hmon_T (m + 3)))
  -- Linear independence of `{t^a * b i | w i + a ≤ n}` for every `n ≥ 3`.
  have hmon_li : ∀ n, 3 ≤ n →
      LinearIndependent k (fun p : {p : Fin d × Fin (n + 1) // w p.1 + p.2.val ≤ n} ↦
        combT C ^ p.1.2.val * b p.1.1) := fun n hn ↦ by
    rw [linearIndependent_iff_card_eq_finrank_span]
    have hsp : Submodule.span k (Set.range fun p : {p : Fin d × Fin (n + 1) //
        w p.1 + p.2.val ≤ n} ↦ combT C ^ p.1.2.val * b p.1.1) = combSections C n := hmon_eq n
    rw [Set.finrank, hsp, finrank_combSections_ge_two C hr (by omega)]
    exact card_birkhoffMonomials_eq hr hn
  -- Uniqueness of polynomial expansion `∑ i, aeval (combT C) (p i) * b i = 0`.
  have hpoly_unique : ∀ p : Fin d → k[X],
      (∑ i : Fin d, Polynomial.aeval (combT C) (p i) * b i) = 0 → ∀ i, p i = 0 := by
    intro p hp
    let N : ℕ := max 3 (Finset.univ.sup fun i : Fin d ↦ w i + (p i).natDegree)
    have hN3 : 3 ≤ N := le_max_left _ _
    have hNdeg : ∀ i : Fin d, w i + (p i).natDegree ≤ N := fun i ↦
      le_trans (Finset.le_sup (f := fun j : Fin d ↦ w j + (p j).natDegree) (Finset.mem_univ i))
        (le_max_right _ _)
    let ccoef : {q : Fin d × Fin (N + 1) // w q.1 + q.2.val ≤ N} → k :=
      fun q ↦ (p q.1.1).coeff q.1.2.val
    have hsum_eq : ∑ q : {q : Fin d × Fin (N + 1) // w q.1 + q.2.val ≤ N},
        ccoef q • (combT C ^ q.1.2.val * b q.1.1) = 0 := by
      rw [← hp]
      trans ∑ i : Fin d, ∑ a : Fin (N + 1),
          if w i + a.val ≤ N then (p i).coeff a.val • (combT C ^ a.val * b i) else 0
      · simp only [ccoef]
        rw [← Finset.sum_subtype
          (Finset.univ.filter fun q : Fin d × Fin (N + 1) ↦ w q.1 + q.2.val ≤ N)
          (fun _ ↦ by simp)
          (fun q : Fin d × Fin (N + 1) ↦ (p q.1).coeff q.2.val • (combT C ^ q.2.val * b q.1))]
        rw [Finset.sum_filter, Fintype.sum_prod_type]
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hdeg_le : (p i).natDegree ≤ N := by have := hNdeg i; omega
        rw [aeval_eq_sum_fin (combT C) hdeg_le, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        by_cases hia : w i + a.val ≤ N
        · simp only [hia, ↓reduceIte, smul_mul_assoc]
        · simp only [hia, ↓reduceIte]
          have hlt : (p i).natDegree < a.val := by have := hNdeg i; omega
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, zero_smul, zero_mul]
    have hzero := Fintype.linearIndependent_iff.mp (hmon_li N hN3) ccoef hsum_eq
    intro i
    ext m
    rw [Polynomial.coeff_zero]
    by_cases hm : w i + m ≤ N
    · exact hzero ⟨(i, ⟨m, by omega⟩), hm⟩
    · have hlt : (p i).natDegree < m := by have := hNdeg i; omega
      exact Polynomial.coeff_eq_zero_of_natDegree_lt hlt
  -- Property 4: exact characterization of `combSections C n`.
  have hsec_char : ∀ (n : ℕ) (f : Fin (s + 1) → RatFunc k),
      f ∈ combSections C n ↔
        ∃! p : Fin d → k[X],
          (∀ i, (n < w i → p i = 0) ∧ (w i ≤ n → (p i).natDegree ≤ n - w i)) ∧
          f = ∑ i : Fin d, Polynomial.aeval (combT C) (p i) * b i := by
    intro n f
    constructor
    · intro hf
      rw [← hmon_eq n] at hf
      rw [Submodule.mem_span_range_iff_exists_fun] at hf
      obtain ⟨c, hc⟩ := hf
      let p : Fin d → k[X] := fun i ↦
        ∑ a : Fin (n + 1), if h : w i + a.val ≤ n then
          Polynomial.C (c ⟨(i, a), h⟩) * Polynomial.X ^ a.val else 0
      have hp_deg : ∀ i, (n < w i → p i = 0) ∧ (w i ≤ n → (p i).natDegree ≤ n - w i) :=
        fun i ↦ by
        constructor
        · intro hlt
          refine Finset.sum_eq_zero fun a _ ↦ ?_
          split_ifs <;> first | omega | rfl
        · intro hle
          refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun a _ ↦ ?_
          split_ifs with h
          · exact (Polynomial.natDegree_C_mul_le _ _).trans
              (by rw [Polynomial.natDegree_X_pow]; omega)
          · simp
      have hfeq : f = ∑ i : Fin d, Polynomial.aeval (combT C) (p i) * b i := by
        rw [← hc]
        let c' : Fin d × Fin (n + 1) → k := fun q ↦
          if h : w q.1 + q.2.val ≤ n then c ⟨q, h⟩ else 0
        trans ∑ i : Fin d, ∑ a : Fin (n + 1),
            if h : w i + a.val ≤ n then c ⟨(i, a), h⟩ • (combT C ^ a.val * b i) else 0
        · trans ∑ q : {q : Fin d × Fin (n + 1) // w q.1 + q.2.val ≤ n},
              c' q.1 • (combT C ^ q.1.2.val * b q.1.1)
          · refine Finset.sum_congr rfl fun q _ ↦ ?_
            simp only [c', q.2, ↓reduceDIte]
          · rw [← Finset.sum_subtype
              (Finset.univ.filter fun q : Fin d × Fin (n + 1) ↦ w q.1 + q.2.val ≤ n)
              (fun _ ↦ by simp)
              (fun q : Fin d × Fin (n + 1) ↦ c' q • (combT C ^ q.2.val * b q.1)),
              Finset.sum_filter, Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
            by_cases h : w i + a.val ≤ n
            · simp only [c', h, ↓reduceDIte, ↓reduceIte]
            · simp only [h, ↓reduceDIte, ↓reduceIte]
        · refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [p, map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          split_ifs with h
          · simp [Algebra.smul_def, mul_assoc]
          · simp
      refine ⟨p, ⟨hp_deg, hfeq⟩, fun p' ⟨_, hp'eq⟩ ↦ ?_⟩
      have hdiff : ∑ i : Fin d, Polynomial.aeval (combT C) (p' i - p i) * b i = 0 := by
        simp only [map_sub, sub_mul, Finset.sum_sub_distrib, ← hp'eq, ← hfeq, sub_self]
      funext i
      exact sub_eq_zero.mp (hpoly_unique (fun i ↦ p' i - p i) hdiff i)
    · rintro ⟨p, ⟨hp_deg, rfl⟩, _⟩
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      by_cases hwi : n < w i
      · rw [(hp_deg i).1 hwi, map_zero, zero_mul]; exact (combSections C n).zero_mem
      · have hle : w i ≤ n := Nat.le_of_not_lt hwi
        rw [aeval_eq_sum_fin (combT C) ((hp_deg i).2 hle), Finset.sum_mul]
        refine Submodule.sum_mem _ fun a _ ↦ ?_
        rw [smul_mul_assoc]
        refine Submodule.smul_mem _ _ ?_
        rw [← hmon_eq n]
        exact Submodule.subset_span ⟨⟨⟨i, ⟨a.val, by have := a.isLt; omega⟩⟩, by
          dsimp only; have := a.isLt; omega⟩, rfl⟩
  -- Property 5: free `k[t]`-basis of `combChart0 C`.
  have hchart0_char : ∀ f : Fin (s + 1) → RatFunc k,
      f ∈ combChart0 C ↔
        ∃! p : Fin d → k[X], f = ∑ i : Fin d, Polynomial.aeval (combT C) (p i) * b i := by
    intro f
    constructor
    · intro hf
      obtain ⟨N, hN⟩ := combChart0_exists_mem_combSections C hf
      obtain ⟨p, ⟨_, hp⟩, _⟩ := (hsec_char N f).mp hN
      refine ⟨p, hp, fun p' hp' ↦ ?_⟩
      have hdiff : ∑ i : Fin d, Polynomial.aeval (combT C) (p' i - p i) * b i = 0 := by
        simp only [map_sub, sub_mul, Finset.sum_sub_distrib, ← hp', ← hp, sub_self]
      funext i
      exact sub_eq_zero.mp (hpoly_unique (fun i ↦ p' i - p i) hdiff i)
    · rintro ⟨p, rfl, _⟩
      refine (combChart0 C).sum_mem fun i _ ↦ (combChart0 C).mul_mem ?_ (hb_mem i).1
      rw [aeval_eq_sum_fin (combT C) le_rfl]
      exact (combChart0 C).sum_mem fun a _ ↦
        (combChart0 C).smul_mem ((combChart0 C).pow_mem (combT_mem_combChart0 C) _) _
  -- Property 6: free `k[t⁻¹]`-basis of `combChart1 C`.
  have hchart1_char : ∀ g : Fin (s + 1) → RatFunc k,
      g ∈ combChart1 C ↔
        ∃! q : Fin d → k[X],
          g = ∑ i : Fin d, Polynomial.aeval (combTInv C) (q i) * (combTInv C ^ (w i) * b i) := by
    intro g
    constructor
    · intro hg
      obtain ⟨N, hN⟩ := combChart1_exists_pow_mul_mem_combSections C hg
      obtain ⟨p, ⟨hp_deg, hpeq⟩, _⟩ := (hsec_char N (combT C ^ N * g)).mp hN
      let q : Fin d → k[X] := fun i ↦
        if h : w i ≤ N then
          ∑ a : Fin (N - w i + 1),
            Polynomial.C ((p i).coeff a.val) * Polynomial.X ^ (N - w i - a.val)
        else 0
      have hq_eq : g =
          ∑ i : Fin d, Polynomial.aeval (combTInv C) (q i) * (combTInv C ^ (w i) * b i) := by
        have hg_mul : g = combTInv C ^ N * (combT C ^ N * g) := by
          rw [← mul_assoc, ← mul_pow, combTInv_mul_combT, one_pow, one_mul]
        rw [hg_mul, hpeq, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hwi : w i ≤ N
        · rw [aeval_eq_sum_fin (combT C) ((hp_deg i).2 hwi)]
          simp only [q, hwi, ↓reduceDIte, map_sum, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          simp only [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, Algebra.smul_def]
          have hpow : combTInv C ^ N * combT C ^ a.val =
              combTInv C ^ (N - w i - a.val) * combTInv C ^ (w i) := by
            have ha := a.isLt
            have h1 : combTInv C ^ N =
                combTInv C ^ (N - w i - a.val) * combTInv C ^ (w i) * combTInv C ^ a.val := by
              rw [← pow_add, ← pow_add]
              congr 1; omega
            rw [h1, mul_assoc, mul_assoc, ← mul_pow, combTInv_mul_combT, one_pow, mul_one]
          calc combTInv C ^ N * (algebraMap k _ ((p i).coeff a.val) * combT C ^ a.val * b i)
              = algebraMap k _ ((p i).coeff a.val) * (combTInv C ^ N * combT C ^ a.val) * b i := by
                ring
            _ = algebraMap k _ ((p i).coeff a.val) *
                  (combTInv C ^ (N - w i - a.val) * combTInv C ^ (w i)) * b i := by rw [hpow]
            _ = algebraMap k _ ((p i).coeff a.val) * combTInv C ^ (N - w i - a.val) *
                  (combTInv C ^ (w i) * b i) := by ring
        · simp only [q, hwi, ↓reduceDIte, (hp_deg i).1 (Nat.lt_of_not_ge hwi), map_zero,
            zero_mul, mul_zero]
      refine ⟨q, hq_eq, fun q' hq' ↦ ?_⟩
      let M : ℕ := Finset.univ.sup fun i : Fin d ↦ w i + (q' i - q i).natDegree
      have hM : ∀ i : Fin d, w i + (q' i - q i).natDegree ≤ M := fun i ↦
        Finset.le_sup (f := fun j : Fin d ↦ w j + (q' j - q j).natDegree) (Finset.mem_univ i)
      let rpoly : Fin d → k[X] := fun i ↦
        ∑ a : Fin (M - w i + 1),
          Polynomial.C ((q' i - q i).coeff a.val) * Polynomial.X ^ (M - w i - a.val)
      have hr0 : ∑ i : Fin d, Polynomial.aeval (combT C) (rpoly i) * b i = 0 := by
        have hdiff : ∑ i : Fin d,
            Polynomial.aeval (combTInv C) (q' i - q i) * (combTInv C ^ (w i) * b i) = 0 := by
          simp only [map_sub, sub_mul, Finset.sum_sub_distrib, ← hq', ← hq_eq, sub_self]
        have hmul0 := congrArg (combT C ^ M * ·) hdiff
        rw [mul_zero, Finset.mul_sum] at hmul0
        rw [← hmul0]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hdeg : (q' i - q i).natDegree ≤ M - w i := by have := hM i; omega
        rw [aeval_eq_sum_fin (combTInv C) hdeg, map_sum, Finset.sum_mul, Finset.sum_mul,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        simp only [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, Algebra.smul_def]
        have hpow : combT C ^ M * (combTInv C ^ a.val * combTInv C ^ (w i)) =
            combT C ^ (M - w i - a.val) := by
          have ha := a.isLt
          have hMi := hM i
          have h1 : combT C ^ M =
              combT C ^ (M - w i - a.val) * combT C ^ (a.val + w i) := by
            rw [← pow_add]; congr 1; omega
          rw [← pow_add, h1, mul_assoc, ← mul_pow, combT_mul_combTInv, one_pow, mul_one]
        calc algebraMap k _ ((q' i - q i).coeff a.val) * combT C ^ (M - w i - a.val) * b i
            = algebraMap k _ ((q' i - q i).coeff a.val) *
                (combT C ^ M * (combTInv C ^ a.val * combTInv C ^ (w i))) * b i := by rw [hpow]
          _ = combT C ^ M * (algebraMap k _ ((q' i - q i).coeff a.val) * combTInv C ^ a.val *
                (combTInv C ^ (w i) * b i)) := by ring
      have hri0 := hpoly_unique rpoly hr0
      funext i
      apply sub_eq_zero.mp
      ext m
      rw [Polynomial.coeff_zero]
      by_cases hm : m ≤ M - w i
      · have hrc := congrArg (fun P : k[X] ↦ P.coeff (M - w i - m)) (hri0 i)
        simp only [rpoly, finset_sum_coeff, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_pow, Polynomial.coeff_zero] at hrc
        rw [Finset.sum_eq_single ⟨m, by omega⟩] at hrc
        · simpa using hrc
        · intro a _ ha
          have ha_lt := a.isLt
          have hMi := hM i
          have hne : M - w i - m ≠ M - w i - a.val := by
            intro heq; exact ha (Fin.ext (by dsimp only; omega))
          simp [hne]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      · have hlt : (q' i - q i).natDegree < m := by have := hM i; omega
        exact Polynomial.coeff_eq_zero_of_natDegree_lt hlt
    · rintro ⟨q, rfl, _⟩
      refine (combChart1 C).sum_mem fun i _ ↦ (combChart1 C).mul_mem ?_ (hb_mem i).2
      rw [aeval_eq_sum_fin (combTInv C) le_rfl]
      exact (combChart1 C).sum_mem fun a _ ↦
        (combChart1 C).smul_mem ((combChart1 C).pow_mem (combTInv_mem_combChart1 C) _) _
  -- Extract structure constants `c i j l` by expanding `b i * b j ∈ combSections C (w i + w j)`.
  have hmul_exp : ∀ i j : Fin d, ∃ c_ij : Fin d → k[X],
      (∀ l, (w i + w j < w l → c_ij l = 0) ∧
        (w l ≤ w i + w j → (c_ij l).natDegree ≤ w i + w j - w l)) ∧
      b i * b j = ∑ l : Fin d, Polynomial.aeval (combT C) (c_ij l) * b l := fun i j ↦ by
    obtain ⟨c_ij, hc_ij, _⟩ := (hsec_char (w i + w j) (b i * b j)).mp
      (combSections_mul_mem C (hb_mem i) (hb_mem j))
    exact ⟨c_ij, hc_ij⟩
  choose c hc_deg hc_eq using hmul_exp
  exact ⟨b, c, hb0, hb1, hb_mem, hsec_char, hchart0_char, hchart1_char,
    fun i j l ↦ hc_deg i j l, hc_eq⟩

end BirkhoffSplitting

section CombQuadricRank

variable {k : Type*} [Field k]

/-- The quadratic multiplication map `Sym² H⁰(C₀, 𝒪(1)) → H⁰(C₀, 𝒪(2))` sending a
quadric `Q` to `∑ p, Q p • quadricEvalVec (combCoord C) p`. -/
noncomputable def combQuadricMulMap {r s : ℕ} (C : RationalComb k r s) :
    Quadric k r →ₗ[k] (Fin (s + 1) → RatFunc k) where
  toFun Q := ∑ p : Sym2 (Fin (r + 1)), Q p • quadricEvalVec (combCoord C) p
  map_add' Q₁ Q₂ := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' a Q := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, RingHom.id_apply]

/-- The quadratic multiplication map `combQuadricMulMap C` lands in the degree-`2` global
section space `combSections C 2`. -/
theorem combQuadricMulMap_mem_combSections_two {r s : ℕ} (C : RationalComb k r s)
    (Q : Quadric k r) :
    combQuadricMulMap C Q ∈ combSections C 2 := by
  dsimp only [combQuadricMulMap, LinearMap.coe_mk, AddHom.coe_mk]
  refine Submodule.sum_mem (combSections C 2) fun p _ ↦ Submodule.smul_mem _ _ ?_
  induction p using Sym2.ind with
  | _ a b =>
    simpa [quadricEvalVec_mk] using
      combSections_mul_mem C (combCoord_mem_combSections_one C a)
        (combCoord_mem_combSections_one C b)

/-- Over a field of characteristic zero, the kernel of the algebraic quadratic multiplication map
`combQuadricMulMap C` equals the geometric quadric kernel `C.quadricKer`. -/
theorem ker_combQuadricMulMap [CharZero k] {r s : ℕ} (C : RationalComb k r s) :
    LinearMap.ker (combQuadricMulMap C) = C.quadricKer := by
  classical
  ext Q
  rw [LinearMap.mem_ker, RationalComb.mem_quadricKer_iff]
  constructor
  · intro hQ α
    let pts : Fin (2 * r + 1) → k := fun n ↦ (n.val : k)
    have hpts_inj : Function.Injective pts := fun a b h ↦ Fin.ext (Nat.cast_injective h)
    refine evalQuadric_curve_eq_zero_of_samples_snd (C.comp α) Q pts hpts_inj fun n ↦ ?_
    have hα := congrFun hQ α
    simp only [combQuadricMulMap, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply,
      Pi.smul_apply, Pi.zero_apply] at hα
    have hF0 := RatFunc.algebraMap_ne_zero (compF_ne_zero C α)
    let P : k[X] :=
      ∑ p : Sym2 (Fin (r + 1)), Polynomial.C (Q p) * quadricEvalVec (compPoly C α) p
    have hP_rf : algebraMap k[X] (RatFunc k) P / (algebraMap k[X] (RatFunc k) (compF C α)) ^ 2 =
        0 := by
      rw [← hα]
      simp only [P, map_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      induction p using Sym2.ind with
      | _ a b =>
        simp only [quadricEvalVec_mk, Pi.mul_apply, combCoord_apply, map_mul, Algebra.smul_def, sq]
        change (algebraMap k (RatFunc k) (Q s(a, b)) *
            (algebraMap k[X] (RatFunc k) (compPoly C α a) *
              algebraMap k[X] (RatFunc k) (compPoly C α b))) /
            (algebraMap k[X] (RatFunc k) (compF C α) *
              algebraMap k[X] (RatFunc k) (compF C α)) = _
        ring
    have hP0 : P = 0 := RatFunc.algebraMap_injective k
      (by simpa using (div_eq_zero_iff.mp hP_rf).resolve_right (pow_ne_zero 2 hF0))
    have hev : (Polynomial.evalRingHom (pts n)) P = 0 := by rw [hP0, map_zero]
    simp only [P, map_sum, map_mul, Polynomial.coe_evalRingHom, Polynomial.eval_C] at hev
    rw [evalQuadric_def, ← hev]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    congr 1
    induction p using Sym2.ind with
    | _ a b => simp [quadricEvalVec_mk]
  · intro hQ
    ext α
    simp only [combQuadricMulMap, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply,
      Pi.smul_apply, Pi.zero_apply]
    let P : k[X] :=
      ∑ p : Sym2 (Fin (r + 1)), Polynomial.C (Q p) * quadricEvalVec (compPoly C α) p
    have hP0 : P = 0 := by
      by_contra hne
      have hdeg : P.natDegree ≤ 2 * r := by
        refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun p _ ↦ ?_
        refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
        induction p using Sym2.ind with
        | _ a b =>
          simp only [quadricEvalVec_mk]
          exact Polynomial.natDegree_mul_le.trans
            (by have := natDegree_compPoly_le C α a; have := natDegree_compPoly_le C α b; omega)
      have hev : ∀ z : k, P.eval z = 0 := fun z ↦ by
        change (Polynomial.evalRingHom z) P = 0
        simp only [P, map_sum, map_mul, Polynomial.coe_evalRingHom, Polynomial.eval_C]
        have h := hQ α 1 z
        rw [evalQuadric_def] at h
        rw [← h]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        congr 1
        induction p using Sym2.ind with
        | _ a b => simp [quadricEvalVec_mk]
      let pts : Fin (2 * r + 1) → k := fun n ↦ (n.val : k)
      have hpts_inj : Function.Injective pts := fun a b h ↦ Fin.ext (Nat.cast_injective h)
      have hsub : (Finset.univ.image pts).val ⊆ P.roots := by
        intro x hx
        rw [Finset.mem_val, Finset.mem_image] at hx
        obtain ⟨n, _, rfl⟩ := hx
        exact (Polynomial.mem_roots hne).mpr (Polynomial.IsRoot.def.mpr (hev (pts n)))
      have hcard : (Finset.univ.image pts).card ≤ P.roots.card :=
        Multiset.card_le_card ((Multiset.le_iff_subset (Finset.univ.image pts).nodup).mpr hsub)
      rw [Finset.card_image_of_injective _ hpts_inj, Finset.card_fin] at hcard
      have := Polynomial.card_roots' P
      omega
    have hsum_eq : ∑ p : Sym2 (Fin (r + 1)), Q p • (quadricEvalVec (combCoord C) p α) =
        algebraMap k[X] (RatFunc k) P / (algebraMap k[X] (RatFunc k) (compF C α)) ^ 2 := by
      simp only [P, map_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      induction p using Sym2.ind with
      | _ a b =>
        simp only [quadricEvalVec_mk, Pi.mul_apply, combCoord_apply, map_mul, Algebra.smul_def, sq]
        change _ = (algebraMap k (RatFunc k) (Q s(a, b)) *
            (algebraMap k[X] (RatFunc k) (compPoly C α a) *
              algebraMap k[X] (RatFunc k) (compPoly C α b))) /
            (algebraMap k[X] (RatFunc k) (compF C α) *
              algebraMap k[X] (RatFunc k) (compF C α))
        ring
    rw [hsum_eq, hP0, map_zero, zero_div]

/-- Maximal quadric rank lower bound on an aligned nodal rational comb over a field of
characteristic zero: for `2 ≤ r`, the image of `combQuadricMulMap C` has `k`-dimension at least
`min ((r + 2).choose 2) (2 * khoslaDegree r s + 1 - khoslaGenus r s)`. -/
theorem finrank_range_combQuadricMulMap_ge [CharZero k] {r s : ℕ}
    (hr : 2 ≤ r) (C : RationalComb k r s) :
    min ((r + 2).choose 2) (2 * khoslaDegree r s + 1 - khoslaGenus r s) ≤
      Module.finrank k (LinearMap.range (combQuadricMulMap C)) := by
  have hrank := LinearMap.finrank_range_add_finrank_ker (combQuadricMulMap C)
  rw [Module.finrank_pi, Sym2.card, Fintype.card_fin, show r + 1 + 1 = r + 2 by omega,
    ker_combQuadricMulMap C] at hrank
  have hker_le : Module.finrank k C.quadricKer ≤ r.choose 2 - s * (r - 1) := C.quadricKer_le
  have hchoose : (r + 2).choose 2 = r.choose 2 + (2 * r + 1) := by
    have h1 : (r + 2).choose 2 = (r + 1) + (r + 1).choose 2 := by
      simpa [add_assoc] using Nat.choose_succ_succ (r + 1) 1
    have h2 : (r + 1).choose 2 = r + r.choose 2 := by
      simpa using Nat.choose_succ_succ r 1
    omega
  have h2d : 2 * khoslaDegree r s + 1 - khoslaGenus r s = (2 * r + 1) + s * (r - 1) := by
    simp only [khoslaDegree_def, khoslaGenus_def]
    have hmul : s * (r - 1) + s = r * s := by
      rw [mul_comm, ← add_one_mul, Nat.sub_add_cancel (by omega)]
    omega
  by_cases hcase : r.choose 2 ≤ s * (r - 1)
  · have h0 : Module.finrank k C.quadricKer = 0 := by omega
    have hrk : Module.finrank k (LinearMap.range (combQuadricMulMap C)) = (r + 2).choose 2 := by
      omega
    rw [hrk]
    exact min_le_left _ _
  · have hrk : (2 * r + 1) + s * (r - 1) ≤
        Module.finrank k (LinearMap.range (combQuadricMulMap C)) := by omega
    rw [← h2d] at hrk
    exact le_trans (min_le_right _ _) hrk

end CombQuadricRank

end AlgebraicGeometry
