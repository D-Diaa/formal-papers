module

public import PaperLib.NumberTheory.LocalField.LubinTateColemanSeries.ColemanNormOperator
public import TauCeti.NumberTheory.LocalField.Padic

/-!
# Coleman Norm Evaluations on the Cyclotomic Frobenius Series

Over `ℚ_[p]` with uniformizer `π = (p : 𝒪[ℚ_[p]])` and the cyclotomic Frobenius series
`f(T) = (1 + T)^p - 1` (`FrobeniusSeries.cyclotomic 𝒪[ℚ_[p]] p`), this module computes the
Coleman multiplicative norm `colemanNorm` over any compatible nonarchimedean local field
`K / ℚ_[p]` and establishes the `(1 + T)`-power basis over `substSubalgebra`:

1. `basis_one_add_X`: `{1, 1 + T, ..., (1 + T)^(p - 1)}` is a free `substSubalgebra h hh0`-basis
   of `A⟦T⟧` whenever `h(0) = 0` and `h(T) ≡ T^p (mod 𝔪_A)`.
2. `colemanNorm_cyclotomic_X`: `N_f(T) = (-1)^(p+1) • T` for every prime `p`.
3. `colemanNorm_cyclotomic_X_of_odd`: `N_f(T) = T` for every odd prime `p`.
4. `colemanNorm_cyclotomic_neg_X`: `N_f(-T) = -T` for every prime `p` (including `p = 2`).
5. `colemanNorm_cyclotomic_X_two`: `N_f(T) = -T` when `p = 2`.
6. `colemanNorm_cyclotomic_unitRatio`: `N_f(((1 + T)^a - 1) / T) = ((1 + T)^a - 1) / T` written as
   `∑ j ∈ Finset.range a, (1 + T)^j`, for every `a ≥ 1` with `¬ p ∣ a`.

All results are proved under standard Lean axioms.

## Main definitions

No new public definitions are introduced; this module establishes basis and norm identities for
`PaperLib.LubinTate.substSubalgebra`, `PaperLib.LubinTate.colemanNorm`, and
`FrobeniusSeries.cyclotomic`.

## Main results

* `PaperLib.LubinTate.basis_one_add_X`: `{1, 1 + T, ..., (1 + T)^(p - 1)}` forms a free
  `substSubalgebra h hh0`-module basis of `A⟦T⟧`.
* `PaperLib.LubinTate.colemanNorm_cyclotomic_X`: `N_f(T) = (-1)^(p + 1) • T` for every prime `p`.
* `PaperLib.LubinTate.colemanNorm_cyclotomic_X_of_odd`: `N_f(T) = T` for every odd prime `p`.
* `PaperLib.LubinTate.colemanNorm_cyclotomic_neg_X`: `N_f(-T) = -T` for every prime `p`.
* `PaperLib.LubinTate.colemanNorm_cyclotomic_X_two`: `N_f(T) = -T` when `p = 2`.
* `PaperLib.LubinTate.colemanNorm_cyclotomic_unitRatio`:
  `N_f(∑ j ∈ Finset.range a, (1 + T)^j) = ∑ j ∈ Finset.range a, (1 + T)^j` for every `a ≥ 1`
  with `¬ p ∣ a`.

## References

* J. Coates and A. Wiles, *On the conjecture of Birch and Swinnerton-Dyer*, Invent. Math. 39
  (1977), 223--251.
* R. F. Coleman, *Division values of local fields*, Invent. Math. 53 (1979), 91--116.
* S. Lang, *Cyclotomic Fields I and II*, GTM 121, Springer-Verlag, 1990, Ch. 13.
* K. Rubin, *Euler Systems*, Ann. of Math. Stud. 147, Princeton Univ. Press, 2000, Appendix B.
-/

public section

namespace PaperLib.LubinTate

open ValuativeRel IsLocalRing IsNonarchimedeanLocalField
open scoped Finset

section Helpers

private lemma cyclotomic_series_constantCoeff {A : Type*} [CommRing A] (p : ℕ) :
    ((1 + PowerSeries.X : PowerSeries A) ^ p - 1).constantCoeff = 0 := by
  simp

private lemma cyclotomic_series_ne_zero {A : Type*} [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] {p : ℕ} {h : PowerSeries A}
    (hhmod : PowerSeries.map (residue A) h = PowerSeries.X ^ p) : h ≠ 0 := by
  intro h0
  have hres := congrArg (PowerSeries.map (residue A)) h0
  rw [hhmod, map_zero] at hres
  have hc := congrArg (PowerSeries.coeff p) hres
  simp [PowerSeries.coeff_X_pow] at hc

private lemma perm_eq_of_eq_on_compl {α : Type*} (σ τ : Equiv.Perm α) (a : α)
    (hcompl : ∀ x : α, x ≠ a → σ x = τ x) : σ = τ := by
  ext x
  by_cases hxa : x = a
  · subst hxa
    by_contra hne
    obtain ⟨y, hy⟩ := τ.surjective (σ x)
    have hyx : y ≠ x := fun hy_eq ↦ hne (hy_eq ▸ hy.symm)
    have hxy : σ y = τ y := hcompl y hyx
    rw [hy] at hxy
    exact hyx (σ.injective hxy)
  · exact hcompl x hxa

private lemma neg_one_pow_sub_one {A : Type*} [CommRing A] {p : ℕ} (hp : p.Prime) :
    (-1 : A) ^ (p - 1) = (-1 : A) ^ (p + 1) := by
  have hp1 : p + 1 = (p - 1) + 2 := by have := hp.pos; omega
  rw [hp1, pow_add, neg_one_sq, mul_one]

private lemma units_neg_one_pow_smul_eq {A : Type*} [CommRing A] {h : PowerSeries A}
    (hh0 : h.constantCoeff = 0) {n : ℕ} (s : substSubalgebra h hh0) :
    (((-1 : ℤˣ) ^ n • s : substSubalgebra h hh0) : PowerSeries A) =
      (-1 : A) ^ n • (s : PowerSeries A) := by
  change (substSubalgebra h hh0).val (((-1 : ℤˣ) ^ n) • s) = (-1 : A) ^ n • (s : PowerSeries A)
  rw [Units.smul_def, map_zsmul, zsmul_eq_mul, Units.val_pow_eq_pow_val, Units.val_neg,
    Units.val_one, Int.cast_pow, Int.cast_neg, Int.cast_one, Algebra.smul_def]
  simp

private lemma finset_sum_finsupp_apply {ι S : Type*} [AddCommMonoid S]
    (s : Finset ι) (fn : ι → (ι →₀ S)) (i : ι) :
    (∑ x ∈ s, fn x) i = ∑ x ∈ s, fn x i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha => simp [Finset.sum_insert ha]

private lemma norm_X_cyclotomic {A : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [IsAdicComplete (maximalIdeal A) A] {p : ℕ} [NeZero p] (hp : p.Prime)
    (hhmod : PowerSeries.map (residue A) ((1 + PowerSeries.X : PowerSeries A) ^ p - 1) =
      PowerSeries.X ^ p) :
    (Algebra.norm (substSubalgebra ((1 + PowerSeries.X : PowerSeries A) ^ p - 1)
      (cyclotomic_series_constantCoeff (A := A) p)) (PowerSeries.X : PowerSeries A) :
        PowerSeries A) =
      (-1 : A) ^ (p + 1) • ((1 + PowerSeries.X : PowerSeries A) ^ p - 1) := by
  let R := PowerSeries A
  let h : R := (1 + PowerSeries.X : R) ^ p - 1
  let hh0 : h.constantCoeff = 0 := cyclotomic_series_constantCoeff (A := A) p
  let S := substSubalgebra h hh0
  let b := substBasis hp.pos hh0 hhmod
  let M := Algebra.leftMulMatrix b (PowerSeries.X : R)
  let jLast : Fin p := ⟨p - 1, Nat.sub_lt hp.pos one_pos⟩
  have hX_mem : h ∈ S := ⟨PowerSeries.X, by
    simpa [PowerSeries.coe_substAlgHom] using PowerSeries.subst_X (.of_constantCoeff_zero' hh0)⟩
  let hS : S := ⟨h, hX_mem⟩
  have hM_lt : ∀ (i j : Fin p), (j : ℕ) + 1 < p →
      M i j = if i = finRotate p j then 1 else 0 := by
    intro i j hj
    have hrot : finRotate p j = ⟨(j : ℕ) + 1, hj⟩ := by
      apply Fin.ext
      rw [finRotate_apply, Fin.val_add, Fin.val_one' p, Nat.mod_eq_of_lt hp.one_lt,
        Nat.mod_eq_of_lt hj]
    have hmul : (PowerSeries.X : R) * b j = b (finRotate p j) := by
      rw [substBasis_apply, substBasis_apply, hrot, ← pow_succ']
    have hcoeff : M i j = b.repr ((PowerSeries.X : R) * b j) i := by
      dsimp only [M]
      rw [Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply]
      rfl
    simp only [hcoeff, hmul, b.repr_self, Finsupp.single_apply, eq_comm]
  have hrot_last : finRotate p jLast = 0 := by
    apply Fin.ext
    rw [finRotate_apply, Fin.val_add, Fin.val_one' p, Nat.mod_eq_of_lt hp.one_lt,
      show (jLast : ℕ) = p - 1 from rfl, Nat.sub_add_cancel hp.pos, Nat.mod_self, Fin.val_zero]
  have hXp_decomp : (PowerSeries.X : R) ^ p =
      ∑ i : Fin p, (if i = 0 then hS else -((p.choose (i : ℕ) : ℕ) : S)) • b i := by
    let c : Fin p → S := fun i ↦ if i = 0 then hS else -((p.choose (i : ℕ) : ℕ) : S)
    have hsplit : ∑ i : Fin p, c i • b i =
        c 0 • b 0 + ∑ i ∈ Finset.univ.erase (0 : Fin p), c i • b i :=
      (Finset.add_sum_erase Finset.univ (fun i ↦ c i • b i) (Finset.mem_univ 0)).symm
    have h0 : c 0 • b 0 = h := by simp [c, hS, b, substBasis_apply, Algebra.smul_def]
    have herase : ∑ i ∈ Finset.univ.erase (0 : Fin p), c i • b i =
        -(∑ i ∈ Finset.univ.erase (0 : Fin p), (p.choose (i : ℕ) : R) *
          (PowerSeries.X : R) ^ (i : ℕ)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi0 : i ≠ 0 := (Finset.mem_erase.1 hi).1
      change (c i : R) * b i = -((p.choose (i : ℕ) : R) * (PowerSeries.X : R) ^ (i : ℕ))
      simp [c, hi0, b, substBasis_apply]
    have hbin : (PowerSeries.X + 1 : R) ^ p =
        (PowerSeries.X : R) ^ p + 1 +
          ∑ i ∈ Finset.univ.erase (0 : Fin p), (p.choose (i : ℕ) : R) *
            (PowerSeries.X : R) ^ (i : ℕ) := by
      rw [add_pow, Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, mul_one, one_pow,
        mul_one, ← Fin.sum_univ_eq_sum_range,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin p))]
      have hterm0 : (PowerSeries.X : R) ^ ((0 : Fin p) : ℕ) * (1 : R) ^ (p - ((0 : Fin p) : ℕ)) *
          (p.choose ((0 : Fin p) : ℕ) : R) = 1 := by simp
      have hrest : ∑ i ∈ Finset.univ.erase (0 : Fin p),
          (PowerSeries.X : R) ^ (i : ℕ) * (1 : R) ^ (p - (i : ℕ)) * (p.choose (i : ℕ) : R) =
          ∑ i ∈ Finset.univ.erase (0 : Fin p),
            (p.choose (i : ℕ) : R) * (PowerSeries.X : R) ^ (i : ℕ) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [one_pow, mul_one, mul_comm]
      rw [hterm0, hrest]
      ring
    rw [hsplit, h0, herase, show h = (PowerSeries.X + 1 : R) ^ p - 1 by
      dsimp [h]; rw [add_comm (1 : R) PowerSeries.X], hbin]
    ring
  have hM_last : ∀ i : Fin p, M i jLast =
      if i = 0 then hS else -((p.choose (i : ℕ) : ℕ) : S) := by
    intro i
    have hmul : (PowerSeries.X : R) * b jLast = (PowerSeries.X : R) ^ p := by
      rw [substBasis_apply, show (jLast : ℕ) = p - 1 from rfl, ← pow_succ',
        Nat.sub_add_cancel hp.pos]
    have hcoeff : M i jLast = b.repr ((PowerSeries.X : R) * b jLast) i := by
      dsimp only [M]
      rw [Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply]
      rfl
    rw [hcoeff, hmul, hXp_decomp, map_sum, finset_sum_finsupp_apply]
    simp only [map_smul, Module.Basis.repr_self, Finsupp.coe_smul, Pi.smul_apply,
      Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hdet_eq : M.det = Equiv.Perm.sign (finRotate p) • ∏ j : Fin p, M (finRotate p j) j := by
    rw [Matrix.det_apply]
    refine Finset.sum_eq_single (finRotate p) ?_ (fun hm ↦ False.elim (hm (Finset.mem_univ _)))
    intro σ _ hne
    have hne_lt : ∃ j : Fin p, (j : ℕ) + 1 < p ∧ σ j ≠ finRotate p j := by
      by_contra hno
      push Not at hno
      apply hne
      refine perm_eq_of_eq_on_compl σ (finRotate p) jLast fun j hj ↦ ?_
      have hj_lt : (j : ℕ) + 1 < p := by
        have hval : (j : ℕ) ≠ p - 1 := fun hval ↦ hj (Fin.ext hval)
        omega
      exact hno j hj_lt
    obtain ⟨j, hj_lt, hj_ne⟩ := hne_lt
    have hzero : M (σ j) j = 0 := by
      rw [hM_lt (σ j) j hj_lt]
      exact ite_eq_right_iff.mpr fun heq ↦ False.elim (hj_ne heq)
    have hprod0 : (∏ i : Fin p, M (σ i) i) = 0 := Finset.prod_eq_zero (Finset.mem_univ j) hzero
    rw [hprod0, smul_zero]
  have hprod : ∏ j : Fin p, M (finRotate p j) j = hS := by
    rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ M (finRotate p j) j) (Finset.mem_univ jLast)]
    have h1 : M (finRotate p jLast) jLast = hS := by rw [hrot_last, hM_last]; simp
    have h2 : ∏ j ∈ Finset.univ.erase jLast, M (finRotate p j) j = 1 := by
      refine Finset.prod_eq_one fun j hj ↦ ?_
      have hj_ne : j ≠ jLast := (Finset.mem_erase.1 hj).1
      have hj_lt : (j : ℕ) + 1 < p := by
        have hval : (j : ℕ) ≠ p - 1 := fun hval ↦ hj_ne (Fin.ext hval)
        omega
      rw [hM_lt (finRotate p j) j hj_lt]
      simp
    rw [h1, h2, mul_one]
  rw [Algebra.norm_eq_matrix_det b PowerSeries.X, hdet_eq, hprod, sign_finRotate,
    units_neg_one_pow_smul_eq hh0 hS, neg_one_pow_sub_one hp]

private lemma finRotate_pow_apply {p : ℕ} [NeZero p] (k : ℕ) (j : Fin p) :
    ((finRotate p) ^ k) j = j + Fin.ofNat p k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, finRotate_apply, add_assoc]
    congr 1
    apply Fin.ext
    rw [Fin.val_add, Fin.val_ofNat, Fin.val_ofNat, Fin.val_one' p, Nat.add_mod_mod,
      Nat.mod_add_mod]

private lemma sum_div_eq_of_perm {p : ℕ} (hp : 0 < p) (a : ℕ)
    (σ : Equiv.Perm (Fin p)) (hσ : ∀ j : Fin p, (σ j : ℕ) = ((j : ℕ) + a) % p) :
    ∑ j : Fin p, ((j : ℕ) + a) / p = a := by
  have hsum : ∑ j : Fin p, (p * (((j : ℕ) + a) / p) + (σ j : ℕ)) =
      ∑ j : Fin p, ((j : ℕ) + a) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [hσ j, Nat.div_add_mod]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    Equiv.sum_comp σ (fun i : Fin p ↦ (i : ℕ))] at hsum
  exact Nat.eq_of_mul_eq_mul_left hp (by omega)

end Helpers

/-- Given a complete discrete valuation ring `A`, a prime `p`, and a power series `h ∈ A⟦T⟧` with
`h(0) = 0` and `h(T) ≡ T^p (mod 𝔪_A)`, the shifted powers `{1, 1 + T, ..., (1 + T)^(p - 1)}` form a
free `substSubalgebra h hh0`-module basis of `A⟦T⟧`. -/
theorem basis_one_add_X {A : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [IsAdicComplete (maximalIdeal A) A] {p : ℕ} (hp : p.Prime)
    {h : PowerSeries A} (hh0 : h.constantCoeff = 0)
    (hhmod : PowerSeries.map (residue A) h = PowerSeries.X ^ p) :
    ∃ b' : Module.Basis (Fin p) (substSubalgebra h hh0) (PowerSeries A),
      ∀ j : Fin p, b' j = (1 + PowerSeries.X : PowerSeries A) ^ (j : ℕ) := by
  classical
  let R := PowerSeries A
  let S := substSubalgebra h hh0
  let b := substBasis hp.pos hh0 hhmod
  let Y : R := 1 + PowerSeries.X
  let v : Fin p → R := fun j ↦ Y ^ (j : ℕ)
  have hli : LinearIndependent S v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra hne
    push Not at hne
    let s : Finset (Fin p) := Finset.univ.filter fun j ↦ c j ≠ 0
    have hs : s.Nonempty := by
      obtain ⟨j, hj⟩ := hne
      exact ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩⟩
    let j₀ : Fin p := s.max' hs
    have hj₀_ne : c j₀ ≠ 0 := (Finset.mem_filter.1 (Finset.max'_mem s hs)).2
    have hv_decomp : ∀ j : Fin p,
        v j = ∑ k : Fin p, ((j.val.choose (k : ℕ) : ℕ) : S) • b k := by
      intro j
      dsimp [v, Y]
      rw [add_comm (1 : R) PowerSeries.X, add_pow]
      have hsub : ∑ m ∈ Finset.range ((j : ℕ) + 1),
          (PowerSeries.X : R) ^ m * (1 : R) ^ ((j : ℕ) - m) * (j.val.choose m : R) =
          ∑ m ∈ Finset.range p, (j.val.choose m : R) * (PowerSeries.X : R) ^ m := by
        rw [Finset.sum_subset (Finset.range_mono j.isLt)]
        · refine Finset.sum_congr rfl fun m _ ↦ by rw [one_pow, mul_one, mul_comm]
        · intro m _ hm_not
          rw [Finset.mem_range, not_lt] at hm_not
          rw [Nat.choose_eq_zero_of_lt hm_not, Nat.cast_zero, mul_zero]
      rw [hsub, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul, substBasis_apply]
    have hrepr : ∀ j : Fin p, b.repr (v j) j₀ = ((j.val.choose (j₀ : ℕ) : ℕ) : S) := by
      intro j
      rw [hv_decomp j, map_sum, finset_sum_finsupp_apply]
      simp only [map_smul, Module.Basis.repr_self, Finsupp.coe_smul, Pi.smul_apply,
        Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hsum0 : b.repr (∑ j : Fin p, c j • v j) j₀ = 0 := by
      rw [hc, map_zero, Finsupp.zero_apply]
    rw [map_sum, finset_sum_finsupp_apply] at hsum0
    have hterm : ∀ j : Fin p,
        (c j • b.repr (v j)) j₀ = if j = j₀ then c j₀ else 0 := by
      intro j
      rw [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, hrepr j]
      rcases lt_trichotomy j j₀ with hj_lt | rfl | hj_gt
      · simp [Nat.choose_eq_zero_of_lt hj_lt, hj_lt.ne]
      · simp
      · have hj_not : j ∉ s := fun hm ↦ (Finset.le_max' s j hm).not_gt hj_gt
        have hcj0 : c j = 0 := by
          by_contra hne'
          exact hj_not (Finset.mem_filter.2 ⟨Finset.mem_univ j, hne'⟩)
        simp [hcj0, hj_gt.ne']
    simp_rw [map_smul, hterm] at hsum0
    rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ j₀)] at hsum0
    exact hj₀_ne hsum0
  have hsp : Submodule.span S (Set.range v) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ Submodule.span S (Set.range b) := by rw [b.span_eq]; trivial
    refine Submodule.span_le.2 ?_ hx
    rintro _ ⟨i, rfl⟩
    have hbi : b i = (Y - 1 : R) ^ (i : ℕ) := by
      rw [substBasis_apply]; dsimp [Y]; rw [add_sub_cancel_left]
    rw [hbi, sub_pow]
    refine Submodule.sum_mem _ fun k hk ↦ ?_
    have hkp : k < p := lt_of_le_of_lt (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)) i.isLt
    let kFin : Fin p := ⟨k, hkp⟩
    have hterm_eq : (-1 : R) ^ (k + (i : ℕ)) * Y ^ k * (1 : R) ^ ((i : ℕ) - k) *
        ((i : ℕ).choose k : R) =
        ((((-1 : ℤ) ^ (k + (i : ℕ)) * ((i : ℕ).choose k : ℤ) : ℤ) : S)) • v kFin := by
      rw [one_pow, mul_one, Int.cast_smul_eq_zsmul, zsmul_eq_mul, Int.cast_mul, Int.cast_pow,
        Int.cast_neg, Int.cast_one, Int.cast_natCast]
      change _ = _ * Y ^ k
      ring
    rw [hterm_eq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨kFin, rfl⟩)
  exact ⟨Module.Basis.mk hli (le_of_eq hsp.symm), fun _ ↦ by simp only [Module.Basis.coe_mk]; rfl⟩

section Helpers

private lemma perm_classify_and_sign {p a : ℕ} [NeZero p] (hp : p.Prime) (hpa : ¬ p ∣ a) :
    let σ : Equiv.Perm (Fin p) := (finRotate p) ^ a
    (∀ j : Fin p, σ j ≠ j) ∧
    (∀ τ : Equiv.Perm (Fin p), (∀ j : Fin p, τ j = σ j ∨ τ j = j) → τ = 1 ∨ τ = σ) ∧
    Equiv.Perm.sign σ = (-1 : ℤˣ) ^ (p + 1) := by
  intro σ
  have hσ_ne : ∀ j : Fin p, σ j ≠ j := by
    intro j hj
    rw [finRotate_pow_apply] at hj
    have ha0 : Fin.ofNat p a = 0 := add_eq_left.1 hj
    have hmod : a % p = 0 := by simpa [Fin.ext_iff, Fin.val_ofNat] using ha0
    exact hpa (Nat.dvd_of_mod_eq_zero hmod)
  have hτ_cases : ∀ τ : Equiv.Perm (Fin p),
      (∀ j : Fin p, τ j = σ j ∨ τ j = j) → τ = 1 ∨ τ = σ := by
    intro τ hτ
    by_cases hfix : ∃ j₀ : Fin p, τ j₀ = j₀
    · obtain ⟨j₀, hj₀⟩ := hfix
      have hstep : ∀ j : Fin p, τ j = j → τ (σ j) = σ j := by
        intro j hj
        let x := τ.symm (σ j)
        have htx : τ x = σ j := τ.apply_symm_apply (σ j)
        rcases hτ x with hx_sig | hx_id
        · have hxj : x = j := σ.injective (hx_sig ▸ htx)
          exact False.elim (hσ_ne j (by rw [← htx, hxj, hj]))
        · have hxj : x = σ j := hx_id.symm.trans htx
          rw [← hxj, hx_id]
      have hpow : ∀ k : ℕ, τ ((σ ^ k) j₀) = (σ ^ k) j₀ := fun k ↦ by
        induction k with
        | zero => simpa using hj₀
        | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact hstep _ ih
      obtain ⟨u, _, hu⟩ := Nat.exists_mul_mod_eq_one_of_coprime
        (hp.coprime_iff_not_dvd.2 hpa).symm hp.one_lt
      refine Or.inl (Equiv.ext fun i ↦ ?_)
      let m : ℕ := (i - j₀ : Fin p).val
      have hm_eq : (σ ^ (u * m)) j₀ = i := by
        rw [show σ ^ (u * m) = (finRotate p) ^ (a * (u * m)) by dsimp [σ]; rw [← pow_mul],
          finRotate_pow_apply]
        have hcast : Fin.ofNat p (a * (u * m)) = i - j₀ := by
          apply Fin.ext
          rw [Fin.val_ofNat, ← mul_assoc, Nat.mul_mod, hu, one_mul, Nat.mod_mod,
            Nat.mod_eq_of_lt (i - j₀).isLt]
        rw [hcast, add_sub_cancel]
      exact (hm_eq ▸ hpow (u * m))
    · refine Or.inr (Equiv.ext fun j ↦ (hτ j).resolve_right fun hj ↦ hfix ⟨j, hj⟩)
  have hσ_sign : Equiv.Perm.sign σ = (-1 : ℤˣ) ^ (p + 1) := by
    dsimp [σ]
    rw [map_pow, sign_finRotate]
    rcases hp.eq_two_or_odd with rfl | _
    · have ha_odd : Odd a := Nat.odd_iff.2 (by have : ¬ 2 ∣ a := hpa; omega)
      rw [show (2 - 1 : ℕ) = 1 from rfl, pow_one, ha_odd.neg_one_pow]
      decide
    · have hp_ge : 1 ≤ p := hp.pos
      have h1 : Even (p - 1) := ⟨(p - 1) / 2, by omega⟩
      have h2 : Even (p + 1) := ⟨(p + 1) / 2, by omega⟩
      rw [h1.neg_one_pow, one_pow, h2.neg_one_pow]
  exact ⟨hσ_ne, hτ_cases, hσ_sign⟩

private lemma norm_Y_pow_sub_one_cyclotomic {A : Type*} [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] [IsAdicComplete (maximalIdeal A) A] {p : ℕ} [NeZero p]
    (hp : p.Prime)
    (hhmod : PowerSeries.map (residue A) ((1 + PowerSeries.X : PowerSeries A) ^ p - 1) =
      PowerSeries.X ^ p)
    {a : ℕ} (hpa : ¬ p ∣ a) :
    (Algebra.norm (substSubalgebra ((1 + PowerSeries.X : PowerSeries A) ^ p - 1)
      (cyclotomic_series_constantCoeff (A := A) p))
      ((1 + PowerSeries.X : PowerSeries A) ^ a - 1) : PowerSeries A) =
      (-1 : A) ^ (p + 1) • (((1 + (1 + PowerSeries.X : PowerSeries A) ^ p - 1) :
        PowerSeries A) ^ a - 1) := by
  let R := PowerSeries A
  let h : R := (1 + PowerSeries.X : R) ^ p - 1
  let hh0 : h.constantCoeff = 0 := cyclotomic_series_constantCoeff (A := A) p
  let S := substSubalgebra h hh0
  let Y : R := 1 + PowerSeries.X
  obtain ⟨b', hb'⟩ := basis_one_add_X hp hh0 hhmod
  let σ : Equiv.Perm (Fin p) := (finRotate p) ^ a
  obtain ⟨hσ_ne, hτ_cases, hσ_sign⟩ := perm_classify_and_sign hp hpa
  have hσ_val : ∀ j : Fin p, (σ j : ℕ) = ((j : ℕ) + a) % p := fun j ↦ by
    dsimp [σ]
    rw [finRotate_pow_apply, Fin.val_add, Fin.val_ofNat, Nat.add_mod_mod]
  have hη_mem : 1 + h ∈ S := S.add_mem S.one_mem ⟨PowerSeries.X, by
    simpa [PowerSeries.coe_substAlgHom] using
      PowerSeries.subst_X (R := A) (.of_constantCoeff_zero' hh0)⟩
  let η : S := ⟨1 + h, hη_mem⟩
  have hYp : Y ^ p = (η : R) := by
    change (1 + PowerSeries.X : R) ^ p = 1 + ((1 + PowerSeries.X : R) ^ p - 1)
    ring
  let M := Algebra.leftMulMatrix b' (Y ^ a - 1)
  have hM_entry : ∀ i j : Fin p,
      M i j = (if i = σ j then η ^ (((j : ℕ) + a) / p) else 0) - (if i = j then 1 else 0) := by
    intro i j
    have hmul : (Y ^ a - 1) * b' j =
        η ^ (((j : ℕ) + a) / p) • b' (σ j) - (1 : S) • b' j := by
      rw [hb' j, hb' (σ j), sub_mul, one_mul, ← pow_add, add_comm a (j : ℕ)]
      have hdiv : ((j : ℕ) + a) = p * (((j : ℕ) + a) / p) + (σ j : ℕ) := by
        rw [hσ_val j, Nat.div_add_mod]
      conv_lhs => arg 1; rw [hdiv, pow_add, pow_mul, hYp]
      rw [Algebra.smul_def, Algebra.smul_def]
      change (η : R) ^ (((j : ℕ) + a) / p) * Y ^ (σ j : ℕ) - Y ^ (j : ℕ) =
        ((η ^ (((j : ℕ) + a) / p) : S) : R) * Y ^ (σ j : ℕ) - ((1 : S) : R) * Y ^ (j : ℕ)
      rw [SubmonoidClass.coe_pow, OneMemClass.coe_one, one_mul]
    have hcoeff : M i j = b'.repr ((Y ^ a - 1) * b' j) i := by
      dsimp only [M]
      rw [Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply]
      rfl
    simp only [hcoeff, hmul, map_sub, map_smul, b'.repr_self, Finsupp.coe_sub, Pi.sub_apply,
      Finsupp.coe_smul, Pi.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero, eq_comm]
  have h1_ne_σ : (1 : Equiv.Perm (Fin p)) ≠ σ := fun h1 ↦
    hσ_ne 0 (congrArg (fun τ : Equiv.Perm (Fin p) ↦ τ 0) h1).symm
  have hdet_eq : M.det = Equiv.Perm.sign (1 : Equiv.Perm (Fin p)) • (∏ j : Fin p, M j j) +
      Equiv.Perm.sign σ • (∏ j : Fin p, M (σ j) j) := by
    rw [Matrix.det_apply]
    have hsub : Finset.sum Finset.univ
          (fun τ : Equiv.Perm (Fin p) ↦ Equiv.Perm.sign τ • ∏ j : Fin p, M (τ j) j) =
        Finset.sum ({1, σ} : Finset (Equiv.Perm (Fin p)))
          (fun τ : Equiv.Perm (Fin p) ↦ Equiv.Perm.sign τ • ∏ j : Fin p, M (τ j) j) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun τ _ hτ_not ↦ ?_
      have hne1 : τ ≠ 1 := fun h1 ↦ hτ_not (by simp [h1])
      have hneσ : τ ≠ σ := fun hσ' ↦ hτ_not (by simp [hσ'])
      have hnot_all : ¬ ∀ j : Fin p, τ j = σ j ∨ τ j = j := fun hall ↦
        (hτ_cases τ hall).elim hne1 hneσ
      push Not at hnot_all
      obtain ⟨j, hjσ, hjj⟩ := hnot_all
      have hM0 : M (τ j) j = 0 := by
        rw [hM_entry (τ j) j, ite_eq_right_iff.mpr fun h ↦ False.elim (hjσ h),
          ite_eq_right_iff.mpr fun h ↦ False.elim (hjj h), sub_zero]
      have hprod0 : (∏ i : Fin p, M (τ i) i) = 0 := Finset.prod_eq_zero (Finset.mem_univ j) hM0
      rw [hprod0, smul_zero]
    rw [hsub, Finset.sum_pair h1_ne_σ]
    simp
  have hprod1 : ∏ j : Fin p, M j j = (-1 : S) ^ p := by
    have hterm : ∀ j : Fin p, M j j = -1 := fun j ↦ by
      rw [hM_entry j j, ite_eq_right_iff.mpr fun h ↦ False.elim ((hσ_ne j).symm h),
        ite_eq_left rfl, zero_sub]
    simp_rw [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hprodσ : ∏ j : Fin p, M (σ j) j = η ^ a := by
    have hterm : ∀ j : Fin p, M (σ j) j = η ^ (((j : ℕ) + a) / p) := fun j ↦ by
      rw [hM_entry (σ j) j, ite_eq_left rfl,
        ite_eq_right_iff.mpr fun h ↦ False.elim (hσ_ne j h), sub_zero]
    simp_rw [hterm, Finset.prod_pow_eq_pow_sum, sum_div_eq_of_perm hp.pos a σ hσ_val]
  rw [Algebra.norm_eq_matrix_det b' (Y ^ a - 1), hdet_eq, map_one, one_smul, hprod1, hprodσ,
    hσ_sign, AddMemClass.coe_add, units_neg_one_pow_smul_eq hh0 (η ^ a),
    SubmonoidClass.coe_pow, SubmonoidClass.coe_pow, Subalgebra.coe_neg, OneMemClass.coe_one]
  have h1h : (1 + (1 + PowerSeries.X : R) ^ p - 1 : R) = (η : R) := by
    change 1 + (1 + PowerSeries.X : R) ^ p - 1 = 1 + ((1 + PowerSeries.X : R) ^ p - 1)
    ring
  rw [h1h, show (-1 : R) ^ p = -((-1 : R) ^ (p + 1)) by rw [pow_succ, mul_neg_one, neg_neg]]
  simp only [Algebra.smul_def, map_neg, map_pow, map_one]
  ring

private lemma coe_algebra_norm_substSubalgebra_congr {A : Type*} [CommRing A]
    {h₁ h₂ : PowerSeries A} (hh : h₁ = h₂) (hh₁ : h₁.constantCoeff = 0)
    (hh₂ : h₂.constantCoeff = 0) (g : PowerSeries A) :
    ((Algebra.norm (substSubalgebra h₁ hh₁) g : substSubalgebra h₁ hh₁) : PowerSeries A) =
      ((Algebra.norm (substSubalgebra h₂ hh₂) g : substSubalgebra h₂ hh₂) : PowerSeries A) := by
  subst hh
  rfl

end Helpers

/-- For any prime `p`, any compatible nonarchimedean local field `K / ℚ_[p]`, and the cyclotomic
Frobenius series `f(T) = (1 + T)^p - 1` over `ℤ_[p]`, `colemanNorm` sends `T` to
`(-1)^(p + 1) • T`. -/
theorem colemanNorm_cyclotomic_X {p : ℕ} [Fact p.Prime]
    (hπ : Irreducible (p : 𝒪[ℚ_[p]])) (hchar : CharP 𝓀[ℚ_[p]] p)
    (hcard : Nat.card 𝓀[ℚ_[p]] = p ^ 1)
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Algebra ℚ_[p] K] [ValuativeExtension ℚ_[p] K] :
    colemanNorm hπ hchar hcard (FrobeniusSeries.cyclotomic 𝒪[ℚ_[p]] p) K PowerSeries.X =
      (-1 : 𝒪[K]) ^ (p + 1) • PowerSeries.X := by
  have hp : p.Prime := Fact.out
  have _ : NeZero p := ⟨hp.ne_zero⟩
  have _ : IsAdicComplete 𝓂[K] 𝒪[K] := isAdicComplete_maximalIdeal_integerRing
  let f := FrobeniusSeries.cyclotomic 𝒪[ℚ_[p]] p
  let h : PowerSeries 𝒪[K] := f.toPowerSeries.map (algebraMap 𝒪[ℚ_[p]] 𝒪[K])
  have hh_eq : h = (1 + PowerSeries.X : PowerSeries 𝒪[K]) ^ p - 1 := by
    dsimp [h, f]
    rw [FrobeniusSeries.cyclotomic_toPowerSeries, map_sub, map_pow, map_add, map_one,
      PowerSeries.map_X]
  have hh0 : h.constantCoeff = 0 := map_algebraMap_f_constantCoeff f
  have hhmod : PowerSeries.map (residue 𝒪[K]) h = PowerSeries.X ^ p := by
    simpa only [pow_one] using map_residue_map_algebraMap_f (L := K) hπ f
  have hsub : PowerSeries.HasSubst h := .of_constantCoeff_zero' hh0
  apply PowerSeries.substAlgHom_injective hsub (cyclotomic_series_ne_zero hhmod)
  have hnorm := norm_X_cyclotomic (A := 𝒪[K]) hp (by simpa only [← hh_eq] using hhmod)
  rw [PowerSeries.coe_substAlgHom hsub, colemanNorm_subst,
    coe_algebra_norm_substSubalgebra_congr hh_eq _ (cyclotomic_series_constantCoeff p), hnorm,
    ← hh_eq, ← PowerSeries.coe_substAlgHom hsub, map_smul, PowerSeries.coe_substAlgHom,
    PowerSeries.subst_X hsub]

/-- For any odd prime `p`, `colemanNorm` for the cyclotomic Frobenius series fixes `T`. -/
theorem colemanNorm_cyclotomic_X_of_odd {p : ℕ} [Fact p.Prime]
    (hπ : Irreducible (p : 𝒪[ℚ_[p]])) (hchar : CharP 𝓀[ℚ_[p]] p)
    (hcard : Nat.card 𝓀[ℚ_[p]] = p ^ 1)
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Algebra ℚ_[p] K] [ValuativeExtension ℚ_[p] K]
    (hp : Odd p) :
    colemanNorm hπ hchar hcard (FrobeniusSeries.cyclotomic 𝒪[ℚ_[p]] p) K PowerSeries.X =
      PowerSeries.X := by
  rw [colemanNorm_cyclotomic_X, hp.add_one.neg_one_pow, one_smul]

/-- For every prime `p` (including `p = 2`), `colemanNorm` for the cyclotomic Frobenius series
fixes `-T`. -/
theorem colemanNorm_cyclotomic_neg_X {p : ℕ} [Fact p.Prime]
    (hπ : Irreducible (p : 𝒪[ℚ_[p]])) (hchar : CharP 𝓀[ℚ_[p]] p)
    (hcard : Nat.card 𝓀[ℚ_[p]] = p ^ 1)
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Algebra ℚ_[p] K] [ValuativeExtension ℚ_[p] K] :
    colemanNorm hπ hchar hcard (FrobeniusSeries.cyclotomic 𝒪[ℚ_[p]] p) K (-PowerSeries.X) =
      -PowerSeries.X := by
  have hneg : (-PowerSeries.X : PowerSeries 𝒪[K]) =
      PowerSeries.C (-1 : 𝒪[K]) * PowerSeries.X := by
    rw [map_neg, map_one, neg_one_mul]
  rw [hneg, map_mul, colemanNorm_C, colemanNorm_cyclotomic_X, pow_one, Algebra.smul_def,
    ← PowerSeries.C_eq_algebraMap, ← mul_assoc, ← map_mul PowerSeries.C,
    ← pow_add, show p + (p + 1) = 2 * p + 1 by omega]
  have hodd : Odd (2 * p + 1) := ⟨p, rfl⟩
  rw [hodd.neg_one_pow, map_neg, map_one, neg_one_mul]

/-- For `p = 2`, `colemanNorm` for the cyclotomic Frobenius series sends `T` to `-T`. -/
theorem colemanNorm_cyclotomic_X_two
    (hπ : Irreducible (2 : 𝒪[ℚ_[2]])) (hchar : CharP 𝓀[ℚ_[2]] 2)
    (hcard : Nat.card 𝓀[ℚ_[2]] = 2 ^ 1)
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Algebra ℚ_[2] K] [ValuativeExtension ℚ_[2] K] :
    colemanNorm hπ hchar hcard (FrobeniusSeries.cyclotomic 𝒪[ℚ_[2]] 2) K PowerSeries.X =
      -PowerSeries.X := by
  rw [colemanNorm_cyclotomic_X, show (-1 : 𝒪[K]) ^ (2 + 1) = -1 by norm_num, neg_one_smul]

/-- For any prime `p` and any `a ≥ 1` with `¬ p ∣ a`, `colemanNorm` for the cyclotomic Frobenius
series fixes `∑ j ∈ Finset.range a, (1 + T)^j = ((1 + T)^a - 1) / T`. -/
theorem colemanNorm_cyclotomic_unitRatio {p : ℕ} [Fact p.Prime]
    (hπ : Irreducible (p : 𝒪[ℚ_[p]])) (hchar : CharP 𝓀[ℚ_[p]] p)
    (hcard : Nat.card 𝓀[ℚ_[p]] = p ^ 1)
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Algebra ℚ_[p] K] [ValuativeExtension ℚ_[p] K]
    (a : ℕ) (_ha : 1 ≤ a) (hpa : ¬ p ∣ a) :
    colemanNorm hπ hchar hcard (FrobeniusSeries.cyclotomic 𝒪[ℚ_[p]] p) K
        (∑ j ∈ Finset.range a, (1 + PowerSeries.X) ^ j) =
      ∑ j ∈ Finset.range a, (1 + PowerSeries.X) ^ j := by
  have hp : p.Prime := Fact.out
  have _ : NeZero p := ⟨hp.ne_zero⟩
  have _ : IsAdicComplete 𝓂[K] 𝒪[K] := isAdicComplete_maximalIdeal_integerRing
  let f := FrobeniusSeries.cyclotomic 𝒪[ℚ_[p]] p
  let h : PowerSeries 𝒪[K] := f.toPowerSeries.map (algebraMap 𝒪[ℚ_[p]] 𝒪[K])
  have hh_eq : h = (1 + PowerSeries.X : PowerSeries 𝒪[K]) ^ p - 1 := by
    dsimp [h, f]
    rw [FrobeniusSeries.cyclotomic_toPowerSeries, map_sub, map_pow, map_add, map_one,
      PowerSeries.map_X]
  have hh0 : h.constantCoeff = 0 := map_algebraMap_f_constantCoeff f
  have hhmod : PowerSeries.map (residue 𝒪[K]) h = PowerSeries.X ^ p := by
    simpa only [pow_one] using map_residue_map_algebraMap_f (L := K) hπ f
  have hsub : PowerSeries.HasSubst h := .of_constantCoeff_zero' hh0
  have hnorm_num :
      colemanNorm hπ hchar hcard f K ((1 + PowerSeries.X : PowerSeries 𝒪[K]) ^ a - 1) =
        (-1 : 𝒪[K]) ^ (p + 1) • ((1 + PowerSeries.X : PowerSeries 𝒪[K]) ^ a - 1) := by
    apply PowerSeries.substAlgHom_injective hsub (cyclotomic_series_ne_zero hhmod)
    have hnorm := norm_Y_pow_sub_one_cyclotomic (A := 𝒪[K]) hp
      (by simpa only [← hh_eq] using hhmod) hpa
    rw [PowerSeries.coe_substAlgHom hsub, colemanNorm_subst,
      coe_algebra_norm_substSubalgebra_congr hh_eq _ (cyclotomic_series_constantCoeff p), hnorm,
      ← PowerSeries.coe_substAlgHom hsub, map_smul, map_sub, map_pow, map_add, map_one,
      PowerSeries.coe_substAlgHom, PowerSeries.subst_X hsub, hh_eq, add_sub_assoc]
  have hgeom : (∑ j ∈ Finset.range a, (1 + PowerSeries.X : PowerSeries 𝒪[K]) ^ j) *
      PowerSeries.X = (1 + PowerSeries.X : PowerSeries 𝒪[K]) ^ a - 1 := by
    have hg := geom_sum_mul (1 + PowerSeries.X : PowerSeries 𝒪[K]) a
    rwa [add_sub_cancel_left] at hg
  have hmul := congrArg (colemanNorm hπ hchar hcard f K) hgeom
  rw [map_mul, colemanNorm_cyclotomic_X, hnorm_num, ← hgeom, ← Algebra.mul_smul_comm] at hmul
  have hnz : (-1 : 𝒪[K]) ^ (p + 1) • (PowerSeries.X : PowerSeries 𝒪[K]) ≠ 0 := by
    rw [Algebra.smul_def, ← PowerSeries.C_eq_algebraMap]
    refine mul_ne_zero (fun h0 ↦ ?_) PowerSeries.X_ne_zero
    have hc := congrArg PowerSeries.constantCoeff h0
    rw [PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_zero] at hc
    exact (IsUnit.ne_zero ((isUnit_one.neg).pow (p + 1))) hc
  exact mul_right_cancel₀ hnz hmul

end PaperLib.LubinTate
