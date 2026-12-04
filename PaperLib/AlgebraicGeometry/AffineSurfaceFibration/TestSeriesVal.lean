module

public import PaperLib.AlgebraicGeometry.AffineSurfaceFibration.PuiseuxChar

import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Test-Series Valuation and Characteristic Orbit Polynomials

This module builds the rational test-series machinery used in the proof of the
Abhyankar–Moh–Suzuki degree divisibility theorem:

1. **Test-series embedding (`emb`)**: Embeds `HahnSeries ℤ K` into
   `HahnSeries ℚ (Polynomial K)` via `j ↦ (j : ℚ)` and `c ↦ C c`, together with order,
   leading-coefficient, non-cancellation (`hahn_sum_distinct_Z_deg`), and truncation
   (`truncLt`) lemmas.
2. **Lagrange valuation preservation (`eval₂_polyIsSigmaInv_of_lt_q`)**: Any nonzero
   `σ`-invariant polynomial `P` of `Y`-degree `< q_k = m / d_k` preserves order and has
   `Z`-degree `0` at any series `y` strictly closer to `Ȳ_k` than its Galois conjugates.
3. **Taylor min-affine valuation (`eval₂_order_eq_min_affine`)**: The order of
   `P.eval₂ (emb K) (emb K Yb + single t X)` is a finite minimum of rational affine
   functions of `t`.
4. **Characteristic orbit polynomials (`charPoly`) and `H_k`-adic `Z`-degree bound
   (`eval₂_Z_deg_lt_of_polyIsSigmaInv`)**: Establishes `Z`-degree `1` for `H_k(Y_t)`, the
   binomial lower bound `natDegree_add_pow_sub_pow_ge`, and the upper bound `< N` for any
   `σ`-invariant polynomial of degree `< N * q_k`.
-/

@[expose] public section

namespace AbhyankarMohSuzuki

open Polynomial

/-! ### 1. Basic helpers, embedding `HahnSeries ℤ K →+* HahnSeries ℚ K[Z]`, and truncations -/

private lemma hahn_leadingCoeff_single {Γ R : Type*} [LinearOrder Γ] [Zero Γ] [Zero R]
    {a : Γ} {c : R} (hc : c ≠ 0) :
    (HahnSeries.single a c).leadingCoeff = c := by
  rw [HahnSeries.leadingCoeff_eq, HahnSeries.order_single hc, HahnSeries.coeff_single_same]

lemma poly_natDegree_sum_lt {R ι : Type*} [Semiring R] {s : Finset ι} {f : ι → Polynomial R}
    {n : ℕ} (hn : 0 < n) (h : ∀ i ∈ s, (f i).natDegree < n) :
    (∑ i ∈ s, f i).natDegree < n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hn]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) ?_
    exact max_lt (h a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

lemma natDegree_sub_lt_of_monic_eq {R : Type*} [Ring R] [Nontrivial R]
    {P Q : Polynomial R} {d : ℕ} (hd : 0 < d) (hP : P.Monic) (hQ : Q.Monic)
    (hPd : P.natDegree = d) (hQd : Q.natDegree = d) :
    (P - Q).natDegree < d := by
  by_cases h0 : P - Q = 0
  · rw [h0, natDegree_zero]; exact hd
  · have hdeg_eq : P.degree = Q.degree := by
      rw [degree_eq_natDegree hP.ne_zero, degree_eq_natDegree hQ.ne_zero, hPd, hQd]
    have hlc_eq : P.leadingCoeff = Q.leadingCoeff := by
      rw [hP.leadingCoeff, hQ.leadingCoeff]
    have hlt := Polynomial.degree_sub_lt_left hdeg_eq hP.ne_zero hlc_eq
    rw [degree_eq_natDegree h0, degree_eq_natDegree hP.ne_zero, hPd] at hlt
    exact WithBot.coe_lt_coe.mp hlt

lemma withTop_sum_ne_top {Γ ι : Type*} [AddCommMonoid Γ] {s : Finset ι} {f : ι → WithTop Γ}
    (h : ∀ i ∈ s, f i ≠ ⊤) : ∑ i ∈ s, f i ≠ ⊤ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact WithTop.add_ne_top.mpr
      ⟨h a (Finset.mem_insert_self a s), ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)⟩

lemma not_dvd_sub_fin {n : ℕ} {a b : Fin n} (hne : a ≠ b) :
    ¬ ((n : ℤ) ∣ ((a.1 : ℤ) - (b.1 : ℤ))) := by
  intro hdvd
  have hdiff0 : (a.1 : ℤ) - (b.1 : ℤ) ≠ 0 := fun h0 ↦ hne (Fin.ext (by omega))
  have hpos : 0 < ((a.1 : ℤ) - (b.1 : ℤ)).natAbs := Int.natAbs_pos.mpr hdiff0
  have hle : n ≤ ((a.1 : ℤ) - (b.1 : ℤ)).natAbs :=
    Nat.le_of_dvd hpos (Int.natCast_dvd.mp hdvd)
  have hlt1 := a.2
  have hlt2 := b.2
  omega

/-- Functorial ring homomorphism `HahnSeries.map` induced by a ring homomorphism `f : R →+* S`. -/
noncomputable def hahnMapRingHom {Γ R S : Type*} [AddCommMonoid Γ] [PartialOrder Γ]
    [IsOrderedCancelAddMonoid Γ] [Semiring R] [Semiring S] (f : R →+* S) :
    HahnSeries Γ R →+* HahnSeries Γ S where
  toFun x := x.map f
  map_one' := HahnSeries.map_one f.toMonoidWithZeroHom
  map_mul' _ _ := HahnSeries.map_mul f.toNonUnitalRingHom
  map_zero' := HahnSeries.map_zero f.toZeroHom
  map_add' _ _ := HahnSeries.map_add f.toAddMonoidHom

/-- Ring embedding `HahnSeries ℤ K →+* HahnSeries ℚ (Polynomial K)` sending `u^j` to `u^(j:ℚ)`
and coefficients `c : K` to constants `C c : Polynomial K`. -/
noncomputable def emb (K : Type*) [CommSemiring K] :
    HahnSeries ℤ K →+* HahnSeries ℚ (Polynomial K) :=
  (hahnMapRingHom (Polynomial.C : K →+* Polynomial K)).comp
    (HahnSeries.embDomainRingHom (Int.castAddHom ℚ) Int.cast_injective fun _ _ ↦ Int.cast_le)

@[simp]
lemma emb_coeff_int {K : Type*} [CommSemiring K] (f : HahnSeries ℤ K) (j : ℤ) :
    (emb K f).coeff (j : ℚ) = C (f.coeff j) := by
  exact congrArg C (HahnSeries.embDomain_coeff (a := j))

lemma emb_coeff_of_not_int {K : Type*} [CommSemiring K] (f : HahnSeries ℤ K) {q : ℚ}
    (hq : ∀ j : ℤ, (j : ℚ) ≠ q) : (emb K f).coeff q = 0 := by
  have hnotmem : q ∉ Set.range (Int.castAddHom ℚ) := by
    rintro ⟨j, hj⟩
    exact hq j hj
  exact (congrArg C (HahnSeries.embDomain_of_notMem_range hnotmem)).trans (map_zero C)

lemma emb_injective (K : Type*) [CommSemiring K] : Function.Injective (emb K) := by
  intro f g hfg
  ext j
  have hc := congrArg (fun x : HahnSeries ℚ (Polynomial K) ↦ x.coeff (j : ℚ)) hfg
  rw [emb_coeff_int, emb_coeff_int] at hc
  exact Polynomial.C_injective hc

@[simp]
lemma emb_eq_zero_iff {K : Type*} [CommSemiring K] {f : HahnSeries ℤ K} :
    emb K f = 0 ↔ f = 0 :=
  ⟨fun h ↦ emb_injective K (h.trans (map_zero _).symm), fun h ↦ by rw [h, map_zero]⟩

lemma emb_orderTop_of_ne_zero {K : Type*} [CommRing K] {f : HahnSeries ℤ K}
    (hf : f ≠ 0) :
    (emb K f).orderTop = ((f.order : ℚ) : WithTop ℚ) := by
  have hef : emb K f ≠ 0 := fun h ↦ hf (emb_eq_zero_iff.mp h)
  have hne_supp : (emb K f).support.Nonempty := HahnSeries.support_nonempty_iff.mpr hef
  have hmem : (f.order : ℚ) ∈ (emb K f).support := by
    rw [HahnSeries.mem_support, emb_coeff_int, ne_eq, Polynomial.C_eq_zero]
    rw [← HahnSeries.leadingCoeff_eq]
    exact HahnSeries.leadingCoeff_ne_zero.mpr hf
  have hmin : ∀ q ∈ (emb K f).support, (f.order : ℚ) ≤ q := by
    intro q hq
    rw [HahnSeries.mem_support] at hq
    by_cases hint : ∃ j : ℤ, (j : ℚ) = q
    · rcases hint with ⟨j, rfl⟩
      rw [emb_coeff_int, ne_eq, Polynomial.C_eq_zero] at hq
      have hle : f.order ≤ j := HahnSeries.order_le_of_coeff_ne_zero hq
      exact_mod_cast hle
    · push Not at hint
      exact (hq (emb_coeff_of_not_int f hint)).elim
  rw [HahnSeries.orderTop_of_ne_zero hef]
  congr 1
  exact le_antisymm ((emb K f).isWF_support.min_le hne_supp hmem)
    (hmin _ ((emb K f).isWF_support.min_mem hne_supp))

lemma emb_order {K : Type*} [CommRing K] {f : HahnSeries ℤ K} (hf : f ≠ 0) :
    (emb K f).order = (f.order : ℚ) :=
  hahn_order_eq_of_orderTop_eq (emb_orderTop_of_ne_zero hf)

lemma emb_leadingCoeff {K : Type*} [CommRing K] {f : HahnSeries ℤ K} (hf : f ≠ 0) :
    (emb K f).leadingCoeff = C f.leadingCoeff := by
  rw [HahnSeries.leadingCoeff_eq, emb_order hf, emb_coeff_int, HahnSeries.leadingCoeff_eq]

lemma hahn_orderTop_ge_iff {Γ R : Type*} [LinearOrder Γ] [Zero R] {x : HahnSeries Γ R} {a : Γ} :
    (a : WithTop Γ) ≤ x.orderTop ↔ ∀ g < a, x.coeff g = 0 := by
  constructor
  · intro h g hg
    by_contra hc
    have hle : x.orderTop ≤ (g : WithTop Γ) := HahnSeries.orderTop_le_of_coeff_ne_zero hc
    exact not_lt_of_ge (WithTop.coe_le_coe.mp (le_trans h hle)) hg
  · intro h
    by_cases hx : x = 0
    · rw [hx, HahnSeries.orderTop_zero]; exact le_top
    · rw [HahnSeries.orderTop_of_ne_zero hx, WithTop.coe_le_coe]
      by_contra hlt
      push Not at hlt
      have hmem := x.isWF_support.min_mem (HahnSeries.support_nonempty_iff.mpr hx)
      rw [HahnSeries.mem_support] at hmem
      exact hmem (h _ hlt)

lemma hahn_orderTop_gt_iff {Γ R : Type*} [LinearOrder Γ] [Zero R] {x : HahnSeries Γ R} {a : Γ} :
    (a : WithTop Γ) < x.orderTop ↔ ∀ g ≤ a, x.coeff g = 0 := by
  constructor
  · intro h g hg
    by_contra hc
    have hle : x.orderTop ≤ (g : WithTop Γ) := HahnSeries.orderTop_le_of_coeff_ne_zero hc
    exact not_le_of_gt (WithTop.coe_lt_coe.mp (lt_of_lt_of_le h hle)) hg
  · intro h
    by_cases hx : x = 0
    · rw [hx, HahnSeries.orderTop_zero]; exact WithTop.coe_lt_top a
    · rw [HahnSeries.orderTop_of_ne_zero hx, WithTop.coe_lt_coe]
      by_contra hle
      push Not at hle
      have hmem := x.isWF_support.min_mem (HahnSeries.support_nonempty_iff.mpr hx)
      rw [HahnSeries.mem_support] at hmem
      exact hmem (h _ hle)

lemma hahn_orderTop_eq_of_ge_and_coeff_ne {Γ R : Type*} [LinearOrder Γ] [Zero Γ] [Zero R]
    {x : HahnSeries Γ R} {a : Γ} (hge : (a : WithTop Γ) ≤ x.orderTop) (hc : x.coeff a ≠ 0) :
    x ≠ 0 ∧ x.orderTop = (a : WithTop Γ) ∧ x.order = a ∧ x.leadingCoeff = x.coeff a := by
  have hx : x ≠ 0 := fun h ↦ hc (by rw [h, HahnSeries.coeff_zero])
  have hot : x.orderTop = (a : WithTop Γ) :=
    le_antisymm (HahnSeries.orderTop_le_of_coeff_ne_zero hc) hge
  have hord : x.order = a := hahn_order_eq_of_orderTop_eq hot
  exact ⟨hx, hot, hord, by rw [HahnSeries.leadingCoeff_eq, hord]⟩

lemma hahn_orderTop_sum_ge {Γ R ι : Type*} [LinearOrder Γ] [AddCommMonoid R]
    (s : Finset ι) (f : ι → HahnSeries Γ R) (a : Γ)
    (h : ∀ i ∈ s, (a : WithTop Γ) ≤ (f i).orderTop) :
    (a : WithTop Γ) ≤ (∑ i ∈ s, f i).orderTop := by
  rw [hahn_orderTop_ge_iff]
  intro g hg
  rw [HahnSeries.coeff_sum]
  exact Finset.sum_eq_zero fun i hi ↦ (hahn_orderTop_ge_iff.mp (h i hi)) g hg

lemma hahn_orderTop_sum_gt {Γ R ι : Type*} [LinearOrder Γ] [AddCommMonoid R]
    (s : Finset ι) (f : ι → HahnSeries Γ R) (a : Γ)
    (h : ∀ i ∈ s, (a : WithTop Γ) < (f i).orderTop) :
    (a : WithTop Γ) < (∑ i ∈ s, f i).orderTop := by
  rw [hahn_orderTop_gt_iff]
  intro g hg
  rw [HahnSeries.coeff_sum]
  exact Finset.sum_eq_zero fun i hi ↦ (hahn_orderTop_gt_iff.mp (h i hi)) g hg

lemma hahn_orderTop_prod {Γ R ι : Type*} [AddCommGroup Γ] [LinearOrder Γ]
    [IsOrderedAddMonoid Γ] [CommRing R] [IsDomain R]
    (s : Finset ι) (f : ι → HahnSeries Γ R) :
    (∏ i ∈ s, f i).orderTop = ∑ i ∈ s, (f i).orderTop := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, HahnSeries.orderTop_mul, ih]

lemma hahn_leadingCoeff_prod {Γ R ι : Type*} [AddCommGroup Γ] [LinearOrder Γ]
    [IsOrderedAddMonoid Γ] [CommRing R] [IsDomain R]
    (s : Finset ι) (f : ι → HahnSeries Γ R) :
    (∏ i ∈ s, f i).leadingCoeff = ∏ i ∈ s, (f i).leadingCoeff := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, HahnSeries.leadingCoeff_mul, ih]

lemma hahn_orderTop_pow {Γ R : Type*} [AddCommGroup Γ] [LinearOrder Γ]
    [IsOrderedAddMonoid Γ] [CommRing R] [IsDomain R]
    (x : HahnSeries Γ R) (n : ℕ) :
    (x ^ n).orderTop = n • x.orderTop := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, HahnSeries.orderTop_mul, ih, succ_nsmul]

lemma hahn_leadingCoeff_pow {Γ R : Type*} [AddCommGroup Γ] [LinearOrder Γ]
    [IsOrderedAddMonoid Γ] [CommRing R] [IsDomain R]
    (x : HahnSeries Γ R) (n : ℕ) :
    (x ^ n).leadingCoeff = x.leadingCoeff ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, HahnSeries.leadingCoeff_mul, ih, pow_succ]

lemma hahn_coeff_mul_of_orderTop_ge {Γ R : Type*} [AddCommGroup Γ] [LinearOrder Γ]
    [IsOrderedAddMonoid Γ] [CommRing R] [IsDomain R]
    {x y : HahnSeries Γ R} {a b : Γ}
    (hx : (a : WithTop Γ) ≤ x.orderTop) (hy : (b : WithTop Γ) ≤ y.orderTop) :
    (x * y).coeff (a + b) = x.coeff a * y.coeff b := by
  by_cases hxa : x.coeff a = 0
  · have hxgt : (a : WithTop Γ) < x.orderTop := by
      rw [hahn_orderTop_gt_iff]
      intro g hg
      rcases eq_or_lt_of_le hg with rfl | hlt
      · exact hxa
      · exact hahn_orderTop_ge_iff.mp hx g hlt
    have hgt : ((a + b : Γ) : WithTop Γ) < (x * y).orderTop := by
      rw [HahnSeries.orderTop_mul, WithTop.coe_add]
      exact WithTop.add_lt_add_of_lt_of_le WithTop.coe_ne_top hxgt hy
    rw [hxa, zero_mul, hahn_orderTop_gt_iff.mp hgt (a + b) le_rfl]
  · by_cases hyb : y.coeff b = 0
    · have hygt : (b : WithTop Γ) < y.orderTop := by
        rw [hahn_orderTop_gt_iff]
        intro g hg
        rcases eq_or_lt_of_le hg with rfl | hlt
        · exact hyb
        · exact hahn_orderTop_ge_iff.mp hy g hlt
      have hgt : ((a + b : Γ) : WithTop Γ) < (x * y).orderTop := by
        rw [HahnSeries.orderTop_mul, WithTop.coe_add]
        exact WithTop.add_lt_add_of_le_of_lt WithTop.coe_ne_top hx hygt
      rw [hyb, mul_zero, hahn_orderTop_gt_iff.mp hgt (a + b) le_rfl]
    · obtain ⟨_, hxo, _, hxlc⟩ := hahn_orderTop_eq_of_ge_and_coeff_ne hx hxa
      obtain ⟨_, hyo, _, hylc⟩ := hahn_orderTop_eq_of_ge_and_coeff_ne hy hyb
      have hxy_ot : (x * y).orderTop = ((a + b : Γ) : WithTop Γ) := by
        rw [HahnSeries.orderTop_mul, hxo, hyo, ← WithTop.coe_add]
      have hxy_ord : (x * y).order = a + b := hahn_order_eq_of_orderTop_eq hxy_ot
      rw [← hxy_ord, ← HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_mul, hxlc, hylc]

lemma hahn_coeff_pow_of_orderTop_ge {Γ R : Type*} [AddCommGroup Γ] [LinearOrder Γ]
    [IsOrderedAddMonoid Γ] [CommRing R] [IsDomain R]
    {x : HahnSeries Γ R} {a : Γ} (hx : (a : WithTop Γ) ≤ x.orderTop) (n : ℕ) :
    ((n • a : Γ) : WithTop Γ) ≤ (x ^ n).orderTop ∧
    (x ^ n).coeff (n • a) = (x.coeff a) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hge : (((n + 1) • a : Γ) : WithTop Γ) ≤ (x ^ (n + 1)).orderTop := by
      rw [pow_succ, HahnSeries.orderTop_mul, succ_nsmul, WithTop.coe_add]
      exact add_le_add ih.1 hx
    refine ⟨hge, ?_⟩
    rw [pow_succ, succ_nsmul, hahn_coeff_mul_of_orderTop_ge ih.1 hx, ih.2, pow_succ]

/-- Key non-cancellation lemma: a sum of `HahnSeries ℚ (Polynomial K)` terms whose nonzero leading
coefficients have distinct `Z`-degrees `i.1` cannot cancel at its minimal order. -/
lemma hahn_sum_distinct_Z_deg {K : Type*} [Field K] {N : ℕ}
    (f : Fin N → HahnSeries ℚ (Polynomial K))
    (hdeg : ∀ i : Fin N, f i ≠ 0 → ((f i).leadingCoeff).natDegree = i.1)
    {S : Finset (Fin N)} (hS_mem : ∀ i, i ∈ S ↔ f i ≠ 0) (hS : S.Nonempty) :
    ∑ i : Fin N, f i ≠ 0 ∧
    (∑ i : Fin N, f i).order = S.inf' hS (fun i ↦ (f i).order) ∧
    ((∑ i : Fin N, f i).leadingCoeff).natDegree < N := by
  classical
  set W : ℚ := S.inf' hS fun i ↦ (f i).order
  have hge_all : ∀ i : Fin N, (W : WithTop ℚ) ≤ (f i).orderTop := by
    intro i
    by_cases h0 : f i = 0
    · rw [h0, HahnSeries.orderTop_zero]; exact le_top
    · have hiS : i ∈ S := (hS_mem i).mpr h0
      rw [HahnSeries.orderTop_of_ne_zero h0, ← HahnSeries.order_of_ne h0, WithTop.coe_le_coe]
      exact Finset.inf'_le (fun j ↦ (f j).order) hiS
  have hsum_ge : (W : WithTop ℚ) ≤ (∑ i : Fin N, f i).orderTop :=
    hahn_orderTop_sum_ge Finset.univ f W fun i _ ↦ hge_all i
  obtain ⟨i_min, hi_min_S, hi_min_eq⟩ := Finset.exists_mem_eq_inf' hS fun i ↦ (f i).order
  let T : Finset (Fin N) := S.filter fun i ↦ (f i).order = W
  have hT_ne : T.Nonempty := ⟨i_min, Finset.mem_filter.mpr ⟨hi_min_S, hi_min_eq.symm⟩⟩
  have hcoeff_sum : (∑ i : Fin N, f i).coeff W = ∑ i ∈ T, (f i).leadingCoeff := by
    rw [HahnSeries.coeff_sum]
    have hzero : ∀ i ∈ (Finset.univ : Finset (Fin N)), i ∉ T → (f i).coeff W = 0 := by
      intro i _ hiT
      by_cases h0 : f i = 0
      · rw [h0, HahnSeries.coeff_zero]
      · have hiS : i ∈ S := (hS_mem i).mpr h0
        have hneW : (f i).order ≠ W := fun h ↦ hiT (Finset.mem_filter.mpr ⟨hiS, h⟩)
        have hltW : W < (f i).order :=
          lt_of_le_of_ne (Finset.inf'_le (fun j ↦ (f j).order) hiS) hneW.symm
        have hgt_ot : (W : WithTop ℚ) < (f i).orderTop := by
          rw [HahnSeries.orderTop_of_ne_zero h0, ← HahnSeries.order_of_ne h0, WithTop.coe_lt_coe]
          exact hltW
        exact hahn_orderTop_gt_iff.mp hgt_ot W le_rfl
    rw [← Finset.sum_subset (Finset.subset_univ T) hzero]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [HahnSeries.leadingCoeff_eq, (Finset.mem_filter.mp hi).2]
  let i₀ : Fin N := T.max' hT_ne
  have hi₀_T : i₀ ∈ T := Finset.max'_mem T hT_ne
  have hi₀_ne : f i₀ ≠ 0 := (hS_mem i₀).mp (Finset.mem_filter.mp hi₀_T).1
  have hlc₀_ne : (f i₀).leadingCoeff ≠ 0 := HahnSeries.leadingCoeff_ne_zero.mpr hi₀_ne
  have hlc₀_deg : ((f i₀).leadingCoeff).natDegree = i₀.1 := hdeg i₀ hi₀_ne
  have hsum_coeff_deg :
      ((∑ i ∈ T, (f i).leadingCoeff).natDegree = i₀.1) ∧ (∑ i ∈ T, (f i).leadingCoeff ≠ 0) := by
    rw [← Finset.add_sum_erase T (fun i ↦ (f i).leadingCoeff) hi₀_T]
    by_cases he : T.erase i₀ = ∅
    · rw [he, Finset.sum_empty, add_zero]; exact ⟨hlc₀_deg, hlc₀_ne⟩
    · obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr he
      have hj_lt : j.1 < i₀.1 :=
        lt_of_le_of_ne (Finset.le_max' T j (Finset.mem_of_mem_erase hj))
          (fun h ↦ (Finset.ne_of_mem_erase hj) (Fin.ext h))
      have hrest_lt : (∑ i ∈ T.erase i₀, (f i).leadingCoeff).natDegree < i₀.1 := by
        refine poly_natDegree_sum_lt (by omega) fun i hi ↦ ?_
        have hi_ne : f i ≠ 0 :=
          (hS_mem i).mp (Finset.mem_filter.mp (Finset.mem_of_mem_erase hi)).1
        rw [hdeg i hi_ne]
        exact lt_of_le_of_ne (Finset.le_max' T i (Finset.mem_of_mem_erase hi))
          (fun h ↦ (Finset.ne_of_mem_erase hi) (Fin.ext h))
      have hdeg_add : ((f i₀).leadingCoeff + ∑ i ∈ T.erase i₀, (f i).leadingCoeff).natDegree =
          i₀.1 := by
        rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rwa [hlc₀_deg]), hlc₀_deg]
      refine ⟨hdeg_add, fun h0 ↦ ?_⟩
      rw [h0, Polynomial.natDegree_zero] at hdeg_add; omega
  have hcw_ne : (∑ i : Fin N, f i).coeff W ≠ 0 := by rw [hcoeff_sum]; exact hsum_coeff_deg.2
  obtain ⟨hsum_ne, _, hsum_ord, hsum_lc⟩ := hahn_orderTop_eq_of_ge_and_coeff_ne hsum_ge hcw_ne
  refine ⟨hsum_ne, hsum_ord, ?_⟩
  rw [hsum_lc, hcoeff_sum, hsum_coeff_deg.1]
  exact i₀.2

/-- Truncation of a Laurent series `f ∈ HahnSeries ℤ K` strictly below exponent `M : ℤ`. -/
noncomputable def truncLt {K : Type*} [Zero K] (f : HahnSeries ℤ K) (M : ℤ) :
    HahnSeries ℤ K where
  coeff j := if j < M then f.coeff j else 0
  isPWO_support' := f.isPWO_support.mono fun j hj ↦ by
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hj
    exact hj.2

@[simp]
lemma truncLt_coeff {K : Type*} [Zero K] (f : HahnSeries ℤ K) (M j : ℤ) :
    (truncLt f M).coeff j = if j < M then f.coeff j else 0 :=
  rfl

lemma sigmaAut_truncLt_eq_self {K : Type*} [Field K] {m d_k : ℕ} {ω : K}
    (hm : 0 < m) (hω : IsPrimitiveRoot ω m) (hd_dvd : d_k ∣ m)
    {Y₀ : HahnSeries ℤ K} {M : ℤ}
    (hdiv : ∀ j ∈ Y₀.support, j < M → (d_k : ℤ) ∣ j)
    {r : ℤ} (hr : ((m / d_k : ℕ) : ℤ) ∣ r) :
    sigmaAut ω (hω.ne_zero hm.ne') r (truncLt Y₀ M) = truncLt Y₀ M := by
  ext j
  rw [sigmaAut_coeff, truncLt_coeff]
  by_cases hj : j < M
  · simp only [hj, ite_true]
    by_cases hc : Y₀.coeff j = 0
    · simp [hc]
    · have hj_dvd : (d_k : ℤ) ∣ j := hdiv j ((HahnSeries.mem_support Y₀ j).mpr hc) hj
      rcases hr with ⟨a, rfl⟩
      rcases hj_dvd with ⟨b, rfl⟩
      have hm_dvd : (m : ℤ) ∣ ((m / d_k : ℕ) : ℤ) * a * ((d_k : ℤ) * b) := by
        refine ⟨a * b, ?_⟩
        have hmul : ((m / d_k : ℕ) : ℤ) * (d_k : ℤ) = (m : ℤ) := by
          exact_mod_cast Nat.div_mul_cancel hd_dvd
        calc ((m / d_k : ℕ) : ℤ) * a * ((d_k : ℤ) * b)
            = (((m / d_k : ℕ) : ℤ) * (d_k : ℤ)) * (a * b) := by ring
          _ = (m : ℤ) * (a * b) := by rw [hmul]
      rw [(hω.zpow_eq_one_iff_dvd _).mpr hm_dvd, one_mul]
  · simp [hj]

lemma order_sub_truncLt {K : Type*} [Field K] {Y₀ : HahnSeries ℤ K} {M : ℤ}
    (hM : M ∈ Y₀.support) :
    Y₀ - truncLt Y₀ M ≠ 0 ∧ (Y₀ - truncLt Y₀ M).orderTop = (M : WithTop ℤ) ∧
    (Y₀ - truncLt Y₀ M).order = M ∧ (Y₀ - truncLt Y₀ M).leadingCoeff = Y₀.coeff M := by
  have hge : (M : WithTop ℤ) ≤ (Y₀ - truncLt Y₀ M).orderTop := by
    rw [hahn_orderTop_ge_iff]
    intro j hj
    simp [truncLt_coeff, hj]
  have hc : (Y₀ - truncLt Y₀ M).coeff M = Y₀.coeff M := by simp [truncLt_coeff]
  have hne : (Y₀ - truncLt Y₀ M).coeff M ≠ 0 := by
    rw [hc]; exact (HahnSeries.mem_support Y₀ M).mp hM
  obtain ⟨h1, h2, h3, h4⟩ := hahn_orderTop_eq_of_ge_and_coeff_ne hge hne
  exact ⟨h1, h2, h3, h4.trans hc⟩

lemma order_truncLt_sub_sigmaAut {K : Type*} [Field K] {m h : ℕ} {ω : K}
    (hm : 0 < m) (hω : IsPrimitiveRoot ω m) {Y₀ : HahnSeries ℤ K}
    {d : Fin (h + 1) → ℕ} {M : Fin h → ℤ}
    (hd0 : d 0 = m)
    (hstep : ∀ i : Fin h, d i.succ ∣ d i.castSucc ∧ d i.succ < d i.castSucc)
    (hM : ∀ i : Fin h, M i ∈ Y₀.support ∧ ¬ ((d i.castSucc : ℤ) ∣ M i) ∧
      (∀ j ∈ Y₀.support, j < M i → (d i.castSucc : ℤ) ∣ j) ∧
      d i.succ = Nat.gcd (d i.castSucc) (M i).natAbs)
    (hmono : StrictMono M)
    {i k : Fin h} (hik : i < k) {r : ℤ}
    (hdvd : ((m / d i.castSucc : ℕ) : ℤ) ∣ r)
    (hndvd : ¬ (((m / d i.succ : ℕ) : ℤ) ∣ r)) :
    let hω0 := hω.ne_zero hm.ne'
    let Yb := truncLt Y₀ (M k)
    Yb - sigmaAut ω hω0 r Yb ≠ 0 ∧
    (Yb - sigmaAut ω hω0 r Yb).orderTop = (M i : WithTop ℤ) ∧
    (Yb - sigmaAut ω hω0 r Yb).order = M i ∧
    (Yb - sigmaAut ω hω0 r Yb).leadingCoeff = (Y₀ - sigmaAut ω hω0 r Y₀).leadingCoeff := by
  intro hω0 Yb
  have horig := order_sub_sigmaAut_eq_charExp hm hω hd0 hstep hM hdvd hndvd
  have hMi_lt : M i < M k := hmono hik
  have hge : (M i : WithTop ℤ) ≤ (Yb - sigmaAut ω hω0 r Yb).orderTop := by
    rw [hahn_orderTop_ge_iff]
    intro j hj
    have hj_k : j < M k := lt_trans hj hMi_lt
    have hot : ((M i : ℤ) : WithTop ℤ) ≤ (Y₀ - sigmaAut ω hω0 r Y₀).orderTop := by
      rw [HahnSeries.orderTop_of_ne_zero horig.1, ← HahnSeries.order_of_ne horig.1, horig.2]
    have h0 : (Y₀ - sigmaAut ω hω0 r Y₀).coeff j = 0 := hahn_orderTop_ge_iff.mp hot j hj
    simpa [Yb, HahnSeries.coeff_sub, sigmaAut_coeff, truncLt_coeff, hj_k] using h0
  have hc_eq : (Yb - sigmaAut ω hω0 r Yb).coeff (M i) =
      (Y₀ - sigmaAut ω hω0 r Y₀).coeff (M i) := by
    simp [Yb, HahnSeries.coeff_sub, sigmaAut_coeff, truncLt_coeff, hMi_lt]
  have hc_ne : (Yb - sigmaAut ω hω0 r Yb).coeff (M i) ≠ 0 := by
    rw [hc_eq, ← horig.2, ← HahnSeries.leadingCoeff_eq]
    exact HahnSeries.leadingCoeff_ne_zero.mpr horig.1
  obtain ⟨h1, h2, h3, h4⟩ := hahn_orderTop_eq_of_ge_and_coeff_ne hge hc_ne
  exact ⟨h1, h2, h3, by rw [h4, hc_eq, ← horig.2, HahnSeries.leadingCoeff_eq]⟩

/-! ### 2. Lagrange valuation preservation and Taylor min-affine formula -/

/-- Locate the unique `i < k` with `(m / d_i) ∣ r` and `¬ ((m / d_{i+1}) ∣ r)` when
`¬ ((m / d_k) ∣ r)`. -/
lemma exists_charIdx_of_not_dvd {m h : ℕ} {d : Fin (h + 1) → ℕ}
    (hm : 0 < m) (hd0 : d 0 = m) {k : Fin (h + 1)} {r : ℤ}
    (hndvd : ¬ (((m / d k : ℕ) : ℤ) ∣ r)) :
    ∃ i : Fin h, i.1 < k.1 ∧
      ((m / d i.castSucc : ℕ) : ℤ) ∣ r ∧ ¬ (((m / d i.succ : ℕ) : ℤ) ∣ r) := by
  by_contra hall
  push Not at hall
  have hind : ∀ t : ℕ, (ht : t ≤ k.1) → ((m / d ⟨t, by omega⟩ : ℕ) : ℤ) ∣ r := by
    intro t
    induction t with
    | zero =>
      intro _
      have hdiv1 : m / d ⟨0, by omega⟩ = 1 := by
        have h0 : (⟨0, by omega⟩ : Fin (h + 1)) = 0 := rfl
        rw [h0, hd0, Nat.div_self hm]
      rw [hdiv1, Nat.cast_one]
      exact one_dvd r
    | succ t ih =>
      intro ht
      have htk : t < k.1 := by omega
      exact hall ⟨t, by omega⟩ htk (ih (by omega))
  exact hndvd (hind k.1 le_rfl)

lemma div_dvd_div_of_le {m h : ℕ} {d : Fin (h + 1) → ℕ} (hm : 0 < m)
    (hd0 : d 0 = m) (hstep : ∀ i : Fin h, d i.succ ∣ d i.castSucc)
    {a b : Fin (h + 1)} (hab : a ≤ b) :
    m / d a ∣ m / d b := by
  have hda : d a ∣ m := hd0 ▸ dvd_of_le_chain hstep (Fin.zero_le a)
  have hdb : d b ∣ m := hd0 ▸ dvd_of_le_chain hstep (Fin.zero_le b)
  have hdb_pos : 0 < d b := Nat.pos_of_dvd_of_pos hdb hm
  rcases dvd_of_le_chain hstep hab with ⟨c, hc⟩
  refine ⟨c, ?_⟩
  apply mul_right_cancel₀ hdb_pos.ne'
  calc (m / d b) * d b = m := Nat.div_mul_cancel hdb
    _ = (m / d a) * d a := (Nat.div_mul_cancel hda).symm
    _ = (m / d a) * c * d b := by rw [hc]; ring

/-- Unified Lagrange valuation lemma: if `P ∈ (HahnSeries ℤ K)[Y]` is nonzero, `σ`-invariant,
and of degree `< q_k` (`q_k = m / d_k`), and `y ∈ HahnSeries ℚ K[Z]` satisfies
`(emb(α_0 - α_r)).orderTop < (y - emb α_0).orderTop` for all `r ≠ 0`, then `P(y)` is nonzero with
the same `orderTop` and `leadingCoeff` as `emb (P.eval (α 0))`. -/
lemma eval₂_polyIsSigmaInv_of_lt_q {K : Type*} [Field K] {m h : ℕ} {ω : K}
    (hm : 0 < m) (hω : IsPrimitiveRoot ω m) {Y₀ : HahnSeries ℤ K}
    {d : Fin (h + 1) → ℕ} {M : Fin h → ℤ}
    (hd0 : d 0 = m)
    (hstep : ∀ i : Fin h, d i.succ ∣ d i.castSucc ∧ d i.succ < d i.castSucc)
    (hM : ∀ i : Fin h, M i ∈ Y₀.support ∧ ¬ ((d i.castSucc : ℤ) ∣ M i) ∧
      (∀ j ∈ Y₀.support, j < M i → (d i.castSucc : ℤ) ∣ j) ∧
      d i.succ = Nat.gcd (d i.castSucc) (M i).natAbs)
    (hmono : StrictMono M)
    (k : Fin h)
    {P : Polynomial (HahnSeries ℤ K)}
    (hP_inv : PolyIsSigmaInv ω (hω.ne_zero hm.ne') P) (hP_ne : P ≠ 0)
    (hP_deg : P.natDegree < m / d k.castSucc)
    {y : HahnSeries ℚ (Polynomial K)}
    (hy : ∀ r : Fin (m / d k.castSucc), r.1 ≠ 0 →
      (emb K (truncLt Y₀ (M k) -
        sigmaAut ω (hω.ne_zero hm.ne') r (truncLt Y₀ (M k)))).orderTop <
      (y - emb K (truncLt Y₀ (M k))).orderTop) :
    P.eval (truncLt Y₀ (M k)) ≠ 0 ∧
    P.eval₂ (emb K) y ≠ 0 ∧
    (P.eval₂ (emb K) y).orderTop = (emb K (P.eval (truncLt Y₀ (M k)))).orderTop ∧
    (P.eval₂ (emb K) y).leadingCoeff = C (P.eval (truncLt Y₀ (M k))).leadingCoeff := by
  classical
  let hω0 := hω.ne_zero hm.ne'
  set qk := m / d k.castSucc
  have hdk_dvd : d k.castSucc ∣ m :=
    hd0 ▸ dvd_of_le_chain (fun j ↦ (hstep j).1) (Fin.zero_le _)
  have hqk_mul : qk * d k.castSucc = m := Nat.div_mul_cancel hdk_dvd
  have hqk_pos : 0 < qk := by
    by_contra h0
    have : qk = 0 := Nat.eq_zero_of_not_pos h0
    rw [this, zero_mul] at hqk_mul; omega
  let Yb := truncLt Y₀ (M k)
  let α : Fin qk → HahnSeries ℤ K := fun r ↦ sigmaAut ω hω0 r Yb
  have hα0 : α ⟨0, hqk_pos⟩ = Yb := by simp [α, sigmaAut_zero]
  have hYb_fix : ∀ r : ℤ, (qk : ℤ) ∣ r → sigmaAut ω hω0 r Yb = Yb :=
    fun r hr ↦ sigmaAut_truncLt_eq_self hm hω hdk_dvd (hM k).2.2.1 hr
  have hα_inj : Function.Injective α := by
    intro r₁ r₂ hr
    by_contra hne
    have hndvd : ¬ ((qk : ℤ) ∣ ((r₁.1 : ℤ) - (r₂.1 : ℤ))) := not_dvd_sub_fin hne
    obtain ⟨i, hik, hdvd_i, hndvd_i⟩ := exists_charIdx_of_not_dvd hm hd0 hndvd
    have hdiff_ne := (order_truncLt_sub_sigmaAut hm hω hd0 hstep hM hmono
      (show i < k from hik) hdvd_i hndvd_i).1
    have hsub : sigmaAut ω hω0 (r₂.1 : ℤ) (Yb - sigmaAut ω hω0 ((r₁.1 : ℤ) - (r₂.1 : ℤ)) Yb) =
        α r₂ - α r₁ := by
      rw [map_sub, ← sigmaAut_add, add_sub_cancel]
    rw [sub_eq_zero.mpr hr.symm] at hsub
    exact hdiff_ne ((sigmaAut ω hω0 (r₂.1 : ℤ)).injective (hsub.trans (map_zero _).symm))
  have hP_eval_r : ∀ r : Fin qk, P.eval (α r) = sigmaAut ω hω0 r (P.eval Yb) :=
    fun r ↦ hP_inv.eval_sigmaAut r Yb
  have hPYb_ne : P.eval Yb ≠ 0 := by
    intro h0
    have hsub : Finset.univ.image α ⊆ P.roots.toFinset := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨r, _, rfl⟩
      exact Multiset.mem_toFinset.mpr
        ((Polynomial.mem_roots hP_ne).mpr
          (by rw [Polynomial.IsRoot.def, hP_eval_r r, h0, map_zero]))
    have hcard : qk ≤ P.natDegree := calc
      qk = (Finset.univ.image α).card := by
        rw [Finset.card_image_of_injective _ hα_inj, Finset.card_fin]
      _ ≤ P.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ P.roots.card := Multiset.toFinset_card_le _
      _ ≤ P.natDegree := Polynomial.card_roots' P
    omega
  let D : Fin qk → HahnSeries ℤ K := fun r ↦ ∏ j ∈ Finset.univ.erase r, (α r - α j)
  have hD_ne : ∀ r : Fin qk, D r ≠ 0 := fun r ↦
    Finset.prod_ne_zero_iff.mpr fun j hj ↦
      sub_ne_zero.mpr fun h ↦ (Finset.ne_of_mem_erase hj) (hα_inj h.symm)
  let L : Fin qk → Polynomial (HahnSeries ℤ K) := fun r ↦
    C (D r)⁻¹ * ∏ j ∈ Finset.univ.erase r, (X - C (α j))
  have hL_eval : ∀ r s : Fin qk, (L r).eval (α s) = if s = r then 1 else 0 := by
    intro r s
    simp only [L, eval_mul, eval_C, eval_prod, eval_sub, eval_X]
    by_cases hsr : s = r
    · subst hsr; simp only [ite_true]; exact inv_mul_cancel₀ (hD_ne s)
    · simp only [hsr, ite_false]
      rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hsr, Finset.mem_univ s⟩) (sub_self _),
        mul_zero]
  have hL_deg : ∀ r : Fin qk, (L r).natDegree < qk := by
    intro r
    have hprod_deg : (∏ j ∈ Finset.univ.erase r, (X - C (α j))).natDegree = qk - 1 := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _]
      simp [Finset.card_erase_of_mem (Finset.mem_univ r)]
    have hle : (L r).natDegree ≤ qk - 1 := by
      dsimp only [L]
      calc (C (D r)⁻¹ * ∏ j ∈ Finset.univ.erase r, (X - C (α j))).natDegree
          ≤ (C (D r)⁻¹).natDegree + (∏ j ∈ Finset.univ.erase r, (X - C (α j))).natDegree :=
            Polynomial.natDegree_mul_le
        _ = qk - 1 := by rw [natDegree_C, zero_add, hprod_deg]
    omega
  have huniq : ∀ Q : Polynomial (HahnSeries ℤ K),
      Q.natDegree < qk → (∀ s : Fin qk, Q.eval (α s) = 0) → Q = 0 := by
    intro Q hQdeg hQeval
    by_contra hQne
    have hsub : Finset.univ.image α ⊆ Q.roots.toFinset := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨s, _, rfl⟩
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQne).mpr (hQeval s))
    have hcard : qk ≤ Q.natDegree := calc
      qk = (Finset.univ.image α).card := by
        rw [Finset.card_image_of_injective _ hα_inj, Finset.card_fin]
      _ ≤ Q.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ Q.roots.card := Multiset.toFinset_card_le _
      _ ≤ Q.natDegree := Polynomial.card_roots' Q
    omega
  have hlagrange : ∀ Q : Polynomial (HahnSeries ℤ K), Q.natDegree < qk →
      Q = ∑ r : Fin qk, C (Q.eval (α r)) * L r := by
    intro Q hQdeg
    apply sub_eq_zero.mp
    apply huniq
    · have hsum_deg : (∑ r : Fin qk, C (Q.eval (α r)) * L r).natDegree < qk := by
        refine poly_natDegree_sum_lt hqk_pos fun r _ ↦ ?_
        calc (C (Q.eval (α r)) * L r).natDegree
            ≤ (C (Q.eval (α r))).natDegree + (L r).natDegree := Polynomial.natDegree_mul_le
          _ = (L r).natDegree := by rw [natDegree_C, zero_add]
          _ < qk := hL_deg r
      exact lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _) (max_lt hQdeg hsum_deg)
    · intro s
      rw [eval_sub, eval_finsetSum]
      simp only [eval_mul, eval_C, hL_eval, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true, sub_self]
  have hsumL : (1 : Polynomial (HahnSeries ℤ K)) = ∑ r : Fin qk, L r := by
    simpa using hlagrange 1 (by simp [hqk_pos])
  have hP_sub_eq : P - C (P.eval Yb) =
      ∑ r ∈ (Finset.univ : Finset (Fin qk)).erase ⟨0, hqk_pos⟩,
        C (P.eval (α r) - P.eval Yb) * L r := by
    have hP_eq := hlagrange P hP_deg
    have hC_eq : C (P.eval Yb) = ∑ r : Fin qk, C (P.eval Yb) * L r := by
      rw [← Finset.mul_sum, ← hsumL, mul_one]
    calc P - C (P.eval Yb)
        = (∑ r : Fin qk, C (P.eval (α r)) * L r) - (∑ r : Fin qk, C (P.eval Yb) * L r) := by
          rw [← hP_eq, ← hC_eq]
      _ = ∑ r : Fin qk, C (P.eval (α r) - P.eval Yb) * L r := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun r _ ↦ by rw [map_sub, sub_mul]
      _ = ∑ r ∈ (Finset.univ : Finset (Fin qk)).erase ⟨0, hqk_pos⟩,
            C (P.eval (α r) - P.eval Yb) * L r := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨0, hqk_pos⟩), hα0, sub_self, map_zero,
            zero_mul, zero_add]
  have hDr_eq : ∀ r : Fin qk, D r = sigmaAut ω hω0 r (D ⟨0, hqk_pos⟩) := by
    intro r
    dsimp only [D]
    rw [map_prod]
    let e : Fin qk → Fin qk := fun j ↦ ⟨(r.1 + j.1) % qk, Nat.mod_lt _ hqk_pos⟩
    have he_alpha : ∀ j : Fin qk, sigmaAut ω hω0 r (α j) = α (e j) := by
      intro j
      dsimp only [α, e]
      rw [← sigmaAut_add]
      have hdvd : (qk : ℤ) ∣ (((r.1 : ℤ) + (j.1 : ℤ)) - (((r.1 + j.1) % qk : ℕ) : ℤ)) := by
        refine ⟨((r.1 + j.1) / qk : ℕ), ?_⟩
        have hdiv : (qk : ℤ) * (((r.1 + j.1) / qk : ℕ) : ℤ) + (((r.1 + j.1) % qk : ℕ) : ℤ) =
            (r.1 : ℤ) + (j.1 : ℤ) := by exact_mod_cast Nat.div_add_mod (r.1 + j.1) qk
        linarith
      calc sigmaAut ω hω0 ((r.1 : ℤ) + (j.1 : ℤ)) Yb
          = sigmaAut ω hω0 (((r.1 + j.1) % qk : ℕ) : ℤ)
              (sigmaAut ω hω0 (((r.1 : ℤ) + (j.1 : ℤ)) - (((r.1 + j.1) % qk : ℕ) : ℤ)) Yb) := by
            rw [← sigmaAut_add]; ring_nf
        _ = sigmaAut ω hω0 (((r.1 + j.1) % qk : ℕ) : ℤ) Yb := by rw [hYb_fix _ hdvd]
    have h0_eq : e ⟨0, hqk_pos⟩ = r := Fin.ext (by simp [e, Nat.mod_eq_of_lt r.2])
    have he_inj : Function.Injective e := fun j₁ j₂ hj ↦ by
      have hv : (r.1 + j₁.1) % qk = (r.1 + j₂.1) % qk := congrArg Fin.val hj
      have hsub : (qk : ℤ) ∣ ((j₁.1 : ℤ) - (j₂.1 : ℤ)) := by
        have hhv : ((r.1 : ℤ) + (j₁.1 : ℤ)) % (qk : ℤ) = ((r.1 : ℤ) + (j₂.1 : ℤ)) % (qk : ℤ) := by
          exact_mod_cast hv
        have hmod := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hhv
        have hsub2 : ((r.1 : ℤ) + (j₁.1 : ℤ)) - ((r.1 : ℤ) + (j₂.1 : ℤ)) =
            (j₁.1 : ℤ) - (j₂.1 : ℤ) := by ring
        rw [hsub2] at hmod
        exact Int.dvd_of_emod_eq_zero hmod
      by_contra hne
      exact not_dvd_sub_fin hne hsub
    symm
    refine Finset.prod_nbij e ?_ ?_ ?_ ?_
    · intro j hj
      exact Finset.mem_erase.mpr
        ⟨fun h ↦ (Finset.ne_of_mem_erase hj) (he_inj (h.trans h0_eq.symm)), Finset.mem_univ _⟩
    · intro j₁ _ j₂ _ hj; exact he_inj hj
    · intro s hs
      let j : Fin qk := ⟨(s.1 + qk - r.1) % qk, Nat.mod_lt _ hqk_pos⟩
      have hej : e j = s := Fin.ext <| by
        dsimp only [e, j]
        have hr_le : r.1 ≤ s.1 + qk := by omega
        have h1 : (r.1 + (s.1 + qk - r.1) % qk) % qk = (r.1 + (s.1 + qk - r.1)) % qk := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        rw [h1, Nat.add_sub_cancel' hr_le, Nat.add_mod_right, Nat.mod_eq_of_lt s.2]
      refine ⟨j,
        Finset.mem_erase.mpr ⟨fun h ↦ (Finset.ne_of_mem_erase hs) ?_, Finset.mem_univ _⟩, hej⟩
      rw [← hej, h, h0_eq]
    · intro j _
      rw [map_sub, he_alpha ⟨0, hqk_pos⟩, h0_eq, he_alpha j]
  have hLr_pos : ∀ r ∈ (Finset.univ : Finset (Fin qk)).erase ⟨0, hqk_pos⟩,
      (0 : WithTop ℚ) < ((L r).eval₂ (emb K) y).orderTop := by
    intro r hr
    have hr0 : r.1 ≠ 0 := fun h ↦ (Finset.ne_of_mem_erase hr) (Fin.ext h)
    have hmul : emb K (D r) * (L r).eval₂ (emb K) y =
        ∏ j ∈ Finset.univ.erase r, (y - emb K (α j)) := by
      simp only [L, eval₂_mul, eval₂_C, eval₂_finsetProd, eval₂_sub, eval₂_X]
      rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ (hD_ne r), map_one, one_mul]
    have hDr_ord : (emb K (D r)).orderTop =
        ∑ j ∈ (Finset.univ : Finset (Fin qk)).erase ⟨0, hqk_pos⟩,
          (emb K (Yb - α j)).orderTop := by
      have hord_eq : (D r).order = (D ⟨0, hqk_pos⟩).order := by rw [hDr_eq r, sigmaAut_order]
      rw [emb_orderTop_of_ne_zero (hD_ne r), hord_eq,
        ← emb_orderTop_of_ne_zero (hD_ne ⟨0, hqk_pos⟩)]
      dsimp only [D]
      rw [map_prod, hahn_orderTop_prod]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hα0]
    have hRHS_gt : (emb K (D r)).orderTop <
        (∏ j ∈ Finset.univ.erase r, (y - emb K (α j))).orderTop := by
      rw [hahn_orderTop_prod, hDr_ord]
      have h0_in : (⟨0, hqk_pos⟩ : Fin qk) ∈ Finset.univ.erase r :=
        Finset.mem_erase.mpr ⟨fun h ↦ hr0 (congrArg Fin.val h).symm, Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase _ _ hr, ← Finset.add_sum_erase _ _ h0_in, Finset.erase_right_comm]
      have hhead : (emb K (Yb - α r)).orderTop < (y - emb K (α ⟨0, hqk_pos⟩)).orderTop := by
        rw [hα0]; exact hy r hr0
      have htail :
          ∑ j ∈ (Finset.univ.erase r).erase ⟨0, hqk_pos⟩, (y - emb K (α j)).orderTop =
          ∑ j ∈ (Finset.univ.erase r).erase ⟨0, hqk_pos⟩, (emb K (Yb - α j)).orderTop := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj0 : j.1 ≠ 0 := fun h ↦ (Finset.ne_of_mem_erase hj) (Fin.ext h)
        have hsplit : y - emb K (α j) = emb K (Yb - α j) + (y - emb K Yb) := by
          rw [map_sub]; ring
        rw [hsplit]
        exact HahnSeries.orderTop_add_eq_left (hy j hj0)
      rw [htail]
      have htail_ne :
          ∑ j ∈ (Finset.univ.erase r).erase ⟨0, hqk_pos⟩, (emb K (Yb - α j)).orderTop ≠ ⊤ := by
        refine withTop_sum_ne_top fun j hj ↦ ?_
        have hne_sub : Yb - α j ≠ 0 := by
          rw [← hα0]; exact sub_ne_zero.mpr fun h ↦ (Finset.ne_of_mem_erase hj) (hα_inj h).symm
        rw [emb_orderTop_of_ne_zero hne_sub]
        exact WithTop.coe_ne_top
      exact WithTop.add_lt_add_right htail_ne hhead
    rw [← hmul, HahnSeries.orderTop_mul] at hRHS_gt
    by_contra hle
    push Not at hle
    have hle' := add_le_add_right hle (emb K (D r)).orderTop
    rw [add_zero] at hle'
    exact not_lt_of_ge hle' hRHS_gt
  have hdiff_gt : (emb K (P.eval Yb)).orderTop <
      (P.eval₂ (emb K) y - emb K (P.eval Yb)).orderTop := by
    have heval_sub : P.eval₂ (emb K) y - emb K (P.eval Yb) =
        ∑ r ∈ (Finset.univ : Finset (Fin qk)).erase ⟨0, hqk_pos⟩,
          emb K (P.eval (α r) - P.eval Yb) * (L r).eval₂ (emb K) y := by
      have h1 := congrArg (Polynomial.eval₂ (emb K) y) hP_sub_eq
      simp only [eval₂_sub, eval₂_C, eval₂_finsetSum, eval₂_mul] at h1
      exact h1
    rw [heval_sub, emb_orderTop_of_ne_zero hPYb_ne]
    refine hahn_orderTop_sum_gt _ _ _ fun r hr ↦ ?_
    rw [HahnSeries.orderTop_mul]
    have hcoeff_ge : (((P.eval Yb).order : ℚ) : WithTop ℚ) ≤
        (emb K (P.eval (α r) - P.eval Yb)).orderTop := by
      by_cases h0 : P.eval (α r) - P.eval Yb = 0
      · rw [h0, map_zero, HahnSeries.orderTop_zero]; exact le_top
      · rw [emb_orderTop_of_ne_zero h0, WithTop.coe_le_coe]
        have h1 : (P.eval (α r)).orderTop = (P.eval Yb).orderTop := by
          rw [hP_eval_r r, sigmaAut_orderTop]
        have hmin := HahnSeries.min_orderTop_le_orderTop_sub (x := P.eval (α r)) (y := P.eval Yb)
        rw [h1, min_self, HahnSeries.orderTop_of_ne_zero hPYb_ne,
          ← HahnSeries.order_of_ne hPYb_ne, HahnSeries.orderTop_of_ne_zero h0,
          ← HahnSeries.order_of_ne h0, WithTop.coe_le_coe] at hmin
        exact_mod_cast hmin
    have hsum_lt := WithTop.add_lt_add_of_le_of_lt WithTop.coe_ne_top hcoeff_ge (hLr_pos r hr)
    rwa [add_zero] at hsum_lt
  have hsplit : P.eval₂ (emb K) y = emb K (P.eval Yb) + (P.eval₂ (emb K) y - emb K (P.eval Yb)) :=
    by ring
  have hot : (P.eval₂ (emb K) y).orderTop = (emb K (P.eval Yb)).orderTop := by
    conv_lhs => rw [hsplit]
    exact HahnSeries.orderTop_add_eq_left hdiff_gt
  have hlc : (P.eval₂ (emb K) y).leadingCoeff = C (P.eval Yb).leadingCoeff := by
    conv_lhs => rw [hsplit]
    rw [HahnSeries.leadingCoeff_add_eq_left hdiff_gt, emb_leadingCoeff hPYb_ne]
  have hne : P.eval₂ (emb K) y ≠ 0 := by
    intro h0
    rw [h0, HahnSeries.orderTop_zero, emb_orderTop_of_ne_zero hPYb_ne] at hot
    exact WithTop.coe_ne_top hot.symm
  exact ⟨hPYb_ne, hne, hot, hlc⟩

/-- Taylor min-affine formula for `(P.eval₂ (emb K) (emb K Yb + single t X)).order`. -/
lemma eval₂_order_eq_min_affine {K : Type*} [Field K]
    (Yb : HahnSeries ℤ K) {P : Polynomial (HahnSeries ℤ K)} (hP : P ≠ 0) :
    ∃ (L : Finset (ℚ × ℚ)) (hL : L.Nonempty),
      (∀ p ∈ L, ∃ j ≤ P.natDegree, (Polynomial.taylor Yb P).coeff j ≠ 0 ∧
        p = ((((Polynomial.taylor Yb P).coeff j).order : ℚ), (j : ℚ))) ∧
      (∀ j ≤ P.natDegree, (Polynomial.taylor Yb P).coeff j ≠ 0 →
        ((((Polynomial.taylor Yb P).coeff j).order : ℚ), (j : ℚ)) ∈ L) ∧
      (∀ t : ℚ,
        let Yt : HahnSeries ℚ (Polynomial K) := emb K Yb + HahnSeries.single t X
        P.eval₂ (emb K) Yt ≠ 0 ∧
        (P.eval₂ (emb K) Yt).order = L.inf' hL (fun p ↦ p.1 + p.2 * t)) := by
  classical
  set Q := Polynomial.taylor Yb P
  set L : Finset (ℚ × ℚ) :=
    ((Finset.range (P.natDegree + 1)).filter fun j ↦ Q.coeff j ≠ 0).image
      fun j ↦ (((Q.coeff j).order : ℚ), (j : ℚ))
  have hQ_ne : Q ≠ 0 := fun h0 ↦ hP ((Polynomial.taylor_eq_zero Yb P).mp h0)
  have hQ_deg : Q.natDegree = P.natDegree := Polynomial.natDegree_taylor P Yb
  have hL : L.Nonempty := by
    have hc : Q.coeff P.natDegree ≠ 0 := by
      rw [← hQ_deg]; exact Polynomial.leadingCoeff_ne_zero.mpr hQ_ne
    exact ⟨(((Q.coeff P.natDegree).order : ℚ), (P.natDegree : ℚ)),
      Finset.mem_image.mpr ⟨P.natDegree,
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self _), hc⟩, rfl⟩⟩
  refine ⟨L, hL, ?_, ?_, ?_⟩
  · intro p hp
    rcases Finset.mem_image.mp hp with ⟨j, hj, rfl⟩
    rcases Finset.mem_filter.mp hj with ⟨hj_lt, hj_ne⟩
    exact ⟨j, Nat.lt_succ_iff.mp (Finset.mem_range.mp hj_lt), hj_ne, rfl⟩
  · intro j hj hne
    exact Finset.mem_image.mpr ⟨j,
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hj), hne⟩, rfl⟩
  · intro t Yt
    have hsum_eq : P.eval₂ (emb K) Yt =
        ∑ j : Fin (P.natDegree + 1),
          emb K (Q.coeff j.1) * HahnSeries.single ((j.1 : ℚ) * t) (X ^ j.1) := by
      have htaylor : P = Q.comp (X - C Yb) := by
        have h := Polynomial.taylor_taylor P (-Yb) Yb
        rw [neg_add_cancel, Polynomial.taylor_zero] at h
        rw [← h, Polynomial.taylor_apply, C_neg, ← sub_eq_add_neg]
      have hev : P.eval₂ (emb K) Yt = Q.eval₂ (emb K) (HahnSeries.single t X) := by
        conv_lhs => rw [htaylor]
        rw [Polynomial.eval₂_comp]
        have harg : (X - C Yb).eval₂ (emb K) Yt = HahnSeries.single t X := by simp [Yt]
        rw [harg]
      rw [hev, Polynomial.eval₂_eq_sum_range' (emb K) (Nat.lt_succ_of_le (le_of_eq hQ_deg)),
        ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [HahnSeries.single_pow, nsmul_eq_mul]
    let f : Fin (P.natDegree + 1) → HahnSeries ℚ (Polynomial K) :=
      fun j ↦ emb K (Q.coeff j.1) * HahnSeries.single ((j.1 : ℚ) * t) (X ^ j.1)
    have hf_ne_iff : ∀ j : Fin (P.natDegree + 1), f j ≠ 0 ↔ Q.coeff j.1 ≠ 0 := by
      intro j
      constructor
      · intro h h0; exact h (by simp [f, h0])
      · intro h
        have h1 : emb K (Q.coeff j.1) ≠ 0 := fun h0 ↦ h (emb_eq_zero_iff.mp h0)
        have h2 : HahnSeries.single ((j.1 : ℚ) * t) (X ^ j.1 : Polynomial K) ≠ 0 := by
          intro h0
          have := congrArg (fun s : HahnSeries ℚ (Polynomial K) ↦ s.coeff ((j.1 : ℚ) * t)) h0
          simp [pow_ne_zero j.1 Polynomial.X_ne_zero] at this
        exact mul_ne_zero h1 h2
    have hf_ord : ∀ j : Fin (P.natDegree + 1), Q.coeff j.1 ≠ 0 →
        (f j).order = ((Q.coeff j.1).order : ℚ) + (j.1 : ℚ) * t ∧
        ((f j).leadingCoeff).natDegree = j.1 := by
      intro j hj
      have h1 := emb_orderTop_of_ne_zero (K := K) hj
      have h2 : (HahnSeries.single ((j.1 : ℚ) * t) (X ^ j.1 : Polynomial K)).orderTop =
          (((j.1 : ℚ) * t : ℚ) : WithTop ℚ) :=
        HahnSeries.orderTop_single (pow_ne_zero j.1 Polynomial.X_ne_zero)
      have hot : (f j).orderTop =
          ((((Q.coeff j.1).order : ℚ) + (j.1 : ℚ) * t : ℚ) : WithTop ℚ) := by
        dsimp only [f]
        rw [HahnSeries.orderTop_mul, h1, h2, ← WithTop.coe_add]
      have hlc : (f j).leadingCoeff = C (Q.coeff j.1).leadingCoeff * X ^ j.1 := by
        dsimp only [f]
        rw [HahnSeries.leadingCoeff_mul, emb_leadingCoeff hj,
          hahn_leadingCoeff_single (pow_ne_zero j.1 Polynomial.X_ne_zero)]
      refine ⟨hahn_order_eq_of_orderTop_eq hot, ?_⟩
      rw [hlc, Polynomial.natDegree_C_mul_X_pow j.1 _ (HahnSeries.leadingCoeff_ne_zero.mpr hj)]
    set S : Finset (Fin (P.natDegree + 1)) :=
      (Finset.univ : Finset (Fin (P.natDegree + 1))).filter fun j ↦ f j ≠ 0
    have hS_mem : ∀ j, j ∈ S ↔ f j ≠ 0 := fun j ↦ by simp [S]
    have hS : S.Nonempty := by
      have hc : Q.coeff P.natDegree ≠ 0 := by
        rw [← hQ_deg]; exact Polynomial.leadingCoeff_ne_zero.mpr hQ_ne
      exact ⟨⟨P.natDegree, Nat.lt_succ_self _⟩, (hS_mem _).mpr ((hf_ne_iff _).mpr hc)⟩
    have hres :=
      hahn_sum_distinct_Z_deg f (fun j hj ↦ (hf_ord j ((hf_ne_iff j).mp hj)).2) hS_mem hS
    rw [hsum_eq]
    refine ⟨hres.1, ?_⟩
    rw [hres.2.1]
    apply le_antisymm
    · refine Finset.le_inf' hL _ fun p hp ↦ ?_
      rcases Finset.mem_image.mp hp with ⟨j, hj, rfl⟩
      rcases Finset.mem_filter.mp hj with ⟨hj_lt, hj_ne⟩
      let jf : Fin (P.natDegree + 1) := ⟨j, Finset.mem_range.mp hj_lt⟩
      have hjf_S : jf ∈ S := (hS_mem jf).mpr ((hf_ne_iff jf).mpr hj_ne)
      calc S.inf' hS (fun i ↦ (f i).order) ≤ (f jf).order := Finset.inf'_le _ hjf_S
        _ = ((Q.coeff j).order : ℚ) + (j : ℚ) * t := (hf_ord jf hj_ne).1
    · refine Finset.le_inf' hS _ fun jf hjf ↦ ?_
      have hj_ne : Q.coeff jf.1 ≠ 0 := (hf_ne_iff jf).mp ((hS_mem jf).mp hjf)
      have hp_mem : (((Q.coeff jf.1).order : ℚ), (jf.1 : ℚ)) ∈ L :=
        Finset.mem_image.mpr ⟨jf.1,
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr jf.2, hj_ne⟩, rfl⟩
      calc L.inf' hL (fun p ↦ p.1 + p.2 * t)
          ≤ ((Q.coeff jf.1).order : ℚ) + (jf.1 : ℚ) * t := Finset.inf'_le _ hp_mem
        _ = (f jf).order := (hf_ord jf hj_ne).1.symm

/-! ### 3. Roots-of-unity product, binomial lower bound, `charPoly`, and `H_k`-adic bound -/

/-- Product of `X - C (c * ζ^j)` over `j : Fin d` equals `X^d - C (c^d)` for a primitive `d`-th
root of unity `ζ`. -/
lemma prod_X_sub_C_mul_primRoot {K : Type*} [Field K] {d : ℕ} (hd : 0 < d)
    {ζ : K} (hζ : IsPrimitiveRoot ζ d) (c : K) :
    ∏ j : Fin d, (X - C (c * ζ ^ j.1)) = X ^ d - C (c ^ d) := by
  classical
  by_cases hc : c = 0
  · subst hc; simp [zero_pow hd.ne']
  · have hmonL : (∏ j : Fin d, (X - C (c * ζ ^ j.1))).Monic :=
      Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
    have hdegL : (∏ j : Fin d, (X - C (c * ζ ^ j.1))).natDegree = d := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _]
      have h1 : ∑ j : Fin d, (X - C (c * ζ ^ j.1)).natDegree = ∑ _j : Fin d, 1 :=
        Finset.sum_congr rfl fun j _ ↦ Polynomial.natDegree_X_sub_C (c * ζ ^ j.1)
      rw [h1]; simp
    have hmonR : (X ^ d - C (c ^ d) : Polynomial K).Monic :=
      Polynomial.monic_X_pow_sub_C (c ^ d) hd.ne'
    have hdegR : (X ^ d - C (c ^ d) : Polynomial K).natDegree = d :=
      Polynomial.natDegree_X_pow_sub_C (c ^ d)
    set D := (∏ j : Fin d, (X - C (c * ζ ^ j.1))) - (X ^ d - C (c ^ d))
    have hD_deg : D.natDegree < d := natDegree_sub_lt_of_monic_eq hd hmonL hmonR hdegL hdegR
    have hD_eval : ∀ j : Fin d, D.eval (c * ζ ^ j.1) = 0 := by
      intro j
      dsimp only [D]
      rw [eval_sub, eval_prod, Finset.prod_eq_zero (Finset.mem_univ j) (by simp),
        eval_sub, eval_pow, eval_X, eval_C, mul_pow, ← pow_mul, mul_comm j.1 d, pow_mul,
        hζ.pow_eq_one, one_pow, mul_one, sub_self, sub_self]
    have hinj : Function.Injective (fun j : Fin d ↦ c * ζ ^ j.1) := fun j₁ j₂ hj ↦
      Fin.ext (hζ.injOn_pow (Finset.mem_coe.mpr (Finset.mem_range.mpr j₁.2))
        (Finset.mem_coe.mpr (Finset.mem_range.mpr j₂.2)) (mul_left_cancel₀ hc hj))
    have hD0 : D = 0 := by
      by_contra hDne
      have hsub : Finset.univ.image (fun j : Fin d ↦ c * ζ ^ j.1) ⊆ D.roots.toFinset := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
        exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hDne).mpr (hD_eval j))
      have hcard : d ≤ D.natDegree := calc
        d = (Finset.univ.image (fun j : Fin d ↦ c * ζ ^ j.1)).card := by
          rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
        _ ≤ D.roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ D.roots.card := Multiset.toFinset_card_le _
        _ ≤ D.natDegree := Polynomial.card_roots' D
      omega
    exact sub_eq_zero.mp hD0

/-- In characteristic `0`, if `deg h_Z = s ≥ 1`, `e_Z ≠ 0`, `deg e_Z < s`, and `d ≥ 2`, then
`(d - 1) * s ≤ deg ((h_Z + e_Z)^d - h_Z^d)`. -/
lemma natDegree_add_pow_sub_pow_ge {K : Type*} [Field K] [CharZero K]
    {h_Z e_Z : Polynomial K} {d s : ℕ} (hd : 2 ≤ d) (hs : 1 ≤ s)
    (hh_deg : h_Z.natDegree = s) (he_ne : e_Z ≠ 0) (he_lt : e_Z.natDegree < s) :
    (d - 1) * s ≤ ((h_Z + e_Z) ^ d - h_Z ^ d).natDegree := by
  have hh_ne : h_Z ≠ 0 := by intro h0; rw [h0, natDegree_zero] at hh_deg; omega
  have hbinom : (h_Z + e_Z) ^ d - h_Z ^ d =
      C (d : K) * e_Z * h_Z ^ (d - 1) +
      ∑ j ∈ Finset.Ico 2 (d + 1), e_Z ^ j * h_Z ^ (d - j) * C ((d.choose j : ℕ) : K) := by
    rw [add_comm h_Z e_Z, add_pow]
    have hsplit0 : Finset.range (d + 1) = insert 0 (insert 1 (Finset.Ico 2 (d + 1))) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    have h0_not : (0 : ℕ) ∉ insert 1 (Finset.Ico 2 (d + 1)) := by simp
    have h1_not : (1 : ℕ) ∉ Finset.Ico 2 (d + 1) := by simp
    rw [hsplit0, Finset.sum_insert h0_not, Finset.sum_insert h1_not]
    have ht0 : e_Z ^ 0 * h_Z ^ (d - 0) * (d.choose 0 : Polynomial K) = h_Z ^ d := by simp
    have ht1 : e_Z ^ 1 * h_Z ^ (d - 1) * (d.choose 1 : Polynomial K) =
        C (d : K) * e_Z * h_Z ^ (d - 1) := by
      rw [pow_one, Nat.choose_one_right, show (d : Polynomial K) = C (d : K) by simp]; ring
    rw [ht0, ht1]
    have hrest : ∑ j ∈ Finset.Ico 2 (d + 1), e_Z ^ j * h_Z ^ (d - j) * (d.choose j : Polynomial K) =
        ∑ j ∈ Finset.Ico 2 (d + 1), e_Z ^ j * h_Z ^ (d - j) * C ((d.choose j : ℕ) : K) :=
      Finset.sum_congr rfl fun j _ ↦ by simp
    rw [hrest]; ring
  have hmain_deg : (C (d : K) * e_Z * h_Z ^ (d - 1)).natDegree = (d - 1) * s + e_Z.natDegree := by
    have hd_ne : (d : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h1 : (C (d : K) * e_Z).natDegree = e_Z.natDegree := Polynomial.natDegree_C_mul hd_ne
    have h1_ne : C (d : K) * e_Z ≠ 0 := mul_ne_zero (Polynomial.C_ne_zero.mpr hd_ne) he_ne
    rw [Polynomial.natDegree_mul h1_ne (pow_ne_zero _ hh_ne), h1, Polynomial.natDegree_pow,
      hh_deg, add_comm]
  have hrest_lt : (∑ j ∈ Finset.Ico 2 (d + 1),
      e_Z ^ j * h_Z ^ (d - j) * C ((d.choose j : ℕ) : K)).natDegree <
      (d - 1) * s + e_Z.natDegree := by
    refine poly_natDegree_sum_lt (Nat.add_pos_left (Nat.mul_pos (by omega) hs) _) fun j hj ↦ ?_
    have hj_ge : 2 ≤ j := (Finset.mem_Ico.mp hj).1
    have hj_le : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hj).2
    calc (e_Z ^ j * h_Z ^ (d - j) * C ((d.choose j : ℕ) : K)).natDegree
        ≤ (e_Z ^ j * h_Z ^ (d - j)).natDegree + (C ((d.choose j : ℕ) : K)).natDegree :=
          Polynomial.natDegree_mul_le
      _ ≤ (e_Z ^ j).natDegree + (h_Z ^ (d - j)).natDegree + 0 := by
          rw [natDegree_C]; exact add_le_add Polynomial.natDegree_mul_le le_rfl
      _ = j * e_Z.natDegree + (d - j) * s := by
          rw [add_zero, Polynomial.natDegree_pow, Polynomial.natDegree_pow, hh_deg]
      _ < (d - 1) * s + e_Z.natDegree := by
          have h1 : (j - 1) * e_Z.natDegree < (j - 1) * s :=
            Nat.mul_lt_mul_of_pos_left he_lt (by omega)
          have h2 : j * e_Z.natDegree = (j - 1) * e_Z.natDegree + e_Z.natDegree := by
            have : j = (j - 1) + 1 := by omega
            conv_lhs => rw [this, add_mul, one_mul]
          have h3 : (j - 1) * s + (d - j) * s = (d - 1) * s := by
            rw [← add_mul]; congr 1; omega
          omega
  rw [hbinom, Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rwa [hmain_deg]), hmain_deg]
  omega

/-- Characteristic orbit polynomial `H_k = ∏_{r : Fin q_k} (X - C (σ_r Ȳ_k))` of degree
`q_k = m / d_k`. -/
noncomputable def charPoly {K : Type*} [Field K] {m h : ℕ} {ω : K} (hm : 0 < m)
    (hω : IsPrimitiveRoot ω m) (Y₀ : HahnSeries ℤ K) (d : Fin (h + 1) → ℕ)
    (M : Fin h → ℤ) (k : Fin h) : Polynomial (HahnSeries ℤ K) :=
  ∏ r : Fin (m / d k.castSucc),
    (X - C (sigmaAut ω (hω.ne_zero hm.ne') r (truncLt Y₀ (M k))))

lemma charPoly_def {K : Type*} [Field K] {m h : ℕ} {ω : K} (hm : 0 < m)
    (hω : IsPrimitiveRoot ω m) (Y₀ : HahnSeries ℤ K) (d : Fin (h + 1) → ℕ)
    (M : Fin h → ℤ) (k : Fin h) :
    charPoly hm hω Y₀ d M k =
      ∏ r : Fin (m / d k.castSucc),
        (X - C (sigmaAut ω (hω.ne_zero hm.ne') r (truncLt Y₀ (M k)))) :=
  rfl

lemma charPoly_monic_deg_inv {K : Type*} [Field K] {m h : ℕ} {ω : K}
    (hm : 0 < m) (hω : IsPrimitiveRoot ω m) {Y₀ : HahnSeries ℤ K}
    {d : Fin (h + 1) → ℕ} {M : Fin h → ℤ}
    (hd0 : d 0 = m)
    (hstep : ∀ i : Fin h, d i.succ ∣ d i.castSucc ∧ d i.succ < d i.castSucc)
    (hM : ∀ i : Fin h, M i ∈ Y₀.support ∧ ¬ ((d i.castSucc : ℤ) ∣ M i) ∧
      (∀ j ∈ Y₀.support, j < M i → (d i.castSucc : ℤ) ∣ j) ∧
      d i.succ = Nat.gcd (d i.castSucc) (M i).natAbs)
    (k : Fin h) :
    (charPoly hm hω Y₀ d M k).Monic ∧
    (charPoly hm hω Y₀ d M k).natDegree = m / d k.castSucc ∧
    PolyIsSigmaInv ω (hω.ne_zero hm.ne') (charPoly hm hω Y₀ d M k) := by
  let hω0 := hω.ne_zero hm.ne'
  have hdk_dvd : d k.castSucc ∣ m :=
    hd0 ▸ dvd_of_le_chain (fun j ↦ (hstep j).1) (Fin.zero_le _)
  have hqk_mul : (m / d k.castSucc) * d k.castSucc = m := Nat.div_mul_cancel hdk_dvd
  have hqk_pos : 0 < m / d k.castSucc := by
    by_contra h0
    have : m / d k.castSucc = 0 := Nat.eq_zero_of_not_pos h0
    rw [this, zero_mul] at hqk_mul; omega
  refine ⟨Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _, ?_, ?_⟩
  · rw [charPoly, Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _]
    have h1 : ∑ r : Fin (m / d k.castSucc),
        (X - C (sigmaAut ω hω0 r (truncLt Y₀ (M k)))).natDegree =
        ∑ _r : Fin (m / d k.castSucc), 1 :=
      Finset.sum_congr rfl fun r _ ↦ Polynomial.natDegree_X_sub_C _
    rw [h1]; simp
  · exact PolyIsSigmaInv.prod_sigmaAut_orbit hω0 hqk_pos
      (sigmaAut_truncLt_eq_self hm hω hdk_dvd (hM k).2.2.1 (dvd_refl _))

/-- Helper: `Y_t - emb (truncLt Y₀ (M k))` has `orderTop = t` and `leadingCoeff.natDegree = 1`
whenever `t ≤ M k` and `k ≤ h - 1`. -/
lemma orderTop_Yt_sub_truncLt {K : Type*} [Field K] {h : ℕ} {Y₀ : HahnSeries ℤ K}
    {M : Fin h → ℤ} (hh : 2 ≤ h) (hmono : StrictMono M) {t : ℚ} {k : Fin h}
    (ht_le : t ≤ (M k : ℚ)) :
    let Ylast := truncLt Y₀ (M ⟨h - 1, by omega⟩)
    let Yt : HahnSeries ℚ (Polynomial K) := emb K Ylast + HahnSeries.single t X
    let z := Yt - emb K (truncLt Y₀ (M k))
    z ≠ 0 ∧ z.orderTop = (t : WithTop ℚ) ∧ z.leadingCoeff.natDegree = 1 := by
  intro Ylast Yt z
  let h1 : Fin h := ⟨h - 1, by omega⟩
  have hk_le_h1 : k ≤ h1 := show k.1 ≤ h - 1 by omega
  have hdiff_ge : (t : WithTop ℚ) ≤ (emb K (Ylast - truncLt Y₀ (M k))).orderTop := by
    rw [hahn_orderTop_ge_iff]
    intro g hg
    by_cases hint : ∃ j : ℤ, (j : ℚ) = g
    · rcases hint with ⟨j, rfl⟩
      rw [emb_coeff_int, Polynomial.C_eq_zero]
      have hj_k : j < M k := by
        have : (j : ℚ) < (M k : ℚ) := lt_of_lt_of_le hg ht_le
        exact_mod_cast this
      have hj_h1 : j < M h1 := lt_of_lt_of_le hj_k (hmono.monotone hk_le_h1)
      simp [Ylast, h1, truncLt_coeff, hj_k, hj_h1]
    · push Not at hint; exact emb_coeff_of_not_int _ hint
  have hdiff_cdeg : ((emb K (Ylast - truncLt Y₀ (M k))).coeff t).natDegree = 0 := by
    by_cases hint : ∃ j : ℤ, (j : ℚ) = t
    · rcases hint with ⟨j, rfl⟩; rw [emb_coeff_int, Polynomial.natDegree_C]
    · push Not at hint; rw [emb_coeff_of_not_int _ hint, Polynomial.natDegree_zero]
  have hz_eq : z = emb K (Ylast - truncLt Y₀ (M k)) + HahnSeries.single t X := by
    dsimp only [z, Yt]; rw [map_sub]; ring
  have hz_ge : (t : WithTop ℚ) ≤ z.orderTop := by
    rw [hz_eq]
    exact le_trans (le_min hdiff_ge (by rw [HahnSeries.orderTop_single Polynomial.X_ne_zero]))
      HahnSeries.min_orderTop_le_orderTop_add
  have hz_coeff : z.coeff t = (emb K (Ylast - truncLt Y₀ (M k))).coeff t + X := by
    rw [hz_eq, HahnSeries.coeff_add, HahnSeries.coeff_single_same]
  have hz_deg : (z.coeff t).natDegree = 1 := by
    rw [hz_coeff, add_comm, Polynomial.natDegree_add_eq_left_of_natDegree_lt
      (by rw [hdiff_cdeg, Polynomial.natDegree_X]; omega), Polynomial.natDegree_X]
  have hz_cne : z.coeff t ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hz_deg; omega
  obtain ⟨h1', h2', _, h4'⟩ := hahn_orderTop_eq_of_ge_and_coeff_ne hz_ge hz_cne
  exact ⟨h1', h2', by rw [h4', hz_deg]⟩

/-- Helper: `H_k(Y_t)` is nonzero with `leadingCoeff.natDegree = 1` when `k` is minimal with
`t ≤ M k`. -/
lemma eval₂_charPoly_Z_deg {K : Type*} [Field K] {m h : ℕ} {ω : K}
    (hm : 0 < m) (hω : IsPrimitiveRoot ω m) {Y₀ : HahnSeries ℤ K}
    {d : Fin (h + 1) → ℕ} {M : Fin h → ℤ} (hh : 2 ≤ h)
    (hd0 : d 0 = m)
    (hstep : ∀ i : Fin h, d i.succ ∣ d i.castSucc ∧ d i.succ < d i.castSucc)
    (hM : ∀ i : Fin h, M i ∈ Y₀.support ∧ ¬ ((d i.castSucc : ℤ) ∣ M i) ∧
      (∀ j ∈ Y₀.support, j < M i → (d i.castSucc : ℤ) ∣ j) ∧
      d i.succ = Nat.gcd (d i.castSucc) (M i).natAbs)
    (hmono : StrictMono M)
    {t : ℚ} {k : Fin h} (ht_le : t ≤ (M k : ℚ))
    (ht_min : ∀ i : Fin h, i < k → (M i : ℚ) < t) :
    let Ylast := truncLt Y₀ (M ⟨h - 1, by omega⟩)
    let Yt : HahnSeries ℚ (Polynomial K) := emb K Ylast + HahnSeries.single t X
    (charPoly hm hω Y₀ d M k).eval₂ (emb K) Yt ≠ 0 ∧
    (((charPoly hm hω Y₀ d M k).eval₂ (emb K) Yt).leadingCoeff).natDegree = 1 := by
  intro Ylast Yt
  let hω0 := hω.ne_zero hm.ne'
  set qk := m / d k.castSucc
  have hdk_dvd : d k.castSucc ∣ m :=
    hd0 ▸ dvd_of_le_chain (fun j ↦ (hstep j).1) (Fin.zero_le _)
  have hqk_mul : qk * d k.castSucc = m := Nat.div_mul_cancel hdk_dvd
  have hqk_pos : 0 < qk := by
    by_contra h0
    have : qk = 0 := Nat.eq_zero_of_not_pos h0
    rw [this, zero_mul] at hqk_mul; omega
  have hr0 := orderTop_Yt_sub_truncLt (K := K) (Y₀ := Y₀) hh hmono ht_le
  have hfac : ∀ r : Fin qk,
      let f := Yt - emb K (sigmaAut ω hω0 r (truncLt Y₀ (M k)))
      f ≠ 0 ∧ f.leadingCoeff.natDegree = if r.1 = 0 then 1 else 0 := by
    intro r f
    by_cases hr : r.1 = 0
    · have hfeq : f = Yt - emb K (truncLt Y₀ (M k)) := by
        simp [f, hr, sigmaAut_zero]
      rw [hfeq]
      simp only [hr, ite_true]
      exact ⟨hr0.1, hr0.2.2⟩
    · have hndvd : ¬ ((qk : ℤ) ∣ (r.1 : ℤ)) := by
        intro hdvd
        have hr_pos : 0 < r.1 := Nat.pos_of_ne_zero hr
        have := Nat.le_of_dvd hr_pos (Int.ofNat_dvd.mp hdvd)
        omega
      obtain ⟨i, hik, hdvd_i, hndvd_i⟩ := exists_charIdx_of_not_dvd hm hd0 hndvd
      have hdiff := order_truncLt_sub_sigmaAut hm hω hd0 hstep hM hmono
        (show i < k from hik) hdvd_i hndvd_i
      have hlt : (emb K (truncLt Y₀ (M k) -
          sigmaAut ω hω0 r (truncLt Y₀ (M k)))).orderTop <
          (Yt - emb K (truncLt Y₀ (M k))).orderTop := by
        rw [emb_orderTop_of_ne_zero hdiff.1, hdiff.2.2.1, hr0.2.1, WithTop.coe_lt_coe]
        exact ht_min i hik
      have hsplit : f = emb K (truncLt Y₀ (M k) - sigmaAut ω hω0 r (truncLt Y₀ (M k))) +
          (Yt - emb K (truncLt Y₀ (M k))) := by
        dsimp only [f]; rw [map_sub]; ring
      have hot : f.orderTop = ((M i : ℚ) : WithTop ℚ) := by
        rw [hsplit, HahnSeries.orderTop_add_eq_left hlt, emb_orderTop_of_ne_zero hdiff.1,
          hdiff.2.2.1]
      have hlc : f.leadingCoeff =
          C (truncLt Y₀ (M k) - sigmaAut ω hω0 r (truncLt Y₀ (M k))).leadingCoeff := by
        rw [hsplit, HahnSeries.leadingCoeff_add_eq_left hlt, emb_leadingCoeff hdiff.1]
      have hne : f ≠ 0 := fun h0 ↦ by
        rw [h0, HahnSeries.orderTop_zero] at hot; exact WithTop.coe_ne_top hot.symm
      refine ⟨hne, ?_⟩
      simp [hr, hlc]
  have hev : (charPoly hm hω Y₀ d M k).eval₂ (emb K) Yt =
      ∏ r : Fin qk, (Yt - emb K (sigmaAut ω hω0 r (truncLt Y₀ (M k)))) := by
    dsimp only [charPoly, hω0]
    rw [eval₂_finsetProd]
    simp only [eval₂_sub, eval₂_X, eval₂_C]
    rfl
  rw [hev]
  have hprod_ne : ∏ r : Fin qk, (Yt - emb K (sigmaAut ω hω0 r (truncLt Y₀ (M k)))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun r _ ↦ (hfac r).1
  refine ⟨hprod_ne, ?_⟩
  rw [hahn_leadingCoeff_prod, Polynomial.natDegree_prod _ _
    fun r _ ↦ HahnSeries.leadingCoeff_ne_zero.mpr (hfac r).1]
  have hsum : ∑ r : Fin qk,
      ((Yt - emb K (sigmaAut ω hω0 r (truncLt Y₀ (M k)))).leadingCoeff).natDegree =
      ∑ r : Fin qk, (if r.1 = 0 then 1 else 0) :=
    Finset.sum_congr rfl fun r _ ↦ (hfac r).2
  rw [hsum, Finset.sum_eq_single ⟨0, hqk_pos⟩]
  · simp
  · intro r _ hr
    have hr0 : r.1 ≠ 0 := fun h ↦ hr (Fin.ext h)
    simp [hr0]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- `H_k`-adic `Z`-degree bound: every nonzero `PolyIsSigmaInv` polynomial `Q` of degree
`< N * q_k` satisfies `Q(Y_t) ≠ 0` and `(Q(Y_t)).leadingCoeff.natDegree < N`. -/
lemma eval₂_Z_deg_lt_of_polyIsSigmaInv {K : Type*} [Field K] {m h : ℕ} {ω : K}
    (hm : 0 < m) (hω : IsPrimitiveRoot ω m) {Y₀ : HahnSeries ℤ K}
    {d : Fin (h + 1) → ℕ} {M : Fin h → ℤ} (hh : 2 ≤ h)
    (hd0 : d 0 = m)
    (hstep : ∀ i : Fin h, d i.succ ∣ d i.castSucc ∧ d i.succ < d i.castSucc)
    (hM : ∀ i : Fin h, M i ∈ Y₀.support ∧ ¬ ((d i.castSucc : ℤ) ∣ M i) ∧
      (∀ j ∈ Y₀.support, j < M i → (d i.castSucc : ℤ) ∣ j) ∧
      d i.succ = Nat.gcd (d i.castSucc) (M i).natAbs)
    (hmono : StrictMono M)
    {t : ℚ} {k : Fin h} (ht_le : t ≤ (M k : ℚ))
    (ht_min : ∀ i : Fin h, i < k → (M i : ℚ) < t) :
    let Ylast := truncLt Y₀ (M ⟨h - 1, by omega⟩)
    let Yt : HahnSeries ℚ (Polynomial K) := emb K Ylast + HahnSeries.single t X
    ∀ (N : ℕ) (Q : Polynomial (HahnSeries ℤ K)),
      PolyIsSigmaInv ω (hω.ne_zero hm.ne') Q → Q ≠ 0 → Q.natDegree < N * (m / d k.castSucc) →
      Q.eval₂ (emb K) Yt ≠ 0 ∧ ((Q.eval₂ (emb K) Yt).leadingCoeff).natDegree < N := by
  classical
  intro Ylast Yt N Q hQ_inv hQ_ne hQ_deg
  let hω0 := hω.ne_zero hm.ne'
  set Hk := charPoly hm hω Y₀ d M k
  set qk := m / d k.castSucc
  obtain ⟨hHk_mon, hHk_deg, hHk_inv⟩ := charPoly_monic_deg_inv hm hω hd0 hstep hM k
  have hHk_pos : 0 < qk := by
    have hdk_dvd : d k.castSucc ∣ m :=
      hd0 ▸ dvd_of_le_chain (fun j ↦ (hstep j).1) (Fin.zero_le _)
    have hmul : qk * d k.castSucc = m := Nat.div_mul_cancel hdk_dvd
    by_contra h0
    have : qk = 0 := Nat.eq_zero_of_not_pos h0
    rw [this, zero_mul] at hmul; omega
  have hHk_ev := eval₂_charPoly_Z_deg hm hω hh hd0 hstep hM hmono ht_le ht_min
  have hexpand : ∀ (n : ℕ) (R : Polynomial (HahnSeries ℤ K)),
      PolyIsSigmaInv ω hω0 R → R.natDegree < n * qk →
      ∃ P : Fin n → Polynomial (HahnSeries ℤ K),
        (∀ j : Fin n, PolyIsSigmaInv ω hω0 (P j) ∧ (P j).natDegree < qk) ∧
        R = ∑ j : Fin n, P j * Hk ^ j.1 := by
    intro n
    induction n with
    | zero =>
      intro R _ hRdeg; simp at hRdeg
    | succ n ih =>
      intro R hR_inv hR_deg
      let r := R %ₘ Hk
      let q := R /ₘ Hk
      have hdiv_inv := hR_inv.divByMonic_and_modByMonic hHk_inv hHk_mon
      have hr_deg : r.natDegree < qk := by
        by_cases hr0 : r = 0
        · rw [hr0, natDegree_zero]; exact hHk_pos
        · have hlt := Polynomial.degree_modByMonic_lt R hHk_mon
          rw [degree_eq_natDegree hr0, degree_eq_natDegree hHk_mon.ne_zero, hHk_deg] at hlt
          exact WithBot.coe_lt_coe.mp hlt
      by_cases hn0 : n = 0
      · subst hn0
        have hq0 : q = 0 := by
          have hR_lt : R.degree < Hk.degree := by
            by_cases hR0 : R = 0
            · rw [hR0, degree_zero, degree_eq_natDegree hHk_mon.ne_zero]
              exact WithBot.bot_lt_coe _
            · rw [degree_eq_natDegree hR0, degree_eq_natDegree hHk_mon.ne_zero, hHk_deg]
              exact WithBot.coe_lt_coe.mpr (by simpa using hR_deg)
          exact (Polynomial.divByMonic_eq_zero_iff hHk_mon).mpr hR_lt
        refine ⟨fun _ ↦ r, fun _ ↦ ⟨hdiv_inv.2, hr_deg⟩, ?_⟩
        have hsplit := (Polynomial.modByMonic_add_div R Hk).symm
        rw [show R /ₘ Hk = q from rfl, hq0, mul_zero, add_zero] at hsplit
        simpa [r] using hsplit
      · have hq_deg : q.natDegree < n * qk := by
          have hdeg_q : q.natDegree = R.natDegree - qk := by
            dsimp only [q]
            rw [Polynomial.natDegree_divByMonic R hHk_mon, hHk_deg]
          have h1 : R.natDegree < n * qk + qk := by
            simpa [Nat.succ_mul] using hR_deg
          have hpos_nqk : 0 < n * qk := Nat.mul_pos (Nat.pos_of_ne_zero hn0) hHk_pos
          omega
        obtain ⟨P', hP'_prop, hP'_eq⟩ := ih q hdiv_inv.1 hq_deg
        let PNew : Fin (n + 1) → Polynomial (HahnSeries ℤ K) := Fin.cons r P'
        refine ⟨PNew, ?_, ?_⟩
        · intro j
          refine Fin.cases ?_ (fun i ↦ ?_) j
          · exact ⟨hdiv_inv.2, hr_deg⟩
          · exact hP'_prop i
        · rw [Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one]
          have h0 : PNew 0 = r := rfl
          rw [h0]
          have htail : ∑ i : Fin n, PNew i.succ * Hk ^ (i.succ).1 =
              Hk * ∑ i : Fin n, P' i * Hk ^ i.1 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hs : PNew i.succ = P' i := rfl
            rw [hs, Fin.val_succ, pow_succ]; ring
          rw [htail, ← hP'_eq]
          exact (Polynomial.modByMonic_add_div R Hk).symm
  obtain ⟨P, hP_prop, hQ_eq⟩ := hexpand N Q hQ_inv hQ_deg
  have hhy : ∀ r : Fin qk, r.1 ≠ 0 →
      (emb K (truncLt Y₀ (M k) -
        sigmaAut ω hω0 r (truncLt Y₀ (M k)))).orderTop <
      (Yt - emb K (truncLt Y₀ (M k))).orderTop := by
    intro r hr
    have hndvd : ¬ ((qk : ℤ) ∣ (r.1 : ℤ)) := by
      intro hdvd
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero hr) (Int.ofNat_dvd.mp hdvd)
      omega
    obtain ⟨i, hik, hdvd_i, hndvd_i⟩ := exists_charIdx_of_not_dvd hm hd0 hndvd
    have hdiff := order_truncLt_sub_sigmaAut hm hω hd0 hstep hM hmono
      (show i < k from hik) hdvd_i hndvd_i
    have hr0 := orderTop_Yt_sub_truncLt (K := K) (Y₀ := Y₀) hh hmono ht_le
    rw [emb_orderTop_of_ne_zero hdiff.1, hdiff.2.2.1, hr0.2.1, WithTop.coe_lt_coe]
    exact ht_min i hik
  let f : Fin N → HahnSeries ℚ (Polynomial K) :=
    fun j ↦ (P j).eval₂ (emb K) Yt * (Hk.eval₂ (emb K) Yt) ^ j.1
  have hQ_ev : Q.eval₂ (emb K) Yt = ∑ j : Fin N, f j := by
    conv_lhs => rw [hQ_eq]
    simp [f, eval₂_finsetSum, eval₂_mul, eval₂_pow]
  have hf_ne_iff : ∀ j : Fin N, f j ≠ 0 ↔ P j ≠ 0 := by
    intro j
    constructor
    · intro h h0; exact h (by simp [f, h0])
    · intro hPj
      have hPj_ev := (eval₂_polyIsSigmaInv_of_lt_q hm hω hd0 hstep hM hmono k
        (hP_prop j).1 hPj (hP_prop j).2 hhy).2.1
      exact mul_ne_zero hPj_ev (pow_ne_zero j.1 hHk_ev.1)
  have hf_deg : ∀ j : Fin N, f j ≠ 0 → ((f j).leadingCoeff).natDegree = j.1 := by
    intro j hfj
    have hPj := (hf_ne_iff j).mp hfj
    have hPj_res := eval₂_polyIsSigmaInv_of_lt_q hm hω hd0 hstep hM hmono k
      (hP_prop j).1 hPj (hP_prop j).2 hhy
    have hPj_lc_ne : ((P j).eval₂ (emb K) Yt).leadingCoeff ≠ 0 :=
      HahnSeries.leadingCoeff_ne_zero.mpr hPj_res.2.1
    have hHk_lc_ne : (Hk.eval₂ (emb K) Yt).leadingCoeff ≠ 0 :=
      HahnSeries.leadingCoeff_ne_zero.mpr hHk_ev.1
    dsimp only [f]
    rw [HahnSeries.leadingCoeff_mul, hahn_leadingCoeff_pow,
      Polynomial.natDegree_mul hPj_lc_ne (pow_ne_zero j.1 hHk_lc_ne),
      hPj_res.2.2.2, Polynomial.natDegree_C, zero_add,
      Polynomial.natDegree_pow, hHk_ev.2, mul_one]
  set S : Finset (Fin N) := (Finset.univ : Finset (Fin N)).filter fun j ↦ f j ≠ 0
  have hS_mem : ∀ j, j ∈ S ↔ f j ≠ 0 := fun j ↦ by simp [S]
  have hS : S.Nonempty := by
    by_contra hEmpty
    rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
    have hall : ∀ j : Fin N, f j = 0 := fun j ↦ by
      by_contra hj
      have : j ∈ S := (hS_mem j).mpr hj
      rw [hEmpty] at this
      exact Finset.notMem_empty j this
    have hQ0 : Q = 0 := by
      rw [hQ_eq]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hPj0 : P j = 0 := not_not.mp ((hf_ne_iff j).not.mp (not_not.mpr (hall j)))
      rw [hPj0, zero_mul]
    exact hQ_ne hQ0
  have hres := hahn_sum_distinct_Z_deg f hf_deg hS_mem hS
  rw [hQ_ev]
  exact ⟨hres.1, hres.2.2⟩

end AbhyankarMohSuzuki
