module

public import PaperLib.NumberTheory.Padics.LacunaryPhi.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import TauCeti.RingTheory.LaurentSeries.LaurentPolynomial
import PaperLib.NumberTheory.Padics.LacunaryPhi.SparseBase
import PaperLib.NumberTheory.Padics.LacunaryPhi.GreedyExtract

/-!
# Laurent-Polynomial Linear Independence of $p$-Coprime $H$-Series

This module proves that for any integer $p \ge 2$ and any commutative ring $R$, the constant
series $H_{\emptyset}(X) = 1$ together with all generalized lacunary series
$H_{a_1,\dots,a_r}(X)$ ($a_i \in \mathbb{N}_{>0}$, $p \nmid a_i$) are linearly independent over
the Laurent polynomial ring $R[T; T^{-1}]$ inside the formal Laurent series ring $R((X))$.
In particular, they are linearly independent over $\mathbb{Z}[T; T^{-1}]$ and
$(\mathbb{Z}/p^\gamma\mathbb{Z})[T; T^{-1}]$, as well as over the polynomial rings $R[X]$ inside
$R\llbracket X \rrbracket$.

## Main declarations

- `PaperLib.PowerSeries.linearIndependent_lacunaryH_laurent`: linear independence of the
  $p$-coprime family
  `fun a : {a : List ℕ+ // ∀ x ∈ a, ¬ p ∣ (x : ℕ)} ↦ (lacunaryH p a.1 R : LaurentSeries R)`
  over $R[T; T^{-1}]$ in $R((X))$.
- `PaperLib.PowerSeries.linearIndependent_lacunaryH_polynomial`: linear independence of the same
  family over $R[X]$ inside $R\llbracket X \rrbracket$.
- `PaperLib.PowerSeries.linearIndependent_lacunaryH_zmod`: specialization to
  $\mathbb{Z}/p^\gamma\mathbb{Z}$ over $(\mathbb{Z}/p^\gamma\mathbb{Z})[T; T^{-1}]$.
- `PaperLib.PowerSeries.coeff_linearComb_lacunaryH_eq_zero`: direct finite-support
  coefficient-vanishing form over $R[T; T^{-1}]$.
- `PaperLib.PowerSeries.lacunaryH_not_linearIndependent_of_dvd`: sharpness witness at $p = 2$
  showing linear independence fails if $p$-divisible indices are included ($H_2 = H_1 - X$).
-/

public section

namespace PaperLib.PowerSeries

open _root_.PowerSeries

section LinearIndep

open scoped LaurentPolynomial LaurentSeries Polynomial

private lemma natAbs_le_of_mem_support {R : Type*} [Semiring R] {q : R[T;T⁻¹]} {e : ℤ}
    (he : e ∈ q.coeff.support) : e.natAbs ≤ q.coeff.support.sup Int.natAbs :=
  Finset.le_sup (f := Int.natAbs) he

private lemma mem_foldr_max_le (l : List ℕ) {x : ℕ} (hx : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at hx
  | cons y ys ih =>
    rcases List.mem_cons.1 hx with rfl | hxs
    · exact le_max_left _ _
    · exact (ih hxs).trans (le_max_right _ _)

private lemma exists_decreasing_of_coeff_lacunaryH_ne_zero {p M : ℕ} {b : List ℕ+}
    {R : Type*} [Semiring R] (hcoeff : coeff M (lacunaryH p b R) ≠ 0) :
    ∃ n : Fin b.length → ℕ,
      (∀ i j : Fin b.length, i < j → n j < n i) ∧
        ∑ i : Fin b.length, (b[i] : ℕ) * p ^ n i = M := by
  classical
  rw [coeff_lacunaryH, lacunaryHCount_def] at hcoeff
  have hcard :
      (Finset.univ.filter fun n : Fin b.length → Fin (M + 1) ↦
        (∀ i j : Fin b.length, i < j → (n j : ℕ) < (n i : ℕ)) ∧
          ∑ i : Fin b.length, (b[i] : ℕ) * p ^ (n i : ℕ) = M).card ≠ 0 := by
    intro hc0
    apply hcoeff
    rw [hc0, Nat.cast_zero]
  obtain ⟨n, hn⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero hcard)
  rw [Finset.mem_filter] at hn
  exact ⟨fun i ↦ (n i : ℕ), hn.2.1, hn.2.2⟩

private lemma coeff_ofPowerSeries_int {R : Type*} [Semiring R] (f : R⟦X⟧) (k : ℤ) :
    (HahnSeries.ofPowerSeries ℤ R f).coeff k =
      if 0 ≤ k then coeff k.toNat f else 0 := by
  by_cases h0 : 0 ≤ k
  · rw [ite_eq_left h0]
    have hk : k = (k.toNat : ℤ) := (Int.toNat_of_nonneg h0).symm
    conv_lhs => rw [hk]
    exact HahnSeries.ofPowerSeries_apply_coeff f k.toNat
  · rw [ite_eq_right h0, HahnSeries.ofPowerSeries_apply,
      HahnSeries.embDomain_notin_image_support]
    rintro ⟨n, _, hn⟩
    simp only [Nat.castOrderEmbedding_apply] at hn
    omega

private lemma coeff_toLaurentSeries_mul_coe_powerSeries {R : Type*} [CommRing R]
    (q : R[T;T⁻¹]) (f : R⟦X⟧) (M : ℕ) :
    ((LaurentPolynomial.toLaurentSeries q * (f : R⸨X⸩)).coeff (M : ℤ)) =
      ∑ e ∈ q.coeff.support, q.coeff e *
        if 0 ≤ (M : ℤ) - e then coeff ((M : ℤ) - e).toNat f else 0 := by
  classical
  have hq : q = ∑ e ∈ q.coeff.support, AddMonoidAlgebra.single e (q.coeff e) := by
    ext n
    rw [AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
    simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases hn : n ∈ q.coeff.support
    · rw [Finset.sum_eq_single n]
      · simp
      · intro e _ hne
        simp [hne]
      · exact fun h ↦ False.elim (h hn)
    · rw [Finsupp.notMem_support_iff.mp hn]
      symm
      refine Finset.sum_eq_zero fun e he ↦ ?_
      have hne : e ≠ n := fun h ↦ hn (h ▸ he)
      simp [hne]
  conv_lhs => rw [hq]
  rw [map_sum, Finset.sum_mul, HahnSeries.coeff_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [LaurentPolynomial.toLaurentSeries_single]
  have hsingle_eq : HahnSeries.single e (q.coeff e) =
      HahnSeries.single (0 : ℤ) (q.coeff e) * HahnSeries.single e (1 : R) := by
    rw [HahnSeries.single_mul_single, zero_add, mul_one]
  rw [hsingle_eq, mul_assoc, HahnSeries.coeff_single_zero_mul]
  congr 1
  have hmul : (HahnSeries.single e (1 : R) * (f : R⸨X⸩)).coeff (M : ℤ) =
      ((f : R⸨X⸩).coeff ((M : ℤ) - e)) := by
    rw [HahnSeries.coeff_single_mul, one_mul, sub_eq_neg_add]
  rw [hmul, show ((f : R⸨X⸩) : R⸨X⸩) = HahnSeries.ofPowerSeries ℤ R f from rfl,
    coeff_ofPowerSeries_int]

private lemma coeff_linearComb_lacunaryH_eq_zero_aux {p : ℕ} (hp : 1 < p)
    {R : Type*} [CommRing R]
    (s : Finset {a : List ℕ+ // ∀ x ∈ a, ¬ p ∣ (x : ℕ)})
    (f : {a : List ℕ+ // ∀ x ∈ a, ¬ p ∣ (x : ℕ)} → R[T;T⁻¹])
    (hsum : ∑ a ∈ s, f a • (lacunaryH p a.1 R : R⸨X⸩) = 0)
    (a₀ : {a : List ℕ+ // ∀ x ∈ a, ¬ p ∣ (x : ℕ)}) (ha₀ : a₀ ∈ s) :
    f a₀ = 0 := by
  classical
  by_contra hfa₀
  let s' := s.filter fun a ↦ f a ≠ 0
  have ha₀' : a₀ ∈ s' := Finset.mem_filter.2 ⟨ha₀, hfa₀⟩
  have hsum' : ∑ a ∈ s', f a • (lacunaryH p a.1 R : R⸨X⸩) = 0 := by
    rw [← hsum, Finset.sum_filter]
    symm
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    split_ifs with h
    · rfl
    · simp only [not_not] at h
      rw [h, zero_smul]
  let nilSub : {a : List ℕ+ // ∀ x ∈ a, ¬ p ∣ (x : ℕ)} := ⟨[], fun _ hx ↦ nomatch hx⟩
  let sPos := s'.erase nilSub
  by_cases hsPos : sPos = ∅
  · have ha₀_nil : a₀ = nilSub := by
      by_contra hne
      have : a₀ ∈ sPos := Finset.mem_erase.2 ⟨hne, ha₀'⟩
      rw [hsPos] at this
      exact Finset.notMem_empty _ this
    subst ha₀_nil
    have hs'_eq : s' = {nilSub} := by
      ext x
      rw [Finset.mem_singleton]
      constructor
      · intro hx
        by_contra hne
        have : x ∈ sPos := Finset.mem_erase.2 ⟨hne, hx⟩
        rw [hsPos] at this
        exact Finset.notMem_empty _ this
      · rintro rfl
        exact ha₀'
    rw [hs'_eq, Finset.sum_singleton, lacunaryH_nil] at hsum'
    have h1coe : ((1 : R⟦X⟧) : R⸨X⸩) = 1 :=
      RingHom.map_one (HahnSeries.ofPowerSeries ℤ R)
    rw [h1coe, Algebra.smul_def, mul_one,
      LaurentPolynomial.algebraMap_eq_toLaurentSeries] at hsum'
    exact hfa₀ (LaurentPolynomial.toLaurentSeries_injective (hsum'.trans (map_zero _).symm))
  · have hsPos_ne : sPos.Nonempty := Finset.nonempty_iff_ne_empty.2 hsPos
    obtain ⟨aMax, haMax_mem, haMax_max⟩ :=
      sPos.exists_max_image (fun a ↦ a.1.length) hsPos_ne
    have haMax_ne_nil : aMax ≠ nilSub := (Finset.mem_erase.1 haMax_mem).1
    have haMax_in_s' : aMax ∈ s' := (Finset.mem_erase.1 haMax_mem).2
    have hfaMax : f aMax ≠ 0 := (Finset.mem_filter.1 haMax_in_s').2
    have hr_pos : 1 ≤ aMax.1.length := by
      refine List.length_pos_of_ne_nil fun hnil ↦ haMax_ne_nil ?_
      exact Subtype.ext hnil
    have hsupp_ne : (f aMax).coeff.support.Nonempty :=
      Finsupp.support_nonempty_iff.2 (AddMonoidAlgebra.coeff_injective.ne hfaMax)
    obtain ⟨e₀, he₀⟩ := hsupp_ne
    have hshift :
        ∑ a ∈ s', (LaurentPolynomial.T (-e₀) * f a) • (lacunaryH p a.1 R : R⸨X⸩) = 0 := by
      have hT : (LaurentPolynomial.T (-e₀) : R[T;T⁻¹]) •
          ∑ a ∈ s', f a • (lacunaryH p a.1 R : R⸨X⸩) = 0 := by
        rw [hsum', smul_zero]
      rw [Finset.smul_sum] at hT
      simpa [← mul_smul] using hT
    let g : {a : List ℕ+ // ∀ x ∈ a, ¬ p ∣ (x : ℕ)} → R[T;T⁻¹] :=
      fun a ↦ LaurentPolynomial.T (-e₀) * f a
    have hg_zero : (g aMax).coeff 0 ≠ 0 := by
      dsimp only [g]
      rw [show (LaurentPolynomial.T (-e₀) : R[T;T⁻¹]) = AddMonoidAlgebra.single (-e₀) 1 from rfl,
        AddMonoidAlgebra.coeff_single_mul_apply, one_mul, neg_neg, add_zero]
      exact Finsupp.mem_support_iff.1 he₀
    let entryMax : ℕ := s'.sup fun a ↦ (a.1.map PNat.val).foldr max 0
    let expMax : ℕ := s'.sup fun a ↦ (g a).coeff.support.sup Int.natAbs
    let d : ℕ := max 1 (max entryMax expMax)
    have hd_pos : 1 ≤ d := le_max_left _ _
    let r : ℕ := aMax.1.length
    let aFun : Fin r → ℕ := fun i ↦ (aMax.1[i] : ℕ)
    let M : ℕ := (lacunarySparseGapSum p d r aFun).toNat
    have ha_bounds : ∀ i : Fin r, 1 ≤ aFun i ∧ aFun i ≤ d ∧ ¬ p ∣ aFun i := fun i ↦ by
      refine ⟨aMax.1[i].pos, ?_, aMax.2 _ (List.getElem_mem i.isLt)⟩
      have hmem_le : (aMax.1[i] : ℕ) ≤ (aMax.1.map PNat.val).foldr max 0 :=
        mem_foldr_max_le (aMax.1.map PNat.val)
          (List.mem_map.2 ⟨aMax.1[i], List.getElem_mem i.isLt, rfl⟩)
      have hsup : (aMax.1.map PNat.val).foldr max 0 ≤ entryMax :=
        Finset.le_sup (f := fun a : {a : List ℕ+ // ∀ x ∈ a, ¬ p ∣ (x : ℕ)} ↦
          (a.1.map PNat.val).foldr max 0) haMax_in_s'
      exact hmem_le.trans (hsup.trans (le_max_left _ _ |>.trans (le_max_right _ _)))
    have hM_int : (M : ℤ) = lacunarySparseGapSum p d r aFun := by
      have hnonneg : 0 ≤ lacunarySparseGapSum p d r aFun := by
        rw [lacunarySparseGapSum_def]
        refine Finset.sum_nonneg fun i _ ↦ ?_
        positivity
      exact Int.toNat_of_nonneg hnonneg
    have hM_ge : (p : ℤ) ^ (2 * d) ≤ (M : ℤ) := by
      rw [hM_int, lacunarySparseGapSum_def]
      let iLast : Fin r := ⟨r - 1, Nat.sub_lt hr_pos Nat.one_pos⟩
      have hterm : (p : ℤ) ^ (2 * d) ≤
          (aFun iLast : ℤ) * (p : ℤ) ^ (2 * d * (r - iLast.1)) := by
        have hsub : r - iLast.1 = 1 := by dsimp [iLast]; omega
        rw [hsub, mul_one]
        exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast (ha_bounds iLast).1)
      refine hterm.trans ?_
      exact Finset.single_le_sum (f := fun i : Fin r ↦ (aFun i : ℤ) * (p : ℤ) ^ (2 * d * (r - i.1)))
        (fun i _ ↦ by positivity) (Finset.mem_univ iLast)
    have hterm_zero : ∀ a ∈ s', a ≠ aMax →
        ((LaurentPolynomial.toLaurentSeries (g a) * (lacunaryH p a.1 R : R⸨X⸩)).coeff (M : ℤ)) =
          0 := by
      intro a ha hane
      rw [coeff_toLaurentSeries_mul_coe_powerSeries]
      refine Finset.sum_eq_zero fun e he ↦ ?_
      have he_abs : (|e| : ℤ) ≤ d := by
        have h1 : e.natAbs ≤ (g a).coeff.support.sup Int.natAbs :=
          natAbs_le_of_mem_support he
        have h2 : (g a).coeff.support.sup Int.natAbs ≤ expMax :=
          Finset.le_sup (f := fun x : {a : List ℕ+ // ∀ x ∈ a, ¬ p ∣ (x : ℕ)} ↦
            (g x).coeff.support.sup Int.natAbs) ha
        have h3 : e.natAbs ≤ d := h1.trans (h2.trans (le_max_right _ _ |>.trans (le_max_right _ _)))
        have h4 : |e| = (e.natAbs : ℤ) := (Int.natCast_natAbs e).symm
        rw [h4]
        exact_mod_cast h3
      by_cases h0 : 0 ≤ (M : ℤ) - e
      · rw [ite_eq_left h0]
        by_cases ha_nil : a = nilSub
        · subst ha_nil
          rw [lacunaryH_nil, coeff_one]
          have hne0 : ((M : ℤ) - e).toNat ≠ 0 := by
            have hlt : (d : ℤ) < (p : ℤ) ^ (2 * d) := by
              have h1 : (d : ℤ) < (2 : ℤ) ^ d := by
                exact_mod_cast Nat.lt_pow_self (by decide : 1 < 2) (n := d)
              have h2 : (2 : ℤ) ^ d ≤ (p : ℤ) ^ d :=
                pow_le_pow_left₀ (by decide) (by exact_mod_cast (hp : 2 ≤ p)) d
              have h3 : (p : ℤ) ^ d < (p : ℤ) ^ (2 * d) :=
                pow_lt_pow_right₀ (by exact_mod_cast hp) (by omega)
              exact (h1.trans_le h2).trans h3
            have hle_e : e ≤ d := (le_abs_self e).trans he_abs
            omega
          simp [hne0]
        · have ha_pos : a ∈ sPos := Finset.mem_erase.2 ⟨ha_nil, ha⟩
          have hlen_le : a.1.length ≤ r := haMax_max a ha_pos
          have ha_len_pos : 1 ≤ a.1.length := List.length_pos_of_ne_nil fun hnil ↦
            ha_nil (Subtype.ext hnil)
          by_cases hcoeff : coeff ((M : ℤ) - e).toNat (lacunaryH p a.1 R) = 0
          · rw [hcoeff, mul_zero]
          · exfalso
            obtain ⟨n, hn_dec, hn_sum⟩ := exists_decreasing_of_coeff_lacunaryH_ne_zero hcoeff
            let bFun : Fin a.1.length → ℕ := fun j ↦ (a.1[j] : ℕ)
            have hb_bounds : ∀ j : Fin a.1.length, 1 ≤ bFun j ∧ bFun j ≤ d ∧ ¬ p ∣ bFun j :=
              fun j ↦ by
                refine ⟨a.1[j].pos, ?_, a.2 _ (List.getElem_mem j.isLt)⟩
                have hmem_le : (a.1[j] : ℕ) ≤ (a.1.map PNat.val).foldr max 0 :=
                  mem_foldr_max_le (a.1.map PNat.val)
                    (List.mem_map.2 ⟨a.1[j], List.getElem_mem j.isLt, rfl⟩)
                have hsup : (a.1.map PNat.val).foldr max 0 ≤ entryMax :=
                  Finset.le_sup (f := fun x : {a : List ℕ+ // ∀ x ∈ a, ¬ p ∣ (x : ℕ)} ↦
                    (x.1.map PNat.val).foldr max 0) ha
                exact hmem_le.trans (hsup.trans (le_max_left _ _ |>.trans (le_max_right _ _)))
            have heq_sparse :
                lacunarySparseGapSum p d r aFun =
                  lacunarySparseWeightedSum p a.1.length bFun n + e := by
              rw [← hM_int, lacunarySparseWeightedSum_def]
              have hsum_z : (∑ j : Fin a.1.length, (bFun j : ℤ) * (p : ℤ) ^ n j) =
                  (M : ℤ) - e := by
                have hz := congrArg (Int.ofNat) hn_sum
                rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, Int.toNat_of_nonneg h0] at hz
                push_cast [bFun] at hz ⊢
                exact hz
              linarith
            obtain ⟨hreq, _, hmatch⟩ := lacunary_sparse_unique hp hd_pos hlen_le ha_len_pos
              aFun bFun n e ha_bounds hb_bounds hn_dec he_abs heq_sparse
            apply hane
            apply Subtype.ext
            refine List.ext_getElem hreq.symm fun i hi1 hi2 ↦ ?_
            apply PNat.coe_injective
            have hmi := (hmatch ⟨i, hi1⟩).1
            exact hmi.symm
      · rw [ite_eq_right h0, mul_zero]
    have hterm_max :
        ((LaurentPolynomial.toLaurentSeries (g aMax) *
          (lacunaryH p aMax.1 R : R⸨X⸩)).coeff (M : ℤ)) = (g aMax).coeff 0 := by
      rw [coeff_toLaurentSeries_mul_coe_powerSeries]
      have h0_mem : (0 : ℤ) ∈ (g aMax).coeff.support :=
        Finsupp.mem_support_iff.2 hg_zero
      rw [Finset.sum_eq_single (0 : ℤ)]
      · have h0le : (0 : ℤ) ≤ (M : ℤ) - 0 := by omega
        rw [ite_eq_left h0le, sub_zero, Int.toNat_natCast]
        have hM_coeff : coeff M (lacunaryH p aMax.1 R) = 1 := by
          let hn₀ : Fin r → ℕ := fun i ↦ 2 * d * (r - i.1)
          have hdec₀ : ∀ i j : Fin r, i < j → hn₀ j < hn₀ i := fun i j hij ↦ by
            dsimp only [hn₀]
            have _hi : i.1 < r := i.isLt
            have _hj : j.1 < r := j.isLt
            have _hij' : i.1 < j.1 := hij
            have : r - j.1 < r - i.1 := by omega
            nlinarith [hd_pos]
          have hsum₀ : ∑ i : Fin r, (aMax.1[i] : ℕ) * p ^ hn₀ i = M := by
            have hz : (∑ i : Fin r, (aFun i : ℤ) * (p : ℤ) ^ hn₀ i) = (M : ℤ) := by
              rw [hM_int, lacunarySparseGapSum_def]
            exact_mod_cast hz
          have hbound₀ : ∀ i : Fin r, hn₀ i < M + 1 := fun i ↦ by
            have h1 : hn₀ i < p ^ hn₀ i := Nat.lt_pow_self hp
            have h2 : p ^ hn₀ i ≤ (aMax.1[i] : ℕ) * p ^ hn₀ i :=
              Nat.le_mul_of_pos_left _ aMax.1[i].pos
            have h3 : (aMax.1[i] : ℕ) * p ^ hn₀ i ≤
                ∑ j : Fin r, (aMax.1[j] : ℕ) * p ^ hn₀ j :=
              Finset.single_le_sum (f := fun j : Fin r ↦ (aMax.1[j] : ℕ) * p ^ hn₀ j)
                (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
            omega
          let n₀Fin : Fin r → Fin (M + 1) := fun i ↦ ⟨hn₀ i, hbound₀ i⟩
          have hle1 : lacunaryHCount p M aMax.1 ≤ 1 :=
            lacunaryHCount_le_one_of_not_dvd hp M aMax.1 fun x hx ↦ aMax.2 x hx
          have hge1 : 1 ≤ lacunaryHCount p M aMax.1 := by
            rw [lacunaryHCount_def]
            exact Nat.succ_le_of_lt (Finset.card_pos.2
              ⟨n₀Fin, Finset.mem_filter.2 ⟨Finset.mem_univ _, hdec₀, hsum₀⟩⟩)
          rw [coeff_lacunaryH, le_antisymm hle1 hge1, Nat.cast_one]
        rw [hM_coeff, mul_one]
      · intro e he hne
        have he_abs : (|e| : ℤ) ≤ d := by
          have h1 : e.natAbs ≤ (g aMax).coeff.support.sup Int.natAbs :=
            natAbs_le_of_mem_support he
          have h2 : (g aMax).coeff.support.sup Int.natAbs ≤ expMax :=
            Finset.le_sup (f := fun x : {a : List ℕ+ // ∀ x ∈ a, ¬ p ∣ (x : ℕ)} ↦
              (g x).coeff.support.sup Int.natAbs) haMax_in_s'
          have h3 : e.natAbs ≤ d :=
            h1.trans (h2.trans (le_max_right _ _ |>.trans (le_max_right _ _)))
          have h4 : |e| = (e.natAbs : ℤ) := (Int.natCast_natAbs e).symm
          rw [h4]
          exact_mod_cast h3
        by_cases h0 : 0 ≤ (M : ℤ) - e
        · rw [ite_eq_left h0]
          by_cases hcoeff : coeff ((M : ℤ) - e).toNat (lacunaryH p aMax.1 R) = 0
          · rw [hcoeff, mul_zero]
          · exfalso
            obtain ⟨n, hn_dec, hn_sum⟩ := exists_decreasing_of_coeff_lacunaryH_ne_zero hcoeff
            have heq_sparse :
                lacunarySparseGapSum p d r aFun =
                  lacunarySparseWeightedSum p r aFun n + e := by
              rw [← hM_int, lacunarySparseWeightedSum_def]
              have hsum_z : (∑ j : Fin r, (aFun j : ℤ) * (p : ℤ) ^ n j) = (M : ℤ) - e := by
                have hz := congrArg (Int.ofNat) hn_sum
                rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, Int.toNat_of_nonneg h0] at hz
                push_cast [aFun] at hz ⊢
                exact hz
              linarith
            obtain ⟨_, he0, _⟩ := lacunary_sparse_unique hp hd_pos le_rfl hr_pos
              aFun aFun n e ha_bounds ha_bounds hn_dec he_abs heq_sparse
            exact hne he0
        · rw [ite_eq_right h0, mul_zero]
      · intro hnot
        exact False.elim (hnot h0_mem)
    have hcoeff_shift := congrArg (fun x : R⸨X⸩ ↦ x.coeff (M : ℤ)) hshift
    rw [HahnSeries.coeff_sum, HahnSeries.coeff_zero, Finset.sum_eq_single aMax] at hcoeff_shift
    · simp only [Algebra.smul_def, LaurentPolynomial.algebraMap_eq_toLaurentSeries] at hcoeff_shift
      rw [hterm_max] at hcoeff_shift
      exact hg_zero hcoeff_shift
    · intro a ha hne
      simp only [Algebra.smul_def, LaurentPolynomial.algebraMap_eq_toLaurentSeries]
      exact hterm_zero a ha hne
    · intro hnot
      exact False.elim (hnot haMax_in_s')

/-- **Laurent-polynomial linear independence of $p$-coprime $H$-series**: for any integer
$p \ge 2$ and any commutative ring $R$, the constant series $H_\emptyset(X) = 1$ together with all
generalized lacunary series $H_{a_1,\dots,a_r}(X)$ ($p \nmid a_i$) are linearly independent over
$R[T; T^{-1}]$ inside $R((X))$. -/
theorem linearIndependent_lacunaryH_laurent {p : ℕ} (hp : 1 < p) (R : Type*) [CommRing R] :
    LinearIndependent R[T;T⁻¹]
      (fun a : {a : List ℕ+ // ∀ x ∈ a, ¬ p ∣ (x : ℕ)} ↦ (lacunaryH p a.1 R : R⸨X⸩)) := by
  classical
  nontriviality R
  rw [linearIndependent_iff']
  intro s f hsum a₀ ha₀
  exact coeff_linearComb_lacunaryH_eq_zero_aux hp s f hsum a₀ ha₀

/-- **Polynomial linear independence of $p$-coprime $H$-series**: for any integer $p \ge 2$ and
any commutative ring $R$, the $p$-coprime generalized lacunary series $H_a(X)$ are linearly
independent over $R[X]$ inside $R\llbracket X \rrbracket$. -/
theorem linearIndependent_lacunaryH_polynomial {p : ℕ} (hp : 1 < p) (R : Type*) [CommRing R] :
    LinearIndependent R[X]
      (fun a : {a : List ℕ+ // ∀ x ∈ a, ¬ p ∣ (x : ℕ)} ↦ lacunaryH p a.1 R) := by
  classical
  nontriviality R
  let ι := {a : List ℕ+ // ∀ x ∈ a, ¬ p ∣ (x : ℕ)}
  have hlaurent := linearIndependent_lacunaryH_laurent hp R
  have hinj_smul : Function.Injective (fun r : R[X] ↦ r • (1 : R[T;T⁻¹])) := by
    intro q₁ q₂ hq
    simp only [Algebra.smul_def, mul_one] at hq
    exact Polynomial.toLaurent_injective hq
  have hpoly_sub :
      LinearIndependent R[X]
        (fun a : ι ↦ (lacunaryH p a.1 R : R⸨X⸩)) :=
    hlaurent.restrict_scalars hinj_smul
  let coePS : R⟦X⟧ →ₗ[R[X]] R⸨X⸩ :=
    { toFun := fun f ↦ (f : R⸨X⸩)
      map_add' := map_add (HahnSeries.ofPowerSeries ℤ R)
      map_smul' := fun q f ↦ by
        simp only [Algebra.smul_def, RingHom.id_apply, _root_.PowerSeries.algebraMap_apply',
          Algebra.algebraMap_self, map_id]
        change (HahnSeries.ofPowerSeries ℤ R) ((q : R⟦X⟧) * f) =
          algebraMap R[X] R⸨X⸩ q * (HahnSeries.ofPowerSeries ℤ R) f
        rw [RingHom.map_mul, IsScalarTower.algebraMap_apply R[X] R[T;T⁻¹] R⸨X⸩,
          LaurentPolynomial.algebraMap_eq_toLaurent,
          LaurentPolynomial.algebraMap_eq_toLaurentSeries,
          LaurentPolynomial.toLaurentSeries_toLaurent] }
  have hcoe_eq : (coePS ∘ fun a : ι ↦ lacunaryH p a.1 R) =
      (fun a : ι ↦ (lacunaryH p a.1 R : R⸨X⸩)) := rfl
  exact (hcoe_eq ▸ hpoly_sub).of_comp coePS

/-- **Modular Laurent-polynomial linear independence**: for any integer $p \ge 2$ and modulus
$M : \mathbb{N}$ (in particular $M = p^\gamma$), the $p$-coprime series $H_a(X)$ are linearly
independent over $(\mathbb{Z}/M\mathbb{Z})[T; T^{-1}]$ inside $(\mathbb{Z}/M\mathbb{Z})((X))$. -/
theorem linearIndependent_lacunaryH_zmod {p : ℕ} (hp : 1 < p) (M : ℕ) :
    LinearIndependent (ZMod M)[T;T⁻¹]
      (fun a : {a : List ℕ+ // ∀ x ∈ a, ¬ p ∣ (x : ℕ)} ↦
        (lacunaryH p a.1 (ZMod M) : (ZMod M)⸨X⸩)) :=
  linearIndependent_lacunaryH_laurent hp (ZMod M)

/-- Direct finite-sum coefficient-extraction form of Laurent-polynomial linear independence: if a
finite $R[T; T^{-1}]$-linear combination of distinct $p$-coprime $H$-series vanishes in $R((X))$,
then every coefficient Laurent polynomial vanishes. -/
theorem coeff_linearComb_lacunaryH_eq_zero {p : ℕ} (hp : 1 < p) (R : Type*) [CommRing R]
    {s : Finset {a : List ℕ+ // ∀ x ∈ a, ¬ p ∣ (x : ℕ)}}
    (q : {a : List ℕ+ // ∀ x ∈ a, ¬ p ∣ (x : ℕ)} → R[T;T⁻¹])
    (hsum : ∑ a ∈ s, q a • (lacunaryH p a.1 R : R⸨X⸩) = 0) :
    ∀ a ∈ s, q a = 0 :=
  (linearIndependent_iff'.1 (linearIndependent_lacunaryH_laurent hp R)) s q hsum

/-- Concrete base witness for linear independence: at $p = 2$, $H_{[1]}(X)$ and
$H_{[1, 1]}(X)$ are linearly independent over $\mathbb{Z}[T; T^{-1}]$ in $\mathbb{Z}((X))$
(and if $q_1 \cdot H_{[1]} + q_2 \cdot H_{[1,1]} = 0$, then $q_1 = q_2 = 0$). -/
private theorem lacunaryH_two_pair_indep_witness (q₁ q₂ : ℤ[T;T⁻¹])
    (h : q₁ • (lacunaryH 2 [1] ℤ : ℤ⸨X⸩) + q₂ • (lacunaryH 2 [1, 1] ℤ : ℤ⸨X⸩) = 0) :
    q₁ = 0 ∧ q₂ = 0 := by
  let a₁ : {a : List ℕ+ // ∀ x ∈ a, ¬ 2 ∣ (x : ℕ)} := ⟨[1], by decide⟩
  let a₂ : {a : List ℕ+ // ∀ x ∈ a, ¬ 2 ∣ (x : ℕ)} := ⟨[1, 1], by decide⟩
  have hne : a₁ ≠ a₂ := by decide
  let s : Finset {a : List ℕ+ // ∀ x ∈ a, ¬ 2 ∣ (x : ℕ)} := {a₁, a₂}
  let q : {a : List ℕ+ // ∀ x ∈ a, ¬ 2 ∣ (x : ℕ)} → ℤ[T;T⁻¹] :=
    fun a ↦ if a = a₁ then q₁ else if a = a₂ then q₂ else 0
  have hsum : ∑ a ∈ s, q a • (lacunaryH 2 a.1 ℤ : ℤ⸨X⸩) = 0 := by
    rw [Finset.sum_pair hne]
    simp only [q, ite_eq_left rfl, ite_eq_right hne.symm]
    exact h
  have hzero := coeff_linearComb_lacunaryH_eq_zero (by decide) ℤ q hsum
  refine ⟨?_, ?_⟩
  · simpa [q] using hzero a₁ (Finset.mem_insert_self a₁ _)
  · simpa [q, hne.symm] using hzero a₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self a₂))

/-- Sharpness witness for the $p$-coprimality condition: at $p = 2$, allowing the parameter
$b = [2]$ (divisible by $2$) yields the nontrivial $\mathbb{Z}[X]$-linear relation
$H_{[2]}(X) - H_{[1]}(X) + X H_{\emptyset}(X) = 0$. -/
theorem lacunaryH_not_linearIndependent_of_dvd :
    (1 : ℤ[T;T⁻¹]) • (lacunaryH 2 [2] ℤ : ℤ⸨X⸩) +
      (-1 : ℤ[T;T⁻¹]) • (lacunaryH 2 [1] ℤ : ℤ⸨X⸩) +
      (LaurentPolynomial.T 1 : ℤ[T;T⁻¹]) • (lacunaryH 2 [] ℤ : ℤ⸨X⸩) = 0 := by
  have hrel : (lacunaryH 2 [2] ℤ : ℤ⟦X⟧) = lacunaryH 2 [1] ℤ - (X : ℤ⟦X⟧) := by
    rw [lacunaryH_singleton (by decide) 2 ℤ, lacunaryH_singleton_one (by decide) ℤ]
    exact expand_lacunaryPhi_eq_sub (p := 2) (by decide) ℤ
  have hcoe : (lacunaryH 2 [2] ℤ : ℤ⸨X⸩) - (lacunaryH 2 [1] ℤ : ℤ⸨X⸩) +
      ((X : ℤ⟦X⟧) : ℤ⸨X⸩) = 0 := by
    have h0 := congrArg (HahnSeries.ofPowerSeries ℤ ℤ) hrel
    rw [map_sub] at h0
    change (lacunaryH 2 [2] ℤ : ℤ⸨X⸩) = (lacunaryH 2 [1] ℤ : ℤ⸨X⸩) - ((X : ℤ⟦X⟧) : ℤ⸨X⸩) at h0
    rw [h0]
    ring
  rw [lacunaryH_nil]
  have h1coe : ((1 : ℤ⟦X⟧) : ℤ⸨X⸩) = (1 : ℤ⸨X⸩) := RingHom.map_one _
  have hT1 : (LaurentPolynomial.T 1 : ℤ[T;T⁻¹]) • ((1 : ℤ⟦X⟧) : ℤ⸨X⸩) = ((X : ℤ⟦X⟧) : ℤ⸨X⸩) := by
    rw [h1coe, Algebra.smul_def, LaurentPolynomial.algebraMap_eq_toLaurentSeries,
      LaurentPolynomial.toLaurentSeries_T, mul_one,
      show ((X : ℤ⟦X⟧) : ℤ⸨X⸩) = HahnSeries.single 1 1 from HahnSeries.ofPowerSeries_X]
  rw [hT1]
  simpa [sub_eq_add_neg, add_assoc, Algebra.smul_def] using hcoe

end LinearIndep

end PaperLib.PowerSeries
