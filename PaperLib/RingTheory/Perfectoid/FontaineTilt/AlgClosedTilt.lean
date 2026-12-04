module

public import PaperLib.RingTheory.Perfectoid.TiltField
public import Mathlib.Analysis.Normed.Field.Krasner
public import Mathlib.FieldTheory.Perfect

import Mathlib.Analysis.Normed.Field.Approximation
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Tilting Equivalence of Algebraic Closure on Perfectoid Fields

Fix a prime `p`. This module proves two foundational results on algebraic closure in ultrametric
perfectoid fields (Scholze, *Perfectoid spaces*, Proposition 3.8):

1. **Algebraic closure from dense subfields in perfect fields**
   (`PerfectoidField.isAlgClosed_of_denseRange_of_perfectField`): if `E` is an algebraically closed
   dense subfield of a complete ultrametric nontrivially normed perfect field `L` (in any
   characteristic), then `L` is algebraically closed.
2. **Bidirectional tilting equivalence for algebraic closure**
   (`PerfectoidField.Tilt.isAlgClosed_of_isAlgClosed`,
   `PerfectoidField.Tilt.isAlgClosed_untilt_of_isAlgClosed`,
   `PerfectoidField.Tilt.isAlgClosed_iff`): a perfectoid field `K` at `p` is algebraically closed
   if and only if its tilt `Tilt p K` is algebraically closed.

## Main declarations

* `PerfectoidField.isAlgClosed_of_denseRange_of_perfectField`: dense algebraically closed subfields
  force algebraic closure of any complete ultrametric nontrivially normed perfect field.
* `PerfectoidField.Tilt.isAlgClosed_of_isAlgClosed`: if `K` is algebraically closed, then
  `Tilt p K` is algebraically closed.
* `PerfectoidField.Tilt.isAlgClosed_untilt_of_isAlgClosed`: if `Tilt p K` is algebraically closed,
  then `K` is algebraically closed.
* `PerfectoidField.Tilt.isAlgClosed_iff`: `IsAlgClosed (Tilt p K) ↔ IsAlgClosed K`.
-/

@[expose] public section

noncomputable section

universe u

open Filter Topology Polynomial TauCeti.Huber TauCeti.Perfectoid
open scoped IntermediateField

namespace PerfectoidField

section DensePerfect

/-- If `E` is an algebraically closed dense subfield of a complete ultrametric nontrivially normed
perfect field `L` (in arbitrary characteristic), then `L` is algebraically closed. -/
theorem isAlgClosed_of_denseRange_of_perfectField {E L : Type*} [Field E]
    [NontriviallyNormedField L] [CompleteSpace L] [PerfectField L] [IsUltrametricDist L]
    [Algebra E L] (hd : DenseRange (algebraMap E L)) [IsAlgClosed E] : IsAlgClosed L := by
  apply IsAlgClosed.of_exists_root
  intro f fmon firr
  have fnatdeg0 : f.natDegree ≠ 0 := firr.natDegree_pos.ne'
  let M := f.SplittingField
  let _instNF : NormedField M := spectralNorm.normedField L M
  let _instNA : NormedAlgebra L M := spectralNorm.normedAlgebra L M
  have hdeg_ne : (f.map (algebraMap L M)).degree ≠ 0 := by
    rw [degree_map_eq_of_injective (algebraMap L M).injective]
    exact degree_ne_of_natDegree_ne fnatdeg0
  let a : M := rootOfSplits (SplittingField.splits f) hdeg_ne
  have fa0 : f.aeval a = 0 := by
    rw [← eval_map_algebraMap]
    exact eval_rootOfSplits (SplittingField.splits f) hdeg_ne
  have hmin : f = minpoly L a := minpoly.eq_of_irreducible_of_monic firr fa0 fmon
  classical
  let S : Finset M := (f.rootSet M).toFinset.filter fun x ↦ x ≠ a
  let δ : ℝ :=
    if hS : S.Nonempty then Finset.min' (S.image fun x ↦ ‖a - x‖) (Finset.image_nonempty.mpr hS)
    else 1
  have norm_sub_le : ∀ a' : M, IsConjRoot L a a' → a ≠ a' → δ ≤ ‖a - a'‖ := by
    intro a' conj hne
    have ha'_mem : a' ∈ f.rootSet M := by
      have hm := (isConjRoot_iff_mem_minpoly_rootSet ⟨f, fmon, fa0⟩).mp conj
      rwa [← hmin] at hm
    by_cases hS : S.Nonempty
    · simp only [hS, ↓reduceDIte, δ]
      apply Finset.min'_le (S.image fun x ↦ ‖a - x‖) ‖a - a'‖
      apply Finset.mem_image_of_mem
      rw [Finset.mem_filter, Set.mem_toFinset]
      exact ⟨ha'_mem, hne.symm⟩
    · exfalso
      rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hS
      have hnotne := hS (Set.mem_toFinset.mpr ha'_mem)
      push Not at hnotne
      exact hne hnotne.symm
  have δpos : 0 < δ := by
    by_cases hS : S.Nonempty
    · simp only [hS, ↓reduceDIte, δ]
      rw [Finset.lt_min'_iff]
      intro y hy
      obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp hy
      rw [Finset.mem_filter] at ha'
      rw [norm_pos_iff, sub_ne_zero]
      exact ha'.2.symm
    · simp only [hS, ↓reduceDIte, δ]
      exact one_pos
  have hmax_pos : 0 < max ‖a‖ 1 := lt_of_lt_of_le one_pos (le_max_right ‖a‖ 1)
  have hε : 0 < (δ / max ‖a‖ 1) ^ f.natDegree / (f.natDegree + 1 : ℝ) :=
    div_pos (pow_pos (div_pos δpos hmax_pos) _) (Nat.cast_add_one_pos _)
  obtain ⟨g, gmon, gdeg, gcoeff⟩ :=
    exists_monic_and_natDegree_eq_and_norm_map_algebraMap_coeff_sub_lt hd fmon hε
  have hgsplits : ((g.map (algebraMap E L)).map (algebraMap L M)).Splits := by
    rw [Polynomial.map_map]
    exact (IsAlgClosed.splits g).map ((algebraMap L M).comp (algebraMap E L))
  obtain ⟨b, hb, hab0⟩ := exists_aroots_norm_sub_lt_of_norm_coeff_sub_lt
    hε fa0 fmon (gmon.map _) (gdeg ▸ g.natDegree_map _) gcoeff hgsplits
  have hab : ‖a - b‖ < δ := by
    have hd_ne : (f.natDegree : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr fnatdeg0
    have hd1_ne : (f.natDegree : ℝ) + 1 ≠ 0 := (Nat.cast_add_one_pos f.natDegree).ne'
    have hmul_eq :
        ((f.natDegree : ℝ) + 1) * ((δ / max ‖a‖ 1) ^ f.natDegree / (f.natDegree + 1 : ℝ)) =
          (δ / max ‖a‖ 1) ^ f.natDegree :=
      mul_div_cancel₀ _ hd1_ne
    rw [hmul_eq, ← Real.rpow_natCast (δ / max ‖a‖ 1),
      ← Real.rpow_mul (div_pos δpos hmax_pos).le, mul_inv_cancel₀ hd_ne,
      Real.rpow_one, div_mul_cancel₀ _ hmax_pos.ne'] at hab0
    exact hab0
  have bbot : b ∈ (⊥ : IntermediateField L M) := by
    rw [Polynomial.aroots_def, Splits.roots_map ((IsAlgClosed.splits g).map _),
      Multiset.mem_map] at hb
    obtain ⟨bL, _, hbL⟩ := hb
    rw [IntermediateField.mem_bot]
    exact ⟨bL, hbL⟩
  rw [Polynomial.mem_aroots] at hb
  have hb_int : IsIntegral L b := ⟨g.map (algebraMap E L), gmon.map _, hb.2⟩
  have hmin_splits : ((minpoly L a).map (algebraMap L M)).Splits := by
    rw [← hmin]
    exact SplittingField.splits f
  have hsep : (minpoly L a).Separable :=
    PerfectField.separable_of_irreducible (minpoly.irreducible ⟨f, fmon, fa0⟩)
  have ha_mem : a ∈ L⟮b⟯ :=
    IsKrasner.krasner hsep hmin_splits hb_int fun a' h1 h2 ↦
      lt_of_lt_of_le hab (norm_sub_le a' h1 h2)
  rw [IntermediateField.adjoin_simple_eq_bot_iff.mpr bbot, IntermediateField.mem_bot] at ha_mem
  obtain ⟨a₀, ha₀⟩ := ha_mem
  refine ⟨a₀, ?_⟩
  apply (algebraMap L M).injective
  rw [← Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval, ha₀, fa0, map_zero]

end DensePerfect

namespace Tilt

section PolynomialHelpers

private theorem norm_finset_sum_le_of_le {R : Type*} [SeminormedRing R] [IsUltrametricDist R]
    {ι : Type*} (s : Finset ι) (f : ι → R) {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ B) : ‖∑ i ∈ s, f i‖ ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, norm_zero]
    exact hB
  | insert a t hat ih =>
    rw [Finset.sum_insert hat]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · exact hf a (Finset.mem_insert_self a t)
    · exact ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)

private theorem norm_root_le_one_of_monic {K : Type*} [NormedField K] [IsUltrametricDist K]
    {P : K[X]} (hP : P.Monic) (hcoeff : ∀ i : ℕ, ‖P.coeff i‖ ≤ 1) {x : K}
    (hx : P.eval x = 0) : ‖x‖ ≤ 1 := by
  by_contra! hgt
  have hx_pos : 0 < ‖x‖ := one_pos.trans hgt
  rcases eq_or_ne P.natDegree 0 with hd0 | hd_ne
  · rw [hP.natDegree_eq_zero.mp hd0, eval_one] at hx
    exact one_ne_zero hx
  · have heval : P.eval x =
        (∑ i ∈ Finset.range P.natDegree, P.coeff i * x ^ i) + x ^ P.natDegree := by
      rw [eval_eq_sum_range, Finset.sum_range_succ, hP.coeff_natDegree, one_mul]
    have hpow_eq : x ^ P.natDegree = -∑ i ∈ Finset.range P.natDegree, P.coeff i * x ^ i := by
      rw [heval] at hx
      exact eq_neg_of_add_eq_zero_right hx
    have hsum_le : ‖∑ i ∈ Finset.range P.natDegree, P.coeff i * x ^ i‖ ≤
        ‖x‖ ^ (P.natDegree - 1) := by
      refine norm_finset_sum_le_of_le _ _ (pow_nonneg hx_pos.le _) fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      rw [norm_mul, norm_pow]
      calc
        ‖P.coeff i‖ * ‖x‖ ^ i ≤ 1 * ‖x‖ ^ i :=
          mul_le_mul_of_nonneg_right (hcoeff i) (pow_nonneg hx_pos.le i)
        _ = ‖x‖ ^ i := one_mul _
        _ ≤ ‖x‖ ^ (P.natDegree - 1) := pow_le_pow_right₀ hgt.le (by omega)
    have hxd_le : ‖x‖ ^ P.natDegree ≤ ‖x‖ ^ (P.natDegree - 1) := by
      rw [← norm_pow, hpow_eq, norm_neg]
      exact hsum_le
    have hxd_gt : ‖x‖ ^ (P.natDegree - 1) < ‖x‖ ^ P.natDegree :=
      pow_lt_pow_right₀ hgt (Nat.sub_one_lt hd_ne)
    exact hxd_gt.not_ge hxd_le

private theorem norm_coeff_multiset_prod_lt_one {K : Type*} [NormedField K] [IsUltrametricDist K]
    (s : Multiset K) (hs : ∀ w ∈ s, ‖w‖ < 1) :
    ∀ r < Multiset.card s, ‖((s.map fun w ↦ X - C w).prod).coeff r‖ < 1 := by
  induction s using Multiset.induction_on with
  | empty =>
    intro r hr
    exact absurd hr (Nat.not_lt_zero r)
  | cons w t ih =>
    intro r hr
    rw [Multiset.card_cons] at hr
    rw [Multiset.map_cons, Multiset.prod_cons]
    let Q : K[X] := (t.map fun u ↦ X - C u).prod
    have hQ_mon : Q.Monic := monic_multisetProd_X_sub_C t
    have hQ_deg : Q.natDegree = Multiset.card t := natDegree_multiset_prod_X_sub_C_eq_card t
    have hw : ‖w‖ < 1 := hs w (Multiset.mem_cons_self w t)
    have ht : ∀ u ∈ t, ‖u‖ < 1 := fun u hu ↦ hs u (Multiset.mem_cons_of_mem hu)
    have hQ_le : ∀ j : ℕ, ‖Q.coeff j‖ ≤ 1 := by
      intro j
      rcases lt_trichotomy j (Multiset.card t) with hlt | rfl | hgt
      · exact (ih ht j hlt).le
      · rw [← hQ_deg, hQ_mon.coeff_natDegree, norm_one]
      · rw [coeff_eq_zero_of_natDegree_lt (hQ_deg.trans_lt hgt), norm_zero]
        exact zero_le_one
    change ‖((X - C w) * Q).coeff r‖ < 1
    rw [sub_mul, coeff_sub, coeff_C_mul]
    rcases r with _ | j
    · rw [coeff_X_mul_zero, zero_sub, norm_neg, norm_mul]
      calc
        ‖w‖ * ‖Q.coeff 0‖ ≤ ‖w‖ * 1 := mul_le_mul_of_nonneg_left (hQ_le 0) (norm_nonneg w)
        _ = ‖w‖ := mul_one _
        _ < 1 := hw
    · rw [coeff_X_mul, sub_eq_add_neg]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
      · exact ih ht j (Nat.lt_of_succ_lt_succ hr)
      · rw [norm_neg, norm_mul]
        calc
          ‖w‖ * ‖Q.coeff (j + 1)‖ ≤ ‖w‖ * 1 :=
            mul_le_mul_of_nonneg_left (hQ_le (j + 1)) (norm_nonneg w)
          _ = ‖w‖ := mul_one _
          _ < 1 := hw

end PolynomialHelpers

section SharpModP

variable (p : ℕ) [Fact p.Prime] (K : Type u)
variable [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
variable [IsPerfectoidField p K]

local instance instFactNilpKLocal : Fact (IsTopologicallyNilpotent (p : K)) :=
  ⟨by
    change Tendsto (fun n : ℕ ↦ (p : K) ^ n) atTop (𝓝 0)
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [norm_pow] using
      tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg (p : K))
        (IsPerfectoidField.norm_natCast_lt_one p K)⟩

private noncomputable def valEquivPlus :
    valuationSubring (Tilt p K) ≃+*
      uniformTilt.plusSubring p (isRingOfIntegralElements_powerBoundedSubring K) where
  toFun x := ⟨x.1.val, by
    rw [uniformTilt.mem_plusSubring_iff_coeff_zero, mem_powerBoundedSubring,
      isPowerBounded_iff_norm_le_one]
    have hx : ‖(x : Tilt p K)‖ ≤ 1 := mem_valuationSubring_iff.mp x.2
    rwa [norm_eq_norm_sharp, sharp_apply] at hx⟩
  invFun x := ⟨⟨x.1⟩, by
    rw [mem_valuationSubring_iff, norm_eq_norm_sharp, sharp_apply]
    exact isPowerBounded_iff_norm_le_one.mp
      (mem_powerBoundedSubring.mp (uniformTilt.mem_plusSubring_iff_coeff_zero.mp x.2))⟩
  left_inv x := Subtype.ext (Tilt.ext rfl)
  right_inv x := Subtype.ext rfl
  map_mul' x y := Subtype.ext (by
    change (x.1 * y.1).val = x.1.val * y.1.val
    rw [val_mul])
  map_add' x y := Subtype.ext (by
    change (x.1 + y.1).val = x.1.val + y.1.val
    rw [val_add])

private noncomputable def sharpModPHom :
    valuationSubring (Tilt p K) →+* ModP (powerBoundedSubring K) p :=
  (uniformTilt.sharpQuot (isRingOfIntegralElements_powerBoundedSubring K)
    (Ideal.span {(p : powerBoundedSubring K)})
    (Ideal.mem_span_singleton_self _)).comp (valEquivPlus p K).toRingHom

private theorem sharpModPHom_apply (x : valuationSubring (Tilt p K)) :
    sharpModPHom p K x =
      Ideal.Quotient.mk (Ideal.span {(p : powerBoundedSubring K)})
        ⟨sharp (x : Tilt p K),
          mem_powerBoundedSubring.mpr (isPowerBounded_iff_norm_le_one.mpr
            ((norm_eq_norm_sharp (x : Tilt p K)).symm.trans_le
              (mem_valuationSubring_iff.mp x.2)))⟩ := by
  change uniformTilt.sharpQuot _ _ _ (valEquivPlus p K x) = _
  rw [uniformTilt.sharpQuot_apply]
  congr 1
  apply Subtype.ext
  rw [uniformTilt.coe_plusSharp]
  exact (sharp_apply x.1).symm

private theorem exists_tilt_norm_sharp_sub_le (z : K) (hz : ‖z‖ ≤ 1) :
    ∃ b : valuationSubring (Tilt p K), ‖sharp (b : Tilt p K) - z‖ ≤ ‖(p : K)‖ := by
  let zPB : powerBoundedSubring K :=
    ⟨z, mem_powerBoundedSubring.mpr (isPowerBounded_iff_norm_le_one.mpr hz)⟩
  obtain ⟨xPlus, hxPlus⟩ := uniformTilt.sharpQuot_surjective (p := p) (B := K)
    (Ideal.span {(p : powerBoundedSubring K)}) (Ideal.mem_span_singleton_self _)
    (Ideal.Quotient.mk _ zPB)
  let b : valuationSubring (Tilt p K) := (valEquivPlus p K).symm xPlus
  refine ⟨b, ?_⟩
  have hmk : sharpModPHom p K b = Ideal.Quotient.mk _ zPB := by
    change uniformTilt.sharpQuot _ _ _ (valEquivPlus p K ((valEquivPlus p K).symm xPlus)) = _
    rw [(valEquivPlus p K).apply_symm_apply]
    exact hxPlus
  rw [sharpModPHom_apply, Ideal.Quotient.eq, Ideal.mem_span_singleton,
    powerBoundedSubring.dvd_iff_norm_le] at hmk
  exact hmk

private theorem norm_sharp_eval_sub_eval_le_natCast {d : ℕ}
    (gC : ℕ → valuationSubring (Tilt p K)) (pC : ℕ → powerBoundedSubring K)
    (hcoeff : ∀ j ≤ d, ‖sharp (gC j : Tilt p K) - (pC j : K)‖ ≤ ‖(p : K)‖)
    (ζ : valuationSubring (Tilt p K)) (z : powerBoundedSubring K)
    (hζz : ‖sharp (ζ : Tilt p K) - (z : K)‖ ≤ ‖(p : K)‖) :
    ‖sharp ((∑ j ∈ Finset.range (d + 1), (gC j : Tilt p K) * (ζ : Tilt p K) ^ j)) -
        (∑ j ∈ Finset.range (d + 1), (pC j : K) * (z : K) ^ j)‖ ≤ ‖(p : K)‖ := by
  let sumTilt : valuationSubring (Tilt p K) := ∑ j ∈ Finset.range (d + 1), gC j * ζ ^ j
  let sumPB : powerBoundedSubring K := ∑ j ∈ Finset.range (d + 1), pC j * z ^ j
  have hmk_coeff : ∀ j ∈ Finset.range (d + 1),
      sharpModPHom p K (gC j) =
        Ideal.Quotient.mk (Ideal.span {(p : powerBoundedSubring K)}) (pC j) := by
    intro j hj
    rw [Finset.mem_range, Nat.lt_succ_iff] at hj
    rw [sharpModPHom_apply, Ideal.Quotient.eq, Ideal.mem_span_singleton,
      powerBoundedSubring.dvd_iff_norm_le]
    exact hcoeff j hj
  have hmk_pt : sharpModPHom p K ζ =
      Ideal.Quotient.mk (Ideal.span {(p : powerBoundedSubring K)}) z := by
    rw [sharpModPHom_apply, Ideal.Quotient.eq, Ideal.mem_span_singleton,
      powerBoundedSubring.dvd_iff_norm_le]
    exact hζz
  have hmk_sum : sharpModPHom p K sumTilt =
      Ideal.Quotient.mk (Ideal.span {(p : powerBoundedSubring K)}) sumPB := by
    dsimp only [sumTilt, sumPB]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [map_mul, map_pow, map_mul, map_pow, hmk_coeff j hj, hmk_pt]
  rw [sharpModPHom_apply, Ideal.Quotient.eq, Ideal.mem_span_singleton,
    powerBoundedSubring.dvd_iff_norm_le] at hmk_sum
  have hcoeTilt : (sumTilt : Tilt p K) =
      ∑ j ∈ Finset.range (d + 1), (gC j : Tilt p K) * (ζ : Tilt p K) ^ j := by
    dsimp only [sumTilt]
    exact map_sum (valuationSubring (Tilt p K)).subtype _ _
  have hcoePB : (sumPB : K) = ∑ j ∈ Finset.range (d + 1), (pC j : K) * (z : K) ^ j := by
    dsimp only [sumPB]
    exact map_sum (powerBoundedSubring K).subtype _ _
  rw [← hcoeTilt, ← hcoePB]
  exact hmk_sum

end SharpModP

section AlgClosedToTilt

private noncomputable def iterFrobSymm (p : ℕ) [Fact p.Prime] (R : Type*) [CommRing R]
    [CharP R p] [PerfectRing R p] : ℕ → (R ≃+* R)
  | 0 => RingEquiv.refl R
  | k + 1 => (iterFrobSymm p R k).trans (frobeniusEquiv R p).symm

private theorem iterFrobSymm_pow_p_pow (p : ℕ) [Fact p.Prime] (R : Type*) [CommRing R]
    [CharP R p] [PerfectRing R p] (n : ℕ) (x : R) :
    (iterFrobSymm p R n x) ^ p ^ n = x := by
  induction n with
  | zero =>
    change x ^ 1 = x
    exact pow_one x
  | succ k ih =>
    change ((frobeniusEquiv R p).symm (iterFrobSymm p R k x)) ^ p ^ (k + 1) = x
    rw [pow_succ', pow_mul, frobeniusEquiv_symm_pow_p, ih]

private theorem norm_iterFrobSymm_le_one (p : ℕ) [Fact p.Prime] (F : Type*)
    [NormedField F] [CharP F p] [PerfectRing F p] (n : ℕ) {x : F} (hx : ‖x‖ ≤ 1) :
    ‖iterFrobSymm p F n x‖ ≤ 1 := by
  have hp_pos : 0 < p ^ n := pow_pos (Fact.out : p.Prime).pos n
  by_contra! hgt
  have hpow_gt : 1 < ‖iterFrobSymm p F n x‖ ^ p ^ n := one_lt_pow₀ hgt hp_pos.ne'
  rw [← norm_pow, iterFrobSymm_pow_p_pow] at hpow_gt
  exact hpow_gt.not_ge hx

/-- **Scholze Proposition 3.8 (Forward Direction)**: if a perfectoid field `K` at `p` is
algebraically closed, then its tilt `Tilt p K` is algebraically closed. -/
theorem isAlgClosed_of_isAlgClosed (p : ℕ) [Fact p.Prime] (K : Type u)
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [IsPerfectoidField p K] [IsAlgClosed K] :
    IsAlgClosed (Tilt p K) := by
  have hp : p.Prime := Fact.out
  by_cases hp0 : (p : K) = 0
  · have _instCharK : CharP K p := (CharP.charP_iff_prime_eq_zero hp).mpr hp0
    let e := ringEquivOfCharP p K
    apply IsAlgClosed.of_exists_root
    intro f fmon firr
    have hdeg : (f.map e.toRingHom).degree ≠ 0 := by
      rw [degree_map_eq_of_injective e.injective]
      exact degree_ne_of_natDegree_ne firr.natDegree_pos.ne'
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_root (f.map e.toRingHom) hdeg
    refine ⟨e.symm c, ?_⟩
    apply e.injective
    change e.toRingHom (f.eval (e.symm c)) = e 0
    rw [map_zero, ← eval_map_apply]
    change eval (e (e.symm c)) (f.map e.toRingHom) = 0
    rw [e.apply_symm_apply]
    exact hc
  · have hp_pos : 0 < ‖(p : K)‖ := norm_pos_iff.mpr hp0
    have hp_lt1 : ‖(p : K)‖ < 1 := IsPerfectoidField.norm_natCast_lt_one p K
    suffices h_int : ∀ (h : (Tilt p K)[X]), h.Monic → Irreducible h →
        (∀ i : ℕ, ‖h.coeff i‖ ≤ 1) → ∃ r : Tilt p K, h.eval r = 0 by
      apply IsAlgClosed.of_exists_root
      intro f fmon firr
      let d : ℕ := f.natDegree
      have hd_pos : 0 < d := firr.natDegree_pos
      let B : ℝ := 1 + ∑ i ∈ Finset.range d, ‖f.coeff i‖
      have hB_ge1 : 1 ≤ B := le_add_of_nonneg_right
        (Finset.sum_nonneg fun i _ ↦ norm_nonneg _)
      have hB_pos : 0 < B := one_pos.trans_le hB_ge1
      obtain ⟨ϖ₀, hϖ₀_pos, hϖ₀_lt1⟩ := NormedField.exists_norm_lt_one (Tilt p K)
      obtain ⟨K_exp, hK_exp⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr hB_pos) hϖ₀_lt1
      let c : Tilt p K := ϖ₀ ^ K_exp
      have hc_pos : 0 < ‖c‖ := by
        dsimp only [c]
        rw [norm_pow]
        exact pow_pos hϖ₀_pos K_exp
      have hc_ne : c ≠ 0 := norm_pos_iff.mp hc_pos
      have hc_le1 : ‖c‖ ≤ 1 := by
        dsimp only [c]
        rw [norm_pow]
        exact pow_le_one₀ hϖ₀_pos.le hϖ₀_lt1.le
      have hcB_le1 : B * ‖c‖ ≤ 1 := by
        dsimp only [c]
        rw [norm_pow]
        calc
          B * ‖ϖ₀‖ ^ K_exp ≤ B * B⁻¹ := mul_le_mul_of_nonneg_left hK_exp.le hB_pos.le
          _ = 1 := mul_inv_cancel₀ hB_pos.ne'
      let g : (Tilt p K)[X] :=
        X ^ d + ∑ i ∈ Finset.range d, C (f.coeff i * c ^ (d - i)) * X ^ i
      have hsum_deg_lt :
          (∑ i ∈ Finset.range d, C (f.coeff i * c ^ (d - i)) * X ^ i).natDegree < d := by
        rw [← Nat.le_sub_one_iff_lt hd_pos]
        refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi ↦ ?_
        rw [Finset.mem_range] at hi
        exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
      have hg_deg : g.natDegree = d := by
        dsimp only [g]
        rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
        · exact natDegree_X_pow d
        · rw [natDegree_X_pow]
          exact hsum_deg_lt
      have hg_mon : g.Monic := by
        rw [Monic, leadingCoeff, hg_deg]
        dsimp only [g]
        rw [coeff_add, coeff_X_pow_self,
          coeff_eq_zero_of_natDegree_lt hsum_deg_lt, add_zero]
      have hg_coeff : ∀ i : ℕ, ‖g.coeff i‖ ≤ 1 := by
        intro i
        rcases lt_trichotomy i d with hlt | rfl | hgt
        · dsimp only [g]
          have hsum_c : (∑ j ∈ Finset.range d, C (f.coeff j * c ^ (d - j)) * X ^ j).coeff i =
              ∑ j ∈ Finset.range d, (C (f.coeff j * c ^ (d - j)) * X ^ j).coeff i :=
            map_sum (Polynomial.lcoeff (Tilt p K) i) _ _
          rw [coeff_add, coeff_X_pow, ite_eq_right_iff.mpr fun h ↦ (hlt.ne h).elim,
            zero_add, hsum_c]
          have hsum_eq :
              (∑ j ∈ Finset.range d, (C (f.coeff j * c ^ (d - j)) * X ^ j).coeff i) =
                f.coeff i * c ^ (d - i) := by
            simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
            rw [Finset.sum_ite_eq (Finset.range d) i,
              ite_eq_left_iff.mpr fun h ↦ (h (Finset.mem_range.mpr hlt)).elim]
          rw [hsum_eq, norm_mul, norm_pow]
          have hfi_le : ‖f.coeff i‖ ≤ B := by
            have hmem : ‖f.coeff i‖ ≤ ∑ j ∈ Finset.range d, ‖f.coeff j‖ :=
              Finset.single_le_sum (fun j _ ↦ norm_nonneg _) (Finset.mem_range.mpr hlt)
            linarith
          have hpow_le_c : ‖c‖ ^ (d - i) ≤ ‖c‖ := by
            have hdi_pos : 1 ≤ d - i := by omega
            calc
              ‖c‖ ^ (d - i) ≤ ‖c‖ ^ 1 := pow_le_pow_of_le_one hc_pos.le hc_le1 hdi_pos
              _ = ‖c‖ := pow_one _
          calc
            ‖f.coeff i‖ * ‖c‖ ^ (d - i) ≤ B * ‖c‖ :=
              mul_le_mul hfi_le hpow_le_c (pow_nonneg hc_pos.le _) hB_pos.le
            _ ≤ 1 := hcB_le1
        · rw [← hg_deg, hg_mon.coeff_natDegree, norm_one]
        · rw [coeff_eq_zero_of_natDegree_lt (hg_deg.trans_lt hgt), norm_zero]
          exact zero_le_one
      have hg_not_unit : ¬ IsUnit g := by
        rw [Polynomial.isUnit_iff_degree_eq_zero, degree_eq_natDegree hg_mon.ne_zero, hg_deg]
        exact mod_cast hd_pos.ne'
      obtain ⟨h₀, hh₀_irr, hh₀_dvd⟩ :=
        WfDvdMonoid.exists_irreducible_factor hg_not_unit hg_mon.ne_zero
      have hh₀_lc : h₀.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hh₀_irr.ne_zero
      let h : (Tilt p K)[X] := C (h₀.leadingCoeff⁻¹) * h₀
      have hh_mon : h.Monic := by
        dsimp only [h]
        rw [Monic, leadingCoeff, natDegree_C_mul (inv_ne_zero hh₀_lc), coeff_C_mul]
        exact inv_mul_cancel₀ hh₀_lc
      let uLead : (Tilt p K)[X]ˣ :=
        { val := C h₀.leadingCoeff⁻¹
          inv := C h₀.leadingCoeff
          val_inv := by rw [← C_mul, inv_mul_cancel₀ hh₀_lc, C_1]
          inv_val := by rw [← C_mul, mul_inv_cancel₀ hh₀_lc, C_1] }
      have hh_assoc : Associated h₀ h :=
        ⟨uLead, by
          change h₀ * C h₀.leadingCoeff⁻¹ = C h₀.leadingCoeff⁻¹ * h₀
          rw [mul_comm]⟩
      have hh_irr : Irreducible h := hh_assoc.irreducible hh₀_irr
      have hh_dvd : h ∣ g := hh_assoc.symm.dvd.trans hh₀_dvd
      have hh_coeff : ∀ i : ℕ, ‖h.coeff i‖ ≤ 1 := by
        rw [← spectralValue_le_one_iff hh_mon]
        let Mh := h.SplittingField
        let _instNFh : NormedField Mh := spectralNorm.normedField (Tilt p K) Mh
        let _instNAh : NormedAlgebra (Tilt p K) Mh := spectralNorm.normedAlgebra (Tilt p K) Mh
        let _instUltMh : IsUltrametricDist Mh := IsUltrametricDist.of_normedAlgebra (Tilt p K)
        let fNorm : AlgebraNorm (Tilt p K) Mh :=
          { toFun := fun x ↦ ‖x‖
            map_zero' := norm_zero
            add_le' := norm_add_le
            neg' := norm_neg
            mul_le' := norm_mul_le
            smul' := norm_smul
            eq_zero_of_map_eq_zero' := fun x hx ↦ norm_eq_zero.mp hx }
        have hpm : IsPowMul fNorm := fun x n _ ↦ norm_pow x n
        have hna : IsNonarchimedean fNorm := IsUltrametricDist.norm_add_le_max
        have hf1 : fNorm 1 = 1 := norm_one (α := Mh)
        have hsp_h : (mapAlg (Tilt p K) Mh h).Splits := by
          rw [mapAlg_eq_map]
          exact SplittingField.splits h
        have hprod_h : mapAlg (Tilt p K) Mh h =
            ((mapAlg (Tilt p K) Mh h).roots.map fun a ↦ X - C a).prod := by
          have hm : (mapAlg (Tilt p K) Mh h).Monic := by
            rw [mapAlg_eq_map]
            exact hh_mon.map _
          have heq := hsp_h.eq_prod_roots
          rw [hm.leadingCoeff, C_1, one_mul] at heq
          exact heq
        classical
        rw [← max_norm_root_eq_spectralValue hpm hna hf1 h _ hprod_h]
        refine ciSup_le fun x ↦ ?_
        split_ifs with hx_mem
        · have haeval_h : h.aeval x = 0 := by
            rw [mapAlg_eq_map, mem_roots (map_monic_ne_zero hh_mon)] at hx_mem
            rwa [← eval_map_algebraMap]
          obtain ⟨q, hq⟩ := hh_dvd
          have haeval_g : g.aeval x = 0 := by
            rw [hq, map_mul, haeval_h, zero_mul]
          exact (norm_root_le_spectralValue hpm hna hg_mon haeval_g).trans
            ((spectralValue_le_one_iff hg_mon).mpr hg_coeff)
        · exact zero_le_one
      obtain ⟨r, hr⟩ := h_int h hh_mon hh_irr hh_coeff
      obtain ⟨q, hq⟩ := hh_dvd
      have hgr : g.eval r = 0 := by
        rw [hq, eval_mul, hr, zero_mul]
      refine ⟨c⁻¹ * r, ?_⟩
      have hscale : c ^ d * f.eval (c⁻¹ * r) = g.eval r := by
        rw [f.eval_eq_sum_range, Finset.mul_sum, Finset.sum_range_succ, fmon.coeff_natDegree,
          one_mul]
        dsimp only [g]
        have hsum_ev : (∑ i ∈ Finset.range d, C (f.coeff i * c ^ (d - i)) * X ^ i).eval r =
            ∑ i ∈ Finset.range d, (C (f.coeff i * c ^ (d - i)) * X ^ i).eval r :=
          map_sum (Polynomial.evalRingHom r) _ _
        rw [eval_add, eval_pow, eval_X, hsum_ev]
        have htop : c ^ d * (c⁻¹ * r) ^ d = r ^ d := by
          rw [mul_pow, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hc_ne, one_pow, one_mul]
        rw [htop, add_comm]
        congr 1
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [Finset.mem_range] at hi
        rw [eval_mul, eval_C, eval_pow, eval_X, mul_pow]
        have hpow_split : c ^ d = c ^ (d - i) * c ^ i := by
          rw [← pow_add, Nat.sub_add_cancel hi.le]
        have hci : c ^ i * (c⁻¹) ^ i = 1 := by
          rw [← mul_pow, mul_inv_cancel₀ hc_ne, one_pow]
        calc
          c ^ d * (f.coeff i * ((c⁻¹) ^ i * r ^ i))
              = f.coeff i * c ^ (d - i) * (c ^ i * (c⁻¹) ^ i) * r ^ i := by
                rw [hpow_split]
                ring
          _ = f.coeff i * c ^ (d - i) * r ^ i := by rw [hci, mul_one]
      rw [hgr] at hscale
      exact (mul_eq_zero.mp hscale).resolve_left (pow_ne_zero d hc_ne)
    intro h hh_mon hh_irr hh_coeff
    let m : ℕ := h.natDegree
    have hm_pos : 0 < m := hh_irr.natDegree_pos
    let Ω := AlgebraicClosure (Tilt p K)
    let _instNFΩ : NormedField Ω := spectralNorm.normedField (Tilt p K) Ω
    let _instNAΩ : NormedAlgebra (Tilt p K) Ω := spectralNorm.normedAlgebra (Tilt p K) Ω
    let _instUltΩ : IsUltrametricDist Ω := IsUltrametricDist.of_normedAlgebra (Tilt p K)
    let _instKrΩ : IsKrasner (Tilt p K) Ω := IsKrasner.of_completeSpace_of_normal (Tilt p K) Ω
    have _instCharΩ : CharP Ω p :=
      ((algebraMap (Tilt p K) Ω).charP_iff (algebraMap (Tilt p K) Ω).injective p).mp inferInstance
    classical
    let Rset : Finset Ω := (h.rootSet Ω).toFinset
    let Pairs : Finset (Ω × Ω) := (Rset ×ˢ Rset).filter fun xy ↦ xy.1 ≠ xy.2
    let δ : ℝ :=
      if hP : Pairs.Nonempty then
        Finset.min' (Pairs.image fun xy ↦ ‖xy.1 - xy.2‖) (Finset.image_nonempty.mpr hP)
      else 1
    have hδ_pos : 0 < δ := by
      by_cases hP : Pairs.Nonempty
      · simp only [hP, ↓reduceDIte, δ]
        rw [Finset.lt_min'_iff]
        intro v hv
        obtain ⟨xy, hxy, rfl⟩ := Finset.mem_image.mp hv
        rw [Finset.mem_filter] at hxy
        rw [norm_pos_iff, sub_ne_zero]
        exact hxy.2
      · simp only [hP, ↓reduceDIte, δ]
        exact one_pos
    have hδ_le : ∀ x₁ ∈ h.rootSet Ω, ∀ x₂ ∈ h.rootSet Ω, x₁ ≠ x₂ → δ ≤ ‖x₁ - x₂‖ := by
      intro x₁ hx₁ x₂ hx₂ hne
      have hmem : (x₁, x₂) ∈ Pairs := by
        rw [Finset.mem_filter, Finset.mem_product, Set.mem_toFinset, Set.mem_toFinset]
        exact ⟨⟨hx₁, hx₂⟩, hne⟩
      have hP : Pairs.Nonempty := ⟨(x₁, x₂), hmem⟩
      simp only [hP, ↓reduceDIte, δ]
      exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hmem)
    obtain ⟨N, hN_lt⟩ := exists_pow_lt_of_lt_one (pow_pos hδ_pos m) hp_lt1
    have hN_le_pow : N ≤ p ^ N := (Nat.lt_pow_self hp.one_lt).le
    have hp_pow_lt : ‖(p : K)‖ ^ p ^ N < δ ^ m :=
      (pow_le_pow_of_le_one hp_pos.le hp_lt1.le hN_le_pow).trans_lt hN_lt
    let ψ : Tilt p K ≃+* Tilt p K := iterFrobSymm p (Tilt p K) N
    let mapEq : (Tilt p K)[X] ≃+* (Tilt p K)[X] := Polynomial.mapEquiv ψ
    let hN : (Tilt p K)[X] := mapEq h
    have hhN_eq : hN = h.map ψ.toRingHom := rfl
    have hhN_mon : hN.Monic := hh_mon.map ψ.toRingHom
    have hhN_deg : hN.natDegree = m := hh_mon.natDegree_map ψ.toRingHom
    have hhN_irr : Irreducible hN :=
      { not_isUnit := fun hu ↦ hh_irr.not_isUnit (by
          have hu' : IsUnit (mapEq.symm hN) := hu.map mapEq.symm
          rwa [mapEq.symm_apply_apply] at hu')
        isUnit_or_isUnit := fun {a b} hab ↦ by
          have hab' := congrArg mapEq.symm hab
          rw [map_mul, mapEq.symm_apply_apply] at hab'
          rcases hh_irr.isUnit_or_isUnit hab' with ha | hb
          · exact Or.inl (by
              have ha' : IsUnit (mapEq (mapEq.symm a)) := ha.map mapEq
              rwa [mapEq.apply_symm_apply] at ha')
          · exact Or.inr (by
              have hb' : IsUnit (mapEq (mapEq.symm b)) := hb.map mapEq
              rwa [mapEq.apply_symm_apply] at hb') }
    have hhN_coeff : ∀ i : ℕ, ‖hN.coeff i‖ ≤ 1 := by
      intro i
      rw [hhN_eq, coeff_map]
      exact norm_iterFrobSymm_le_one p (Tilt p K) N (hh_coeff i)
    let P : K[X] := ∑ j ∈ Finset.range (m + 1), C (sharp (hN.coeff j)) * X ^ j
    have hPsum_lt : (∑ j ∈ Finset.range m, C (sharp (hN.coeff j)) * X ^ j).natDegree < m := by
      rw [← Nat.le_sub_one_iff_lt hm_pos]
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
    have hP_split : P = (∑ j ∈ Finset.range m, C (sharp (hN.coeff j)) * X ^ j) + X ^ m := by
      dsimp only [P]
      rw [Finset.sum_range_succ, ← hhN_deg, hhN_mon.coeff_natDegree, map_one, C_1, one_mul]
    have hP_deg : P.natDegree = m := by
      rw [hP_split, add_comm, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
      · exact natDegree_X_pow m
      · rw [natDegree_X_pow]
        exact hPsum_lt
    have hP_mon : P.Monic := by
      rw [Monic, leadingCoeff, hP_deg, hP_split, coeff_add, coeff_X_pow_self,
        coeff_eq_zero_of_natDegree_lt hPsum_lt, zero_add]
    have hP_coeff : ∀ i : ℕ, ‖P.coeff i‖ ≤ 1 := by
      intro i
      rcases le_or_gt i m with hle | hgt
      · dsimp only [P]
        have hsum_c : (∑ j ∈ Finset.range (m + 1), C (sharp (hN.coeff j)) * X ^ j).coeff i =
            ∑ j ∈ Finset.range (m + 1), (C (sharp (hN.coeff j)) * X ^ j).coeff i :=
          map_sum (Polynomial.lcoeff K i) _ _
        rw [hsum_c]
        simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_ite_eq (Finset.range (m + 1)) i,
          ite_eq_left_iff.mpr fun hi ↦ (hi (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))).elim,
          ← norm_eq_norm_sharp]
        exact hhN_coeff i
      · rw [coeff_eq_zero_of_natDegree_lt (hP_deg.trans_lt hgt), norm_zero]
        exact zero_le_one
    have hP_deg_ne : P.degree ≠ 0 :=
      degree_ne_of_natDegree_ne (hP_deg.trans_ne hm_pos.ne')
    obtain ⟨α, hα_eval⟩ := IsAlgClosed.exists_root P hP_deg_ne
    have hα_le1 : ‖α‖ ≤ 1 := norm_root_le_one_of_monic hP_mon hP_coeff hα_eval
    obtain ⟨bN, hbN⟩ := exists_tilt_norm_sharp_sub_le p K α hα_le1
    let gCoeff : ℕ → valuationSubring (Tilt p K) :=
      fun j ↦ ⟨hN.coeff j, mem_valuationSubring_iff.mpr (hhN_coeff j)⟩
    let pCoeff : ℕ → powerBoundedSubring K :=
      fun j ↦ ⟨sharp (hN.coeff j), mem_powerBoundedSubring.mpr (isPowerBounded_iff_norm_le_one.mpr
        ((norm_eq_norm_sharp _).symm.trans_le (hhN_coeff j)))⟩
    let αPB : powerBoundedSubring K :=
      ⟨α, mem_powerBoundedSubring.mpr (isPowerBounded_iff_norm_le_one.mpr hα_le1)⟩
    have hmod_eval := norm_sharp_eval_sub_eval_le_natCast p K (d := m) gCoeff pCoeff
      (fun j _ ↦ by
        change ‖sharp (hN.coeff j) - sharp (hN.coeff j)‖ ≤ ‖(p : K)‖
        rw [sub_self, norm_zero]
        exact hp_pos.le)
      bN αPB hbN
    have hP_eval_sum : ∑ j ∈ Finset.range (m + 1), (pCoeff j : K) * (αPB : K) ^ j = P.eval α := by
      dsimp only [P, pCoeff, αPB]
      have hsum_ev : (∑ j ∈ Finset.range (m + 1), C (sharp (hN.coeff j)) * X ^ j).eval α =
          ∑ j ∈ Finset.range (m + 1), (C (sharp (hN.coeff j)) * X ^ j).eval α :=
        map_sum (Polynomial.evalRingHom α) _ _
      rw [hsum_ev]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [eval_mul, eval_C, eval_pow, eval_X]
    have hhN_eval_sum :
        ∑ j ∈ Finset.range (m + 1), (gCoeff j : Tilt p K) * (bN : Tilt p K) ^ j =
          hN.eval (bN : Tilt p K) := by
      rw [hN.eval_eq_sum_range, hhN_deg]
    rw [hP_eval_sum, hα_eval, sub_zero, hhN_eval_sum, ← norm_eq_norm_sharp] at hmod_eval
    have hsp_hN : (hN.map (algebraMap (Tilt p K) Ω)).Splits :=
      IsAlgClosed.splits (hN.map (algebraMap (Tilt p K) Ω))
    let rootsN : Multiset Ω := (hN.map (algebraMap (Tilt p K) Ω)).roots
    have hcard_rootsN : Multiset.card rootsN = m := by
      have hc := hsp_hN.natDegree_eq_card_roots
      rw [hhN_mon.natDegree_map, hhN_deg] at hc
      exact hc.symm
    let bΩ : Ω := algebraMap (Tilt p K) Ω (bN : Tilt p K)
    have hprod_norm : (rootsN.map fun x ↦ ‖bΩ - x‖).prod = ‖hN.eval (bN : Tilt p K)‖ := by
      have hnorm_alg : ‖algebraMap (Tilt p K) Ω (hN.eval (bN : Tilt p K))‖ =
          ‖hN.eval (bN : Tilt p K)‖ := norm_algebraMap' Ω _
      rw [← hnorm_alg, ← Polynomial.eval_map_apply]
      have hmonΩ : (hN.map (algebraMap (Tilt p K) Ω)).Monic := hhN_mon.map _
      rw [hsp_hN.eval_eq_prod_roots_of_monic hmonΩ]
      change (rootsN.map fun x ↦ ‖bΩ - x‖).prod = ‖(rootsN.map fun x ↦ bΩ - x).prod‖
      clear hsp_hN hmonΩ hnorm_alg
      induction rootsN using Multiset.induction_on with
      | empty => simp
      | cons u s ih =>
        rw [Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons,
          norm_mul, ih]
    have hex_root : ∃ r ∈ rootsN, ‖r - bΩ‖ ^ m ≤ ‖(p : K)‖ := by
      by_contra! hall
      obtain ⟨r₀, hr₀⟩ := Multiset.card_pos_iff_exists_mem.mp (hcard_rootsN.symm ▸ hm_pos)
      have hprod_gt : ‖(p : K)‖ ^ m < (rootsN.map fun x ↦ ‖bΩ - x‖ ^ m).prod := by
        have hconst : ‖(p : K)‖ ^ m = (rootsN.map fun _ ↦ ‖(p : K)‖).prod := by
          rw [Multiset.map_const', hcard_rootsN, Multiset.prod_replicate]
        rw [hconst]
        obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem hr₀
        rw [ht, Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons]
        have hhead : ‖(p : K)‖ < ‖bΩ - r₀‖ ^ m := by
          rw [norm_sub_rev]
          exact hall r₀ hr₀
        have htail : (t.map fun _ ↦ ‖(p : K)‖).prod ≤ (t.map fun x ↦ ‖bΩ - x‖ ^ m).prod :=
          Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ ↦ hp_pos.le) fun x hx ↦ by
            rw [norm_sub_rev]
            exact (hall x (ht ▸ Multiset.mem_cons_of_mem hx)).le
        have htail_pos : 0 < (t.map fun x ↦ ‖bΩ - x‖ ^ m).prod := by
          refine lt_of_lt_of_le ?_ htail
          rw [Multiset.map_const', Multiset.prod_replicate]
          exact pow_pos hp_pos _
        exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hhead htail hp_pos.le htail_pos
      have hpow_prod : (rootsN.map fun x ↦ ‖bΩ - x‖ ^ m).prod =
          (rootsN.map fun x ↦ ‖bΩ - x‖).prod ^ m := by
        clear hall hr₀ r₀
        induction rootsN using Multiset.induction_on with
        | empty => simp
        | cons u s ih => rw [Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons,
            Multiset.prod_cons, ih, mul_pow]
      rw [hpow_prod, hprod_norm] at hprod_gt
      exact hprod_gt.not_ge (pow_le_pow_left₀ (norm_nonneg _) hmod_eval m)
    obtain ⟨r, hr_mem, hr_dist⟩ := hex_root
    have hr_aeval : hN.aeval r = 0 := by
      rw [mem_roots (map_monic_ne_zero hhN_mon)] at hr_mem
      rwa [← eval_map_algebraMap]
    have hmin_r_symm : hN = minpoly (Tilt p K) r :=
      minpoly.eq_of_irreducible_of_monic hhN_irr hr_aeval hhN_mon
    have hr_sep : (minpoly (Tilt p K) r).Separable := by
      rw [← hmin_r_symm]
      exact PerfectField.separable_of_irreducible hhN_irr
    have hr_sp : ((minpoly (Tilt p K) r).map (algebraMap (Tilt p K) Ω)).Splits := by
      rw [← hmin_r_symm]
      exact hsp_hN
    have hbΩ_int : IsIntegral (Tilt p K) bΩ := isIntegral_algebraMap
    have hpow_root_h : ∀ z : Ω, hN.aeval z = 0 → z ^ p ^ N ∈ h.rootSet Ω := by
      intro z hz
      rw [mem_rootSet_of_ne hh_mon.ne_zero]
      have hz_pow : (hN.aeval z) ^ p ^ N = h.aeval (z ^ p ^ N) := by
        rw [hhN_eq, aeval_eq_sum_range, aeval_eq_sum_range, hh_mon.natDegree_map]
        let frobIter : ℕ → (Ω →+* Ω) :=
          fun k ↦ Nat.recOn k (RingHom.id Ω) fun _ (fIter : Ω →+* Ω) ↦ (frobenius Ω p).comp fIter
        have hfrob_apply : ∀ (k : ℕ) (w : Ω), frobIter k w = w ^ p ^ k := by
          intro k w
          induction k with
          | zero =>
            change w = w ^ 1
            exact (pow_one w).symm
          | succ k ih =>
            change (frobenius Ω p) (frobIter k w) = w ^ p ^ (k + 1)
            rw [frobenius_def, ih, ← pow_mul, ← pow_succ]
        rw [← hfrob_apply N, map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_pow, hfrob_apply N, hfrob_apply N,
          coeff_map]
        change (algebraMap (Tilt p K) Ω (ψ (h.coeff j))) ^ p ^ N * (z ^ p ^ N) ^ j =
          algebraMap (Tilt p K) Ω (h.coeff j) * (z ^ p ^ N) ^ j
        rw [← map_pow, iterFrobSymm_pow_p_pow]
      rw [← hz_pow, hz, zero_pow (pow_ne_zero N hp.ne_zero)]
    have hr_krasner : ∀ r' : Ω, IsConjRoot (Tilt p K) r r' → r ≠ r' → ‖r - bΩ‖ < ‖r - r'‖ := by
      intro r' hconj hne
      have hr'_mem : r' ∈ hN.rootSet Ω := by
        have hm := (isConjRoot_iff_mem_minpoly_rootSet ⟨hN, hhN_mon, hr_aeval⟩).mp hconj
        rwa [← hmin_r_symm] at hm
      have hr'_aeval : hN.aeval r' = 0 := (mem_rootSet.mp hr'_mem).2
      have hp1 : r ^ p ^ N ∈ h.rootSet Ω := hpow_root_h r hr_aeval
      have hp2 : r' ^ p ^ N ∈ h.rootSet Ω := hpow_root_h r' hr'_aeval
      have hp_ne : r ^ p ^ N ≠ r' ^ p ^ N := by
        intro heq_pow
        have hsub0 : (r - r') ^ p ^ N = 0 := by
          rw [sub_pow_char_pow, heq_pow, sub_self]
        exact hne (sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsub0))
      have hsep_pow : δ ≤ ‖r - r'‖ ^ p ^ N := by
        have hle := hδ_le (r ^ p ^ N) hp1 (r' ^ p ^ N) hp2 hp_ne
        rwa [← sub_pow_char_pow, norm_pow] at hle
      have hpow_lt : ‖r - bΩ‖ ^ (m * p ^ N) < ‖r - r'‖ ^ (m * p ^ N) := by
        calc
          ‖r - bΩ‖ ^ (m * p ^ N) = (‖r - bΩ‖ ^ m) ^ p ^ N := pow_mul _ _ _
          _ ≤ ‖(p : K)‖ ^ p ^ N := pow_le_pow_left₀ (pow_nonneg (norm_nonneg _) _) hr_dist _
          _ < δ ^ m := hp_pow_lt
          _ ≤ (‖r - r'‖ ^ p ^ N) ^ m := pow_le_pow_left₀ hδ_pos.le hsep_pow m
          _ = ‖r - r'‖ ^ (m * p ^ N) := by rw [← pow_mul, mul_comm]
      exact lt_of_pow_lt_pow_left₀ (m * p ^ N) (norm_nonneg _) hpow_lt
    have hr_bot : r ∈ (Tilt p K)⟮bΩ⟯ := IsKrasner.krasner hr_sep hr_sp hbΩ_int hr_krasner
    have hbΩ_bot : bΩ ∈ (⊥ : IntermediateField (Tilt p K) Ω) :=
      IntermediateField.mem_bot.mpr ⟨(bN : Tilt p K), rfl⟩
    rw [IntermediateField.adjoin_simple_eq_bot_iff.mpr hbΩ_bot,
      IntermediateField.mem_bot] at hr_bot
    obtain ⟨r₀, hr₀⟩ := hr_bot
    refine ⟨r₀ ^ p ^ N, ?_⟩
    apply (algebraMap (Tilt p K) Ω).injective
    rw [map_zero, ← aeval_algebraMap_apply_eq_algebraMap_eval, map_pow, hr₀]
    exact (mem_rootSet.mp (hpow_root_h r hr_aeval)).2

end AlgClosedToTilt

section TiltToAlgClosed

private theorem exists_norm_pow_eq_of_isAlgClosed_tilt (p : ℕ) [Fact p.Prime] (K : Type u)
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [IsPerfectoidField p K] [IsAlgClosed (Tilt p K)] (c : K) {n : ℕ} (hn : n ≠ 0) :
    ∃ π : K, ‖π‖ ^ n = ‖c‖ := by
  obtain ⟨x, hx⟩ := exists_norm_eq p K c
  have hdeg : (X ^ n - C x : (Tilt p K)[X]).degree ≠ 0 := by
    rw [degree_X_pow_sub_C (Nat.pos_of_ne_zero hn) x]
    exact mod_cast hn
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root (X ^ n - C x : (Tilt p K)[X]) hdeg
  rw [Polynomial.IsRoot.def, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hy
  refine ⟨sharp y, ?_⟩
  rw [← norm_eq_norm_sharp, ← norm_pow, hy, hx]

private theorem exists_next_approx_of_isAlgClosed_tilt (p : ℕ) [Fact p.Prime] (K : Type u)
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [IsPerfectoidField p K] [IsAlgClosed (Tilt p K)] (hp0 : (p : K) ≠ 0)
    {P : K[X]} (hP_mon : P.Monic) (hd_pos : 0 < P.natDegree) (y : K) :
    ∃ y' : K, ‖P.eval y'‖ ≤ ‖P.eval y‖ * ‖(p : K)‖ ∧
      ‖y' - y‖ ^ P.natDegree ≤ ‖P.eval y‖ := by
  by_cases hy0 : P.eval y = 0
  · refine ⟨y, ?_, ?_⟩
    · rw [hy0, norm_zero, zero_mul]
    · rw [sub_self, norm_zero, zero_pow hd_pos.ne', hy0, norm_zero]
  · classical
    let d : ℕ := P.natDegree
    let Q : K[X] := P.comp (C y + X)
    have hQ_mon : Q.Monic := by
      have hlin_mon : (C y + X : K[X]).Monic := by
        rw [add_comm]
        exact monic_X_add_C y
      exact hP_mon.comp hlin_mon (by
        rw [add_comm, natDegree_X_add_C]
        exact one_ne_zero)
    have hQ_deg : Q.natDegree = d := by
      dsimp only [Q, d]
      rw [natDegree_comp, add_comm (C y) X, natDegree_X_add_C, mul_one]
    have hQ_eval : ∀ w : K, Q.eval w = P.eval (y + w) := by
      intro w
      dsimp only [Q]
      rw [eval_comp, eval_add, eval_C, eval_X]
    let b₀ : K := Q.coeff 0
    have hb₀_eq : b₀ = P.eval y := by
      dsimp only [b₀]
      rw [Polynomial.coeff_zero_eq_eval_zero, hQ_eval, add_zero]
    have hb₀_ne : b₀ ≠ 0 := hb₀_eq.trans_ne hy0
    have hb₀_pos : 0 < ‖b₀‖ := norm_pos_iff.mpr hb₀_ne
    have hbd : Q.coeff d = 1 := by
      rw [← hQ_deg]
      exact hQ_mon.coeff_natDegree
    have hex_root_j : ∀ j ∈ Finset.Icc 1 d, Q.coeff j ≠ 0 →
        ∃ π_j : K, ‖Q.coeff j‖ * ‖π_j‖ ^ j = ‖b₀‖ := by
      intro j hj hbj
      have hj_ne : j ≠ 0 := by
        rw [Finset.mem_Icc] at hj
        omega
      obtain ⟨π_j, hπ_j⟩ :=
        exists_norm_pow_eq_of_isAlgClosed_tilt p K (b₀ / Q.coeff j) hj_ne
      refine ⟨π_j, ?_⟩
      rw [hπ_j, norm_div, mul_div_cancel₀ _ (norm_pos_iff.mpr hbj).ne']
    let J : Finset ℕ := (Finset.Icc 1 d).filter fun j ↦ Q.coeff j ≠ 0
    have hd_mem_J : d ∈ J := by
      rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hd_pos, le_rfl⟩, hbd.symm ▸ one_ne_zero⟩
    let choosePi : (j : ℕ) → j ∈ J → K := fun j hj ↦
      (hex_root_j j (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hj).2).choose
    have hchoosePi_spec : ∀ (j : ℕ) (hj : j ∈ J),
        ‖Q.coeff j‖ * ‖choosePi j hj‖ ^ j = ‖b₀‖ := fun j hj ↦
      (hex_root_j j (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hj).2).choose_spec
    let normsJ : Finset ℝ := J.attach.image fun j ↦ ‖choosePi j.1 j.2‖
    have hnormsJ_ne : normsJ.Nonempty :=
      Finset.image_nonempty.mpr ⟨⟨d, hd_mem_J⟩, Finset.mem_attach _ _⟩
    obtain ⟨⟨j₀, hj₀⟩, _, hj₀_min⟩ :=
      Finset.mem_image.mp (Finset.min'_mem normsJ hnormsJ_ne)
    let π : K := choosePi j₀ hj₀
    have hπ_le : ∀ (j : ℕ) (hj : j ∈ J), ‖π‖ ≤ ‖choosePi j hj‖ := by
      intro j hj
      dsimp only [π]
      rw [hj₀_min]
      exact Finset.min'_le normsJ _ (Finset.mem_image_of_mem _ (Finset.mem_attach _ ⟨j, hj⟩))
    have hbj₀_eq : ‖Q.coeff j₀ * π ^ j₀‖ = ‖b₀‖ := by
      rw [norm_mul, norm_pow]
      exact hchoosePi_spec j₀ hj₀
    have hπ_pos : 0 < ‖π‖ := by
      by_contra! hle0
      have hπ0 : ‖π‖ = 0 := le_antisymm hle0 (norm_nonneg π)
      have hj₀_pos : 0 < j₀ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj₀).1).1
      rw [norm_mul, norm_pow, hπ0, zero_pow hj₀_pos.ne', mul_zero] at hbj₀_eq
      exact hb₀_pos.ne hbj₀_eq
    have hπ_pow_d : ‖π‖ ^ d ≤ ‖b₀‖ := by
      calc
        ‖π‖ ^ d ≤ ‖choosePi d hd_mem_J‖ ^ d :=
          pow_le_pow_left₀ (norm_nonneg π) (hπ_le d hd_mem_J) d
        _ = 1 * ‖choosePi d hd_mem_J‖ ^ d := (one_mul _).symm
        _ = ‖Q.coeff d‖ * ‖choosePi d hd_mem_J‖ ^ d := by rw [hbd, norm_one]
        _ = ‖b₀‖ := hchoosePi_spec d hd_mem_J
    have hbj_le : ∀ j ∈ Finset.Icc 1 d, ‖Q.coeff j * π ^ j‖ ≤ ‖b₀‖ := by
      intro j hj_icc
      by_cases hqz : Q.coeff j = 0
      · rw [hqz, zero_mul, norm_zero]
        exact hb₀_pos.le
      · have hj_J : j ∈ J := Finset.mem_filter.mpr ⟨hj_icc, hqz⟩
        rw [norm_mul, norm_pow]
        calc
          ‖Q.coeff j‖ * ‖π‖ ^ j ≤ ‖Q.coeff j‖ * ‖choosePi j hj_J‖ ^ j :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg π) (hπ_le j hj_J) j)
              (norm_nonneg _)
          _ = ‖b₀‖ := hchoosePi_spec j hj_J
    let Kset : Finset ℕ := (Finset.Icc 1 d).filter fun j ↦ ‖Q.coeff j * π ^ j‖ = ‖b₀‖
    have hKset_ne : Kset.Nonempty :=
      ⟨j₀, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj₀).1, hbj₀_eq⟩⟩
    let k : ℕ := Finset.max' Kset hKset_ne
    have hk_mem : k ∈ Kset := Finset.max'_mem Kset hKset_ne
    have hk_icc : 1 ≤ k ∧ k ≤ d := Finset.mem_Icc.mp (Finset.mem_filter.mp hk_mem).1
    have hbk_norm : ‖Q.coeff k * π ^ k‖ = ‖b₀‖ := (Finset.mem_filter.mp hk_mem).2
    let sScale : K := Q.coeff k * π ^ k
    have hsScale_norm : ‖sScale‖ = ‖b₀‖ := hbk_norm
    have hsScale_ne : sScale ≠ 0 := norm_pos_iff.mp (hsScale_norm.trans_gt hb₀_pos)
    let cCoeff : ℕ → K := fun j ↦ sScale⁻¹ * (Q.coeff j * π ^ j)
    have hc_le1 : ∀ j ≤ d, ‖cCoeff j‖ ≤ 1 := by
      intro j hj
      dsimp only [cCoeff]
      rw [norm_mul, norm_inv, hsScale_norm]
      rcases eq_or_ne j 0 with rfl | hj0
      · rw [pow_zero, mul_one, inv_mul_cancel₀ hb₀_pos.ne']
      · exact inv_mul_le_one_of_le₀ (hbj_le j (Finset.mem_Icc.mpr ⟨by omega, hj⟩)) hb₀_pos.le
    have hc0_norm : ‖cCoeff 0‖ = 1 := by
      dsimp only [cCoeff]
      rw [pow_zero, mul_one, norm_mul, norm_inv, hsScale_norm]
      exact inv_mul_cancel₀ hb₀_pos.ne'
    have hck_eq1 : cCoeff k = 1 := inv_mul_cancel₀ hsScale_ne
    have hp_pos : 0 < ‖(p : K)‖ := norm_pos_iff.mpr hp0
    have hp_lt1 : ‖(p : K)‖ < 1 := IsPerfectoidField.norm_natCast_lt_one p K
    let gC : ℕ → valuationSubring (Tilt p K) := fun j ↦
      if hjk : j = k then 1
      else if hjd : j ≤ d then (exists_tilt_norm_sharp_sub_le p K (cCoeff j) (hc_le1 j hjd)).choose
      else 0
    have hgC_approx : ∀ j ≤ d, ‖sharp (gC j : Tilt p K) - cCoeff j‖ ≤ ‖(p : K)‖ := by
      intro j hjd
      dsimp only [gC]
      split_ifs with hjk
      · subst hjk
        rw [OneMemClass.coe_one, map_one, hck_eq1, sub_self, norm_zero]
        exact hp_pos.le
      · exact (exists_tilt_norm_sharp_sub_le p K (cCoeff j) (hc_le1 j hjd)).choose_spec
    have hgCk : (gC k : Tilt p K) = 1 := by
      dsimp only [gC]
      simp only [↓reduceDIte, OneMemClass.coe_one]
    have hgC0_norm : ‖(gC 0 : Tilt p K)‖ = 1 := by
      have happr := hgC_approx 0 (Nat.zero_le d)
      have hlt_max : ‖sharp (gC 0 : Tilt p K) + -cCoeff 0‖ <
          max ‖sharp (gC 0 : Tilt p K)‖ ‖-cCoeff 0‖ := by
        refine lt_max_of_lt_right ?_
        rw [norm_neg, hc0_norm, ← sub_eq_add_neg]
        exact happr.trans_lt hp_lt1
      have heq := IsUltrametricDist.norm_eq_of_add_norm_lt_max hlt_max
      rw [norm_neg, hc0_norm, ← norm_eq_norm_sharp] at heq
      exact heq
    have hgC0_ne : (gC 0 : Tilt p K) ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hgC0_norm
      exact zero_ne_one hgC0_norm
    let H : (Tilt p K)[X] :=
      ∑ i ∈ Finset.range (d + 1), C ((gC 0 : Tilt p K)⁻¹ * (gC (d - i) : Tilt p K)) * X ^ i
    have hH_split : H =
        (∑ i ∈ Finset.range d, C ((gC 0 : Tilt p K)⁻¹ * (gC (d - i) : Tilt p K)) * X ^ i) +
          X ^ d := by
      dsimp only [H]
      rw [Finset.sum_range_succ, Nat.sub_self, inv_mul_cancel₀ hgC0_ne, C_1, one_mul]
    have hHsum_lt :
        (∑ i ∈ Finset.range d,
          C ((gC 0 : Tilt p K)⁻¹ * (gC (d - i) : Tilt p K)) * X ^ i).natDegree < d := by
      rw [← Nat.le_sub_one_iff_lt hd_pos]
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
    have hH_deg : H.natDegree = d := by
      rw [hH_split, add_comm, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
      · exact natDegree_X_pow d
      · rw [natDegree_X_pow]
        exact hHsum_lt
    have hH_mon : H.Monic := by
      rw [Monic, leadingCoeff, hH_deg, hH_split, coeff_add, coeff_X_pow_self,
        coeff_eq_zero_of_natDegree_lt hHsum_lt, zero_add]
    have hH_coeff_dk : ‖H.coeff (d - k)‖ = 1 := by
      dsimp only [H]
      have hsum_c : (∑ i ∈ Finset.range (d + 1),
          C ((gC 0 : Tilt p K)⁻¹ * (gC (d - i) : Tilt p K)) * X ^ i).coeff (d - k) =
          ∑ i ∈ Finset.range (d + 1),
            (C ((gC 0 : Tilt p K)⁻¹ * (gC (d - i) : Tilt p K)) * X ^ i).coeff (d - k) :=
        map_sum (Polynomial.lcoeff (Tilt p K) (d - k)) _ _
      rw [hsum_c]
      simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq (Finset.range (d + 1)) (d - k),
        ite_eq_left_iff.mpr fun h ↦ (h (Finset.mem_range.mpr (by omega))).elim,
        Nat.sub_sub_self hk_icc.2, hgCk, mul_one, norm_inv, hgC0_norm, inv_one]
    have hH_sp : H.Splits := IsAlgClosed.splits H
    have hH_prod : H = (H.roots.map fun w ↦ X - C w).prod := by
      have heq := hH_sp.eq_prod_roots
      rw [hH_mon.leadingCoeff, C_1, one_mul] at heq
      exact heq
    have hcard_H : Multiset.card H.roots = d := by
      rw [← hH_sp.natDegree_eq_card_roots, hH_deg]
    have hex_w : ∃ w ∈ H.roots, 1 ≤ ‖w‖ := by
      by_contra! hall_lt1
      have hdk_lt : d - k < Multiset.card H.roots := by
        rw [hcard_H]
        omega
      have hlt := norm_coeff_multiset_prod_lt_one H.roots hall_lt1 (d - k) hdk_lt
      rw [← hH_prod, hH_coeff_dk] at hlt
      exact lt_irrefl 1 hlt
    obtain ⟨w, hw_mem, hw_ge1⟩ := hex_w
    have hw_eval : H.eval w = 0 := (mem_roots hH_mon.ne_zero).mp hw_mem
    have hw_ne : w ≠ 0 := norm_pos_iff.mp (one_pos.trans_le hw_ge1)
    have hζ_le1 : ‖w⁻¹‖ ≤ 1 := by
      rw [norm_inv]
      exact inv_le_one_of_one_le₀ hw_ge1
    let ζ : valuationSubring (Tilt p K) := ⟨w⁻¹, mem_valuationSubring_iff.mpr hζ_le1⟩
    have hG_eval_zero : ∑ j ∈ Finset.range (d + 1), (gC j : Tilt p K) * (ζ : Tilt p K) ^ j = 0 := by
      have hmul_w :
          (gC 0 : Tilt p K)⁻¹ * w ^ d *
            (∑ j ∈ Finset.range (d + 1), (gC j : Tilt p K) * (w⁻¹) ^ j) = H.eval w := by
        rw [Finset.mul_sum]
        dsimp only [H]
        have hsum_ev : (∑ i ∈ Finset.range (d + 1),
            C ((gC 0 : Tilt p K)⁻¹ * (gC (d - i) : Tilt p K)) * X ^ i).eval w =
            ∑ i ∈ Finset.range (d + 1),
              (C ((gC 0 : Tilt p K)⁻¹ * (gC (d - i) : Tilt p K)) * X ^ i).eval w :=
          map_sum (Polynomial.evalRingHom w) _ _
        rw [hsum_ev, ← Finset.sum_flip]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_range, Nat.lt_succ_iff] at hj
        rw [eval_mul, eval_C, eval_pow, eval_X]
        have hw_split : w ^ d = w ^ j * w ^ (d - j) := by
          rw [← pow_add, Nat.add_sub_of_le hj]
        have hwinv : w ^ (d - j) * (w⁻¹) ^ (d - j) = 1 := by
          rw [← mul_pow, mul_inv_cancel₀ hw_ne, one_pow]
        calc
          (gC 0 : Tilt p K)⁻¹ * w ^ d * ((gC (d - j) : Tilt p K) * (w⁻¹) ^ (d - j))
              = (gC 0 : Tilt p K)⁻¹ * (gC (d - j) : Tilt p K) * w ^ j *
                  (w ^ (d - j) * (w⁻¹) ^ (d - j)) := by
                rw [hw_split]
                ring
          _ = (gC 0 : Tilt p K)⁻¹ * (gC (d - j) : Tilt p K) * w ^ j := by rw [hwinv, mul_one]
      rw [hw_eval] at hmul_w
      have hpref_ne : (gC 0 : Tilt p K)⁻¹ * w ^ d ≠ 0 :=
        mul_ne_zero (inv_ne_zero hgC0_ne) (pow_ne_zero d hw_ne)
      exact (mul_eq_zero.mp hmul_w).resolve_left hpref_ne
    let z : K := sharp (ζ : Tilt p K)
    have hz_le1 : ‖z‖ ≤ 1 := by
      dsimp only [z]
      rw [← norm_eq_norm_sharp]
      exact hζ_le1
    let pC : ℕ → powerBoundedSubring K := fun j ↦
      if hjd : j ≤ d then
        ⟨cCoeff j, mem_powerBoundedSubring.mpr (isPowerBounded_iff_norm_le_one.mpr (hc_le1 j hjd))⟩
      else 0
    have hpC_coe : ∀ j ≤ d, (pC j : K) = cCoeff j := by
      intro j hjd
      dsimp only [pC]
      split_ifs
      rfl
    let zPB : powerBoundedSubring K :=
      ⟨z, mem_powerBoundedSubring.mpr (isPowerBounded_iff_norm_le_one.mpr hz_le1)⟩
    have hmod_R := norm_sharp_eval_sub_eval_le_natCast p K gC pC
      (fun j hjd ↦ by
        rw [hpC_coe j hjd]
        exact hgC_approx j hjd)
      ζ zPB
      (by
        change ‖sharp (ζ : Tilt p K) - sharp (ζ : Tilt p K)‖ ≤ ‖(p : K)‖
        rw [sub_self, norm_zero]
        exact hp_pos.le)
    rw [hG_eval_zero, map_zero, zero_sub, norm_neg] at hmod_R
    have hR_sum : sScale * (∑ j ∈ Finset.range (d + 1), (pC j : K) * (zPB : K) ^ j) =
        Q.eval (π * z) := by
      rw [Finset.mul_sum, Q.eval_eq_sum_range, hQ_deg]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range, Nat.lt_succ_iff] at hj
      rw [hpC_coe j hj]
      dsimp only [zPB, cCoeff]
      rw [mul_pow, ← mul_assoc, mul_inv_cancel_left₀ hsScale_ne, mul_assoc]
    refine ⟨y + π * z, ?_, ?_⟩
    · rw [← hQ_eval, ← hR_sum, norm_mul, hsScale_norm, hb₀_eq]
      exact mul_le_mul_of_nonneg_left hmod_R (norm_nonneg _)
    · rw [add_sub_cancel_left, norm_mul, mul_pow]
      calc
        ‖π‖ ^ d * ‖z‖ ^ d ≤ ‖π‖ ^ d * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg z) hz_le1) (pow_nonneg hπ_pos.le d)
        _ = ‖π‖ ^ d := mul_one _
        _ ≤ ‖b₀‖ := hπ_pow_d
        _ = ‖P.eval y‖ := by rw [hb₀_eq]

/-- **Scholze Proposition 3.8 (Converse Direction)**: if the tilt `Tilt p K` of a perfectoid field
`K` at `p` is algebraically closed, then `K` is algebraically closed. -/
theorem isAlgClosed_untilt_of_isAlgClosed (p : ℕ) [Fact p.Prime] (K : Type u)
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [IsPerfectoidField p K] [IsAlgClosed (Tilt p K)] :
    IsAlgClosed K := by
  have hp : p.Prime := Fact.out
  by_cases hp0 : (p : K) = 0
  · have _instCharK : CharP K p := (CharP.charP_iff_prime_eq_zero hp).mpr hp0
    let e := ringEquivOfCharP p K
    apply IsAlgClosed.of_exists_root
    intro P Pmon Pirr
    have hdeg : (P.map e.symm.toRingHom).degree ≠ 0 := by
      rw [degree_map_eq_of_injective e.symm.injective]
      exact degree_ne_of_natDegree_ne Pirr.natDegree_pos.ne'
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_root (P.map e.symm.toRingHom) hdeg
    refine ⟨e x, ?_⟩
    apply e.symm.injective
    change e.symm.toRingHom (P.eval (e x)) = e.symm 0
    rw [map_zero, ← eval_map_apply]
    change eval (e.symm (e x)) (P.map e.symm.toRingHom) = 0
    rw [e.symm_apply_apply]
    exact hx
  · have hp_pos : 0 < ‖(p : K)‖ := norm_pos_iff.mpr hp0
    have hp_lt1 : ‖(p : K)‖ < 1 := IsPerfectoidField.norm_natCast_lt_one p K
    apply IsAlgClosed.of_exists_root
    intro P Pmon Pirr
    let d : ℕ := P.natDegree
    have hd_pos : 0 < d := Pirr.natDegree_pos
    let step : K → K := fun y ↦
      (exists_next_approx_of_isAlgClosed_tilt p K hp0 Pmon hd_pos y).choose
    have hstep_eval : ∀ y : K, ‖P.eval (step y)‖ ≤ ‖P.eval y‖ * ‖(p : K)‖ := fun y ↦
      (exists_next_approx_of_isAlgClosed_tilt p K hp0 Pmon hd_pos y).choose_spec.1
    have hstep_dist : ∀ y : K, ‖step y - y‖ ^ d ≤ ‖P.eval y‖ := fun y ↦
      (exists_next_approx_of_isAlgClosed_tilt p K hp0 Pmon hd_pos y).choose_spec.2
    let ySeq : ℕ → K := fun n ↦ Nat.recOn n 0 fun _ prev ↦ step prev
    have hySeq_eval : ∀ n : ℕ, ‖P.eval (ySeq n)‖ ≤ ‖P.eval 0‖ * ‖(p : K)‖ ^ n := by
      intro n
      induction n with
      | zero =>
        change ‖P.eval 0‖ ≤ ‖P.eval 0‖ * ‖(p : K)‖ ^ 0
        rw [pow_zero, mul_one]
      | succ k ih =>
        calc
          ‖P.eval (step (ySeq k))‖ ≤ ‖P.eval (ySeq k)‖ * ‖(p : K)‖ := hstep_eval (ySeq k)
          _ ≤ (‖P.eval 0‖ * ‖(p : K)‖ ^ k) * ‖(p : K)‖ :=
            mul_le_mul_of_nonneg_right ih hp_pos.le
          _ = ‖P.eval 0‖ * ‖(p : K)‖ ^ (k + 1) := by rw [mul_assoc, pow_succ]
    have hdiff_tendsto : Tendsto (fun n ↦ ‖ySeq (n + 1) - ySeq n‖) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hC0_pos : 0 < max ‖P.eval 0‖ 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
      obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos (pow_pos hε d) hC0_pos) hp_lt1
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
      have hpow_lt : ‖ySeq (n + 1) - ySeq n‖ ^ d < ε ^ d := by
        calc
          ‖ySeq (n + 1) - ySeq n‖ ^ d ≤ ‖P.eval (ySeq n)‖ := hstep_dist (ySeq n)
          _ ≤ ‖P.eval 0‖ * ‖(p : K)‖ ^ n := hySeq_eval n
          _ ≤ max ‖P.eval 0‖ 1 * ‖(p : K)‖ ^ N :=
            mul_le_mul (le_max_left _ _) (pow_le_pow_of_le_one hp_pos.le hp_lt1.le hn)
              (pow_nonneg hp_pos.le n) hC0_pos.le
          _ < max ‖P.eval 0‖ 1 * (ε ^ d / max ‖P.eval 0‖ 1) :=
            mul_lt_mul_of_pos_left hN hC0_pos
          _ = ε ^ d := mul_div_cancel₀ _ hC0_pos.ne'
      exact lt_of_pow_lt_pow_left₀ d hε.le hpow_lt
    have hySeq_cauchy : CauchySeq ySeq := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hdiff_tendsto ε hε
      have hstep_lt : ∀ k ≥ N, ‖ySeq (k + 1) - ySeq k‖ < ε := by
        intro k hk
        have hd := hN k hk
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hd
      have hle_diff : ∀ m ≥ N, ∀ n ≥ m, dist (ySeq m) (ySeq n) < ε := by
        intro m hm n hmn
        induction n, hmn using Nat.le_induction with
        | base =>
          rw [dist_self]
          exact hε
        | succ k hmk ih =>
          rw [dist_eq_norm] at ih ⊢
          have htri : ‖ySeq m - ySeq (k + 1)‖ ≤
              max ‖ySeq m - ySeq k‖ ‖ySeq k - ySeq (k + 1)‖ := by
            simpa only [sub_add_sub_cancel] using
              IsUltrametricDist.norm_add_le_max (ySeq m - ySeq k) (ySeq k - ySeq (k + 1))
          refine htri.trans_lt (max_lt ih ?_)
          rw [norm_sub_rev]
          exact hstep_lt k (hm.trans hmk)
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      rcases le_total m n with hmn | hnm
      · exact hle_diff m hm n hmn
      · rw [dist_comm]
        exact hle_diff n hn m hnm
    obtain ⟨yLim, hyLim⟩ := cauchySeq_tendsto_of_complete hySeq_cauchy
    refine ⟨yLim, ?_⟩
    rw [← norm_le_zero_iff]
    have hpoly_cont : Continuous fun x : K ↦ P.eval x := by
      have hfun : (fun x : K ↦ P.eval x) =
          fun x : K ↦ ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * x ^ i := by
        ext x
        exact P.eval_eq_sum_range x
      rw [hfun]
      clear hfun
      classical
      induction (Finset.range (P.natDegree + 1)) using Finset.induction_on with
      | empty =>
        simpa only [Finset.sum_empty] using continuous_const
      | @insert i s hi ih =>
        have hterm : Continuous fun x : K ↦ P.coeff i * x ^ i :=
          continuous_const.mul (continuous_pow i)
        have hins : (fun x : K ↦ ∑ j ∈ insert i s, P.coeff j * x ^ j) =
            fun x : K ↦ P.coeff i * x ^ i + ∑ j ∈ s, P.coeff j * x ^ j :=
          funext fun x ↦ Finset.sum_insert hi
        rw [hins]
        exact hterm.add ih
    have heval_cont : Continuous fun x : K ↦ ‖P.eval x‖ :=
      continuous_norm.comp hpoly_cont
    have htend_eval : Tendsto (fun n ↦ ‖P.eval (ySeq n)‖) atTop (𝓝 ‖P.eval yLim‖) :=
      (heval_cont.tendsto yLim).comp hyLim
    have htend_rhs : Tendsto (fun n ↦ ‖P.eval 0‖ * ‖(p : K)‖ ^ n) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hp_pos.le hp_lt1)
    exact le_of_tendsto_of_tendsto' htend_eval htend_rhs hySeq_eval

/-- **Scholze Proposition 3.8 (Full Tilting Equivalence for Algebraic Closure)**: a perfectoid
field `K` at `p` is algebraically closed if and only if its tilt `Tilt p K` is algebraically
closed. -/
theorem isAlgClosed_iff (p : ℕ) [Fact p.Prime] (K : Type u)
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [IsPerfectoidField p K] :
    IsAlgClosed (Tilt p K) ↔ IsAlgClosed K :=
  ⟨fun _ ↦ isAlgClosed_untilt_of_isAlgClosed p K, fun _ ↦ isAlgClosed_of_isAlgClosed p K⟩

end TiltToAlgClosed

end Tilt

end PerfectoidField
