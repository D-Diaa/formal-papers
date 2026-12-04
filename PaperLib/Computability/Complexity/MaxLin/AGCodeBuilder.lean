module

public import PaperLib.Computability.Complexity.MaxLin.AGCodeCoords
public import PaperLib.Computability.Complexity.MaxLin.Defs
public import PaperLib.Computability.Complexity.MaxLin.GSInitBuilders

import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.FieldTheory.FunctionField.Consequences.HighDegree

/-!
# Constructive Algebraic-Geometry Multiplication Code Builder on the GS Tower

This module constructs explicit linear-rate, linear-distance algebraic-geometry (AG)
multiplication-friendly codes `(E_1, Z_2)` over any quadratic finite field `E` (`|E| = Q ^ 2`,
`4 ≤ Q`) using the level-`m` second Garcia–Stichtenoth tower, the constructive Pohst–Zassenhaus
Round-2 maximal order `gsRoundTwoLoop`, and single-shot Riemann–Roch extraction from truncated
Laurent series at `P_∞`.

## Main definitions

* `PaperLib.Computability.agGenSeriesList`: truncated shifted Laurent series of the spanning
  family `{x_0 ^ b * v_i}`.
* `PaperLib.Computability.agGenLaurentMatrix`: Laurent-vanishing linear system cutting out
  `ℒ(r · P_∞)` inside `{x_0 ^ b * v_i}`.
* `PaperLib.Computability.agGenEvalMatrix`: evaluation matrix of `{x_0 ^ b * v_i}` on `pts`.
* `PaperLib.Computability.agEvalPipeline`: systematic AG encoding and zero-vanishing basis
  extraction from the generator evaluation matrix and Riemann–Roch bases.
* `PaperLib.Computability.agFromRoundTwo`: Riemann–Roch extraction and code pipeline from the
  maximal-order evaluation and Laurent-series matrices.
* `PaperLib.Computability.buildAGCode`: deterministic AG multiplication code builder returning
  `(E_1, Z_2)`.

## Main results

* `PaperLib.Computability.buildAGCode_spec`: exact dimension, completeness
  (`(E_1 *ᵥ a) * (E_1 *ᵥ b) = E_1 *ᵥ (a * b) + Z_2 *ᵥ z`), and minimum-distance soundness
  (`hammingNorm ((E_1 *ᵥ a) * (E_1 *ᵥ b) - E_1 *ᵥ c - Z_2 *ᵥ z) ≥ |S| - 6 * Q * D` whenever
  `a * b ≠ c`).

## References

* Arnaldo Garcia and Henning Stichtenoth, *On the asymptotic behaviour of some towers of function
  fields over finite fields*, J. Number Theory 61 (1996), no. 2, 248–273,
  `doi:10.1006/jnth.1996.0147`.
* Ken W. Shum, Ilia Aleshnikov, P. Vijay Kumar, Henning Stichtenoth, and Vinay Deolalikar, *A
  low-complexity algorithm for the construction of algebraic-geometric codes better than the
  Gilbert–Varshamov bound*, IEEE Trans. Inform. Theory 47 (2001), no. 6, 2225–2241,
  `doi:10.1109/18.945244`.
* Henning Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Sections 2.2 and 7.4.
-/

public section

open Polynomial Matrix TauCeti TauCeti.AlgebraicGeometry
open PaperLib.FieldTheory PaperLib.FieldTheory.GarciaStichtenoth
open PaperLib.PowerSeries PaperLib.RingTheory PaperLib.Computability.Complexity.MaxLin
open scoped IntermediateField BigOperators

namespace PaperLib.Computability

section Builder

/-- Compute the `D * (B + 1)` truncated Laurent series of `t ^ (D * B + L_pole) * (x_0 ^ b * v_i)`
indexed by `idx = i * (B + 1) + b`. -/
@[expose]
def agGenSeriesList {E : Type*} [Ring E] (D B N_ser : ℕ) (s0 : List E)
    (serMax : List (List E)) : List (List E) :=
  let s0Pows := (List.range (B + 1)).map fun b => polyPowTrunc N_ser s0 b
  (List.range D).flatMap fun i =>
    let viSer := serMax.getD i []
    (List.range (B + 1)).map fun b =>
      psShiftRight N_ser ((B - b) * D) (polyMulTrunc N_ser (s0Pows.getD b []) viSer)

/-- Laurent constraint matrix `(S_tot - r) × (D * (B + 1))` cutting out `ℒ(r · P_∞)`. -/
@[expose]
def agGenLaurentMatrix {E : Type*} [Zero E] (nRows nGen : ℕ) (genSers : List (List E)) :
    List (List E) :=
  (List.range nRows).map fun k =>
    (List.range nGen).map fun idx => (genSers.getD idx []).getD k 0

@[simp] theorem length_agGenLaurentMatrix {E : Type*} [Zero E] (nRows nGen : ℕ)
    (genSers : List (List E)) :
    (agGenLaurentMatrix nRows nGen genSers).length = nRows := by simp [agGenLaurentMatrix]

/-- Evaluation matrix `|pts| × (D * (B + 1))` of `{x_0 ^ b * v_i}` on `pts`. -/
@[expose]
def agGenEvalMatrix {E : Type*} [Monoid E] [Zero E] (D B : ℕ) (pts0 : List E)
    (evalMax : List (List E)) : List (List E) :=
  (List.range pts0.length).map fun j =>
    let a0 := pts0.getD j 0
    (List.range D).flatMap fun i =>
      let vij := matGet evalMax i j
      (List.range (B + 1)).map fun b => a0 ^ b * vij

@[simp] theorem length_agGenEvalMatrix {E : Type*} [Monoid E] [Zero E] (D B : ℕ)
    (pts0 : List E) (evalMax : List (List E)) :
    (agGenEvalMatrix D B pts0 evalMax).length = pts0.length := by simp [agGenEvalMatrix]

/-- Given generator evaluation matrix `genEval` and Riemann–Roch basis matrices `B1` for
`ℒ(d · P_∞)` and `B2` for `ℒ(2 d · P_∞)`, extract the systematic encoding matrix `E_1` and the
`H`-vanishing basis matrix `Z_2`. -/
@[expose]
def agEvalPipeline {E : Type*} [Field E] [DecidableEq E]
    (nPts k_msg nGen : ℕ) (genEval B1 B2 : List (List E)) :
    List (List E) × List (List E) :=
  let nS := nPts - k_msg
  let B1T := matTranspose B1.length nGen B1
  let B2T := matTranspose B2.length nGen B2
  let genEvalH := genEval.take k_msg
  let genEvalS := genEval.drop k_msg
  let MH1 := matMulList k_msg nGen B1.length genEvalH B1T
  let MS1 := matMulList nS nGen B1.length genEvalS B1T
  let R1 := rightInverse k_msg B1.length MH1
  let E1 := matMulList nS B1.length k_msg MS1 R1
  let MH2 := matMulList k_msg nGen B2.length genEvalH B2T
  let MS2 := matMulList nS nGen B2.length genEvalS B2T
  let W2 := kernelBasis B2.length MH2
  let W2T := matTranspose W2.length B2.length W2
  let Z2 := matMulList nS B2.length W2.length MS2 W2T
  (E1, Z2)

/-- Extract `(E_1, Z_2)` from the maximal-order evaluation matrix `evalMax` and truncated Laurent
series matrix `serMax` produced by Round-2. -/
@[expose]
def agFromRoundTwo {E : Type*} [Field E] [DecidableEq E]
    (D B d S_tot N_ser nPts k_msg : ℕ) (pts0 s0 : List E)
    (evalMax serMax : List (List E)) : List (List E) × List (List E) :=
  let nGen := D * (B + 1)
  let genSers := agGenSeriesList D B N_ser s0 serMax
  let B1 := kernelBasis nGen (agGenLaurentMatrix (S_tot - d) nGen genSers)
  let B2 := kernelBasis nGen (agGenLaurentMatrix (S_tot - 2 * d) nGen genSers)
  let genEval := agGenEvalMatrix D B pts0 evalMax
  agEvalPipeline nPts k_msg nGen genEval B1 B2

/-- **Constructive AG Multiplication Code Builder:** given a finite field `E`, parameter `Q`
(`4 ≤ Q`, `|E| = Q ^ 2`), and message length `k_msg ≥ 1`, returns `(E_1, Z_2)` where:
* `E_1` is an `|S| × k_msg` systematic AG encoding matrix for `ℒ(d · P_∞)` (`d = 3 * Q * D`),
* `Z_2` is an `|S| × r_0'` zero-vanishing basis matrix for `{g ∈ ℒ(2 d · P_∞) | g|_H = 0}`. -/
@[expose]
noncomputable def buildAGCode (E : Type*) [Field E] [Fintype E] [DecidableEq E] (Q k_msg : ℕ) :
    List (List E) × List (List E) :=
  let m := (gsTowerParams Q k_msg).1
  let D := (gsTowerParams Q k_msg).2.1
  let shifts := (gsTowerParams Q k_msg).2.2
  let d := 3 * Q * D
  let L_pole := 2 * D * D * D
  let B_pot := Q * Q * Q * Q * D * D + Q * Q * D * D * D
  let L_poly := B_pot + 4
  let B := 2 * D * B_pot + L_pole + 2 * d
  let S_tot := D * B + L_pole
  let N_ser := S_tot + 1
  let M_ser := D + N_ser
  let Rmax := Q * Q * D * D * D
  let pts := gsPointsListCapped E Q m D
  let pts0 := pts.map fun tup => tup.getD 0 0
  let ys := gsInvSeriesList (E := E) M_ser Q m
  let coordSeries := (List.range (m + 1)).map fun i =>
    gsShiftInvSeries N_ser (shifts.getD i 0) (ys.getD (m - i) [])
  let s0 := coordSeries.getD 0 []
  let T0 := (gsBuildInitStateCapped E L_poly Q D m).1
  let ev0 := gsBuildInitEvalCapped L_poly Q D m pts
  let ser0 := gsBuildInitSerCapped N_ser Q m D L_pole coordSeries shifts
  let stMax := gsRoundTwoLoop D L_poly N_ser (Fintype.card E) pts.length Rmax pts0 s0
    (gsZeroLocusList E Q) (T0, (ev0, ser0))
  agFromRoundTwo D B d S_tot N_ser pts.length k_msg pts0 s0 stMax.2.1 stMax.2.2

private theorem laurentCoeff_eq_psCoeff {E K : Type*} [Field E] [Field K] [Algebra E K]
    (P : Place E K) (hdeg : P.degree = 1) {t : K} (ht : P.ord t = 1)
    {z : K} (hz : z ∈ P.integers) (k : ℕ) :
    P.laurentCoeff hdeg ht (k : ℤ) z =
      PowerSeries.coeff k (P.powerSeriesExpansion hdeg ht ⟨z, hz⟩) := by
  rw [Place.laurentCoeff_apply]
  have h1 := P.laurentSeriesExpansion_coe hdeg ht ⟨z, hz⟩
  exact (congrArg (fun s => HahnSeries.coeff s (k : ℤ)) h1).trans
    (HahnSeries.ofPowerSeries_apply_coeff _ k)

private theorem laurentCoeff_mul_of_mem_integers' {E K : Type*} [Field E] [Field K] [Algebra E K]
    (P : Place E K) (hdeg : P.degree = 1) {t : K} (ht : P.ord t = 1)
    {a b : K} (ha : a ∈ P.integers) (hb : b ∈ P.integers) (k : ℕ) :
    P.laurentCoeff hdeg ht (k : ℤ) (a * b) =
      ∑ r ∈ Finset.range (k + 1),
        P.laurentCoeff hdeg ht (r : ℤ) a * P.laurentCoeff hdeg ht ((k - r : ℕ) : ℤ) b := by
  have hab : a * b ∈ P.integers := mul_mem ha hb
  rw [laurentCoeff_eq_psCoeff P hdeg ht hab k]
  have hmul : (⟨a * b, hab⟩ : P.integers) = ⟨a, ha⟩ * ⟨b, hb⟩ := rfl
  rw [hmul, map_mul, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => PowerSeries.coeff i (P.powerSeriesExpansion hdeg ht ⟨a, ha⟩) *
      PowerSeries.coeff j (P.powerSeriesExpansion hdeg ht ⟨b, hb⟩)) k]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [laurentCoeff_eq_psCoeff P hdeg ht ha i, laurentCoeff_eq_psCoeff P hdeg ht hb (k - i)]

private theorem getD_polyPowTrunc_laurent {E K : Type*} [Field E] [Field K] [Algebra E K]
    (P : Place E K) (hdeg : P.degree = 1) {t : K} (ht : P.ord t = 1)
    {N : ℕ} {a : K} (ha : a ∈ P.integers) {s : List E}
    (hs : ∀ k < N, s.getD k 0 = P.laurentCoeff hdeg ht (k : ℤ) a) :
    ∀ (b : ℕ) (k : ℕ), k < N →
      (polyPowTrunc N s b).getD k 0 = P.laurentCoeff hdeg ht (k : ℤ) (a ^ b)
  | 0, k, hk => by
    simp only [polyPowTrunc, getD_psOne, hk, ↓reduceIte, pow_zero]
    rw [show (1 : K) = algebraMap E K 1 from (map_one _).symm,
      P.laurentCoeff_algebraMap hdeg ht (k : ℤ) 1]
    by_cases hk0 : k = 0 <;> simp [hk0]
  | b + 1, k, hk => by
    simp only [polyPowTrunc]
    rw [getD_polyMulTrunc N s _ k, ite_eq_left hk,
      pow_succ', laurentCoeff_mul_of_mem_integers' P hdeg ht ha (pow_mem ha b) k,
      Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => (listToPoly s).coeff i * (listToPoly (polyPowTrunc N s b)).coeff j) k]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [Finset.mem_range] at hr
    rw [coeff_listToPoly, coeff_listToPoly, hs r (by omega),
      getD_polyPowTrunc_laurent P hdeg ht ha hs b (k - r) (by omega)]

private theorem laurentCoeff_pow_mul {E K : Type*} [Field E] [Field K] [Algebra E K]
    (P : Place E K) (hdeg : P.degree = 1) {t : K} (ht : P.ord t = 1)
    {a : K} (ha : a ∈ P.integers) (s k : ℕ) :
    P.laurentCoeff hdeg ht (k : ℤ) (t ^ s * a) =
      if k < s then 0 else P.laurentCoeff hdeg ht ((k - s : ℕ) : ℤ) a := by
  rw [Place.laurentCoeff_apply, map_mul, ← zpow_natCast,
    P.laurentSeriesExpansion_zpow_uniformizer hdeg ht (s : ℤ),
    HahnSeries.coeff_single_mul, one_mul, ← Place.laurentCoeff_apply]
  split_ifs with hks
  · exact P.laurentCoeff_eq_zero_of_lt_ord hdeg ht
      (lt_of_lt_of_le (by omega) (P.mem_integers_iff_ord_nonneg.mp ha))
  · exact congrArg (fun z : ℤ => P.laurentCoeff hdeg ht z a)
      (Int.ofNat_sub (not_lt.mp hks)).symm

private theorem getD_flatMap_fixed {α : Type*} {B : ℕ} (d : α) :
    ∀ (n : ℕ) (f : ℕ → List α), (∀ t < n, (f t).length = B + 1) →
      ∀ (i b : ℕ), i < n → b < B + 1 →
        ((List.range n).flatMap f).getD (i * (B + 1) + b) d = (f i).getD b d
  | 0, _, _, _, _, hi0, _ => by omega
  | n + 1, f, hlen, i, b, hi', hb' => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    have hpref_len : ((List.range n).flatMap f).length = n * (B + 1) := by
      rw [List.length_flatMap]
      have hmap : ((List.range n).map fun a => (f a).length) = List.replicate n (B + 1) := by
        refine List.ext_getElem (by simp) fun t ht _ => ?_
        simp only [List.length_map, List.length_range] at ht
        simp [hlen t (by omega)]
      rw [hmap, List.sum_replicate, smul_eq_mul]
    by_cases hin : i < n
    · have hlt : i * (B + 1) + b < ((List.range n).flatMap f).length := by
        rw [hpref_len]
        have : (i + 1) * (B + 1) ≤ n * (B + 1) := Nat.mul_le_mul_right _ hin
        nlinarith
      rw [List.getD_eq_getElem _ _ (hlt.trans_le (by simp)),
        List.getElem_append_left hlt, ← List.getD_eq_getElem _ _ hlt]
      exact getD_flatMap_fixed d n f (fun t ht => hlen t (by omega)) i b hin hb'
    · have hieq : i = n := by omega
      rw [hieq]
      have hge : ((List.range n).flatMap f).length ≤ n * (B + 1) + b := by
        rw [hpref_len]; omega
      have hlt_tot : n * (B + 1) + b < (((List.range n).flatMap f) ++ f n).length := by
        rw [List.length_append, hpref_len, hlen n (Nat.lt_succ_self n)]; omega
      have hidx : n * (B + 1) + b - ((List.range n).flatMap f).length = b := by
        rw [hpref_len]; omega
      rw [List.getD_eq_getElem _ _ hlt_tot, List.getElem_append_right hge,
        List.getD_eq_getElem _ _ (by rw [hlen n (Nat.lt_succ_self n)]; exact hb')]
      congr 1

private theorem getD_agGenSeriesList {E : Type*} [Ring E] {D B N_ser : ℕ} (s0 : List E)
    (serMax : List (List E)) {i b : ℕ} (hi : i < D) (hb : b < B + 1) :
    (agGenSeriesList D B N_ser s0 serMax).getD (i * (B + 1) + b) [] =
      psShiftRight N_ser ((B - b) * D) (polyMulTrunc N_ser (polyPowTrunc N_ser s0 b)
        (serMax.getD i [])) := by
  rw [agGenSeriesList, getD_flatMap_fixed [] D _ (fun _ _ => by simp) i b hi hb]
  simp [List.getD_eq_getElem?_getD, hb]

private theorem matGet_agGenEvalMatrix {E : Type*} [Monoid E] [Zero E]
    {D B : ℕ} (pts0 : List E) (evalMax : List (List E))
    {j i b : ℕ} (hj : j < pts0.length) (hi : i < D) (hb : b < B + 1) :
    matGet (agGenEvalMatrix D B pts0 evalMax) j (i * (B + 1) + b) =
      (pts0.getD j 0) ^ b * matGet evalMax i j := by
  rw [matGet_eq_getD, agGenEvalMatrix]
  have hrow : ((List.range pts0.length).map fun j =>
      let a0 := pts0.getD j 0
      (List.range D).flatMap fun i =>
        let vij := matGet evalMax i j
        (List.range (B + 1)).map fun b => a0 ^ b * vij).getD j [] =
      (List.range D).flatMap fun i =>
        (List.range (B + 1)).map fun b => (pts0.getD j 0) ^ b * matGet evalMax i j := by
    simp [List.getD_eq_getElem?_getD, hj]
  rw [hrow, getD_flatMap_fixed (0 : E) D _ (fun _ _ => by simp) i b hi hb]
  simp [List.getD_eq_getElem?_getD, hb]

private theorem agCode_eval_pipeline_spec {E K : Type*} [Field E] [Fintype E] [DecidableEq E]
    [Field K] [Algebra E K] {Q m D k_msg nGen nPts : ℕ}
    (hQ1 : 1 < Q) (hcard : Fintype.card E = Q ^ 2) (hD_eq : D = Q ^ m)
    {x : Fin (m + 1) → K} (h : IsGSTower E Q m x)
    (hk_le : k_msg ≤ Q * D) (hk_le_pts : k_msg ≤ nPts)
    (spanEval : (Fin nGen → E) →ₗ[E] K) (hspanEval_inj : Function.Injective spanEval)
    (ptAt : Fin nPts → (Fin (m + 1) → E))
    (hptAt_mem : ∀ j : Fin nPts, ptAt j ∈ gsPoints E Q m)
    (hptAt_inj : Function.Injective ptAt)
    (genEval B1 B2 : List (List E))
    (hgenEval_dims : MatDims nPts nGen genEval)
    (hgenEval_eval : ∀ (c : Fin nGen → E) (j : Fin nPts)
      (hfc : spanEval c ∈ (h.gsPlace hQ1 hcard (hptAt_mem j)).integers),
      (listToMatrix nPts nGen genEval *ᵥ c) j =
        h.gsEval hQ1 hcard (hptAt_mem j) ⟨spanEval c, hfc⟩)
    (hB1_RR : ∀ u : Fin B1.length → E,
      spanEval (listToMatrix nGen B1.length (matTranspose B1.length nGen B1) *ᵥ u) ∈
        TauCeti.riemannRochSpace
          (((3 * Q * D : ℕ) : ℤ) • WeilDivisor.ofPoint (h.inftyPlace hQ1 hcard)))
    (hB2_RR : ∀ u : Fin B2.length → E,
      spanEval (listToMatrix nGen B2.length (matTranspose B2.length nGen B2) *ᵥ u) ∈
        TauCeti.riemannRochSpace
          (((2 * (3 * Q * D) : ℕ) : ℤ) • WeilDivisor.ofPoint (h.inftyPlace hQ1 hcard)))
    (hB1_surj : ∀ f ∈ TauCeti.riemannRochSpace
        (((3 * Q * D : ℕ) : ℤ) • WeilDivisor.ofPoint (h.inftyPlace hQ1 hcard)),
      ∃ u : Fin B1.length → E,
        spanEval (listToMatrix nGen B1.length (matTranspose B1.length nGen B1) *ᵥ u) = f)
    (hB2_surj : ∀ f ∈ TauCeti.riemannRochSpace
        (((2 * (3 * Q * D) : ℕ) : ℤ) • WeilDivisor.ofPoint (h.inftyPlace hQ1 hcard)),
      ∃ u : Fin B2.length → E,
        spanEval (listToMatrix nGen B2.length (matTranspose B2.length nGen B2) *ᵥ u) = f)
    (hB2_li : LinearIndependent E fun idx : Fin B2.length =>
      fun j : Fin nGen => (B2.get idx).getD j.val 0)
    (nS_out : ℕ) (hnS_out : nPts - k_msg = nS_out)
    (res : List (List E) × List (List E))
    (hres : res = agEvalPipeline nPts k_msg nGen genEval B1 B2) :
    MatDims nS_out k_msg res.1 ∧
    ∃ r_0' : ℕ, r_0' ≤ 6 * Q * D + 1 ∧ MatDims nS_out r_0' res.2 ∧
      (∀ a b : Fin k_msg → E, ∃ z : Fin r_0' → E,
        (listToMatrix nS_out k_msg res.1 *ᵥ a) * (listToMatrix nS_out k_msg res.1 *ᵥ b) =
          listToMatrix nS_out k_msg res.1 *ᵥ (a * b) + listToMatrix nS_out r_0' res.2 *ᵥ z) ∧
      (∀ (a b c : Fin k_msg → E), a * b ≠ c → ∀ z : Fin r_0' → E,
        nS_out - 6 * Q * D ≤ hammingNorm
          ((listToMatrix nS_out k_msg res.1 *ᵥ a) * (listToMatrix nS_out k_msg res.1 *ᵥ b) -
            listToMatrix nS_out k_msg res.1 *ᵥ c - listToMatrix nS_out r_0' res.2 *ᵥ z)) := by
  classical
  subst hnS_out
  subst hres
  dsimp only [agEvalPipeline]
  let nS := nPts - k_msg
  let B1T := matTranspose B1.length nGen B1
  let B2T := matTranspose B2.length nGen B2
  let genEvalH := genEval.take k_msg
  let genEvalS := genEval.drop k_msg
  let MH1 := matMulList k_msg nGen B1.length genEvalH B1T
  let MS1 := matMulList nS nGen B1.length genEvalS B1T
  let R1 := rightInverse k_msg B1.length MH1
  let E1 := matMulList nS B1.length k_msg MS1 R1
  let MH2 := matMulList k_msg nGen B2.length genEvalH B2T
  let MS2 := matMulList nS nGen B2.length genEvalS B2T
  let W2 := kernelBasis B2.length MH2
  let W2T := matTranspose W2.length B2.length W2
  let Z2 := matMulList nS B2.length W2.length MS2 W2T
  let Pinf := h.inftyPlace hQ1 hcard
  have hdeg : Pinf.degree = 1 := h.degree_inftyPlace hQ1 hcard
  let d := 3 * Q * D
  have hB2T_mat : listToMatrix nGen B2.length B2T = (listToMatrix B2.length nGen B2).transpose :=
    listToMatrix_matTranspose B2.length nGen B2
  have hgenEvalH_entry : ∀ (j : Fin k_msg) (idx : Fin nGen),
      listToMatrix k_msg nGen genEvalH j idx =
        listToMatrix nPts nGen genEval ⟨j.val, j.isLt.trans_le hk_le_pts⟩ idx := by
    intro j idx
    simp only [listToMatrix_apply, matGet_eq_getD, genEvalH]
    rw [List.getD_eq_getElem (genEval.take k_msg) [] (by
        rw [List.length_take_of_le (hgenEval_dims.1.symm ▸ hk_le_pts)]; exact j.isLt),
      List.getElem_take,
      ← List.getD_eq_getElem genEval [] (by rw [hgenEval_dims.1]; exact j.isLt.trans_le hk_le_pts)]
  have hgenEvalS_entry : ∀ (j : Fin nS) (idx : Fin nGen),
      listToMatrix nS nGen genEvalS j idx =
        listToMatrix nPts nGen genEval ⟨k_msg + j.val, by dsimp only [nS] at j; omega⟩ idx := by
    intro j idx
    simp only [listToMatrix_apply, matGet_eq_getD, genEvalS]
    rw [List.getD_eq_getElem (genEval.drop k_msg) []
        (by rw [List.length_drop, hgenEval_dims.1]; exact j.isLt),
      List.getElem_drop,
      ← List.getD_eq_getElem genEval [] (by rw [hgenEval_dims.1]; dsimp only [nS] at j; omega)]
  have hMH1_eval : ∀ (u : Fin B1.length → E) (j : Fin k_msg),
      let j' : Fin nPts := ⟨j.val, j.isLt.trans_le hk_le_pts⟩
      let f := spanEval (listToMatrix nGen B1.length B1T *ᵥ u)
      (listToMatrix k_msg B1.length MH1 *ᵥ u) j =
        h.gsEval hQ1 hcard (hptAt_mem j')
          ⟨f, h.mem_integers_gsPlace_of_mem_riemannRochSpace hQ1 hcard d
            (hB1_RR u) (hptAt_mem j')⟩ := by
    intro u j; dsimp only [MH1]; rw [listToMatrix_matMulList, ← Matrix.mulVec_mulVec]
    have hrow : (listToMatrix k_msg nGen genEvalH *ᵥ (listToMatrix nGen B1.length B1T *ᵥ u)) j =
        (listToMatrix nPts nGen genEval *ᵥ (listToMatrix nGen B1.length B1T *ᵥ u))
          ⟨j.val, j.isLt.trans_le hk_le_pts⟩ := by
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.sum_congr rfl fun idx _ => by rw [hgenEvalH_entry j idx]
    rw [hrow]; exact hgenEval_eval _ ⟨j.val, j.isLt.trans_le hk_le_pts⟩ _
  have hMS1_eval : ∀ (u : Fin B1.length → E) (j : Fin nS),
      let j' : Fin nPts := ⟨k_msg + j.val, by have := j.isLt; omega⟩
      let f := spanEval (listToMatrix nGen B1.length B1T *ᵥ u)
      (listToMatrix nS B1.length MS1 *ᵥ u) j =
        h.gsEval hQ1 hcard (hptAt_mem j')
          ⟨f, h.mem_integers_gsPlace_of_mem_riemannRochSpace hQ1 hcard d
            (hB1_RR u) (hptAt_mem j')⟩ := by
    intro u j; dsimp only [MS1]; rw [listToMatrix_matMulList, ← Matrix.mulVec_mulVec]
    have hrow : (listToMatrix nS nGen genEvalS *ᵥ (listToMatrix nGen B1.length B1T *ᵥ u)) j =
        (listToMatrix nPts nGen genEval *ᵥ (listToMatrix nGen B1.length B1T *ᵥ u))
          ⟨k_msg + j.val, by dsimp only [nS] at j; omega⟩ := by
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.sum_congr rfl fun idx _ => by rw [hgenEvalS_entry j idx]
    rw [hrow]; exact hgenEval_eval _ ⟨k_msg + j.val, by dsimp only [nS] at j; omega⟩ _
  have hMH2_eval : ∀ (u : Fin B2.length → E) (j : Fin k_msg),
      let j' : Fin nPts := ⟨j.val, j.isLt.trans_le hk_le_pts⟩
      let f := spanEval (listToMatrix nGen B2.length B2T *ᵥ u)
      (listToMatrix k_msg B2.length MH2 *ᵥ u) j =
        h.gsEval hQ1 hcard (hptAt_mem j')
          ⟨f, h.mem_integers_gsPlace_of_mem_riemannRochSpace hQ1 hcard (2 * d)
            (hB2_RR u) (hptAt_mem j')⟩ := by
    intro u j; dsimp only [MH2]; rw [listToMatrix_matMulList, ← Matrix.mulVec_mulVec]
    have hrow : (listToMatrix k_msg nGen genEvalH *ᵥ (listToMatrix nGen B2.length B2T *ᵥ u)) j =
        (listToMatrix nPts nGen genEval *ᵥ (listToMatrix nGen B2.length B2T *ᵥ u))
          ⟨j.val, j.isLt.trans_le hk_le_pts⟩ := by
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.sum_congr rfl fun idx _ => by rw [hgenEvalH_entry j idx]
    rw [hrow]; exact hgenEval_eval _ ⟨j.val, j.isLt.trans_le hk_le_pts⟩ _
  have hMS2_eval : ∀ (u : Fin B2.length → E) (j : Fin nS),
      let j' : Fin nPts := ⟨k_msg + j.val, by have := j.isLt; omega⟩
      let f := spanEval (listToMatrix nGen B2.length B2T *ᵥ u)
      (listToMatrix nS B2.length MS2 *ᵥ u) j =
        h.gsEval hQ1 hcard (hptAt_mem j')
          ⟨f, h.mem_integers_gsPlace_of_mem_riemannRochSpace hQ1 hcard (2 * d)
            (hB2_RR u) (hptAt_mem j')⟩ := by
    intro u j; dsimp only [MS2]; rw [listToMatrix_matMulList, ← Matrix.mulVec_mulVec]
    have hrow : (listToMatrix nS nGen genEvalS *ᵥ (listToMatrix nGen B2.length B2T *ᵥ u)) j =
        (listToMatrix nPts nGen genEval *ᵥ (listToMatrix nGen B2.length B2T *ᵥ u))
          ⟨k_msg + j.val, by dsimp only [nS] at j; omega⟩ := by
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.sum_congr rfl fun idx _ => by rw [hgenEvalS_entry j idx]
    rw [hrow]; exact hgenEval_eval _ ⟨k_msg + j.val, by dsimp only [nS] at j; omega⟩ _
  have hMH1_surj : Function.Surjective (listToMatrix k_msg B1.length MH1 *ᵥ ·) := by
    intro a
    let Hset : Finset (Fin (m + 1) → E) :=
      Finset.univ.image fun j : Fin k_msg => ptAt ⟨j.val, j.isLt.trans_le hk_le_pts⟩
    have hH_sub : Hset ⊆ gsPoints E Q m := by
      intro α hα; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hα; exact hptAt_mem _
    have hH_card : Hset.card ≤ Q ^ (m + 1) := by
      have hcard_eq : Hset.card = k_msg := by
        dsimp only [Hset]
        rw [Finset.card_image_of_injective
          (f := fun j : Fin k_msg => ptAt ⟨j.val, j.isLt.trans_le hk_le_pts⟩) _
          (fun j₁ j₂ hEq => Fin.ext (congrArg (Fin.val (n := nPts)) (hptAt_inj hEq))),
          Finset.card_fin]
      rw [hcard_eq, pow_succ, ← hD_eq, mul_comm]; exact hk_le
    have hd_ge : 3 * Q ^ (m + 1) ≤ d := by
      change 3 * Q ^ (m + 1) ≤ 3 * Q * D; rw [pow_succ, ← hD_eq]; ring_nf; exact le_rfl
    let target : Hset → E := fun α => a (Finset.mem_image.mp α.2).choose
    have hj_mem : ∀ j : Fin k_msg, ptAt ⟨j.val, j.isLt.trans_le hk_le_pts⟩ ∈ Hset :=
      fun j => Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
    have htarget_eq : ∀ j : Fin k_msg,
        target ⟨ptAt ⟨j.val, j.isLt.trans_le hk_le_pts⟩, hj_mem j⟩ = a j := by
      intro j; dsimp only [target]
      have hspec := (Finset.mem_image.mp (hj_mem j)).choose_spec.2
      have hj_eq : (Finset.mem_image.mp (hj_mem j)).choose = j :=
        Fin.ext (congrArg (Fin.val (n := nPts)) (hptAt_inj hspec))
      rw [hj_eq]
    obtain ⟨⟨f, hf⟩, hfeval⟩ :=
      h.gsEvalMap_surjective_of_card_add_two_mul_pow_le hQ1 hcard (d := d) hH_sub (by omega)
        target
    obtain ⟨u, hu⟩ := hB1_surj f hf
    refine ⟨u, ?_⟩
    ext j
    dsimp only
    rw [hMH1_eval u j]
    have h1 := congrFun hfeval ⟨ptAt ⟨j.val, j.isLt.trans_le hk_le_pts⟩, hj_mem j⟩
    rw [htarget_eq j, h.gsEvalMap_apply] at h1
    have hsub_f : (⟨spanEval (listToMatrix nGen B1.length B1T *ᵥ u),
          h.mem_integers_gsPlace_of_mem_riemannRochSpace hQ1 hcard d (hB1_RR u)
            (hptAt_mem ⟨j.val, j.isLt.trans_le hk_le_pts⟩)⟩ :
          (h.gsPlace hQ1 hcard (hptAt_mem ⟨j.val, j.isLt.trans_le hk_le_pts⟩)).integers) =
        ⟨f, h.mem_integers_gsPlace_of_mem_riemannRochSpace hQ1 hcard d hf
          (hH_sub (hj_mem j))⟩ := Subtype.ext hu
    rw [hsub_f]
    exact h1
  obtain ⟨_, hR1_mul⟩ := rightInverse_spec hMH1_surj
  obtain ⟨_, hW2_ker, hW2_li, hW2_span⟩ :=
    kernelBasis_spec (matDims_matMulList k_msg nGen B2.length genEvalH B2T)
  have hW2T_mat : listToMatrix B2.length W2.length W2T =
      (listToMatrix W2.length B2.length W2).transpose :=
    listToMatrix_matTranspose W2.length B2.length W2
  have hW2_dim : W2.length ≤ 6 * Q * D + 1 := by
    let D₂ : Divisor E K := ((2 * d : ℕ) : ℤ) • WeilDivisor.ofPoint Pinf
    let φ : Fin W2.length → TauCeti.riemannRochSpace D₂ := fun t =>
      ⟨spanEval (listToMatrix nGen B2.length B2T *ᵥ
        (fun i : Fin B2.length => (W2.get t).getD i.val 0)), hB2_RR _⟩
    have hφ_li : LinearIndependent E φ := by
      refine Fintype.linearIndependent_iff.mpr fun g hg => ?_
      have hval : spanEval (listToMatrix nGen B2.length B2T *ᵥ
          (∑ t : Fin W2.length, g t •
            (fun i : Fin B2.length => (W2.get t).getD i.val 0))) = 0 := by
        have h1 := congrArg (TauCeti.riemannRochSpace D₂).subtype hg
        rw [map_sum, map_zero] at h1
        rw [Matrix.mulVec_sum, map_sum]
        refine (Finset.sum_congr rfl fun t _ => ?_).trans h1
        rw [Matrix.mulVec_smul, map_smul]; rfl
      have hB2_u0 : listToMatrix nGen B2.length B2T *ᵥ
          (∑ t : Fin W2.length, g t •
            (fun i : Fin B2.length => (W2.get t).getD i.val 0)) = 0 :=
        hspanEval_inj (hval.trans (map_zero spanEval).symm)
      have hu0 : ∑ t : Fin W2.length, g t •
          (fun i : Fin B2.length => (W2.get t).getD i.val 0) = 0 := by
        refine funext fun i => ?_
        have hsum_B2 : ∑ j : Fin B2.length,
            (∑ t : Fin W2.length, g t • (fun l : Fin B2.length => (W2.get t).getD l.val 0)) j •
              (fun idx : Fin nGen => (B2.get j).getD idx.val 0) = 0 := by
          rw [← hB2_u0]; ext idx; rw [hB2T_mat]
          simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, listToMatrix_apply,
            matGet_eq_getD, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, List.get_eq_getElem]
          exact Finset.sum_congr rfl fun j _ => by rw [List.getD_eq_getElem _ _ j.isLt, mul_comm]
        exact Fintype.linearIndependent_iff.mp hB2_li _ hsum_B2 i
      exact Fintype.linearIndependent_iff.mp hW2_li g hu0
    have hFF : IsFunctionField E K := h.isFunctionField hQ1 hcard
    have hex : IsIntegrallyClosedIn E K := h.isIntegrallyClosedIn hQ1 hcard
    have _ : FiniteDimensional E (TauCeti.riemannRochSpace D₂) :=
      TauCeti.finiteDimensional_riemannRochSpace hFF D₂
    have hcard_le := hφ_li.fintype_card_le_finrank
    rw [Fintype.card_fin] at hcard_le
    have hdeg_D₂ : Divisor.degree D₂ = (2 * d : ℤ) := by
      dsimp only [D₂]; rw [Divisor.degree_zsmul, Divisor.degree_ofPoint, hdeg]; simp
    have hg_lt : TauCeti.genus E K < Q ^ (m + 1) := h.genus_lt hQ1 hcard
    have hdim_D₂ : (Divisor.dim D₂ : ℤ) = (2 * d : ℤ) + 1 - TauCeti.genus E K := by
      have hd_eq : (2 * d : ℕ) = 6 * Q ^ (m + 1) := by
        change 2 * (3 * Q * D) = 6 * Q ^ (m + 1); rw [pow_succ, ← hD_eq]; ring
      rw [Divisor.dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree hFF hex
        (by rw [hdeg_D₂]; omega), hdeg_D₂]
    have hfr_eq : Module.finrank E (TauCeti.riemannRochSpace D₂) = Divisor.dim D₂ :=
      (Divisor.dim_def D₂).symm
    have h2d : 2 * d = 6 * Q * D := by dsimp only [d]; ring
    omega
  have hmul_RR : ∀ {f₁ f₂ : K},
      f₁ ∈ TauCeti.riemannRochSpace ((d : ℤ) • WeilDivisor.ofPoint Pinf) →
      f₂ ∈ TauCeti.riemannRochSpace ((d : ℤ) • WeilDivisor.ofPoint Pinf) →
      f₁ * f₂ ∈ TauCeti.riemannRochSpace (((2 * d : ℕ) : ℤ) • WeilDivisor.ofPoint Pinf) := by
    intro f₁ f₂ hf₁ hf₂
    have hrr1 := mem_riemannRochSpace_iff_mem_integralClosure_and_ord hQ1 hcard h d f₁
    have hrr2 := mem_riemannRochSpace_iff_mem_integralClosure_and_ord hQ1 hcard h d f₂
    have hrr12 := mem_riemannRochSpace_iff_mem_integralClosure_and_ord hQ1 hcard h (2 * d) (f₁ * f₂)
    dsimp only at hrr1 hrr2 hrr12
    rw [hrr1] at hf₁; rw [hrr2] at hf₂; rw [hrr12]
    refine ⟨mul_mem hf₁.1 hf₂.1, ?_⟩
    rcases hf₁.2 with rfl | h1
    · exact Or.inl (zero_mul f₂)
    · rcases hf₂.2 with rfl | h2
      · exact Or.inl (mul_zero f₁)
      · by_cases hf₁0 : f₁ = 0
        · exact Or.inl (by simp [hf₁0])
        · by_cases hf₂0 : f₂ = 0
          · exact Or.inl (by simp [hf₂0])
          · right
            dsimp only [Pinf] at *
            rw [(h.inftyPlace hQ1 hcard).ord_mul hf₁0 hf₂0]
            push_cast; omega
  have hRR_mono : TauCeti.riemannRochSpace ((d : ℤ) • WeilDivisor.ofPoint Pinf) ≤
      TauCeti.riemannRochSpace (((2 * d : ℕ) : ℤ) • WeilDivisor.ofPoint Pinf) :=
    TauCeti.riemannRochSpace_mono fun P => by
      change ((d : ℤ) • WeilDivisor.ofPoint Pinf).coeff P ≤
        (((2 * d : ℕ) : ℤ) • WeilDivisor.ofPoint Pinf).coeff P
      by_cases hP : P = Pinf
      · subst hP
        simp only [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_self, mul_one]
        push_cast; omega
      · simp [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne hP]
  have hEvalR1 : ∀ (v : Fin k_msg → E) (j : Fin k_msg),
      let j' : Fin nPts := ⟨j.val, j.isLt.trans_le hk_le_pts⟩
      let uv := listToMatrix B1.length k_msg R1 *ᵥ v
      let fv := spanEval (listToMatrix nGen B1.length B1T *ᵥ uv)
      h.gsEval hQ1 hcard (hptAt_mem j')
        ⟨fv, h.mem_integers_gsPlace_of_mem_riemannRochSpace hQ1 hcard d
          (hB1_RR uv) (hptAt_mem j')⟩ = v j := fun v j => by
    dsimp only
    rw [← hMH1_eval _ j]
    rw [Matrix.mulVec_mulVec, hR1_mul, Matrix.one_mulVec]
  refine ⟨matDims_matMulList nS B1.length k_msg MS1 R1, W2.length, hW2_dim,
    matDims_matMulList nS B2.length W2.length MS2 W2T, ?_, ?_⟩
  · intro a b
    let u_a := listToMatrix B1.length k_msg R1 *ᵥ a
    let u_b := listToMatrix B1.length k_msg R1 *ᵥ b
    let u_ab := listToMatrix B1.length k_msg R1 *ᵥ (a * b)
    let f_a := spanEval (listToMatrix nGen B1.length B1T *ᵥ u_a)
    let f_b := spanEval (listToMatrix nGen B1.length B1T *ᵥ u_b)
    let f_ab := spanEval (listToMatrix nGen B1.length B1T *ᵥ u_ab)
    let g := f_a * f_b - f_ab
    have hg_RR : g ∈ TauCeti.riemannRochSpace (((2 * d : ℕ) : ℤ) • WeilDivisor.ofPoint Pinf) :=
      sub_mem (hmul_RR (hB1_RR u_a) (hB1_RR u_b)) (hRR_mono (hB1_RR u_ab))
    obtain ⟨u_g, hu_g⟩ := hB2_surj g hg_RR
    have hu_g_ker : listToMatrix k_msg B2.length MH2 *ᵥ u_g = 0 := by
      ext j; rw [hMH2_eval u_g j, Pi.zero_apply]
      let j' : Fin nPts := ⟨j.val, j.isLt.trans_le hk_le_pts⟩
      have hsub : (⟨spanEval (listToMatrix nGen B2.length B2T *ᵥ u_g),
            h.mem_integers_gsPlace_of_mem_riemannRochSpace hQ1 hcard (2 * d)
              (hB2_RR u_g) (hptAt_mem j')⟩ : (h.gsPlace hQ1 hcard (hptAt_mem j')).integers) =
          ⟨f_a, h.mem_integers_gsPlace_of_mem_riemannRochSpace hQ1 hcard d
            (hB1_RR u_a) (hptAt_mem j')⟩ *
          ⟨f_b, h.mem_integers_gsPlace_of_mem_riemannRochSpace hQ1 hcard d
            (hB1_RR u_b) (hptAt_mem j')⟩ -
          ⟨f_ab, h.mem_integers_gsPlace_of_mem_riemannRochSpace hQ1 hcard d
            (hB1_RR u_ab) (hptAt_mem j')⟩ := Subtype.ext hu_g
      rw [hsub, map_sub, map_mul, hEvalR1 a j, hEvalR1 b j, hEvalR1 (a * b) j, Pi.mul_apply,
        sub_self]
    obtain ⟨z, hz⟩ := hW2_span u_g hu_g_ker
    refine ⟨z, ?_⟩
    have hu_g_eq : u_g = listToMatrix B2.length W2.length W2T *ᵥ z := by
      ext i; rw [hz i, hW2T_mat]
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, listToMatrix_apply,
        matGet_eq_getD, List.get_eq_getElem]
      exact Finset.sum_congr rfl fun t _ => by rw [List.getD_eq_getElem _ _ t.isLt, mul_comm]
    ext j
    have hE1_apply : ∀ v : Fin k_msg → E,
        (listToMatrix nS k_msg E1 *ᵥ v) j =
          (listToMatrix nS B1.length MS1 *ᵥ (listToMatrix B1.length k_msg R1 *ᵥ v)) j := fun v => by
      dsimp only [E1]; rw [listToMatrix_matMulList, ← Matrix.mulVec_mulVec]
    have hZ2_apply :
        (listToMatrix nS W2.length Z2 *ᵥ z) j = (listToMatrix nS B2.length MS2 *ᵥ u_g) j := by
      dsimp only [Z2]; rw [listToMatrix_matMulList, ← Matrix.mulVec_mulVec, ← hu_g_eq]
    change (listToMatrix nS k_msg E1 *ᵥ a) j * (listToMatrix nS k_msg E1 *ᵥ b) j =
      (listToMatrix nS k_msg E1 *ᵥ (a * b)) j + (listToMatrix nS W2.length Z2 *ᵥ z) j
    rw [hE1_apply a, hE1_apply b, hE1_apply (a * b), hZ2_apply]
    rw [hMS1_eval u_a j, hMS1_eval u_b j, hMS1_eval u_ab j, hMS2_eval u_g j]
    let j' : Fin nPts := ⟨k_msg + j.val, by have := j.isLt; omega⟩
    have hsub : (⟨spanEval (listToMatrix nGen B2.length B2T *ᵥ u_g),
          h.mem_integers_gsPlace_of_mem_riemannRochSpace hQ1 hcard (2 * d)
            (hB2_RR u_g) (hptAt_mem j')⟩ : (h.gsPlace hQ1 hcard (hptAt_mem j')).integers) =
        ⟨f_a, h.mem_integers_gsPlace_of_mem_riemannRochSpace hQ1 hcard d
          (hB1_RR u_a) (hptAt_mem j')⟩ *
        ⟨f_b, h.mem_integers_gsPlace_of_mem_riemannRochSpace hQ1 hcard d
          (hB1_RR u_b) (hptAt_mem j')⟩ -
        ⟨f_ab, h.mem_integers_gsPlace_of_mem_riemannRochSpace hQ1 hcard d
          (hB1_RR u_ab) (hptAt_mem j')⟩ := Subtype.ext hu_g
    rw [hsub, map_sub, map_mul]; ring
  · intro a b c hab z
    let u_a := listToMatrix B1.length k_msg R1 *ᵥ a
    let u_b := listToMatrix B1.length k_msg R1 *ᵥ b
    let u_c := listToMatrix B1.length k_msg R1 *ᵥ c
    let u_z := listToMatrix B2.length W2.length W2T *ᵥ z
    let f_a := spanEval (listToMatrix nGen B1.length B1T *ᵥ u_a)
    let f_b := spanEval (listToMatrix nGen B1.length B1T *ᵥ u_b)
    let f_c := spanEval (listToMatrix nGen B1.length B1T *ᵥ u_c)
    let h_z := spanEval (listToMatrix nGen B2.length B2T *ᵥ u_z)
    let g := f_a * f_b - f_c - h_z
    have hg_RR : g ∈ TauCeti.riemannRochSpace (((2 * d : ℕ) : ℤ) • WeilDivisor.ofPoint Pinf) :=
      sub_mem (sub_mem (hmul_RR (hB1_RR u_a) (hB1_RR u_b)) (hRR_mono (hB1_RR u_c))) (hB2_RR u_z)
    have hhz_H : ∀ j : Fin k_msg,
        let j' : Fin nPts := ⟨j.val, j.isLt.trans_le hk_le_pts⟩
        h.gsEval hQ1 hcard (hptAt_mem j')
          ⟨h_z, h.mem_integers_gsPlace_of_mem_riemannRochSpace hQ1 hcard (2 * d)
            (hB2_RR u_z) (hptAt_mem j')⟩ = 0 := by
      intro j; dsimp only; rw [← hMH2_eval u_z j]
      have huz_sum : u_z =
          ∑ t : Fin W2.length, z t • (fun i : Fin B2.length => (W2.get t).getD i.val 0) := by
        ext i; dsimp only [u_z]; rw [hW2T_mat]
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, listToMatrix_apply,
          matGet_eq_getD, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, List.get_eq_getElem]
        exact Finset.sum_congr rfl fun t _ => by rw [List.getD_eq_getElem _ _ t.isLt, mul_comm]
      rw [huz_sum, Matrix.mulVec_sum]
      have h0 : ∑ t : Fin W2.length, listToMatrix k_msg B2.length MH2 *ᵥ
            (z t • fun i : Fin B2.length => (W2.get t).getD i.val 0) = 0 :=
        Finset.sum_eq_zero fun t _ => by
          rw [Matrix.mulVec_smul, hW2_ker _ (List.get_mem W2 t), smul_zero]
      rw [h0]; rfl
    have hg_ne0 : g ≠ 0 := by
      have hex : ∃ j₀ : Fin k_msg, a j₀ * b j₀ ≠ c j₀ := by
        by_contra hall; push Not at hall; exact hab (funext hall)
      obtain ⟨j₀, hj₀⟩ := hex
      intro hg0
      let j' : Fin nPts := ⟨j₀.val, j₀.isLt.trans_le hk_le_pts⟩
      have hg_eval : h.gsEval hQ1 hcard (hptAt_mem j')
          ⟨g, h.mem_integers_gsPlace_of_mem_riemannRochSpace hQ1 hcard (2 * d)
            hg_RR (hptAt_mem j')⟩ = a j₀ * b j₀ - c j₀ := by
        have hsub : (⟨g, h.mem_integers_gsPlace_of_mem_riemannRochSpace hQ1 hcard (2 * d)
              hg_RR (hptAt_mem j')⟩ : (h.gsPlace hQ1 hcard (hptAt_mem j')).integers) =
            ⟨f_a, h.mem_integers_gsPlace_of_mem_riemannRochSpace hQ1 hcard d
              (hB1_RR u_a) (hptAt_mem j')⟩ *
            ⟨f_b, h.mem_integers_gsPlace_of_mem_riemannRochSpace hQ1 hcard d
              (hB1_RR u_b) (hptAt_mem j')⟩ -
            ⟨f_c, h.mem_integers_gsPlace_of_mem_riemannRochSpace hQ1 hcard d
              (hB1_RR u_c) (hptAt_mem j')⟩ -
            ⟨h_z, h.mem_integers_gsPlace_of_mem_riemannRochSpace hQ1 hcard (2 * d)
              (hB2_RR u_z) (hptAt_mem j')⟩ := Subtype.ext rfl
        rw [hsub, map_sub, map_sub, map_mul, hEvalR1 a j₀, hEvalR1 b j₀, hEvalR1 c j₀, hhz_H j₀,
          sub_zero]
      have hg_zero : h.gsEval hQ1 hcard (hptAt_mem j')
          ⟨g, h.mem_integers_gsPlace_of_mem_riemannRochSpace hQ1 hcard (2 * d)
            hg_RR (hptAt_mem j')⟩ = 0 := by
        have h0 : (⟨g, h.mem_integers_gsPlace_of_mem_riemannRochSpace hQ1 hcard (2 * d)
            hg_RR (hptAt_mem j')⟩ : (h.gsPlace hQ1 hcard (hptAt_mem j')).integers) = 0 :=
          Subtype.ext hg0
        rw [h0, map_zero]
      exact hj₀ (sub_eq_zero.mp (hg_eval.symm.trans hg_zero))
    let resVec : Fin nS → E :=
      (listToMatrix nS k_msg E1 *ᵥ a) * (listToMatrix nS k_msg E1 *ᵥ b) -
        listToMatrix nS k_msg E1 *ᵥ c - listToMatrix nS W2.length Z2 *ᵥ z
    have hres_eval : ∀ j : Fin nS,
        let j' : Fin nPts := ⟨k_msg + j.val, by have := j.isLt; omega⟩
        resVec j = h.gsEval hQ1 hcard (hptAt_mem j')
          ⟨g, h.mem_integers_gsPlace_of_mem_riemannRochSpace hQ1 hcard (2 * d)
            hg_RR (hptAt_mem j')⟩ := by
      intro j
      let j' : Fin nPts := ⟨k_msg + j.val, by have := j.isLt; omega⟩
      have hE1_apply : ∀ v : Fin k_msg → E,
          (listToMatrix nS k_msg E1 *ᵥ v) j =
            (listToMatrix nS B1.length MS1 *ᵥ (listToMatrix B1.length k_msg R1 *ᵥ v)) j :=
        fun v => by dsimp only [E1]; rw [listToMatrix_matMulList, ← Matrix.mulVec_mulVec]
      have hZ2_apply :
          (listToMatrix nS W2.length Z2 *ᵥ z) j = (listToMatrix nS B2.length MS2 *ᵥ u_z) j := by
        dsimp only [Z2]; rw [listToMatrix_matMulList, ← Matrix.mulVec_mulVec]
      dsimp only [resVec]
      simp only [Pi.sub_apply, Pi.mul_apply, hE1_apply, hZ2_apply]
      rw [hMS1_eval u_a j, hMS1_eval u_b j, hMS1_eval u_c j, hMS2_eval u_z j]
      have hsub : (⟨g, h.mem_integers_gsPlace_of_mem_riemannRochSpace hQ1 hcard (2 * d)
            hg_RR (hptAt_mem j')⟩ : (h.gsPlace hQ1 hcard (hptAt_mem j')).integers) =
          ⟨f_a, h.mem_integers_gsPlace_of_mem_riemannRochSpace hQ1 hcard d
            (hB1_RR u_a) (hptAt_mem j')⟩ *
          ⟨f_b, h.mem_integers_gsPlace_of_mem_riemannRochSpace hQ1 hcard d
            (hB1_RR u_b) (hptAt_mem j')⟩ -
          ⟨f_c, h.mem_integers_gsPlace_of_mem_riemannRochSpace hQ1 hcard d
            (hB1_RR u_c) (hptAt_mem j')⟩ -
          ⟨h_z, h.mem_integers_gsPlace_of_mem_riemannRochSpace hQ1 hcard (2 * d)
            (hB2_RR u_z) (hptAt_mem j')⟩ := Subtype.ext rfl
      rw [hsub, map_sub, map_sub, map_mul]
    let Zidx : Finset (Fin nS) := Finset.univ.filter fun j => resVec j = 0
    let Zpts : Finset (Fin (m + 1) → E) :=
      Zidx.image fun j => ptAt ⟨k_msg + j.val, by dsimp only [nS] at j; omega⟩
    have hZpts_card : Zpts.card = Zidx.card :=
      Finset.card_image_of_injective _ fun j₁ j₂ hEq => by
        have h1 := congrArg Fin.val (hptAt_inj hEq); dsimp at h1; exact Fin.ext (by omega)
    have hZpts_sub : Zpts ⊆ gsPoints E Q m := by
      intro α hα; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hα; exact hptAt_mem _
    have hZpts_le : Zpts.card ≤ 2 * d := by
      refine h.card_zeros_le_of_mem_riemannRochSpace hQ1 hcard (2 * d) hg_ne0 hg_RR Zpts
        hZpts_sub fun α => ?_
      rcases α with ⟨v, hv⟩
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
      exact (hres_eval j).symm.trans (Finset.mem_filter.mp hj).2
    have hpart : hammingNorm resVec + Zidx.card = nS := by
      rw [hammingNorm]
      have hdisj : Disjoint (Finset.univ.filter fun j => resVec j ≠ 0) Zidx :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1 h2
      rw [← Finset.card_union_of_disjoint hdisj]
      have hunion : (Finset.univ.filter fun j => resVec j ≠ 0) ∪ Zidx = Finset.univ := by
        ext j
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Zidx]
        exact ne_or_eq _ _
      rw [hunion, Finset.card_univ, Fintype.card_fin]
    have h2d : 2 * d = 6 * Q * D := by dsimp only [d]; ring
    change nS - 6 * Q * D ≤ hammingNorm resVec
    omega

private theorem agFromRoundTwo_spec {E K : Type*} [Field E] [Fintype E] [DecidableEq E]
    [Field K] [Algebra E K] {Q m D k_msg B_pot L_pole B S_tot N_ser : ℕ}
    (hQ1 : 1 < Q) (hcard : Fintype.card E = Q ^ 2) (hD_eq : D = Q ^ m) (hD_pos : 0 < D)
    {x : Fin (m + 1) → K} (h : IsGSTower E Q m x)
    (hk_le : k_msg ≤ Q * D)
    (hB_def : B = 2 * D * B_pot + L_pole + 2 * (3 * Q * D))
    (hStot_def : S_tot = D * B + L_pole)
    (hNser_def : N_ser = S_tot + 1)
    (ht : (h.inftyPlace hQ1 hcard).ord (x (Fin.last m))⁻¹ = 1)
    (pts : List (List E)) (pts0 s0 : List E) (evalMax serMax : List (List E))
    (hpts_eq : pts = gsPointsList E Q m)
    (hpts0_len : pts0.length = pts.length)
    (hk_le_pts : k_msg ≤ pts.length)
    (hpts0_spec : ∀ (idx : ℕ) (_hidx : idx < pts.length) (α_pt : Fin (m + 1) → E),
      pts.getD idx [] = List.ofFn α_pt → pts0.getD idx 0 = α_pt 0)
    (hs0_spec : ∀ j < N_ser, s0.getD j 0 =
      (h.inftyPlace hQ1 hcard).laurentCoeff (h.degree_inftyPlace hQ1 hcard) ht (j : ℤ)
        ((x (Fin.last m))⁻¹ ^ D * x 0))
    (vD : Fin D → K) (TD : Fin D → Fin D → Fin D → E[X])
    (hbasD : let _ := gsRatFuncAlgebra h; let _ := gsPolyAlgebra h; IsOrderBasis (E := E) vD TD)
    (hmaxD : let _ := gsRatFuncAlgebra h; let _ := gsPolyAlgebra h;
      hbasD.orderSubalgebra = integralClosure E[X] K)
    (hdegTD : ∀ i j k : Fin D, (TD i j k).natDegree ≤ B_pot)
    (hpoleD : ∀ i : Fin D, -(L_pole : ℤ) ≤ (h.inftyPlace hQ1 hcard).ord (vD i))
    (hvD_int : ∀ (α_pt : Fin (m + 1) → E) (hα : α_pt ∈ gsPoints E Q m) (i : Fin D),
      vD i ∈ (h.gsPlace hQ1 hcard hα).integers)
    (hevD_eq : ∀ (idx : ℕ) (_hidx : idx < pts.length) (α_pt : Fin (m + 1) → E)
      (hα : α_pt ∈ gsPoints E Q m), pts.getD idx [] = List.ofFn α_pt →
      ∀ i : Fin D, matGet evalMax i.val idx =
        h.gsEval hQ1 hcard hα ⟨vD i, hvD_int α_pt hα i⟩)
    (hserD_eq : ∀ (i : Fin D) (k : ℕ), k < N_ser →
      (serMax.getD i.val []).getD k 0 =
        (h.inftyPlace hQ1 hcard).laurentCoeff (h.degree_inftyPlace hQ1 hcard) ht (k : ℤ)
          ((x (Fin.last m))⁻¹ ^ L_pole * vD i))
    (nS_out : ℕ) (hnS_out : pts.length - k_msg = nS_out)
    (res : List (List E) × List (List E))
    (hres : res = agFromRoundTwo D B (3 * Q * D) S_tot N_ser pts.length k_msg pts0 s0
      evalMax serMax) :
    MatDims nS_out k_msg res.1 ∧
    ∃ r_0' : ℕ, r_0' ≤ 6 * Q * D + 1 ∧ MatDims nS_out r_0' res.2 ∧
      (∀ a b : Fin k_msg → E, ∃ z : Fin r_0' → E,
        (listToMatrix nS_out k_msg res.1 *ᵥ a) * (listToMatrix nS_out k_msg res.1 *ᵥ b) =
          listToMatrix nS_out k_msg res.1 *ᵥ (a * b) + listToMatrix nS_out r_0' res.2 *ᵥ z) ∧
      (∀ (a b c : Fin k_msg → E), a * b ≠ c → ∀ z : Fin r_0' → E,
        nS_out - 6 * Q * D ≤ hammingNorm
          ((listToMatrix nS_out k_msg res.1 *ᵥ a) * (listToMatrix nS_out k_msg res.1 *ᵥ b) -
            listToMatrix nS_out k_msg res.1 *ᵥ c - listToMatrix nS_out r_0' res.2 *ᵥ z)) := by
  let _ := gsRatFuncAlgebra h
  let _ := gsPolyAlgebra h
  have _ := (gsIsScalarTower_poly_ratFunc h).1
  have _ := (gsIsScalarTower_poly_ratFunc h).2.1
  have _ := (gsIsScalarTower_poly_ratFunc h).2.2
  have _ := (gsTower_finiteDimensional_and_separable hQ1 hcard h).1
  have _ := (gsTower_finiteDimensional_and_separable hQ1 hcard h).2.2
  let Pinf := h.inftyPlace hQ1 hcard
  have hdeg : Pinf.degree = 1 := h.degree_inftyPlace hQ1 hcard
  let t_unif : K := (x (Fin.last m))⁻¹
  have ht_ne : t_unif ≠ 0 := inv_ne_zero (h.coord_ne_zero hQ1 (Fin.last m))
  let d := 3 * Q * D
  let nGen := D * (B + 1)
  have hB1_pos : 0 < B + 1 := Nat.succ_pos B
  let genFun : Fin nGen → K := fun idx =>
    x 0 ^ (idx.val % (B + 1)) * vD ⟨idx.val / (B + 1), Nat.div_lt_of_lt_mul (by
      have := idx.isLt; dsimp only [nGen] at this; linarith)⟩
  let spanEval : (Fin nGen → E) →ₗ[E] K :=
    { toFun := fun c => ∑ idx : Fin nGen, algebraMap E K (c idx) * genFun idx
      map_add' := fun c₁ c₂ => by
        simp_rw [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun s c => by
        simp only [Pi.smul_apply, smul_eq_mul, map_mul, RingHom.id_apply, Algebra.smul_def,
          Finset.mul_sum, mul_assoc] }
  let eProd : Fin D × Fin (B + 1) ≃ Fin nGen :=
    { toFun := fun q => ⟨q.1.val * (B + 1) + q.2.val, by
        have := q.1.isLt; have := q.2.isLt; dsimp only [nGen]; nlinarith⟩
      invFun := fun idx => (⟨idx.val / (B + 1), Nat.div_lt_of_lt_mul (by
          have := idx.isLt; dsimp only [nGen] at this; linarith)⟩,
        ⟨idx.val % (B + 1), Nat.mod_lt _ hB1_pos⟩)
      left_inv := fun ⟨i, b⟩ => by
        ext
        · dsimp; rw [mul_comm, Nat.mul_add_div hB1_pos, Nat.div_eq_of_lt b.isLt, add_zero]
        · dsimp; rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt]
      right_inv := fun idx => by
        ext; dsimp; rw [mul_comm]; exact Nat.div_add_mod idx.val (B + 1) }
  have hspanEval_inj : Function.Injective spanEval := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    let p : Fin D → E[X] := fun i =>
      ∑ b : Fin (B + 1), Polynomial.C (c (eProd (i, b))) * X ^ b.val
    have hsum_eq : spanEval c = ∑ i : Fin D, algebraMap E[X] K (p i) * vD i := by
      dsimp only [spanEval, LinearMap.coe_mk, AddHom.coe_mk]
      rw [← eProd.sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [p, map_sum, map_mul, map_pow, gsPolyAlgebra_algebraMap, gsPolyAlgHom_X,
        ← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply E E[X] K, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hdiv : (i.val * (B + 1) + b.val) / (B + 1) = i.val := by
        rw [mul_comm, Nat.mul_add_div hB1_pos, Nat.div_eq_of_lt b.isLt, add_zero]
      have hmod : (i.val * (B + 1) + b.val) % (B + 1) = b.val := by
        rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt]
      simp only [eProd, Equiv.coe_fn_mk, genFun, hmod]
      have hfin : (⟨(i.val * (B + 1) + b.val) / (B + 1), by rw [hdiv]; exact i.isLt⟩ : Fin D) =
          i := Fin.ext hdiv
      rw [hfin, mul_assoc]
    rw [hsum_eq] at hc
    have hp0 : ∀ i : Fin D, p i = 0 :=
      Fintype.linearIndependent_iff.mp hbasD.linearIndependent_poly p (by
        simpa [Algebra.smul_def] using hc)
    ext idx
    let i := (eProd.symm idx).1
    let b := (eProd.symm idx).2
    have hcoeff := congrArg (fun f : E[X] => f.coeff b.val) (hp0 i)
    rw [Polynomial.coeff_zero, ← Polynomial.lcoeff_apply, map_sum, Finset.sum_eq_single b] at hcoeff
    · simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow, ↓reduceIte] at hcoeff
      have hidx_eq : eProd (i, b) = idx := eProd.apply_symm_apply idx
      rwa [hidx_eq] at hcoeff
    · intro b' _ hb'
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
      have hne : b.val ≠ b'.val := fun hEq => hb' (Fin.ext hEq.symm)
      simp [hne]
    · intro hnot; exact absurd (Finset.mem_univ b) hnot
  have hgen_int : ∀ idx : Fin nGen, genFun idx ∈ integralClosure E[X] K := fun idx => by
    dsimp only [genFun]
    have hx_mem : x 0 ∈ integralClosure E[X] K := by
      have : x 0 = algebraMap E[X] K X := by rw [gsPolyAlgebra_algebraMap, gsPolyAlgHom_X]
      rw [this]; exact algebraMap_mem _ X
    exact mul_mem (pow_mem hx_mem _) (hbasD.mem_integralClosure _)
  have hspan_int : ∀ c : Fin nGen → E, spanEval c ∈ integralClosure E[X] K := fun c => by
    dsimp only [spanEval, LinearMap.coe_mk, AddHom.coe_mk]
    refine Subalgebra.sum_mem _ fun idx _ => mul_mem ?_ (hgen_int idx)
    rw [IsScalarTower.algebraMap_apply E E[X] K]; exact algebraMap_mem _ _
  have hs0_int : t_unif ^ D * x 0 ∈ Pinf.integers := by
    rw [Pinf.mem_integers_iff_ord_nonneg,
      Pinf.ord_mul (pow_ne_zero D ht_ne) (h.coord_ne_zero hQ1 0),
      Pinf.ord_pow, ht, show Pinf.ord (x 0) = -(D : ℤ) by
        have h0 := h.ord_inftyPlace hQ1 hcard 0; simpa [Pinf, hD_eq] using h0]
    omega
  have hv_shift_int : ∀ i : Fin D, t_unif ^ L_pole * vD i ∈ Pinf.integers := fun i => by
    by_cases hvi : vD i = 0
    · rw [hvi, mul_zero]; exact zero_mem _
    · rw [Pinf.mem_integers_iff_ord_nonneg, Pinf.ord_mul (pow_ne_zero L_pole ht_ne) hvi,
        Pinf.ord_pow, ht]
      have : -(L_pole : ℤ) ≤ Pinf.ord (vD i) := hpoleD i
      omega
  have hgen_shift_eq : ∀ (i : Fin D) (b : Fin (B + 1)),
      t_unif ^ S_tot * (x 0 ^ b.val * vD i) =
        t_unif ^ ((B - b.val) * D) * ((t_unif ^ D * x 0) ^ b.val * (t_unif ^ L_pole * vD i)) := by
    intro i b
    have hS : S_tot = (B - b.val) * D + D * b.val + L_pole := by
      have hb : b.val ≤ B := by omega
      have h1 : (B - b.val) * D + D * b.val = D * B := by
        rw [mul_comm D b.val, ← Nat.add_mul, Nat.sub_add_cancel hb, mul_comm]
      omega
    rw [hS, pow_add, pow_add, mul_pow, ← pow_mul]
    ring
  have hgen_shift_int : ∀ idx : Fin nGen, t_unif ^ S_tot * genFun idx ∈ Pinf.integers := by
    intro idx
    let i := (eProd.symm idx).1
    let b := (eProd.symm idx).2
    change t_unif ^ S_tot * (x 0 ^ b.val * vD i) ∈ Pinf.integers
    rw [hgen_shift_eq i b]
    have ht_int : t_unif ∈ Pinf.integers := by rw [Pinf.mem_integers_iff_ord_nonneg, ht]; omega
    exact mul_mem (pow_mem ht_int _) (mul_mem (pow_mem hs0_int _) (hv_shift_int i))
  let genSers := agGenSeriesList D B N_ser s0 serMax
  have hgenSers_eq : ∀ (idx : Fin nGen) (k : ℕ), k < N_ser →
      (genSers.getD idx.val []).getD k 0 =
        Pinf.laurentCoeff hdeg ht (k : ℤ) (t_unif ^ S_tot * genFun idx) := by
    intro idx k hk
    let i := (eProd.symm idx).1
    let b := (eProd.symm idx).2
    have hidx_decomp : idx.val = i.val * (B + 1) + b.val := by
      dsimp [i, b, eProd]; rw [mul_comm]; exact (Nat.div_add_mod idx.val (B + 1)).symm
    change (genSers.getD idx.val []).getD k 0 =
      Pinf.laurentCoeff hdeg ht (k : ℤ) (t_unif ^ S_tot * (x 0 ^ b.val * vD i))
    rw [hidx_decomp, getD_agGenSeriesList s0 serMax i.isLt b.isLt, getD_psShiftRight,
      ite_eq_left hk, hgen_shift_eq i b,
      laurentCoeff_pow_mul Pinf hdeg ht (mul_mem (pow_mem hs0_int _) (hv_shift_int i))]
    by_cases hks : k < (B - b.val) * D
    · have hnot : ¬ (B - b.val) * D ≤ k := by omega
      simp [hks, hnot]
    · have hle : (B - b.val) * D ≤ k := by omega
      simp only [hks, hle, ↓reduceIte]
      rw [getD_polyMulTrunc N_ser _ _ _, ite_eq_left (by omega : k - (B - b.val) * D < N_ser),
        laurentCoeff_mul_of_mem_integers' Pinf hdeg ht (pow_mem hs0_int _) (hv_shift_int i),
        Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun r t => (listToPoly (polyPowTrunc N_ser s0 b.val)).coeff r *
            (listToPoly (serMax.getD i.val [])).coeff t) (k - (B - b.val) * D)]
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [Finset.mem_range] at hr
      rw [coeff_listToPoly, coeff_listToPoly,
        getD_polyPowTrunc_laurent Pinf hdeg ht hs0_int hs0_spec b.val r (by omega),
        hserD_eq i (k - (B - b.val) * D - r) (by omega)]
  have hS_tot_ge : 2 * d ≤ S_tot := by
    have hB_ge : 2 * d ≤ B := by dsimp only [d]; omega
    have hDB_ge : B ≤ D * B := Nat.le_mul_of_pos_left B hD_pos
    omega
  have hLMat_ker_iff : ∀ (r : ℕ), r ≤ 2 * d → ∀ c : Fin nGen → E,
      listToMatrix (S_tot - r) nGen (agGenLaurentMatrix (S_tot - r) nGen genSers) *ᵥ c = 0 ↔
        spanEval c ∈ TauCeti.riemannRochSpace ((r : ℤ) • WeilDivisor.ofPoint Pinf) := by
    intro r hr c
    have hrr := mem_riemannRochSpace_iff_mem_integralClosure_and_ord hQ1 hcard h r (spanEval c)
    dsimp only at hrr
    rw [hrr]
    have hmul_row : ∀ k : Fin (S_tot - r),
        (listToMatrix (S_tot - r) nGen (agGenLaurentMatrix (S_tot - r) nGen genSers) *ᵥ c) k =
          Pinf.laurentCoeff hdeg ht (k.val : ℤ) (t_unif ^ S_tot * spanEval c) := by
      intro k
      simp only [Matrix.mulVec, dotProduct, listToMatrix_apply, matGet_eq_getD,
        agGenLaurentMatrix, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range k.isLt, Option.map_some, Option.getD_some]
      have htsum : t_unif ^ S_tot * spanEval c =
          ∑ idx : Fin nGen, algebraMap E K (c idx) * (t_unif ^ S_tot * genFun idx) := by
        dsimp only [spanEval, LinearMap.coe_mk, AddHom.coe_mk]
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun idx _ => by ring
      rw [htsum, map_sum]
      refine Finset.sum_congr rfl fun idx _ => ?_
      rw [List.getElem?_range idx.isLt, Option.map_some, Option.getD_some,
        ← List.getD_eq_getElem?_getD, ← List.getD_eq_getElem?_getD,
        hgenSers_eq idx k.val (by omega),
        ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
    have hts_int : t_unif ^ S_tot * spanEval c ∈ Pinf.integers := by
      have htsum : t_unif ^ S_tot * spanEval c =
          ∑ idx : Fin nGen, algebraMap E K (c idx) * (t_unif ^ S_tot * genFun idx) := by
        dsimp only [spanEval, LinearMap.coe_mk, AddHom.coe_mk]
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun idx _ => by ring
      rw [htsum]
      exact Subring.sum_mem _ fun idx _ =>
        mul_mem (Pinf.algebraMap_mem_integers _) (hgen_shift_int idx)
    constructor
    · intro hker
      refine ⟨hspan_int c, ?_⟩
      by_cases hc0 : spanEval c = 0
      · exact Or.inl hc0
      · right
        have hts0 : t_unif ^ S_tot * spanEval c ≠ 0 := mul_ne_zero (pow_ne_zero S_tot ht_ne) hc0
        have hfilt : t_unif ^ S_tot * spanEval c ∈ Pinf.filtration ((S_tot - r : ℕ) : ℤ) := by
          rw [Pinf.mem_filtration_iff_forall_laurentCoeff_eq_zero hdeg ht]
          intro n hn
          by_cases hn0 : n < 0
          · exact Pinf.laurentCoeff_eq_zero_of_lt_ord hdeg ht
              (lt_of_lt_of_le hn0 (Pinf.mem_integers_iff_ord_nonneg.mp hts_int))
          · have hlt : n.toNat < S_tot - r := by omega
            have hrow := congrFun hker ⟨n.toNat, hlt⟩
            rw [hmul_row ⟨n.toNat, hlt⟩, Pi.zero_apply] at hrow
            simpa [Int.toNat_of_nonneg (not_lt.mp hn0)] using hrow
        have hord := (Pinf.mem_filtration_iff_le_ord hts0).mp hfilt
        rw [Pinf.ord_mul (pow_ne_zero S_tot ht_ne) hc0, Pinf.ord_pow, ht, mul_one,
          Nat.cast_sub (hr.trans hS_tot_ge)] at hord
        change -(r : ℤ) ≤ Pinf.ord (spanEval c)
        omega
    · rintro ⟨_, hord⟩
      ext k
      rw [hmul_row k, Pi.zero_apply]
      rcases hord with hc0 | hle
      · rw [hc0, mul_zero, map_zero]
      · by_cases hc0 : spanEval c = 0
        · rw [hc0, mul_zero, map_zero]
        · refine Pinf.laurentCoeff_eq_zero_of_lt_ord hdeg ht ?_
          rw [Pinf.ord_mul (pow_ne_zero S_tot ht_ne) hc0, Pinf.ord_pow, ht, mul_one]
          change -(r : ℤ) ≤ Pinf.ord (spanEval c) at hle
          have hk_lt : k.val < S_tot - r := k.isLt
          have hrS : r ≤ S_tot := hr.trans hS_tot_ge
          omega
  have hspan_surj_RR : ∀ (r : ℕ), r ≤ 2 * d → ∀ f : K,
      f ∈ TauCeti.riemannRochSpace ((r : ℤ) • WeilDivisor.ofPoint Pinf) →
        ∃ c : Fin nGen → E, spanEval c = f := by
    intro r hr f hf
    obtain ⟨p, hp_eq, hp_deg⟩ :=
      exists_poly_coords_of_mem_riemannRochSpace hQ1 hcard hD_eq h hbasD hmaxD hdegTD hpoleD hf
    let c : Fin nGen → E := fun idx => (p (eProd.symm idx).1).coeff (eProd.symm idx).2.val
    refine ⟨c, ?_⟩
    rw [hp_eq]
    dsimp only [spanEval, LinearMap.coe_mk, AddHom.coe_mk]
    rw [← eProd.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hdeg_le : (p i).natDegree ≤ B := (hp_deg i).trans (by dsimp only [d] at hr; omega)
    have hpi_sum : p i = ∑ b : Fin (B + 1), Polynomial.C ((p i).coeff b.val) * X ^ b.val := by
      have h1 := Polynomial.as_sum_range' (p i) (B + 1) (by omega)
      simp only [← Polynomial.C_mul_X_pow_eq_monomial] at h1
      rw [Fin.sum_univ_eq_sum_range (fun k => Polynomial.C ((p i).coeff k) * X ^ k)]
      exact h1
    rw [hpi_sum, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hc_val : c (eProd (i, b)) = (p i).coeff b.val := by
      dsimp only [c]; rw [eProd.symm_apply_apply]
    have hdiv : (i.val * (B + 1) + b.val) / (B + 1) = i.val := by
      rw [mul_comm, Nat.mul_add_div hB1_pos, Nat.div_eq_of_lt b.isLt, add_zero]
    have hmod : (i.val * (B + 1) + b.val) % (B + 1) = b.val := by
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt]
    rw [hc_val]
    simp only [genFun, eProd, Equiv.coe_fn_mk, hmod, map_mul, map_pow,
      gsPolyAlgebra_algebraMap, gsPolyAlgHom_X, ← Polynomial.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply E E[X] K]
    have hfin : (⟨(i.val * (B + 1) + b.val) / (B + 1), by rw [hdiv]; exact i.isLt⟩ : Fin D) =
        i := Fin.ext hdiv
    rw [hfin, mul_assoc]
  have hpts_tuple : ∀ j : Fin pts.length,
      ∃ (α_pt : Fin (m + 1) → E) (hα : α_pt ∈ gsPoints E Q m),
        pts.getD j.val [] = List.ofFn α_pt := by
    intro j
    have hmem : pts[j.val] ∈ gsPointsList E Q m := hpts_eq ▸ List.getElem_mem j.isLt
    have hlen : (pts[j.val]).length = m + 1 := length_mem_gsPointsList Q m _ hmem
    let α_pt : Fin (m + 1) → E := fun t => (pts[j.val]).getD t.val 0
    have hof : List.ofFn α_pt = pts[j.val] := by
      refine List.ext_getElem (by simp [hlen]) fun t ht _ => ?_
      rw [List.getElem_ofFn]
      exact List.getD_eq_getElem _ _ (by simp at ht; omega)
    have hα : α_pt ∈ gsPoints E Q m := (mem_gsPointsList_iff Q m α_pt).mp (hof.symm ▸ hmem)
    exact ⟨α_pt, hα, by rw [List.getD_eq_getElem _ _ j.isLt, hof]⟩
  choose ptAt hptAt_mem hptAt_eq using hpts_tuple
  have hptAt_inj : Function.Injective ptAt := by
    intro j₁ j₂ hEq
    have hnd : pts.Nodup := hpts_eq ▸ nodup_gsPointsList Q m
    have h1 := hptAt_eq j₁; have h2 := hptAt_eq j₂
    rw [List.getD_eq_getElem _ _ j₁.isLt] at h1; rw [List.getD_eq_getElem _ _ j₂.isLt] at h2
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp (by rw [h1, h2, hEq]))
  let genEval := agGenEvalMatrix D B pts0 evalMax
  have hgenEval_dims : MatDims pts.length nGen genEval := by
    refine ⟨by simp [genEval, agGenEvalMatrix, hpts0_len], fun row hrow => ?_⟩
    simp only [genEval, agGenEvalMatrix, List.mem_map] at hrow
    obtain ⟨_, _, rfl⟩ := hrow
    rw [List.length_flatMap]
    simp only [List.length_map, List.length_range, List.map_const', List.sum_replicate,
      smul_eq_mul]
    rfl
  have hgenEval_eval : ∀ (c : Fin nGen → E) (j : Fin pts.length)
      (hfc : spanEval c ∈ (h.gsPlace hQ1 hcard (hptAt_mem j)).integers),
      (listToMatrix pts.length nGen genEval *ᵥ c) j =
        h.gsEval hQ1 hcard (hptAt_mem j) ⟨spanEval c, hfc⟩ := by
    intro c j hfc
    have hpts0_j : pts0.getD j.val 0 = ptAt j 0 := hpts0_spec j.val j.isLt (ptAt j) (hptAt_eq j)
    have hx0_int : x 0 ∈ (h.gsPlace hQ1 hcard (hptAt_mem j)).integers :=
      h.coord_mem_integers_gsPlace hQ1 hcard (hptAt_mem j) 0
    have hx0_eval : h.gsEval hQ1 hcard (hptAt_mem j) ⟨x 0, hx0_int⟩ = ptAt j 0 :=
      h.gsEval_coord hQ1 hcard (hptAt_mem j) 0
    have hgen_int_j : ∀ idx : Fin nGen,
        genFun idx ∈ (h.gsPlace hQ1 hcard (hptAt_mem j)).integers := fun idx =>
      mul_mem (pow_mem hx0_int _) (hvD_int (ptAt j) (hptAt_mem j) _)
    have hsub_eq : (⟨spanEval c, hfc⟩ : (h.gsPlace hQ1 hcard (hptAt_mem j)).integers) =
        ∑ idx : Fin nGen, algebraMap E _ (c idx) * ⟨genFun idx, hgen_int_j idx⟩ := by
      apply Subtype.ext
      change spanEval c = (h.gsPlace hQ1 hcard (hptAt_mem j)).integers.subtype _
      rw [map_sum]
      rfl
    rw [hsub_eq, map_sum]
    simp only [Matrix.mulVec, dotProduct, listToMatrix_apply]
    refine Finset.sum_congr rfl fun idx _ => ?_
    rw [map_mul, AlgHom.commutes]
    change matGet genEval j.val idx.val * c idx = c idx * _
    rw [mul_comm]
    refine congrArg (c idx * ·) ?_
    let i := (eProd.symm idx).1
    let b := (eProd.symm idx).2
    have hidx_decomp : idx.val = i.val * (B + 1) + b.val := by
      dsimp [i, b, eProd]; rw [mul_comm]; exact (Nat.div_add_mod idx.val (B + 1)).symm
    rw [hidx_decomp, matGet_agGenEvalMatrix pts0 evalMax (hpts0_len.symm ▸ j.isLt) i.isLt b.isLt,
      hpts0_j, hevD_eq j.val j.isLt (ptAt j) (hptAt_mem j) (hptAt_eq j) i]
    have hg_eq : (⟨genFun idx, hgen_int_j idx⟩ : (h.gsPlace hQ1 hcard (hptAt_mem j)).integers) =
        ⟨x 0, hx0_int⟩ ^ b.val * ⟨vD i, hvD_int (ptAt j) (hptAt_mem j) i⟩ := Subtype.ext rfl
    rw [hg_eq, map_mul, map_pow, hx0_eval]
  have hker_RR : ∀ (r : ℕ) (hr : r ≤ 2 * d),
      let lMat := agGenLaurentMatrix (S_tot - r) nGen genSers
      let Bk := kernelBasis nGen lMat
      let BkT := matTranspose Bk.length nGen Bk
      LinearIndependent E (fun idx : Fin Bk.length =>
          fun j : Fin nGen => (Bk.get idx).getD j.val 0) ∧
      (∀ u : Fin Bk.length → E,
        spanEval (listToMatrix nGen Bk.length BkT *ᵥ u) ∈
          TauCeti.riemannRochSpace ((r : ℤ) • WeilDivisor.ofPoint Pinf)) ∧
      (∀ f ∈ TauCeti.riemannRochSpace ((r : ℤ) • WeilDivisor.ofPoint Pinf),
        ∃ u : Fin Bk.length → E, spanEval (listToMatrix nGen Bk.length BkT *ᵥ u) = f) := by
    intro r hr lMat Bk BkT
    have hlMat_dims : MatDims (S_tot - r) nGen lMat :=
      ⟨by simp [lMat, agGenLaurentMatrix], fun row hrow => by
        simp only [lMat, agGenLaurentMatrix, List.mem_map] at hrow
        obtain ⟨_, _, rfl⟩ := hrow; simp⟩
    obtain ⟨_, hBk_ker, hBk_li, hBk_span⟩ := kernelBasis_spec hlMat_dims
    have hBkT_mul : ∀ (u : Fin Bk.length → E) (idx : Fin nGen),
        (listToMatrix nGen Bk.length BkT *ᵥ u) idx =
          ∑ t : Fin Bk.length, u t * (Bk.get t).getD idx.val 0 := fun u idx => by
      rw [show listToMatrix nGen Bk.length BkT = (listToMatrix Bk.length nGen Bk).transpose from
        listToMatrix_matTranspose Bk.length nGen Bk]
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, listToMatrix_apply,
        matGet_eq_getD, List.get_eq_getElem]
      exact Finset.sum_congr rfl fun t _ => by rw [List.getD_eq_getElem _ _ t.isLt, mul_comm]
    refine ⟨hBk_li, fun u => ?_, fun f hf => ?_⟩
    · rw [← hLMat_ker_iff r hr]
      have hcol : listToMatrix nGen Bk.length BkT *ᵥ u =
          ∑ t : Fin Bk.length, u t • (fun idx : Fin nGen => (Bk.get t).getD idx.val 0) := by
        ext idx; rw [hBkT_mul u idx, Finset.sum_apply]
        exact Finset.sum_congr rfl fun t _ => rfl
      rw [hcol, Matrix.mulVec_sum]
      exact Finset.sum_eq_zero fun t _ => by
        rw [Matrix.mulVec_smul, hBk_ker _ (List.get_mem Bk t), smul_zero]
    · obtain ⟨c, rfl⟩ := hspan_surj_RR r hr f hf
      obtain ⟨u, hu⟩ := hBk_span c ((hLMat_ker_iff r hr c).mpr hf)
      refine ⟨u, congrArg spanEval ?_⟩
      ext idx; rw [hBkT_mul u idx, hu idx]
  let B1 := kernelBasis nGen (agGenLaurentMatrix (S_tot - d) nGen genSers)
  let B2 := kernelBasis nGen (agGenLaurentMatrix (S_tot - 2 * d) nGen genSers)
  have ⟨_, hB1_RR, hB1_surj⟩ := hker_RR d (by omega)
  have ⟨hB2_li, hB2_RR, hB2_surj⟩ := hker_RR (2 * d) le_rfl
  exact agCode_eval_pipeline_spec hQ1 hcard hD_eq h hk_le hk_le_pts
    spanEval hspanEval_inj ptAt hptAt_mem hptAt_inj genEval B1 B2 hgenEval_dims
    hgenEval_eval hB1_RR hB2_RR hB1_surj hB2_surj hB2_li
    nS_out hnS_out res (hres.trans rfl)

/-- **Exact Specification of `buildAGCode`:** for any quadratic finite field `E` (`|E| = Q ^ 2`,
`4 ≤ Q`) and any `k_msg ≥ 1`, let `(m, (D, _)) = gsTowerParams Q k_msg`,
`nS = (Q - 1) * Q * D - k_msg`, and `(E1, Z2) = buildAGCode E Q k_msg`. Then:
1. `D ≤ k_msg ≤ Q * D` and `(Q - 2) * Q * D ≤ nS` with `nS ≤ (Q - 1) * Q * D`;
2. `E1` has dimensions `nS × k_msg` and `Z2` has dimensions `nS × r_0'` with `r_0' ≤ 6 * Q * D + 1`;
3. **Completeness:** for all `a, b : Fin k_msg → E`, there exists `z : Fin r_0' → E` such that
   `(E1_mat *ᵥ a) * (E1_mat *ᵥ b) = E1_mat *ᵥ (a * b) + Z2_mat *ᵥ z`;
4. **Soundness:** for all `a, b, c : Fin k_msg → E` with `a * b ≠ c` and all `z : Fin r_0' → E`,
   `nS - 6 * Q * D ≤ hammingNorm ((E1_mat *ᵥ a) * (E1_mat *ᵥ b) - E1_mat *ᵥ c - Z2_mat *ᵥ z)`. -/
theorem buildAGCode_spec {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    {Q k_msg : ℕ} (hQ : 4 ≤ Q) (hcard : Fintype.card E = Q ^ 2) (hk : 1 ≤ k_msg) :
    let D := (gsTowerParams Q k_msg).2.1
    let nS := (Q - 1) * Q * D - k_msg
    let res := buildAGCode E Q k_msg
    D ≤ k_msg ∧ k_msg ≤ Q * D ∧
    (Q - 2) * Q * D ≤ nS ∧ nS ≤ (Q - 1) * Q * D ∧
    MatDims nS k_msg res.1 ∧
    ∃ r_0' : ℕ, r_0' ≤ 6 * Q * D + 1 ∧ MatDims nS r_0' res.2 ∧
      (∀ a b : Fin k_msg → E, ∃ z : Fin r_0' → E,
        (listToMatrix nS k_msg res.1 *ᵥ a) * (listToMatrix nS k_msg res.1 *ᵥ b) =
          listToMatrix nS k_msg res.1 *ᵥ (a * b) + listToMatrix nS r_0' res.2 *ᵥ z) ∧
      (∀ (a b c : Fin k_msg → E), a * b ≠ c → ∀ z : Fin r_0' → E,
        nS - 6 * Q * D ≤ hammingNorm
          ((listToMatrix nS k_msg res.1 *ᵥ a) * (listToMatrix nS k_msg res.1 *ᵥ b) -
            listToMatrix nS k_msg res.1 *ᵥ c - listToMatrix nS r_0' res.2 *ᵥ z)) := by
  intro D nS res
  let m := (gsTowerParams Q k_msg).1
  let shifts := (gsTowerParams Q k_msg).2.2
  have hspec := gsTowerParams_spec (Q := Q) (k := k_msg) (by omega) hk
  have hm_le : m ≤ k_msg := hspec.1
  have hD_eq : D = Q ^ m := hspec.2.1
  have hD_le : D ≤ k_msg := hspec.2.2.1
  have hk_le : k_msg ≤ Q * D := hspec.2.2.2.1
  have hsh_len : shifts.length = m + 1 := hspec.2.2.2.2.1
  have hsh_get : ∀ i : Fin (m + 1), shifts.getD i.val 0 = Q ^ (m - i.val) := hspec.2.2.2.2.2
  have hQ1 : 1 < Q := by omega
  have hD_pos : 0 < D := by rw [hD_eq]; exact pow_pos (by omega) m
  obtain ⟨K, _, _, x, h⟩ := exists_isGSTower E hQ1 m
  let _ := gsRatFuncAlgebra h
  let _ := gsPolyAlgebra h
  have _ := (gsIsScalarTower_poly_ratFunc h).1
  have _ := (gsIsScalarTower_poly_ratFunc h).2.1
  have _ := (gsIsScalarTower_poly_ratFunc h).2.2
  have _ := (gsTower_finiteDimensional_and_separable hQ1 hcard h).1
  have _ := (gsTower_finiteDimensional_and_separable hQ1 hcard h).2.2
  let Pinf := h.inftyPlace hQ1 hcard
  have hdeg : Pinf.degree = 1 := h.degree_inftyPlace hQ1 hcard
  let t_unif : K := (x (Fin.last m))⁻¹
  have ht : Pinf.ord t_unif = 1 := by
    rw [Pinf.ord_inv]
    have h1 : Pinf.ord (x (Fin.last m)) = -1 := by
      simpa [Pinf, Fin.val_last] using h.ord_inftyPlace hQ1 hcard (Fin.last m)
    rw [h1]; norm_num
  let d := 3 * Q * D
  let L_pole := 2 * D * D * D
  let B_pot := Q * Q * Q * Q * D * D + Q * Q * D * D * D
  let L_poly := B_pot + 4
  let B := 2 * D * B_pot + L_pole + 2 * d
  let S_tot := D * B + L_pole
  let N_ser := S_tot + 1
  let M_ser := D + N_ser
  let Rmax := Q * Q * D * D * D
  let pts := gsPointsListCapped E Q m D
  let pts0 := pts.map fun tup => tup.getD 0 0
  let ys := gsInvSeriesList (E := E) M_ser Q m
  let coordSeries := (List.range (m + 1)).map fun i =>
    gsShiftInvSeries N_ser (shifts.getD i 0) (ys.getD (m - i) [])
  let s0 := coordSeries.getD 0 []
  let T0 := (gsBuildInitStateCapped E L_poly Q D m).1
  let ev0 := gsBuildInitEvalCapped L_poly Q D m pts
  let ser0 := gsBuildInitSerCapped N_ser Q m D L_pole coordSeries shifts
  let stMax := gsRoundTwoLoop D L_poly N_ser (Fintype.card E) pts.length Rmax pts0 s0
    (gsZeroLocusList E Q) (T0, (ev0, ser0))
  have hpts_eq : pts = gsPointsList E Q m := gsPointsListCapped_eq hQ1 hcard hD_eq.ge
  have hpts_len : pts.length = (Q - 1) * Q * D := by
    rw [hpts_eq, length_gsPointsList hQ1 hcard m, pow_succ, ← hD_eq]; ring
  have hk_le_pts : k_msg ≤ pts.length := by
    rw [hpts_len]
    have : 1 * (Q * D) ≤ (Q - 1) * (Q * D) := Nat.mul_le_mul_right _ (by omega)
    nlinarith
  have hnS_eq : pts.length - k_msg = (Q - 1) * Q * D - k_msg := by rw [hpts_len]
  have hnS_ge : (Q - 2) * Q * D ≤ (Q - 1) * Q * D - k_msg := by
    have h1 : (Q - 2) * Q * D + Q * D = (Q - 1) * Q * D := by
      zify [show 2 ≤ Q by omega, show 1 ≤ Q by omega]; ring
    omega
  have hnS_le : (Q - 1) * Q * D - k_msg ≤ (Q - 1) * Q * D := Nat.sub_le _ _
  have hcs_eq : coordSeries = gsShiftedCoordSeries (E := E) N_ser M_ser Q m := by
    rw [gsShiftedCoordSeries_eq_map]
    dsimp only [coordSeries, ys]
    refine List.map_congr_left fun i hi => ?_
    rw [List.mem_range] at hi
    rw [hsh_get ⟨i, hi⟩]
  have hcs_spec : ∀ (i : Fin (m + 1)) (k : ℕ), k < N_ser →
      (coordSeries.getD i.val []).getD k 0 =
        Pinf.laurentCoeff hdeg ht (k : ℤ) (t_unif ^ (Q ^ (m - i.val)) * x i) := by
    rw [hcs_eq]
    exact h.gsShiftedCoordSeries_spec hQ1 hcard (by
      change N_ser + Q ^ m ≤ D + N_ser; rw [hD_eq]; omega)
  have hs0_const : Pinf.laurentCoeff hdeg ht 0 (t_unif ^ (Q ^ m) * x 0) = 1 := by
    have h0 := hcs_spec 0 0 (by dsimp only [N_ser]; omega)
    simp only [Fin.val_zero, Nat.sub_zero, Int.natCast_zero] at h0
    rw [← h0]
    have hget0 : coordSeries.getD 0 [] =
        gsShiftInvSeries N_ser (shifts.getD 0 0) (ys.getD m []) := by
      simp [coordSeries, List.getD_eq_getElem?_getD]
    rw [hget0]
    exact getD_gsShiftInvSeries_zero (by dsimp only [N_ser]; omega) _
  have hs0_spec : ∀ j < N_ser, s0.getD j 0 = Pinf.laurentCoeff hdeg ht (j : ℤ)
      (t_unif ^ D * x 0) := fun j hj => by
    simpa [s0, hD_eq] using hcs_spec 0 j hj
  have hT0_eq : T0 = gsBuildInitTensor E L_poly Q m :=
    congrArg Prod.fst (gsBuildInitStateCapped_eq (E := E) (by omega) hD_eq.ge)
  have hev0_eq : ev0 = gsBuildInitEval L_poly Q m pts :=
    gsBuildInitEvalCapped_eq (by omega) hD_eq.ge pts
  have hser0_eq : ser0 = gsBuildInitSer N_ser Q m D L_pole coordSeries shifts := by
    have h1 := gsBuildInitSerCapped_eq (N := N_ser) (L_pole := L_pole) hQ coordSeries hsh_get
    simpa [ser0, D, hD_eq] using h1
  have hpts0_spec : ∀ (idx : ℕ) (_hidx : idx < pts.length) (α_pt : Fin (m + 1) → E),
      pts.getD idx [] = List.ofFn α_pt → pts0.getD idx 0 = α_pt 0 := by
    intro idx hidx α_pt hpt
    have hget : pts0.getD idx 0 = (pts.getD idx []).getD 0 0 := by
      simp [pts0, List.getD_eq_getElem?_getD, hidx]
    rw [hget, hpt]
    simp [List.getD_eq_getElem?_getD]
  have hL_lt : Q ^ 4 * (Q ^ m) ^ 2 + Q ^ 2 * (Q ^ m) ^ 3 + 2 < L_poly := by
    change Q ^ 4 * (Q ^ m) ^ 2 + Q ^ 2 * (Q ^ m) ^ 3 + 2 <
      Q * Q * Q * Q * D * D + Q * Q * D * D * D + 4
    rw [hD_eq]; ring_nf; omega
  have hL_pole_ge : 2 * (Q ^ m) ^ 3 ≤ L_pole := by
    change 2 * (Q ^ m) ^ 3 ≤ 2 * D * D * D
    rw [hD_eq]; ring_nf; exact le_rfl
  have hRmax_eq : Rmax = Q ^ 2 * D ^ 3 := by dsimp only [Rmax]; ring
  have hstMax_eq : stMax = gsRoundTwoLoop (Q ^ m) L_poly N_ser (Fintype.card E) pts.length
      (Q ^ 2 * (Q ^ m) ^ 3) pts0 (coordSeries.getD 0 []) (gsZeroLocusList E Q)
      (gsBuildInitTensor E L_poly Q m,
        (gsBuildInitEval L_poly Q m pts,
          gsBuildInitSer N_ser Q m (Q ^ m) L_pole coordSeries shifts)) := by
    dsimp only [stMax, s0]
    rw [hT0_eq, hev0_eq, hser0_eq, hRmax_eq, hD_eq]
  obtain ⟨v, T, hbas, hv_int, hmax, hdegT, hpole, hev_dims, hev_eq, hser_dims, hser_eq⟩ :=
    gsRoundTwoLoop_spec hQ hcard hL_lt hL_pole_ge h hpts0_spec hsh_get hcs_spec hs0_const
  rw [← hstMax_eq] at hev_dims hev_eq hser_dims hser_eq
  let eFin : Fin D ≃ Fin (Q ^ m) := finCongr hD_eq
  let vD : Fin D → K := v ∘ eFin
  let TD : Fin D → Fin D → Fin D → E[X] := fun i j k => T (eFin i) (eFin j) (eFin k)
  have hbasD : IsOrderBasis (E := E) vD TD := by
    refine ⟨hbas.linearIndependent.comp eFin eFin.injective, ?_,
      fun i => hbas.mem_integralClosure (eFin i), fun i j => ?_, ?_⟩
    · rw [Set.range_comp, Equiv.range_eq_univ, Set.image_univ]; exact hbas.span_eq_top
    · rw [show vD i * vD j = v (eFin i) * v (eFin j) from rfl, hbas.mul_eq]
      exact (eFin.sum_comp fun k => algebraMap E[X] K (T (eFin i) (eFin j) k) * v k).symm
    · rw [Set.range_comp, Equiv.range_eq_univ, Set.image_univ]; exact hbas.one_mem_span
  have hmaxD : hbasD.orderSubalgebra = integralClosure E[X] K := by
    rw [← hmax]; ext z
    simp only [IsOrderBasis.mem_orderSubalgebra_iff, vD, Set.range_comp, Equiv.range_eq_univ,
      Set.image_univ]
  have hdegTD : ∀ i j k : Fin D, (TD i j k).natDegree ≤ B_pot := fun i j k =>
    (hdegT (eFin i) (eFin j) (eFin k)).trans_eq (by
      change Q ^ 4 * (Q ^ m) ^ 2 + Q ^ 2 * (Q ^ m) ^ 3 =
        Q * Q * Q * Q * D * D + Q * Q * D * D * D
      rw [hD_eq]; ring)
  have hpoleD : ∀ i : Fin D, -(L_pole : ℤ) ≤ Pinf.ord (vD i) := fun i => hpole (eFin i)
  have hvD_int : ∀ (α_pt : Fin (m + 1) → E) (hα : α_pt ∈ gsPoints E Q m) (i : Fin D),
      vD i ∈ (h.gsPlace hQ1 hcard hα).integers := fun α_pt hα i => hv_int α_pt hα (eFin i)
  have hevD_eq : ∀ (idx : ℕ) (hidx : idx < pts.length) (α_pt : Fin (m + 1) → E)
      (hα : α_pt ∈ gsPoints E Q m), pts.getD idx [] = List.ofFn α_pt →
      ∀ i : Fin D, matGet stMax.2.1 i.val idx =
        h.gsEval hQ1 hcard hα ⟨vD i, hvD_int α_pt hα i⟩ := fun idx hidx α_pt hα hpt i =>
    hev_eq idx hidx α_pt hα hpt (eFin i)
  have hserD_eq : ∀ (i : Fin D) (k : ℕ), k < N_ser →
      (stMax.2.2.getD i.val []).getD k 0 =
        Pinf.laurentCoeff hdeg ht (k : ℤ) (t_unif ^ L_pole * vD i) := fun i k hk =>
    hser_eq (eFin i) k hk
  exact ⟨hD_le, hk_le, hnS_ge, hnS_le,
    agFromRoundTwo_spec hQ1 hcard hD_eq hD_pos h hk_le rfl rfl rfl ht
      pts pts0 s0 stMax.2.1 stMax.2.2 hpts_eq (List.length_map _) hk_le_pts
      hpts0_spec hs0_spec vD TD hbasD hmaxD hdegTD hpoleD hvD_int hevD_eq hserD_eq
      nS hnS_eq res (by unfold res buildAGCode; rfl)⟩

end Builder

end PaperLib.Computability
