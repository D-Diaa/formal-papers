module

public import PaperLib.Computability.Complexity.MaxLin.GSOrderTensor
public import PaperLib.RingTheory.IntegralClosure.RoundTwoFiber

import Mathlib.RingTheory.Polynomial.Basic

/-!
# Constructive Pohst–Zassenhaus Round-2 Loop for the GS Tower

This module implements the Garcia–Stichtenoth tower-specific outer Pohst–Zassenhaus Round-2
maximal-order pipeline over `E[X]` for the level-`m` second Garcia–Stichtenoth tower
`IsGSTower E Q m x` (`4 ≤ Q`, `|E| = Q ^ 2`), updating the multiplication tensor `T`, the
splitting-point evaluation matrix `evalMat`, and the uniformly shifted Laurent-series matrix
`serMat` in lockstep using the general fiber-algebra and tensor-update primitives in
`PaperLib.RingTheory.IntegralClosure.RoundTwoFiber`.

## Main definitions

* `PaperLib.Computability.Complexity.MaxLin.gsInvLinSer`: truncated power-series representation
  of `(x_0 - α)⁻¹ ∈ O_{P_∞}` modulo `t ^ N`.
* `PaperLib.Computability.Complexity.MaxLin.evalMatUpdate`,
  `PaperLib.Computability.Complexity.MaxLin.serMatUpdate`: updates to the splitting-point
  evaluation and Laurent-series matrices under a Round-2 basis change.
* `PaperLib.Computability.Complexity.MaxLin.RoundTwoState`: state tuple `(T, (evalMat, serMat))`.
* `PaperLib.Computability.Complexity.MaxLin.gsRoundTwoStep`,
  `PaperLib.Computability.Complexity.MaxLin.gsRoundTwoAtPlace`,
  `PaperLib.Computability.Complexity.MaxLin.gsZeroLocusList`,
  `PaperLib.Computability.Complexity.MaxLin.gsRoundTwoLoop`: constructive Round-2 step,
  single-place iteration, ramified locus list `V = {α ∈ E | α ^ Q + α = 0}`, and outer loop.

## Main results

* `PaperLib.Computability.Complexity.MaxLin.gsInvLinSer_spec`: exactness of the power-series
  inverse `(x_0 - α)⁻¹ mod t ^ N`.
* `PaperLib.Computability.Complexity.MaxLin.matDims_evalMatUpdate`,
  `PaperLib.Computability.Complexity.MaxLin.getD_evalMatUpdate`,
  `PaperLib.Computability.Complexity.MaxLin.matDims_serMatUpdate`,
  `PaperLib.Computability.Complexity.MaxLin.getD_serMatUpdate`: dimension and row-access
  specifications for the auxiliary GS state matrices.

## References

* Henri Cohen, *A Course in Computational Algebraic Number Theory*, GTM 138, Springer, 1993,
  Section 6.1 (Algorithm 6.1.8).
* Michael Pohst and Hans Zassenhaus, *Algorithmic Algebraic Number Theory*, Cambridge University
  Press, 1989, Chapter 6.
* Ken W. Shum, Ilia Aleshnikov, P. Vijay Kumar, Henning Stichtenoth, and Vinay Deolalikar, *A
  low-complexity algorithm for the construction of algebraic-geometric codes better than the
  Gilbert–Varshamov bound*, IEEE Trans. Inform. Theory 47 (2001), no. 6, 2225–2241,
  `doi:10.1109/18.945244`.
-/

open Polynomial PaperLib.FieldTheory PaperLib.PowerSeries PaperLib.RingTheory
open PaperLib.Computability
open scoped BigOperators

namespace PaperLib.Computability.Complexity.MaxLin

section RoundTwoLoop

/-- Constructive truncated power-series expansion of `(x_0 - α)⁻¹ ∈ O_{P_∞}` modulo `t ^ N`,
computed from `s0 ≡ t ^ D * x_0 mod t ^ N` (which has constant term `1`) via
`(x_0 - α)⁻¹ = t ^ D * (s0 - α * t ^ D)⁻¹`. -/
@[expose]
public def gsInvLinSer {E : Type*} [Ring E] (N D : ℕ) (s0 : List E) (α : E) : List E :=
  let raw := polySub N s0 (polyScale N α (polyMonomial E N D))
  let g := (List.range N).map fun k => if k = 0 then (0 : E) else raw.getD k 0
  psShiftRight N D (psInvOnePlus N g)

private theorem length_gsInvLinSer {E : Type*} [Ring E] (N D : ℕ) (s0 : List E) (α : E) :
    (gsInvLinSer N D s0 α).length = N := length_psShiftRight N D _

/-- Update the splitting-point evaluation matrix `evalMat` (`D × nPts`) under the Round-2 basis
change `v'_i = (if i < r then (x_0 - α)⁻¹ else 1) * ∑_l M_{i,l} v_l`. -/
@[expose]
public def evalMatUpdate {E : Type*} [Field E] (D r nPts : ℕ) (α : E) (pts0 : List E)
    (M evalMat : List (List E)) : List (List E) :=
  (List.range D).map fun i =>
    (List.range nPts).map fun idx =>
      (if i < r then (pts0.getD idx 0 - α)⁻¹ else 1) *
        ((List.range D).map fun l => matGet M i l * matGet evalMat l idx).sum

/-- Length specification for `evalMatUpdate`. -/
@[simp]
public theorem length_evalMatUpdate {E : Type*} [Field E] (D r nPts : ℕ) (α : E) (pts0 : List E)
    (M evalMat : List (List E)) : (evalMatUpdate D r nPts α pts0 M evalMat).length = D := by
  simp [evalMatUpdate]

/-- Dimension specification for `evalMatUpdate`. -/
public theorem matDims_evalMatUpdate {E : Type*} [Field E] (D r nPts : ℕ) (α : E) (pts0 : List E)
    (M evalMat : List (List E)) : MatDims D nPts (evalMatUpdate D r nPts α pts0 M evalMat) :=
  ⟨length_evalMatUpdate D r nPts α pts0 M evalMat, fun _ hrow => by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hrow; simp⟩

/-- Row-access specification for `evalMatUpdate`. -/
public theorem getD_evalMatUpdate {E : Type*} [Field E] (D r nPts : ℕ) (α : E) (pts0 : List E)
    (M evalMat : List (List E)) {i : ℕ} (hi : i < D) :
    (evalMatUpdate D r nPts α pts0 M evalMat).getD i [] =
      (List.range nPts).map fun idx => (if i < r then (pts0.getD idx 0 - α)⁻¹ else 1) *
        ((List.range D).map fun l => matGet M i l * matGet evalMat l idx).sum := by
  simp [evalMatUpdate, List.getD_eq_getElem?_getD, hi]

/-- Update the uniformly shifted Laurent-series matrix `serMat` (`D × N`) under the Round-2 basis
change using precomputed `invLin ≡ (x_0 - α)⁻¹ mod t ^ N`. -/
@[expose]
public def serMatUpdate {E : Type*} [Semiring E] (D N r : ℕ) (invLin : List E)
    (M serMat : List (List E)) : List (List E) :=
  (List.range D).map fun i =>
    let row := polySum N ((List.range D).map fun l =>
      polyScale N (matGet M i l) (serMat.getD l []))
    if i < r then polyMulTrunc N invLin row else row

/-- Length specification for `serMatUpdate`. -/
@[simp]
public theorem length_serMatUpdate {E : Type*} [Semiring E] (D N r : ℕ) (invLin : List E)
    (M serMat : List (List E)) : (serMatUpdate D N r invLin M serMat).length = D := by
  simp [serMatUpdate]

/-- Dimension specification for `serMatUpdate`. -/
public theorem matDims_serMatUpdate {E : Type*} [Semiring E] (D N r : ℕ) (invLin : List E)
    (M serMat : List (List E)) : MatDims D N (serMatUpdate D N r invLin M serMat) :=
  ⟨length_serMatUpdate D N r invLin M serMat, fun _ hrow => by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hrow
    split_ifs <;> [exact length_polyMulTrunc N _ _; exact length_polySum N _]⟩

/-- Row-access specification for `serMatUpdate`. -/
public theorem getD_serMatUpdate {E : Type*} [Semiring E] (D N r : ℕ) (invLin : List E)
    (M serMat : List (List E)) {i : ℕ} (hi : i < D) :
    (serMatUpdate D N r invLin M serMat).getD i [] =
      let row := polySum N ((List.range D).map fun l =>
        polyScale N (matGet M i l) (serMat.getD l []))
      if i < r then polyMulTrunc N invLin row else row := by
  simp [serMatUpdate, List.getD_eq_getElem?_getD, hi]

/-- State tuple `(T, (evalMat, serMat))` threaded through the constructive Round-2 loop. -/
public abbrev RoundTwoState (E : Type*) : Type _ :=
  List (List (List (List E))) × (List (List E) × List (List E))

/-- One constructive Pohst–Zassenhaus Round-2 step at `α : E`. Requires `1 ≤ qE` (inherited
from `multiplierBasis`). -/
@[expose]
public def gsRoundTwoStep {E : Type*} [Field E] [DecidableEq E] (D L N qE nPts : ℕ)
    (pts0 : List E) (α : E) (invLin : List E) (st : RoundTwoState E) : RoundTwoState E :=
  let U := multiplierBasis D qE α st.1
  if U.isEmpty then st
  else
    let ext := extendToBasis D U
    let r := ext.1
    let M := ext.2
    let Minv := invertMatrix D M
    let tildeT := tensorChangeBasis D L M Minv st.1
    let T' := tensorScaleAt D L r α tildeT
    let eval' := evalMatUpdate D r nPts α pts0 M st.2.1
    let ser' := serMatUpdate D N r invLin M st.2.2
    (T', (eval', ser'))

/-- Simplification of `gsRoundTwoStep` when `multiplierBasis` is empty. -/
public theorem gsRoundTwoStep_of_isEmpty {E : Type*} [Field E] [DecidableEq E] {D L N qE nPts : ℕ}
    {pts0 : List E} {α : E} {invLin : List E} {st : RoundTwoState E}
    (h : (multiplierBasis D qE α st.1).isEmpty = true) :
    gsRoundTwoStep D L N qE nPts pts0 α invLin st = st := by
  simp [gsRoundTwoStep, h]

/-- Expansion of `gsRoundTwoStep` when `multiplierBasis` is nonempty. -/
public theorem gsRoundTwoStep_of_not_isEmpty {E : Type*} [Field E] [DecidableEq E]
    {D L N qE nPts : ℕ} {pts0 : List E} {α : E} {invLin : List E} {st : RoundTwoState E}
    (h : (multiplierBasis D qE α st.1).isEmpty = false) :
    gsRoundTwoStep D L N qE nPts pts0 α invLin st =
      let ext := extendToBasis D (multiplierBasis D qE α st.1)
      let Minv := invertMatrix D ext.2
      (tensorScaleAt D L ext.1 α (tensorChangeBasis D L ext.2 Minv st.1),
        (evalMatUpdate D ext.1 nPts α pts0 ext.2 st.2.1,
          serMatUpdate D N ext.1 invLin ext.2 st.2.2)) := by
  simp [gsRoundTwoStep, h]

/-- Iterate `gsRoundTwoStep` `Rmax` times at a single ramified fiber `α : E`. Requires `1 ≤ qE`
(inherited from `gsRoundTwoStep`). -/
@[expose]
public def gsRoundTwoAtPlace {E : Type*} [Field E] [DecidableEq E] (D L N qE nPts Rmax : ℕ)
    (pts0 : List E) (α : E) (invLin : List E) (st : RoundTwoState E) : RoundTwoState E :=
  (gsRoundTwoStep D L N qE nPts pts0 α invLin)^[Rmax] st

/-- Unfolding lemma for `gsRoundTwoAtPlace`. -/
public theorem gsRoundTwoAtPlace_eq_iterate {E : Type*} [Field E] [DecidableEq E]
    (D L N qE nPts Rmax : ℕ) (pts0 : List E) (α : E) (invLin : List E) (st : RoundTwoState E) :
    gsRoundTwoAtPlace D L N qE nPts Rmax pts0 α invLin st =
      (gsRoundTwoStep D L N qE nPts pts0 α invLin)^[Rmax] st := rfl

/-- Explicit duplicate-free list of all `α ∈ E` satisfying `α ^ Q + α = 0`. -/
public noncomputable def gsZeroLocusList (E : Type*) [Field E] [Fintype E] [DecidableEq E]
    (Q : ℕ) : List E :=
  (Finset.univ.filter fun a : E => a ^ Q + a = 0).toList

/-- `gsZeroLocusList` has no duplicate entries. -/
public theorem nodup_gsZeroLocusList (E : Type*) [Field E] [Fintype E] [DecidableEq E] (Q : ℕ) :
    (gsZeroLocusList E Q).Nodup := by
  exact Finset.nodup_toList _

/-- Membership characterization for `gsZeroLocusList`. -/
public theorem mem_gsZeroLocusList_iff {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    {Q : ℕ} {α : E} : α ∈ gsZeroLocusList E Q ↔ α ^ Q + α = 0 := by
  simp [gsZeroLocusList]

/-- Full constructive Pohst–Zassenhaus Round-2 loop across all `α ∈ vs`, computing a maximal
`E[X]`-order basis together with its multiplication tensor, splitting-point evaluations, and
uniformly shifted Laurent series at `P_∞`. Requires `1 ≤ qE` (inherited from
`gsRoundTwoAtPlace`). -/
@[expose]
public def gsRoundTwoLoop {E : Type*} [Field E] [DecidableEq E] (D L N qE nPts Rmax : ℕ)
    (pts0 s0 : List E) (vs : List E) (st0 : RoundTwoState E) : RoundTwoState E :=
  vs.foldl (fun st α => gsRoundTwoAtPlace D L N qE nPts Rmax pts0 α (gsInvLinSer N D s0 α) st) st0

/-- Unfolding lemma for `gsRoundTwoLoop`. -/
public theorem gsRoundTwoLoop_eq_foldl {E : Type*} [Field E] [DecidableEq E]
    (D L N qE nPts Rmax : ℕ) (pts0 s0 : List E) (vs : List E) (st0 : RoundTwoState E) :
    gsRoundTwoLoop D L N qE nPts Rmax pts0 s0 vs st0 =
      vs.foldl (fun st α => gsRoundTwoAtPlace D L N qE nPts Rmax pts0 α (gsInvLinSer N D s0 α) st)
        st0 := rfl

/-- Exactness of `gsInvLinSer`: `(x_0 - α)⁻¹ ∈ O_{P_∞}` and its Laurent coefficients `k < N` equal
`(gsInvLinSer N D s0 α).getD k 0`. -/
public theorem gsInvLinSer_spec {E K : Type*} [Field E] [Fintype E] [Field K] [Algebra E K]
    {Q m N : ℕ} (hQ : 1 < Q) (hcard : Fintype.card E = Q ^ 2)
    {x : Fin (m + 1) → K} (h : IsGSTower E Q m x) (α : E) {s0 : List E} :
    let Pinf := h.inftyPlace hQ hcard
    let hdeg : Pinf.degree = 1 := h.degree_inftyPlace hQ hcard
    let t_unif : K := (x (Fin.last m))⁻¹
    let ht : Pinf.ord t_unif = 1 := by
      rw [Pinf.ord_inv]
      have h1 : Pinf.ord (x (Fin.last m)) = -1 := by
        simpa [Pinf, Fin.val_last] using h.ord_inftyPlace hQ hcard (Fin.last m)
      rw [h1]; norm_num
    let D := Q ^ m
    (∀ k < N, s0.getD k 0 = Pinf.laurentCoeff hdeg ht (k : ℤ) (t_unif ^ D * x 0)) →
    Pinf.laurentCoeff hdeg ht 0 (t_unif ^ D * x 0) = 1 →
    (x 0 - algebraMap E K α) ≠ 0 ∧
    (x 0 - algebraMap E K α)⁻¹ ∈ Pinf.integers ∧
    Pinf.ord ((x 0 - algebraMap E K α)⁻¹) = (D : ℤ) ∧
    ∀ k < N, (gsInvLinSer N D s0 α).getD k 0 =
      Pinf.laurentCoeff hdeg ht (k : ℤ) ((x 0 - algebraMap E K α)⁻¹) := by
  intro Pinf hdeg t_unif ht D hs0 hs0_const
  have hD_pos : 0 < D := pow_pos (by omega) m
  have hord_x0 : Pinf.ord (x 0) = -(D : ℤ) := by
    simpa [Pinf, D] using h.ord_inftyPlace hQ hcard 0
  have hne_sub : x 0 - algebraMap E K α ≠ 0 := by
    intro h0
    have hxeq : x 0 = algebraMap E K α := sub_eq_zero.mp h0
    have h1 := h.transcendental_zero
    exact h1 ⟨X - C α, X_sub_C_ne_zero α, by simp [hxeq]⟩
  have hord_sub : Pinf.ord (x 0 - algebraMap E K α) = -(D : ℤ) := by
    by_cases hα : α = 0
    · simp [hα, hord_x0]
    · have hord_α : Pinf.ord (algebraMap E K α) = 0 := TauCeti.Place.ord_algebraMap Pinf α
      have hlt : Pinf.ord (x 0) < Pinf.ord (algebraMap E K α) := by omega
      have hval : Pinf.valuation (algebraMap E K α) < Pinf.valuation (x 0) := by
        have hαK : algebraMap E K α ≠ 0 :=
          (map_ne_zero_iff _ (algebraMap E K).injective).mpr hα
        rw [TauCeti.Place.valuation_eq_exp_neg_ord _ hαK,
          TauCeti.Place.valuation_eq_exp_neg_ord _ (h.coord_ne_zero hQ 0), WithZero.exp_lt_exp]
        omega
      have hv_sub : Pinf.valuation (x 0 - algebraMap E K α) = Pinf.valuation (x 0) := by
        rw [sub_eq_add_neg, add_comm]
        refine Pinf.valuation.map_add_eq_of_lt_right ?_
        simpa using hval
      rw [TauCeti.Place.valuation_eq_exp_neg_ord _ hne_sub,
        TauCeti.Place.valuation_eq_exp_neg_ord _ (h.coord_ne_zero hQ 0),
        WithZero.exp_inj] at hv_sub
      omega
  have hord_inv : Pinf.ord ((x 0 - algebraMap E K α)⁻¹) = (D : ℤ) := by
    rw [Pinf.ord_inv, hord_sub, neg_neg]
  have hinv_int : (x 0 - algebraMap E K α)⁻¹ ∈ Pinf.integers :=
    Pinf.mem_integers_iff_ord_nonneg.mpr (by omega)
  refine ⟨hne_sub, hinv_int, hord_inv, fun k hk => ?_⟩
  let u : K := t_unif ^ D * (x 0 - algebraMap E K α)
  have hu_eq : u = t_unif ^ D * x 0 - algebraMap E K α * t_unif ^ D := by ring
  have ht_ne : t_unif ≠ 0 := inv_ne_zero (h.coord_ne_zero hQ (Fin.last m))
  have ht_int : t_unif ∈ Pinf.integers := Pinf.mem_integers_iff_ord_nonneg.mpr (by omega)
  have hord_u : Pinf.ord u = 0 := by
    rw [Pinf.ord_mul (pow_ne_zero D ht_ne) hne_sub, Pinf.ord_pow, ht, hord_sub]; ring
  have hu_int : u ∈ Pinf.integers := Pinf.mem_integers_iff_ord_nonneg.mpr (by omega)
  have hu_ne : u ≠ 0 := mul_ne_zero (pow_ne_zero D ht_ne) hne_sub
  have hu_inv_int : u⁻¹ ∈ Pinf.integers :=
    Pinf.mem_integers_iff_ord_nonneg.mpr (by rw [Pinf.ord_inv, hord_u]; norm_num)
  have hu_raw : ∀ j < N,
      (polySub N s0 (polyScale N α (polyMonomial E N D))).getD j 0 =
        Pinf.laurentCoeff hdeg ht (j : ℤ) u := by
    intro j hj
    rw [getD_polySub, ite_eq_left hj, getD_polyScale, ite_eq_left hj, hs0 j hj, hu_eq, map_sub]
    congr 1
    rw [← Algebra.smul_def, map_smul, smul_eq_mul, TauCeti.Place.laurentCoeff_apply,
      show t_unif ^ D = t_unif ^ (D : ℤ) from (zpow_natCast _ _).symm,
      TauCeti.Place.laurentSeriesExpansion_zpow_uniformizer, HahnSeries.coeff_single,
      getD_polyMonomial, ite_eq_left hj]
    simp
  have hu0 : Pinf.laurentCoeff hdeg ht 0 u = 1 := by
    rw [hu_eq, map_sub, hs0_const]
    by_cases hα : α = 0
    · simp [hα]
    · have h0' : Pinf.laurentCoeff hdeg ht 0 (algebraMap E K α * t_unif ^ D) = 0 := by
        refine Pinf.laurentCoeff_eq_zero_of_lt_ord hdeg ht ?_
        rw [Pinf.ord_mul ((map_ne_zero_iff _ (algebraMap E K).injective).mpr hα)
          (pow_ne_zero D ht_ne), TauCeti.Place.ord_algebraMap Pinf α, Pinf.ord_pow, ht]
        omega
      rw [h0', sub_zero]
  let raw := polySub N s0 (polyScale N α (polyMonomial E N D))
  let gL := (List.range N).map fun j => if j = 0 then (0 : E) else raw.getD j 0
  have hgL_agree : ∀ j < N, gL.getD j 0 = Pinf.laurentCoeff hdeg ht (j : ℤ) (u - 1) := by
    intro j hj
    simp only [gL, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj,
      Option.map_some, Option.getD_some]
    rw [map_sub, show (1 : K) = algebraMap E K 1 from (map_one _).symm,
      Pinf.laurentCoeff_algebraMap hdeg ht (j : ℤ) 1]
    by_cases hj0 : j = 0
    · subst hj0; simp [hu0]
    · simp only [hj0, ↓reduceIte, Int.natCast_eq_zero, sub_zero]
      exact hu_raw j hj
  have hinv_u : ∀ j < N, (psInvOnePlus N gL).getD j 0 =
      Pinf.laurentCoeff hdeg ht (j : ℤ) u⁻¹ := by
    intro j hj
    by_cases hu1 : u - 1 = 0
    · have hu_eq1 : u = 1 := sub_eq_zero.mp hu1
      have hg0 : gL.getD 0 0 = 0 := by
        rw [hgL_agree 0 (by omega), hu1, map_zero]
      have hg_all : ∀ r < N, gL.getD r 0 = 0 := fun r hr => by
        rw [hgL_agree r hr, hu1, map_zero]
      have hspec := psInvOnePlus_spec N hg0 j hj
      have hpoly1 : listToPoly (polyAdd N (psOne N) gL) = 1 := by
        ext d
        rw [coeff_listToPoly, getD_polyAdd, Polynomial.coeff_one]
        by_cases hd : d < N
        · rw [ite_eq_left hd, getD_psOne, hg_all d hd, add_zero]
          by_cases hd0 : d = 0
          · subst hd0; simp [show 0 < N by omega]
          · simp [hd0]
        · rw [ite_eq_right hd]
          have : d ≠ 0 := by omega
          simp [this]
      rw [getD_polyMulTrunc, ite_eq_left hj, hpoly1, one_mul, coeff_listToPoly] at hspec
      rw [hspec, hu_eq1, inv_one, show (1 : K) = algebraMap E K 1 from (map_one _).symm,
        Pinf.laurentCoeff_algebraMap hdeg ht (j : ℤ) 1]
      simp
    · have hg_ord : 1 ≤ Pinf.ord (u - 1) := by
        have hfilt : u - 1 ∈ Pinf.filtration 1 := by
          rw [Pinf.mem_filtration_iff_forall_laurentCoeff_eq_zero hdeg ht]
          intro n hn
          rcases lt_or_eq_of_le (Int.le_of_lt_add_one (show n < (0 : ℤ) + 1 by omega)) with
            hneg | rfl
          · exact Pinf.laurentCoeff_eq_zero_of_lt_ord hdeg ht
              (lt_of_lt_of_le hneg
                (Pinf.mem_integers_iff_ord_nonneg.mp (sub_mem hu_int (one_mem _))))
          · rw [map_sub, hu0, show (1 : K) = algebraMap E K 1 from (map_one _).symm,
              Pinf.laurentCoeff_algebraMap hdeg ht 0 1]
            simp
        exact (Pinf.mem_filtration_iff_le_ord hu1).mp hfilt
      have h1g : (1 : K) + (u - 1) = u := by ring
      have hinv_eq := list_agree_invOnePlus Pinf hdeg ht hg_ord hgL_agree j hj
      rwa [h1g] at hinv_eq
  -- Finally shift right by `D`, matching `(x 0 - α)⁻¹ = t_unif ^ D * u⁻¹`!
  have hfac : (x 0 - algebraMap E K α)⁻¹ = t_unif ^ D * u⁻¹ := by
    dsimp only [u]
    field_simp [pow_ne_zero D ht_ne, hne_sub]
  rw [gsInvLinSer, getD_psShiftRight, ite_eq_left hk, hfac, TauCeti.Place.laurentCoeff_apply,
    map_mul, show t_unif ^ D = t_unif ^ (D : ℤ) from (zpow_natCast _ _).symm,
    TauCeti.Place.laurentSeriesExpansion_zpow_uniformizer, HahnSeries.coeff_single_mul, one_mul]
  by_cases hD : D ≤ k
  · rw [ite_eq_left hD, hinv_u (k - D) (by omega), TauCeti.Place.laurentCoeff_apply]
    congr 1; exact Int.ofNat_sub hD
  · rw [ite_eq_right hD, ← TauCeti.Place.laurentCoeff_apply]
    have hlt_ord : (k : ℤ) - (D : ℤ) < Pinf.ord u⁻¹ := by
      have hnn := Pinf.mem_integers_iff_ord_nonneg.mp hu_inv_int
      omega
    exact (Pinf.laurentCoeff_eq_zero_of_lt_ord hdeg ht hlt_ord).symm

end RoundTwoLoop

end PaperLib.Computability.Complexity.MaxLin
