module

public import PaperLib.Computability.Complexity.PromiseCSP.Minors

import PaperLib.Computability.Complexity.NotAllEqualSAT.PolyTime
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import PaperLib.Computability.Complexity.PromiseCSP.ComponentQuotient
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

/-!
# Polymorphism-Inclusion Reductions Between Promise CSPs

Formalizes the Brakensiek–Guruswami universal-algebraic polymorphism-inclusion reduction
(Brakensiek and Guruswami, *SIAM Journal on Computing* 50(6):1663–1700, 2021, Theorem 3.1) strictly
under standard Lean axioms:

- **Unconditional polymorphism inclusion** (`Computability.polyTimePromiseReducible_of_pol_subset`):
  for finite single-relation templates `𝒜 : RelStruct (Fin k) r`, `ℬ : RelStruct (Fin l) r` and
  `𝒜' : RelStruct (Fin k) r'`, `ℬ' : RelStruct (Fin l) r'` with `1 ≤ r'`, if every `n`-ary
  polymorphism (`n : ℕ`, including `n = 0`) of `(𝒜, ℬ)` is also a polymorphism of `(𝒜', ℬ')`,
  then $\mathrm{PCSP}(\mathcal{A}', \mathcal{B}') \le_p \mathrm{PCSP}(\mathcal{A}, \mathcal{B})$
  via polynomial-time connected-component quotienting of the indicator gadget structure.
- **Positive-arity polymorphism inclusion**
  (`Computability.polyTimePromiseReducible_of_pos_pol_subset`): when `𝒜'.rel` is nonempty,
  inclusion restricted to positive arities `1 ≤ n` suffices, together with downward transfer of
  `PromiseInP` and upward transfer of `IsPromiseNPHard`.
- **Sharpness of nonemptiness for positive-arity inclusion**
  (`Computability.exists_not_reducible_of_pos_pol_subset_empty_rel`): exhibits concrete unary
  templates with `𝒜'.rel = ∅` satisfying positive-arity polymorphism inclusion (`∀ n ≥ 1`) for
  which no reduction (even uncomputable) maps `pcspNo ℬ'` into `pcspNo ℬ`.

## Main declarations

- **Polymorphism-inclusion reductions**: `Computability.polyTimePromiseReducible_of_pol_subset`,
  `Computability.polyTimePromiseReducible_of_pos_pol_subset`.
- **Complexity-class transfer corollaries**: `Computability.promiseInP_of_pol_subset`,
  `Computability.promiseInP_of_pos_pol_subset`, `Computability.isPromiseNPHard_of_pol_subset`,
  `Computability.isPromiseNPHard_of_pos_pol_subset`.
- **Hypothesis sharpness**: `Computability.exists_not_reducible_of_pos_pol_subset_empty_rel`.
-/

public section

namespace Computability

/-! ### Section 1: Indicator-Gadget Quotient Construction and Polynomial-Time Computability -/

private lemma mul_add_lt_mul {a b c d : ℕ} (ha : a < b) (hc : c < d) : a * d + c < b * d := by
  have h1 : (a + 1) * d ≤ b * d := Nat.mul_le_mul_right d ha
  rw [Nat.succ_mul] at h1
  omega

private lemma computableInPolyTime_constTupleList {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {r : ℕ} (ts : List (Fin r → α → ℕ))
    (hcoord : ∀ t ∈ ts, ∀ i : Fin r, ComputableInPolyTime ea unaryUnit (t i)) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ ts.flatMap fun t ↦ (List.finRange r).flatMap fun i ↦ encodeUnaryNat (t i x)) := by
  induction ts with
  | nil => exact computableInPolyTime_const ea (id : List Bool → List Bool) []
  | cons t ts ih =>
    have hrow : ComputableInPolyTime ea (id : List Bool → List Bool)
        (fun x ↦ (List.finRange r).flatMap fun i ↦ encodeUnaryNat (t i x)) := by
      have hrec : ∀ is : List (Fin r), ComputableInPolyTime ea (id : List Bool → List Bool)
          (fun x ↦ is.flatMap fun i ↦ encodeUnaryNat (t i x)) := by
        intro is
        induction is with
        | nil => exact computableInPolyTime_const ea (id : List Bool → List Bool) []
        | cons i is' ih' =>
          have hhead := (hcoord t (List.mem_cons.mpr (Or.inl rfl)) i).comp
            computableInPolyTime_encodeUnaryNat
          exact (hhead.prodMk ih').comp computableInPolyTime_list_append
      exact hrec (List.finRange r)
    exact (hrow.prodMk (ih fun t' ht' i ↦ hcoord t' (List.mem_cons.mpr (Or.inr ht')) i)).comp
      computableInPolyTime_list_append

private def polAdjFn {r' : ℕ} (N₀ N₁ : ℕ) (idCode : Fin N₀) (edgeCode : Fin r' → Fin N₁)
    (X : FinRelInstance r') (u v : ℕ) : Bool :=
  let V := X.numVerts
  let E := X.tuples.length
  (List.range E).any fun m ↦
    (List.finRange r').any fun idx ↦
      let leftV := (X.tuples[m]?.map fun e ↦ (e idx).1).getD V * N₀ + idCode.1
      let rightV := V * N₀ + m * N₁ + (edgeCode idx).1
      decide (u = leftV ∧ v = rightV)

private def polRepNat {r' : ℕ} (N₀ N₁ : ℕ) (idCode : Fin N₀) (edgeCode : Fin r' → Fin N₁)
    (X : FinRelInstance r') (u : ℕ) : ℕ :=
  let N := X.numVerts * N₀ + X.tuples.length * N₁
  compMinRep (polAdjFn N₀ N₁ idCode edgeCode X) N u

private lemma polRepNat_lt {r' : ℕ} (N₀ N₁ : ℕ) (idCode : Fin N₀) (edgeCode : Fin r' → Fin N₁)
    (X : FinRelInstance r') {u : ℕ} (hu : u < X.numVerts * N₀ + X.tuples.length * N₁) :
    polRepNat N₀ N₁ idCode edgeCode X u < X.numVerts * N₀ + X.tuples.length * N₁ :=
  compMinRep_lt (polAdjFn N₀ N₁ idCode edgeCode X) _ hu

private def polRedFn {r r' : ℕ} (N₀ N₁ : ℕ) (idCode : Fin N₀) (edgeCode : Fin r' → Fin N₁)
    (baseVertTuples : List (Fin r → Fin N₀)) (edgeBlockTuples : List (Fin r → Fin N₁))
    (X : FinRelInstance r') : FinRelInstance r :=
  let N := X.numVerts * N₀ + X.tuples.length * N₁
  let vertTuples : List (Fin r → Fin N) :=
    (List.range X.numVerts).flatMap fun v ↦
      if _ : 0 < X.numVerts then
        baseVertTuples.map fun t i ↦
          let raw := min v (X.numVerts - 1) * N₀ + (t i).1
          ⟨polRepNat N₀ N₁ idCode edgeCode X raw,
            polRepNat_lt N₀ N₁ idCode edgeCode X (by
              have hv : min v (X.numVerts - 1) < X.numVerts := by omega
              have h1 := mul_add_lt_mul hv (t i).2
              omega)⟩
      else []
  let edgeTuples : List (Fin r → Fin N) :=
    (List.range X.tuples.length).flatMap fun m ↦
      if _ : 0 < X.tuples.length then
        match X.tuples[m]? with
        | none => []
        | some _ =>
          edgeBlockTuples.map fun t i ↦
            let raw := X.numVerts * N₀ + min m (X.tuples.length - 1) * N₁ + (t i).1
            ⟨polRepNat N₀ N₁ idCode edgeCode X raw,
              polRepNat_lt N₀ N₁ idCode edgeCode X (by
                have hm : min m (X.tuples.length - 1) < X.tuples.length := by omega
                have h1 := mul_add_lt_mul hm (t i).2
                omega)⟩
      else []
  { numVerts := N, tuples := vertTuples ++ edgeTuples }

private lemma computableInPolyTime_polRedFn {r r' : ℕ} (hr' : 1 ≤ r')
    (N₀ N₁ : ℕ) (idCode : Fin N₀) (edgeCode : Fin r' → Fin N₁)
    (baseVertTuples : List (Fin r → Fin N₀)) (edgeBlockTuples : List (Fin r → Fin N₁)) :
    ComputableInPolyTime (encodeFinRelInstance r') (encodeFinRelInstance r)
      (polRedFn N₀ N₁ idCode edgeCode baseVertTuples edgeBlockTuples) := by
  let adjFn := polAdjFn N₀ N₁ idCode edgeCode
  let repNat := polRepNat N₀ N₁ idCode edgeCode
  have hV_poly := computableInPolyTime_numVerts r'
  have hE_poly := computableInPolyTime_numTuples hr'
  have hN_poly : ComputableInPolyTime (encodeFinRelInstance r') unaryUnit
      (fun X ↦ X.numVerts * N₀ + X.tuples.length * N₁) :=
    (((hV_poly.prodMk (computableInPolyTime_const _ unaryUnit N₀)).comp
        computableInPolyTime_mul_unary).prodMk
      ((hE_poly.prodMk (computableInPolyTime_const _ unaryUnit N₁)).comp
        computableInPolyTime_mul_unary)).comp computableInPolyTime_add_unary
  have hadj_poly : ComputableInPolyTime
      (encodeProdList (encodeProdList (encodeFinRelInstance r') unaryUnit) unaryUnit)
      encodeBool (fun q ↦ adjFn q.1.1 q.1.2 q.2) := by
    have hq1 := computableInPolyTime_fst
      (encodeProdList (encodeFinRelInstance r') unaryUnit) unaryUnit
    have hX := hq1.comp (computableInPolyTime_fst (encodeFinRelInstance r') unaryUnit)
    have hu := hq1.comp (computableInPolyTime_snd (encodeFinRelInstance r') unaryUnit)
    have hv := computableInPolyTime_snd
      (encodeProdList (encodeFinRelInstance r') unaryUnit) unaryUnit
    have hE_q := hX.comp hE_poly
    have hinner : ∀ idx : Fin r', ComputableInPolyTime
        (encodeProdList
          (encodeProdList (encodeProdList (encodeFinRelInstance r') unaryUnit) unaryUnit)
          unaryUnit)
        encodeBool
        (fun w ↦
          let q := w.1
          let m := w.2
          let leftV := (q.1.1.tuples[m]?.map fun e ↦ (e idx).1).getD q.1.1.numVerts * N₀ + idCode.1
          let rightV := q.1.1.numVerts * N₀ + m * N₁ + (edgeCode idx).1
          decide (q.1.2 = leftV ∧ q.2 = rightV)) := by
      intro idx
      have wq := computableInPolyTime_fst
        (encodeProdList (encodeProdList (encodeFinRelInstance r') unaryUnit) unaryUnit) unaryUnit
      have wm := computableInPolyTime_snd
        (encodeProdList (encodeProdList (encodeFinRelInstance r') unaryUnit) unaryUnit) unaryUnit
      have wX := wq.comp hX
      have wu := wq.comp hu
      have wv := wq.comp hv
      have wV := wX.comp hV_poly
      have wE := wX.comp hE_poly
      have hcoord_idx := (wX.prodMk wm).comp (computableInPolyTime_tupleCoord idx)
      have hgetV := ComputableInPolyTime.ite
        ((wm.prodMk wE).comp computableInPolyTime_lt_unary) hcoord_idx wV
      have hleftV := (((hgetV.prodMk (computableInPolyTime_const _ unaryUnit N₀)).comp
          computableInPolyTime_mul_unary).prodMk
        (computableInPolyTime_const _ unaryUnit idCode.1)).comp computableInPolyTime_add_unary
      have hvN0 := (wV.prodMk (computableInPolyTime_const _ unaryUnit N₀)).comp
        computableInPolyTime_mul_unary
      have hmN1 := (wm.prodMk (computableInPolyTime_const _ unaryUnit N₁)).comp
        computableInPolyTime_mul_unary
      have hrightV := (((hvN0.prodMk hmN1).comp computableInPolyTime_add_unary).prodMk
        (computableInPolyTime_const _ unaryUnit (edgeCode idx).1)).comp
        computableInPolyTime_add_unary
      have heq1 := (wu.prodMk hleftV).comp computableInPolyTime_eq_unary
      have heq2 := (wv.prodMk hrightV).comp computableInPolyTime_eq_unary
      exact (ComputableInPolyTime.ite heq1 heq2
        (computableInPolyTime_const _ encodeBool false)).of_eq fun w ↦ by
        dsimp only [Function.comp_apply]
        by_cases hm_lt : w.2 < w.1.1.1.tuples.length
        · have hsome : w.1.1.1.tuples[w.2]? = some w.1.1.1.tuples[w.2] :=
            List.getElem?_eq_getElem hm_lt
          simp only [hsome, Option.map_some, Option.getD_some, hm_lt, decide_true,
            decide_eq_true_eq]
          by_cases h1 : w.1.1.2 = (w.1.1.1.tuples[w.2] idx).1 * N₀ + idCode.1 <;> simp [h1]
        · have hnone : w.1.1.1.tuples[w.2]? = none := List.getElem?_eq_none (by omega)
          simp only [hnone, Option.map_none, Option.getD_none, hm_lt, decide_false,
            decide_eq_true_eq]
          by_cases h1 : w.1.1.2 = w.1.1.1.numVerts * N₀ + idCode.1 <;> simp [h1]
    have hall_idx : ∀ is : List (Fin r'), ComputableInPolyTime
        (encodeProdList
          (encodeProdList (encodeProdList (encodeFinRelInstance r') unaryUnit) unaryUnit)
          unaryUnit)
        encodeBool
        (fun w ↦ is.any fun idx ↦
          let q := w.1
          let m := w.2
          let leftV := (q.1.1.tuples[m]?.map fun e ↦ (e idx).1).getD q.1.1.numVerts * N₀ + idCode.1
          let rightV := q.1.1.numVerts * N₀ + m * N₁ + (edgeCode idx).1
          decide (q.1.2 = leftV ∧ q.2 = rightV)) := by
      intro is
      induction is with
      | nil => exact computableInPolyTime_const _ encodeBool false
      | cons idx is' ih' =>
        exact (ComputableInPolyTime.ite (hinner idx)
          (computableInPolyTime_const _ encodeBool true) ih').of_eq fun _ ↦ by simp
    exact (ComputableInPolyTime.exists_lt hE_q (hall_idx (List.finRange r'))).of_eq fun _ ↦ by
      simp [adjFn, polAdjFn]
  have hrep_poly : ComputableInPolyTime (encodeProdList (encodeFinRelInstance r') unaryUnit)
      unaryUnit (fun p ↦ repNat p.1 p.2) :=
    computableInPolyTime_compMinRep hN_poly hadj_poly
  let vertTemplates : List (Fin r → (FinRelInstance r' × ℕ) → ℕ) :=
    baseVertTuples.map fun t i p ↦ repNat p.1 (p.2 * N₀ + (t i).1)
  have hv_chunk := computableInPolyTime_constTupleList vertTemplates fun tm htm i ↦ by
    rcases List.mem_map.mp htm with ⟨t, _, rfl⟩
    have hp1 := computableInPolyTime_fst (encodeFinRelInstance r') unaryUnit
    have hp2 := computableInPolyTime_snd (encodeFinRelInstance r') unaryUnit
    have hraw := (((hp2.prodMk (computableInPolyTime_const _ unaryUnit N₀)).comp
        computableInPolyTime_mul_unary).prodMk
      (computableInPolyTime_const _ unaryUnit (t i).1)).comp computableInPolyTime_add_unary
    exact (hp1.prodMk hraw).comp hrep_poly
  have hv_part := ComputableInPolyTime.build_flatMap_bool hV_poly hv_chunk
  let edgeTemplates : List (Fin r → (FinRelInstance r' × ℕ) → ℕ) :=
    edgeBlockTuples.map fun t i p ↦ repNat p.1 (p.1.numVerts * N₀ + p.2 * N₁ + (t i).1)
  have he_chunk := computableInPolyTime_constTupleList edgeTemplates fun tm htm i ↦ by
    rcases List.mem_map.mp htm with ⟨t, _, rfl⟩
    have hp1 := computableInPolyTime_fst (encodeFinRelInstance r') unaryUnit
    have hp2 := computableInPolyTime_snd (encodeFinRelInstance r') unaryUnit
    have hvN₀ := ((hp1.comp hV_poly).prodMk (computableInPolyTime_const _ unaryUnit N₀)).comp
      computableInPolyTime_mul_unary
    have hmN₁ := (hp2.prodMk (computableInPolyTime_const _ unaryUnit N₁)).comp
      computableInPolyTime_mul_unary
    have hraw := (((hvN₀.prodMk hmN₁).comp computableInPolyTime_add_unary).prodMk
      (computableInPolyTime_const _ unaryUnit (t i).1)).comp computableInPolyTime_add_unary
    exact (hp1.prodMk hraw).comp hrep_poly
  have he_part := ComputableInPolyTime.build_flatMap_bool hE_poly he_chunk
  have hhead := hN_poly.comp computableInPolyTime_encodeUnaryNat
  refine ComputableInPolyTime.of_encode_eq
    ((hhead.prodMk (hv_part.prodMk he_part |>.comp computableInPolyTime_list_append)).comp
      computableInPolyTime_list_append) fun X ↦ ?_
  dsimp only [Function.comp_apply]
  rw [encodeFinRelInstance_def]
  dsimp only [polRedFn]
  refine congrArg₂ (· ++ ·) rfl ?_
  rw [List.flatMap_append]
  let N := X.numVerts * N₀ + X.tuples.length * N₁
  have hflat_assoc : ∀ (xs : List ℕ) (f : ℕ → List (Fin r → Fin N))
      (g : (Fin r → Fin N) → List Bool),
      (xs.flatMap f).flatMap g = xs.flatMap fun x ↦ (f x).flatMap g := by
    intro xs f g
    induction xs with
    | nil => rfl
    | cons x xs ih => rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_append, ih]
  refine congrArg₂ (· ++ ·) ?_ ?_
  · rw [hflat_assoc]
    refine List.flatMap_congr fun v hv ↦ ?_
    have hv_lt : v < X.numVerts := List.mem_range.mp hv
    have hV_pos : 0 < X.numVerts := by omega
    have hmin : min v (X.numVerts - 1) = v := Nat.min_eq_left (by omega)
    simp [vertTemplates, repNat, hV_pos, hmin, List.flatMap_map]
  · rw [hflat_assoc]
    refine List.flatMap_congr fun m hm ↦ ?_
    have hm_lt : m < X.tuples.length := List.mem_range.mp hm
    have hE_pos : 0 < X.tuples.length := by omega
    have hmin : min m (X.tuples.length - 1) = m := Nat.min_eq_left (by omega)
    cases hget : X.tuples[m]? with
    | none => exact ((List.getElem?_eq_none_iff.mp hget).not_gt hm_lt).elim
    | some _ =>
      simp only [edgeTemplates, repNat, List.flatMap_map, hE_pos, ↓reduceDIte, hmin]

/-! ### Section 2: Core Polymorphism-Inclusion Reductions and Complexity Transfer -/

private theorem polyTimePromiseReducible_of_card_pol_subset {k l r r' : ℕ}
    (hk : 1 ≤ k) (hr' : 1 ≤ r')
    {𝒜 : RelStruct (Fin k) r} {ℬ : RelStruct (Fin l) r}
    {𝒜' : RelStruct (Fin k) r'} {ℬ' : RelStruct (Fin l) r'}
    (hpol_cond : ∀ ⦃n : ℕ⦄, (𝒜'.rel.Nonempty → 1 ≤ n) →
      ∀ f : (Fin n → Fin k) → Fin l, IsPolymorphism 𝒜 ℬ f → IsPolymorphism 𝒜' ℬ' f) :
    PolyTimePromiseReducible (encodeFinRelInstance r') (encodeFinRelInstance r)
      (pcspYes 𝒜') (pcspNo ℬ') (pcspYes 𝒜) (pcspNo ℬ) := by
  classical
  let Alpha := Fin k → Fin k
  let eA : Alpha ≃ Fin (Fintype.card Alpha) := Fintype.equivFin Alpha
  let EdgeDom := {t : Fin r' → Fin k // t ∈ 𝒜'.rel}
  let eE : EdgeDom ≃ Fin (Fintype.card EdgeDom) := Fintype.equivFin EdgeDom
  let Beta := EdgeDom → Fin k
  let eB : Beta ≃ Fin (Fintype.card Beta) := Fintype.equivFin Beta
  obtain ⟨N₀, hN₀_eq⟩ : ∃ n, Fintype.card Alpha = n := ⟨_, rfl⟩
  obtain ⟨N₁, hN₁_eq⟩ : ∃ n, Fintype.card Beta = n := ⟨_, rfl⟩
  let eA' : Alpha ≃ Fin N₀ := hN₀_eq ▸ eA
  let eB' : Beta ≃ Fin N₁ := hN₁_eq ▸ eB
  have hN₀_pos : 0 < N₀ := hN₀_eq ▸ (Fintype.card_pos_iff.mpr ⟨fun _ ↦ ⟨0, hk⟩⟩)
  let idCode : Fin N₀ := eA' id
  have hN₁_pos : 0 < N₁ := hN₁_eq ▸ (Fintype.card_pos_iff.mpr ⟨fun _ ↦ ⟨0, hk⟩⟩)
  let projBeta : Fin r' → Beta := fun idx d ↦ d.1 idx
  let edgeCode : Fin r' → Fin N₁ := fun idx ↦ eB' (projBeta idx)
  let adjFn := polAdjFn N₀ N₁ idCode edgeCode
  let repNat := polRepNat N₀ N₁ idCode edgeCode
  have hrep_lt : ∀ (X : FinRelInstance r') {u : ℕ},
      u < X.numVerts * N₀ + X.tuples.length * N₁ →
      repNat X u < X.numVerts * N₀ + X.tuples.length * N₁ :=
    fun X _ hu ↦ polRepNat_lt N₀ N₁ idCode edgeCode X hu
  have hrep_eq_edge : ∀ (X : FinRelInstance r') {m : ℕ} {e : Fin r' → Fin X.numVerts}
      (hm : m < X.tuples.length) (hget : X.tuples[m]? = some e) (idx : Fin r'),
      repNat X ((e idx).1 * N₀ + idCode.1) =
        repNat X (X.numVerts * N₀ + m * N₁ + (eB' (projBeta idx)).1) := by
    intro X m e hm hget idx
    let N := X.numVerts * N₀ + X.tuples.length * N₁
    have hlu : (e idx).1 * N₀ + idCode.1 < N := by
      have h1 := mul_add_lt_mul (e idx).2 idCode.2
      omega
    have hru : X.numVerts * N₀ + m * N₁ + (eB' (projBeta idx)).1 < N := by
      have h1 := mul_add_lt_mul hm (eB' (projBeta idx)).2
      omega
    have hadj : adjFn X ((e idx).1 * N₀ + idCode.1)
        (X.numVerts * N₀ + m * N₁ + (eB' (projBeta idx)).1) = true := by
      simp only [adjFn, polAdjFn, edgeCode, List.any_eq_true, List.mem_range, List.mem_finRange,
        decide_eq_true_eq]
      exact ⟨m, hm, idx, trivial, by simp [hget], rfl⟩
    exact compMinRep_eq_of_adj (adjFn X) N hlu hru (Or.inl hadj)
  let baseVertTuples : List (Fin r → Fin N₀) :=
    (Finset.univ.filter (fun t : Fin r → Fin N₀ ↦
      ∀ x : Fin k, (fun i ↦ eA'.symm (t i) x) ∈ 𝒜.rel)).toList
  let edgeBlockTuples : List (Fin r → Fin N₁) :=
    ((Finset.univ.filter (fun t : Fin r → Beta ↦
      ∀ d : EdgeDom, (fun i ↦ t i d) ∈ 𝒜.rel)).toList).map fun t i ↦ eB' (t i)
  let redFn := polRedFn N₀ N₁ idCode edgeCode baseVertTuples edgeBlockTuples
  have hpoly :=
    computableInPolyTime_polRedFn hr' N₀ N₁ idCode edgeCode baseVertTuples edgeBlockTuples
  refine polyTimePromiseReducible_iff.mpr ⟨redFn, hpoly, ?_, ?_⟩
  · intro X hX
    rcases hasRelHom_iff.mp (mem_pcspYes_iff.mp hX) with ⟨h, hh⟩
    let N := X.numVerts * N₀ + X.tuples.length * N₁
    let ψRaw : ℕ → Fin k := fun w ↦
      if hw : w < X.numVerts * N₀ then
        let v : Fin X.numVerts := ⟨w / N₀, (Nat.div_lt_iff_lt_mul hN₀_pos).mpr hw⟩
        let c : Fin N₀ := ⟨w % N₀, Nat.mod_lt w hN₀_pos⟩
        eA'.symm c (h v)
      else
        let rem := w - X.numVerts * N₀
        let m := rem / N₁
        let u : Fin N₁ := ⟨rem % N₁, Nat.mod_lt rem hN₁_pos⟩
        match hget : X.tuples[m]? with
        | none => ⟨0, hk⟩
        | some e =>
          let d : EdgeDom := ⟨fun idx ↦ h (e idx), isRelHom_iff.mp hh e (List.mem_of_getElem? hget)⟩
          eB'.symm u d
    have hψ_vert : ∀ (v : Fin X.numVerts) (c : Fin N₀),
        ψRaw (v.1 * N₀ + c.1) = eA'.symm c (h v) := by
      intro v c
      have hw : v.1 * N₀ + c.1 < X.numVerts * N₀ := mul_add_lt_mul v.2 c.2
      simp only [ψRaw, hw, ↓reduceDIte]
      have hdiv : (v.1 * N₀ + c.1) / N₀ = v.1 := by
        rw [Nat.mul_comm v.1 N₀, Nat.mul_add_div hN₀_pos, Nat.div_eq_of_lt c.2, Nat.add_zero]
      have hmod : (v.1 * N₀ + c.1) % N₀ = c.1 := by
        rw [Nat.mul_comm v.1 N₀, Nat.mul_add_mod, Nat.mod_eq_of_lt c.2]
      have hv_eq : (⟨(v.1 * N₀ + c.1) / N₀, (Nat.div_lt_iff_lt_mul hN₀_pos).mpr hw⟩ :
          Fin X.numVerts) = v := Fin.ext hdiv
      have hc_eq : (⟨(v.1 * N₀ + c.1) % N₀, Nat.mod_lt _ hN₀_pos⟩ : Fin N₀) = c := Fin.ext hmod
      rw [hv_eq, hc_eq]
    have hψ_edge : ∀ {m : ℕ} {e : Fin r' → Fin X.numVerts} (hget : X.tuples[m]? = some e)
        (u : Fin N₁),
        ψRaw (X.numVerts * N₀ + m * N₁ + u.1) =
          eB'.symm u ⟨fun idx ↦ h (e idx), isRelHom_iff.mp hh e (List.mem_of_getElem? hget)⟩ := by
      intro m e hget u
      have hge : ¬ (X.numVerts * N₀ + m * N₁ + u.1 < X.numVerts * N₀) := by omega
      have hrem : X.numVerts * N₀ + m * N₁ + u.1 - X.numVerts * N₀ = m * N₁ + u.1 := by omega
      have hdiv : (m * N₁ + u.1) / N₁ = m := by
        rw [Nat.mul_comm m N₁, Nat.mul_add_div hN₁_pos, Nat.div_eq_of_lt u.2, Nat.add_zero]
      have hmod : (m * N₁ + u.1) % N₁ = u.1 := by
        rw [Nat.mul_comm m N₁, Nat.mul_add_mod, Nat.mod_eq_of_lt u.2]
      have hu_eq : (⟨(m * N₁ + u.1) % N₁, Nat.mod_lt _ hN₁_pos⟩ : Fin N₁) = u := Fin.ext hmod
      simp only [ψRaw, hge, ↓reduceDIte, hrem, hu_eq]
      rw [hrem, hdiv]
      split
      · rename_i heq; rw [hget] at heq; cases heq
      · rename_i e' heq; rw [hget] at heq; cases heq; rfl
    have hψ_adj : ∀ {u v : ℕ}, adjFn X u v = true → ψRaw u = ψRaw v := by
      intro u v hadj
      simp only [adjFn, polAdjFn, List.any_eq_true, List.mem_range, List.mem_finRange,
        decide_eq_true_eq] at hadj
      rcases hadj with ⟨m, hm, idx, _, rfl, rfl⟩
      have hget : X.tuples[m]? = some X.tuples[m] := List.getElem?_eq_getElem hm
      simp only [hget, Option.map_some, Option.getD_some]
      rw [hψ_vert (X.tuples[m] idx) idCode, hψ_edge hget (eB' (projBeta idx)),
        Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      rfl
    have hψ_walk : ∀ {u w : ℕ},
        Relation.ReflTransGen (SymmAdjBelow (adjFn X) N) u w → ψRaw u = ψRaw w := by
      intro u w hw
      induction hw with
      | refl => rfl
      | tail _ hstep ih =>
        rcases symmAdjBelow_iff.mp hstep with ⟨_, _, h1 | h2⟩
        · exact ih.trans (hψ_adj h1)
        · exact ih.trans (hψ_adj h2).symm
    have hψ_rep : ∀ {u : ℕ} (hu : u < N), ψRaw (repNat X u) = ψRaw u := fun {u} hu ↦
      (hψ_walk (reflTransGen_symmAdjBelow_compMinRep (adjFn X) N hu)).symm
    refine mem_pcspYes_iff.mpr (hasRelHom_iff.mpr ⟨fun w ↦ ψRaw w.1, isRelHom_iff.mpr ?_⟩)
    intro tup htup
    rw [FinRelInstance.mem_toRelStruct_iff] at htup
    rcases List.mem_append.mp htup with hleft | hright
    · rcases List.mem_flatMap.mp hleft with ⟨v, hv, htup'⟩
      have hv_lt : v < X.numVerts := List.mem_range.mp hv
      have hV_pos : 0 < X.numVerts := by omega
      have hmin : min v (X.numVerts - 1) = v := Nat.min_eq_left (by omega)
      simp only [hV_pos, ↓reduceDIte] at htup'
      rcases List.mem_map.mp htup' with ⟨t, ht, rfl⟩
      have ht_ok : ∀ x : Fin k, (fun i ↦ eA'.symm (t i) x) ∈ 𝒜.rel :=
        (Finset.mem_filter.mp (Finset.mem_toList.mp ht)).2
      have hrow : (fun i ↦ ψRaw (repNat X (min v (X.numVerts - 1) * N₀ + (t i).1))) =
          (fun i ↦ eA'.symm (t i) (h ⟨v, hv_lt⟩)) := by
        ext i
        simp only [hmin]
        have hlt : v * N₀ + (t i).1 < N := by
          have h1 := mul_add_lt_mul hv_lt (t i).2
          omega
        rw [hψ_rep hlt, hψ_vert ⟨v, hv_lt⟩ (t i)]
      rw [hrow]
      exact ht_ok (h ⟨v, hv_lt⟩)
    · rcases List.mem_flatMap.mp hright with ⟨m, hm, htup'⟩
      have hm_lt : m < X.tuples.length := List.mem_range.mp hm
      have hE_pos : 0 < X.tuples.length := by omega
      have hmin : min m (X.tuples.length - 1) = m := Nat.min_eq_left (by omega)
      simp only [hE_pos, ↓reduceDIte] at htup'
      cases hget : X.tuples[m]? with
      | none => simp only [hget] at htup'; cases htup'
      | some e =>
        simp only [hget] at htup'
        rcases List.mem_map.mp htup' with ⟨t, ht, rfl⟩
        rcases List.mem_map.mp ht with ⟨t₀, ht₀, rfl⟩
        have ht₀_ok : ∀ d : EdgeDom, (fun i ↦ t₀ i d) ∈ 𝒜.rel :=
          (Finset.mem_filter.mp (Finset.mem_toList.mp ht₀)).2
        let d_e : EdgeDom := ⟨fun idx ↦ h (e idx), isRelHom_iff.mp hh e (List.mem_of_getElem? hget)⟩
        have hrow : (fun i ↦ ψRaw (repNat X
            (X.numVerts * N₀ + min m (X.tuples.length - 1) * N₁ + (eB' (t₀ i)).1))) =
            (fun i ↦ t₀ i d_e) := by
          ext i
          simp only [hmin]
          have hlt : X.numVerts * N₀ + m * N₁ + (eB' (t₀ i)).1 < N := by
            have h1 := mul_add_lt_mul hm_lt (eB' (t₀ i)).2
            omega
          rw [hψ_rep hlt, hψ_edge hget (eB' (t₀ i)), Equiv.symm_apply_apply]
        rw [hrow]
        exact ht₀_ok d_e
  · intro X hno
    rw [mem_pcspNo_iff]
    intro hredHom
    apply mem_pcspNo_iff.mp hno
    rcases hasRelHom_iff.mp hredHom with ⟨φ, hφ⟩
    let N := X.numVerts * N₀ + X.tuples.length * N₁
    let embedVert : Fin X.numVerts → Fin N := fun v ↦
      ⟨repNat X (v.1 * N₀ + idCode.1), hrep_lt X (by
        have h1 := mul_add_lt_mul v.2 idCode.2
        omega)⟩
    let g : Fin X.numVerts → Fin l := fun v ↦ φ (embedVert v)
    refine hasRelHom_iff.mpr ⟨g, isRelHom_iff.mpr fun e he ↦ ?_⟩
    rw [FinRelInstance.mem_toRelStruct_iff] at he
    obtain ⟨m, hm, he_eq⟩ := List.mem_iff_getElem.mp he
    have hget : X.tuples[m]? = some e := by rw [List.getElem?_eq_getElem hm, he_eq]
    have hE_pos' : 0 < X.tuples.length := by omega
    have hmin : min m (X.tuples.length - 1) = m := Nat.min_eq_left (by omega)
    let embedEdge : Fin N₁ → Fin N := fun u ↦
      ⟨repNat X (X.numVerts * N₀ + m * N₁ + u.1), hrep_lt X (by
        have h1 := mul_add_lt_mul hm u.2
        omega)⟩
    let f_e : (Fin (Fintype.card EdgeDom) → Fin k) → Fin l := fun y ↦
      φ (embedEdge (eB' (fun d ↦ y (eE d))))
    have hf_poly : IsPolymorphism 𝒜 ℬ f_e := by
      rw [isPolymorphism_iff]
      intro M hM
      let t₀ : Fin r → Beta := fun i d ↦ M i (eE d)
      have ht₀_mem : t₀ ∈ (Finset.univ.filter (fun t : Fin r → Beta ↦
          ∀ d : EdgeDom, (fun i ↦ t i d) ∈ 𝒜.rel)).toList :=
        Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ t₀, fun d ↦ hM (eE d)⟩)
      have htup_mem : (fun i ↦ embedEdge (eB' (t₀ i))) ∈ (redFn X).tuples := by
        refine List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr
          ⟨m, List.mem_range.mpr hm, ?_⟩))
        simp only [hE_pos', ↓reduceDIte, hget, List.mem_map]
        refine ⟨fun i ↦ eB' (t₀ i), List.mem_map.mpr ⟨t₀, ht₀_mem, rfl⟩, ?_⟩
        ext i
        simp [embedEdge, hmin, repNat]
      exact isRelHom_iff.mp hφ _ htup_mem
    have hf_poly' := hpol_cond (fun ⟨t₀, ht₀⟩ ↦ Fintype.card_pos_iff.mpr ⟨⟨t₀, ht₀⟩⟩) f_e hf_poly
    let M' : Fin r' → Fin (Fintype.card EdgeDom) → Fin k := fun idx j ↦ (eE.symm j).1 idx
    have hM'_cols : ∀ j : Fin (Fintype.card EdgeDom), (fun idx ↦ M' idx j) ∈ 𝒜'.rel :=
      fun j ↦ (eE.symm j).2
    have hout := isPolymorphism_iff.mp hf_poly' M' hM'_cols
    have hout_eq : (fun idx ↦ f_e (M' idx)) = (fun idx ↦ g (e idx)) := by
      ext idx
      have hfun_eq : (fun d : EdgeDom ↦ M' idx (eE d)) = projBeta idx := by
        ext d
        dsimp only [M', projBeta]
        rw [Equiv.symm_apply_apply]
      dsimp only [f_e, g]
      rw [hfun_eq]
      have hemb_eq : embedEdge (eB' (projBeta idx)) = embedVert (e idx) :=
        Fin.ext (hrep_eq_edge X hm hget idx).symm
      exact congrArg Fin.val (congrArg φ hemb_eq)
    rwa [← hout_eq]

private theorem polyTimePromiseReducible_of_pol_subset_zero_dom {l r r' : ℕ} (hr' : 1 ≤ r')
    {𝒜 : RelStruct (Fin 0) r} {ℬ : RelStruct (Fin l) r}
    {𝒜' : RelStruct (Fin 0) r'} {ℬ' : RelStruct (Fin l) r'}
    (hpol : ∀ (n : ℕ) (f : (Fin n → Fin 0) → Fin l),
      IsPolymorphism 𝒜 ℬ f → IsPolymorphism 𝒜' ℬ' f) :
    PolyTimePromiseReducible (encodeFinRelInstance r') (encodeFinRelInstance r)
      (pcspYes 𝒜') (pcspNo ℬ') (pcspYes 𝒜) (pcspNo ℬ) := by
  let Y₀ : FinRelInstance r := { numVerts := 0, tuples := [] }
  have hY₀_yes : Y₀ ∈ pcspYes 𝒜 :=
    mem_pcspYes_iff.mpr (hasRelHom_iff.mpr
      ⟨Fin.elim0, isRelHom_iff.mpr fun _ ht ↦ by simp [Y₀] at ht⟩)
  by_cases hconst : ∃ b₀ : Fin l, (fun _ : Fin r ↦ b₀) ∈ ℬ.rel
  · rcases hconst with ⟨b₀, hb₀⟩
    have hf₀ : IsPolymorphism 𝒜 ℬ (fun _ : Fin 0 → Fin 0 ↦ b₀) :=
      isPolymorphism_iff.mpr fun _ _ ↦ hb₀
    have hf₀' := isPolymorphism_iff.mp (hpol 0 _ hf₀) (fun _ j ↦ Fin.elim0 j) fun j ↦ Fin.elim0 j
    refine polyTimePromiseReducible_iff.mpr
      ⟨fun _ ↦ Y₀, computableInPolyTime_const (encodeFinRelInstance r') (encodeFinRelInstance r) Y₀,
        fun _ _ ↦ hY₀_yes, fun X hX ↦ ?_⟩
    exfalso
    exact mem_pcspNo_iff.mp hX (hasRelHom_iff.mpr ⟨fun _ ↦ b₀, isRelHom_iff.mpr fun _ _ ↦ hf₀'⟩)
  · let Y₁ : FinRelInstance r := { numVerts := 1, tuples := [fun _ ↦ ⟨0, Nat.zero_lt_one⟩] }
    have hcond : ComputableInPolyTime (encodeFinRelInstance r') encodeBool
        (fun X ↦ decide (X.numVerts = 0)) :=
      ((computableInPolyTime_numVerts r').prodMk
        (computableInPolyTime_const _ unaryUnit 0)).comp computableInPolyTime_eq_unary
    have hpoly : ComputableInPolyTime (encodeFinRelInstance r') (encodeFinRelInstance r)
        (fun X ↦ if decide (X.numVerts = 0) then Y₀ else Y₁) :=
      hcond.ite (computableInPolyTime_const _ _ Y₀) (computableInPolyTime_const _ _ Y₁)
    refine polyTimePromiseReducible_iff.mpr ⟨_, hpoly, fun X hX ↦ ?_, fun X hX ↦ ?_⟩
    · rcases hasRelHom_iff.mp (mem_pcspYes_iff.mp hX) with ⟨h, _⟩
      have hn0 : X.numVerts = 0 := by
        by_contra hne
        exact Fin.elim0 (h ⟨0, Nat.pos_of_ne_zero hne⟩)
      simpa [hn0] using hY₀_yes
    · have hne0 : X.numVerts ≠ 0 := by
        intro hn0
        apply mem_pcspNo_iff.mp hX
        refine hasRelHom_iff.mpr ⟨fun v ↦ (Nat.not_lt_zero v.1 (hn0 ▸ v.2)).elim, ?_⟩
        rw [isRelHom_iff]
        intro t _
        have := (t ⟨0, hr'⟩).2
        omega
      simp only [hne0, decide_false, Bool.false_eq_true, ↓reduceIte, mem_pcspNo_iff]
      intro hhom
      rcases hasRelHom_iff.mp hhom with ⟨φ, hφ⟩
      apply hconst
      refine ⟨φ ⟨0, Nat.zero_lt_one⟩, ?_⟩
      exact isRelHom_iff.mp hφ (fun _ ↦ ⟨0, Nat.zero_lt_one⟩) (by simp [Y₁])

/-- Brakensiek–Guruswami polymorphism-inclusion reduction (`1 ≤ r'`): if every `n`-ary polymorphism
(`n : ℕ`) of `(𝒜, ℬ)` is also a polymorphism of `(𝒜', ℬ')`, then
$\mathrm{PCSP}(\mathcal{A}', \mathcal{B}') \le_p \mathrm{PCSP}(\mathcal{A}, \mathcal{B})$. -/
theorem polyTimePromiseReducible_of_pol_subset {k l r r' : ℕ} (hr' : 1 ≤ r')
    {𝒜 : RelStruct (Fin k) r} {ℬ : RelStruct (Fin l) r}
    {𝒜' : RelStruct (Fin k) r'} {ℬ' : RelStruct (Fin l) r'}
    (hpol : ∀ (n : ℕ) (f : (Fin n → Fin k) → Fin l),
      IsPolymorphism 𝒜 ℬ f → IsPolymorphism 𝒜' ℬ' f) :
    PolyTimePromiseReducible (encodeFinRelInstance r') (encodeFinRelInstance r)
      (pcspYes 𝒜') (pcspNo ℬ') (pcspYes 𝒜) (pcspNo ℬ) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact polyTimePromiseReducible_of_pol_subset_zero_dom hr' hpol
  · exact polyTimePromiseReducible_of_card_pol_subset hk hr' fun n _ f hf ↦ hpol n f hf

/-- Positive-arity Brakensiek–Guruswami polymorphism-inclusion reduction (`1 ≤ r'`): when `𝒜'.rel`
is nonempty, inclusion `Pol^{(n)}(𝒜, ℬ) ⊆ Pol^{(n)}(𝒜', ℬ')` restricted to positive arities
`1 ≤ n` suffices for $\mathrm{PCSP}(\mathcal{A}', \mathcal{B}') \le_p
\mathrm{PCSP}(\mathcal{A}, \mathcal{B})$. -/
theorem polyTimePromiseReducible_of_pos_pol_subset {k l r r' : ℕ} (hr' : 1 ≤ r')
    {𝒜 : RelStruct (Fin k) r} {ℬ : RelStruct (Fin l) r}
    {𝒜' : RelStruct (Fin k) r'} {ℬ' : RelStruct (Fin l) r'}
    (hrel : 𝒜'.rel.Nonempty)
    (hpol : ∀ ⦃n : ℕ⦄, 1 ≤ n → ∀ f : (Fin n → Fin k) → Fin l,
      IsPolymorphism 𝒜 ℬ f → IsPolymorphism 𝒜' ℬ' f) :
    PolyTimePromiseReducible (encodeFinRelInstance r') (encodeFinRelInstance r)
      (pcspYes 𝒜') (pcspNo ℬ') (pcspYes 𝒜) (pcspNo ℬ) := by
  rcases hrel with ⟨t₀, ht₀⟩
  have hk : 1 ≤ k := by
    have := (t₀ ⟨0, hr'⟩).2
    omega
  exact polyTimePromiseReducible_of_card_pol_subset hk hr'
    fun _ hpos f hf ↦ hpol (hpos ⟨t₀, ht₀⟩) f hf

/-- Downward transfer of `PromiseInP` under polymorphism inclusion (`Pol(𝒜, ℬ) ⊆ Pol(𝒜', ℬ')`). -/
theorem promiseInP_of_pol_subset {k l r r' : ℕ} (hr' : 1 ≤ r')
    {𝒜 : RelStruct (Fin k) r} {ℬ : RelStruct (Fin l) r}
    {𝒜' : RelStruct (Fin k) r'} {ℬ' : RelStruct (Fin l) r'}
    (hpol : ∀ (n : ℕ) (f : (Fin n → Fin k) → Fin l),
      IsPolymorphism 𝒜 ℬ f → IsPolymorphism 𝒜' ℬ' f)
    (hP : PromiseInP (encodeFinRelInstance r) (pcspYes 𝒜) (pcspNo ℬ)) :
    PromiseInP (encodeFinRelInstance r') (pcspYes 𝒜') (pcspNo ℬ') :=
  hP.of_reducible (polyTimePromiseReducible_of_pol_subset hr' hpol)

/-- Downward transfer of `PromiseInP` under positive-arity polymorphism inclusion with `𝒜'.rel`
nonempty. -/
theorem promiseInP_of_pos_pol_subset {k l r r' : ℕ} (hr' : 1 ≤ r')
    {𝒜 : RelStruct (Fin k) r} {ℬ : RelStruct (Fin l) r}
    {𝒜' : RelStruct (Fin k) r'} {ℬ' : RelStruct (Fin l) r'}
    (hrel : 𝒜'.rel.Nonempty)
    (hpol : ∀ ⦃n : ℕ⦄, 1 ≤ n → ∀ f : (Fin n → Fin k) → Fin l,
      IsPolymorphism 𝒜 ℬ f → IsPolymorphism 𝒜' ℬ' f)
    (hP : PromiseInP (encodeFinRelInstance r) (pcspYes 𝒜) (pcspNo ℬ)) :
    PromiseInP (encodeFinRelInstance r') (pcspYes 𝒜') (pcspNo ℬ') :=
  hP.of_reducible (polyTimePromiseReducible_of_pos_pol_subset hr' hrel hpol)

/-- Upward transfer of `IsPromiseNPHard` under polymorphism inclusion (`1 ≤ r`, `1 ≤ r'`). -/
theorem isPromiseNPHard_of_pol_subset {k l r r' : ℕ} (hr : 1 ≤ r) (hr' : 1 ≤ r')
    {𝒜 : RelStruct (Fin k) r} {ℬ : RelStruct (Fin l) r}
    {𝒜' : RelStruct (Fin k) r'} {ℬ' : RelStruct (Fin l) r'}
    (hpol : ∀ (n : ℕ) (f : (Fin n → Fin k) → Fin l),
      IsPolymorphism 𝒜 ℬ f → IsPolymorphism 𝒜' ℬ' f)
    (hhard : IsPromiseNPHard (encodeFinRelInstance r') (pcspYes 𝒜') (pcspNo ℬ')) :
    IsPromiseNPHard (encodeFinRelInstance r) (pcspYes 𝒜) (pcspNo ℬ) :=
  hhard.of_finRel_reducible hr' hr (polyTimePromiseReducible_of_pol_subset hr' hpol)

/-- Upward transfer of `IsPromiseNPHard` under positive-arity polymorphism inclusion (`1 ≤ r`,
`1 ≤ r'`) when `𝒜'.rel` is nonempty. -/
theorem isPromiseNPHard_of_pos_pol_subset {k l r r' : ℕ} (hr : 1 ≤ r) (hr' : 1 ≤ r')
    {𝒜 : RelStruct (Fin k) r} {ℬ : RelStruct (Fin l) r}
    {𝒜' : RelStruct (Fin k) r'} {ℬ' : RelStruct (Fin l) r'}
    (hrel : 𝒜'.rel.Nonempty)
    (hpol : ∀ ⦃n : ℕ⦄, 1 ≤ n → ∀ f : (Fin n → Fin k) → Fin l,
      IsPolymorphism 𝒜 ℬ f → IsPolymorphism 𝒜' ℬ' f)
    (hhard : IsPromiseNPHard (encodeFinRelInstance r') (pcspYes 𝒜') (pcspNo ℬ')) :
    IsPromiseNPHard (encodeFinRelInstance r) (pcspYes 𝒜) (pcspNo ℬ) :=
  hhard.of_finRel_reducible hr' hr (polyTimePromiseReducible_of_pos_pol_subset hr' hrel hpol)

/-! ### Section 3: Sharpness of `𝒜'.rel.Nonempty` Under Positive-Arity Inclusion -/

/-- Hypothesis sharpness for `polyTimePromiseReducible_of_pos_pol_subset`: when `𝒜'.rel` is
allowed to be empty, positive-arity polymorphism inclusion (`∀ n ≥ 1`) does NOT imply
`PolyTimePromiseReducible` (nor even the existence of a set-theoretic map sending `pcspNo ℬ'` into
`pcspNo ℬ`), because `0`-ary polymorphisms separate `ℬ.rel = Set.univ` from `ℬ'.rel = ∅`. -/
theorem exists_not_reducible_of_pos_pol_subset_empty_rel :
    ∃ (𝒜 ℬ 𝒜' ℬ' : RelStruct (Fin 1) 1),
      HasRelHom 𝒜 ℬ ∧ HasRelHom 𝒜' ℬ' ∧
      (∀ ⦃n : ℕ⦄, 1 ≤ n → ∀ f : (Fin n → Fin 1) → Fin 1,
        IsPolymorphism 𝒜 ℬ f → IsPolymorphism 𝒜' ℬ' f) ∧
      ¬ PolyTimePromiseReducible (encodeFinRelInstance 1) (encodeFinRelInstance 1)
          (pcspYes 𝒜') (pcspNo ℬ') (pcspYes 𝒜) (pcspNo ℬ) := by
  let 𝒜 : RelStruct (Fin 1) 1 := ⟨∅⟩
  let ℬ : RelStruct (Fin 1) 1 := ⟨Set.univ⟩
  let 𝒜' : RelStruct (Fin 1) 1 := ⟨∅⟩
  let ℬ' : RelStruct (Fin 1) 1 := ⟨∅⟩
  refine ⟨𝒜, ℬ, 𝒜', ℬ',
    hasRelHom_iff.mpr ⟨id, isRelHom_iff.mpr fun _ ht ↦ False.elim ht⟩,
    hasRelHom_iff.mpr ⟨id, isRelHom_iff.mpr fun _ ht ↦ False.elim ht⟩, ?_, ?_⟩
  · intro n hn f _
    rw [isPolymorphism_iff]
    intro M hM
    exact False.elim (hM ⟨0, hn⟩)
  · intro hred
    rcases polyTimePromiseReducible_iff.mp hred with ⟨F, _, _, hno⟩
    let I₀ : FinRelInstance 1 := { numVerts := 1, tuples := [fun _ ↦ 0] }
    have hI₀_no : I₀ ∈ pcspNo ℬ' := by
      rw [mem_pcspNo_iff, hasRelHom_iff]
      rintro ⟨h, hh⟩
      exact isRelHom_iff.mp hh (fun _ ↦ 0) (by simp [I₀])
    have hFI₀_no := mem_pcspNo_iff.mp (hno I₀ hI₀_no)
    exact hFI₀_no (hasRelHom_iff.mpr ⟨fun _ ↦ 0, isRelHom_iff.mpr fun _ _ ↦ Set.mem_univ _⟩)

end Computability
