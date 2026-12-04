/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Computability.RE
public import PaperLib.GroupTheory.SemidirectProduct.CertArithmetic
public import PaperLib.LinearAlgebra.Matrix.KrylovCyclic

import PaperLib.Computability.ComputableAnalysis.EffectiveEncoding
import TauCeti.Computability.RE

/-!
# Computable Certificates for Non-Existence of Integral Cyclic Vectors

This module defines the computable certificate format `CompanionCert` and the decidable
verification predicate `CertValid : List (List ℤ) → CompanionCert → Prop` used to prove that
non-rank-`2` free abelian mapping tori are recursively enumerable (Levitt–Metaftsis, 2012).

## Main Definitions & Results

- `FactorCert`, `UnitCert`, `LogEntryCert`, `InvCert`, `CompanionCert`: `Primcodable` certificate
  encodings built on `QPair`, `CQPair`, and `PolyList`.
- `CertValid`: exact mathematical verification predicate on `(L, cert)`.
- `computablePred_certValid`: `CertValid` is decidable (`ComputablePred`).
- `rePred_exists_certValid`: existence of a valid certificate is recursively enumerable (`REPred`).

## References

- G. Levitt and V. Metaftsis, *Rank of mapping tori and companion matrices*,
  Enseign. Math. (2) **58** (2012), no. 1–2, 189–203. DOI: `10.4171/LEM/58-1-9`.
-/

public section

namespace PaperLib.FreeByCyclic

section CompanionCertPred

/-- Certificate for a single monic factor `(p, e)` with isolating radius `δ` and root centers
`(reals, cx)`. -/
abbrev FactorCert := (PolyList × ℕ) × (QPair × List QPair × List CQPair)

/-- Unit witness `(u, v, q)` certifying `u * v = 1 + q * f`. -/
abbrev UnitCert := PolyList × PolyList × PolyList

/-- Certified norm and log bounds `((rLo, rHi), (lLo, lHi), N)` for `log ‖u(z)‖`. -/
abbrev LogEntryCert := (QPair × QPair) × (QPair × QPair) × ℕ

/-- Certified rational approximation `((Q, Q_inv), ε)` proving invertibility of `M_log`. -/
abbrev InvCert := (List (List QPair) × List (List QPair)) × QPair

/-- Complete certificate for non-existence of an integral cyclic vector of a unimodular matrix. -/
abbrev CompanionCert :=
  List ℤ × List FactorCert × ((PolyList × PolyList) × ℕ) ×
    List UnitCert × List (List LogEntryCert) × InvCert × ℕ

/-- All `deg p` root centers `[reals, cx, conj cx]` of a `FactorCert`. -/
@[expose] def factorAllCenters (fc : FactorCert) : List CQPair :=
  fc.2.2.1.map cqOfReal ++ fc.2.2.2 ++ fc.2.2.2.map cqConj

/-- Non-omitted place data `(center, δ, R + 1)` across all factors. -/
@[expose] def nonOmittedCenters (factors : List FactorCert) : List (CQPair × QPair × ℕ) :=
  (factors.map fun fc ↦
    ((fc.2.2.1.map cqOfReal ++ fc.2.2.2).tail).map fun c ↦
      (c, fc.2.1, 2 + polyNormInfL fc.1.1)).flatten

/-- Product `∏ p_i^{e_i}` of the factor certificate list. -/
@[expose] def factorProdPoly (factors : List FactorCert) : PolyList :=
  polyProdL (factors.map fun fc ↦ polyPowL fc.1.1 fc.1.2)

/-- Squarefree product `∏ p_i` of the factor certificate list. -/
@[expose] def factorRedPoly (factors : List FactorCert) : PolyList :=
  polyProdL (factors.map fun fc ↦ fc.1.1)

/-- Maximum exponent `max_i e_i` (at least `1`) across all factors. -/
@[expose] def factorMaxExp (factors : List FactorCert) : ℕ :=
  listMaxNat (factors.map fun fc ↦ fc.1.2)

/-- Entry `(i, j)` of the `r × r` rational matrix product `A * B`. -/
@[expose] def qMatMulEntry (A B : List (List QPair)) (r i j : ℕ) : QPair :=
  (List.range r).foldl
    (fun acc k ↦ qAdd acc (qMul ((A.getD i []).getD k (0, 1)) ((B.getD k []).getD j (0, 1))))
    (0, 1)

/-- Row `ℓ¹`-norm `∑_{k < r} |A_{i,k}|` of a rational matrix `A`. -/
@[expose] def qRowL1Norm (A : List (List QPair)) (r i : ℕ) : QPair :=
  (List.range r).foldl
    (fun acc k ↦ qAdd acc (qAbs ((A.getD i []).getD k (0, 1))))
    (0, 1)

/-- Explicit final search box radius computed from `(L, cert)`. -/
@[expose] def computeFinalBoxBound (L : List (List ℤ)) (cert : CompanionCert) : ℕ :=
  let n := L.length
  let v₀ := cert.1
  let factors := cert.2.1
  let b := cert.2.2.1.1.2
  let L_entry := cert.2.2.2.2.2.2
  let r := (nonOmittedCenters factors).length
  let Δ := (PaperLib.Matrix.listDet (PaperLib.Matrix.listKrylov L v₀)).natAbs
  let f := factorProdPoly factors
  let fRed := factorRedPoly factors
  let eMax := factorMaxExp factors
  let M := natPow Δ (n - 1)
  let B_root := M * natPow 3 (n * r * L_entry)
  let B₀ := lagrangeBoundL fRed b B_root
  let B₁ := nilpotentBoundL f fRed eMax M B₀
  let M_A := matNormInfL L
  let M_v₀ := polyNormInfL v₀
  n * B₁ * natPow (max 1 (n * M_A)) n * M_v₀

/-- Validity predicate for a single `FactorCert`: monic of degree `d ≥ 1`, positive exponent,
valid `δ ∈ (0, 1]`, separated isolating disks, and `‖p(c)‖ < δ^d` at every center. -/
@[expose] def FactorCertValid (fc : FactorCert) : Prop :=
  let p := fc.1.1
  let e := fc.1.2
  let δ := fc.2.1
  let reals := fc.2.2.1
  let cx := fc.2.2.2
  let d := p.length - 1
  let allC := factorAllCenters fc
  2 ≤ p.length ∧
  p.getD d 0 = 1 ∧
  1 ≤ e ∧
  qValid δ ∧ qLt (0, 1) δ ∧ qLe δ (1, 1) ∧
  (∀ x ∈ reals, qValid x) ∧
  (∀ w ∈ cx, cqValid w ∧ qLe δ w.2) ∧
  reals.length + 2 * cx.length = d ∧
  1 ≤ reals.length + cx.length ∧
  (∀ i ∈ List.range d, ∀ j ∈ List.range d,
    i < j → qLe (qMul (4, 1) (qMul δ δ))
      (cqNormSq (cqSub (allC.getD i (cqOfInt 0)) (allC.getD j (cqOfInt 0))))) ∧
  (∀ c ∈ allC, qLt (cqNormSq (polyEvalCQ p c)) (qPow (qMul δ δ) d))

/-- Validity predicate for a single `LogEntryCert` bounding `log ‖u(z)‖` for `z ∈ B(c, δ)`. -/
@[expose] def LogEntryValid (u : PolyList) (c : CQPair) (δ : QPair) (R : ℕ)
    (L_entry : ℕ) (le : LogEntryCert) : Prop :=
  let rLo := le.1.1
  let rHi := le.1.2
  let lLo := le.2.1.1
  let lHi := le.2.1.2
  let N := le.2.2
  let lip := qMul (qNat (polyLipBoundL u R)) δ
  let evSq := cqNormSq (polyEvalCQ u c)
  qValid rLo ∧ qLt (0, 1) rLo ∧
  qValid rHi ∧
  qValid lLo ∧ qValid lHi ∧
  1 ≤ N ∧
  qLe (qMul (qAdd rLo lip) (qAdd rLo lip)) evSq ∧
  qLe lip rHi ∧
  qLe evSq (qMul (qSub rHi lip) (qSub rHi lip)) ∧
  qLt (0, 1) (qSub (1, 1) (qDivN lLo N)) ∧
  qLe (1, 1) (qMul rLo (qPow (qSub (1, 1) (qDivN lLo N)) N)) ∧
  qLe (0, 1) (qAdd (1, 1) (qDivN lHi N)) ∧
  qLe rHi (qPow (qAdd (1, 1) (qDivN lHi N)) N) ∧
  qLe (qAbs lLo) (qNat L_entry) ∧
  qLe (qAbs lHi) (qNat L_entry)

/-- Validity predicate for `InvCert`: `Q_inv * Q = I`, `|lLo - Q| ≤ ε`, `|lHi - Q| ≤ ε`, and
strict perturbation bound `r * ε * ‖Q_inv‖_∞ < 1`. -/
@[expose] def InvCertValid (r : ℕ) (logBounds : List (List LogEntryCert)) (ic : InvCert) : Prop :=
  let Q := ic.1.1
  let Q_inv := ic.1.2
  let ε := ic.2
  qValid ε ∧ qLt (0, 1) ε ∧
  Q.length = r ∧ Q_inv.length = r ∧
  (∀ row ∈ Q, row.length = r ∧ ∀ x ∈ row, qValid x) ∧
  (∀ row ∈ Q_inv, row.length = r ∧ ∀ x ∈ row, qValid x) ∧
  (∀ i ∈ List.range r, ∀ j ∈ List.range r,
    qEq (qMatMulEntry Q_inv Q r i j) (if i = j then (1, 1) else (0, 1))) ∧
  (∀ i ∈ List.range r, ∀ j ∈ List.range r,
    let le := (logBounds.getD i []).getD j (((1, 1), (1, 1)), ((0, 1), (0, 1)), 1)
    let qij := (Q.getD i []).getD j (0, 1)
    qLe (qAbs (qSub le.2.1.1 qij)) ε ∧ qLe (qAbs (qSub le.2.1.2 qij)) ε) ∧
  (∀ i ∈ List.range r,
    qLt (qMul (qMul (qNat r) ε) (qRowL1Norm Q_inv r i)) (1, 1))

/-- Complete certificate verification predicate on `(L, cert)`. -/
@[expose] def CertValid (L : List (List ℤ)) (cert : CompanionCert) : Prop :=
  let n := L.length
  let v₀ := cert.1
  let factors := cert.2.1
  let a := cert.2.2.1.1.1
  let b := cert.2.2.1.1.2
  let c := cert.2.2.1.2
  let units := cert.2.2.2.1
  let logBounds := cert.2.2.2.2.1
  let ic := cert.2.2.2.2.2.1
  let L_entry := cert.2.2.2.2.2.2
  let f := factorProdPoly factors
  let fRed := factorRedPoly factors
  let places := nonOmittedCenters factors
  let r := places.length
  let B := computeFinalBoxBound L cert
  PaperLib.Matrix.IsUnimodularList L ∧
  1 ≤ n ∧
  v₀.length = n ∧
  PaperLib.Matrix.listDet (PaperLib.Matrix.listKrylov L v₀) ≠ 0 ∧
  1 ≤ factors.length ∧
  (∀ fc ∈ factors, FactorCertValid fc) ∧
  (factors.map fun fc ↦ (fc.1.1.length - 1) * fc.1.2).sum = n ∧
  (∀ k ∈ List.range n,
    signPow n * PaperLib.Matrix.listDet (PaperLib.Matrix.listShiftDiag L (Int.ofNat k)) =
      polyEvalZ f (Int.ofNat k)) ∧
  1 ≤ c ∧
  polyEqL (polyAddL (polyMulL a fRed) (polyMulL b (polyDerivL fRed))) [Int.ofNat c] ∧
  units.length = r ∧
  (∀ uvq ∈ units, polyEqL (polyMulL uvq.1 uvq.2.1) (polyAddL [1] (polyMulL uvq.2.2 f))) ∧
  logBounds.length = r ∧
  (∀ row ∈ logBounds, row.length = r) ∧
  (∀ i ∈ List.range r, ∀ j ∈ List.range r,
    let u := (units.getD i ([], [], [])).1
    let pl := places.getD j (cqOfInt 0, (1, 1), 2)
    let le := (logBounds.getD i []).getD j (((1, 1), (1, 1)), ((0, 1), (0, 1)), 1)
    LogEntryValid u pl.1 pl.2.1 pl.2.2 L_entry le) ∧
  InvCertValid r logBounds ic ∧
  (∀ v ∈ PaperLib.Matrix.listBox (-(Int.ofNat B)) (2 * B + 1) n,
    PaperLib.Matrix.listDet (PaperLib.Matrix.listKrylov L v) ≠ 1 ∧
      PaperLib.Matrix.listDet (PaperLib.Matrix.listKrylov L v) ≠ -1)

-- Primrec / ComputablePred proofs for CertValid

private lemma primrec_factorAllCenters : Primrec factorAllCenters :=
  Primrec.list_append.comp
    (Primrec.list_append.comp
      (Primrec.list_map (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
        (primrec_cqOfReal.comp Primrec.snd).to₂)
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
    (Primrec.list_map (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
      (primrec_cqConj.comp Primrec.snd).to₂)

private lemma primrec_nonOmittedCenters : Primrec nonOmittedCenters := by
  have htail : Primrec fun fc : FactorCert ↦ (fc.2.2.1.map cqOfReal ++ fc.2.2.2).tail :=
    Primrec.list_tail.comp
      (Primrec.list_append.comp
        (Primrec.list_map (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
          (primrec_cqOfReal.comp Primrec.snd).to₂)
        (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  have hinner : Primrec fun fc : FactorCert ↦
      ((fc.2.2.1.map cqOfReal ++ fc.2.2.2).tail).map fun c ↦
        (c, fc.2.1, 2 + polyNormInfL fc.1.1) :=
    Primrec.list_map htail
      (Primrec.pair Primrec.snd
        (Primrec.pair (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
          (Primrec.nat_add.comp (Primrec.const 2)
            (primrec_polyNormInfL.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))))).to₂
  exact Primrec.list_flatten.comp (Primrec.list_map Primrec.id (hinner.comp Primrec.snd).to₂)

private lemma primrec_factorProdPoly : Primrec factorProdPoly :=
  primrec_polyProdL.comp
    (Primrec.list_map Primrec.id
      (primrec_polyPowL.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))).to₂)

private lemma primrec_factorRedPoly : Primrec factorRedPoly :=
  primrec_polyProdL.comp
    (Primrec.list_map Primrec.id (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)).to₂)

private lemma primrec_factorMaxExp : Primrec factorMaxExp :=
  primrec_listMaxNat.comp
    (Primrec.list_map Primrec.id (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)).to₂)

private lemma primrec_qMatMulEntry :
    Primrec fun p : (List (List QPair) × List (List QPair)) × (ℕ × ℕ × ℕ) ↦
      qMatMulEntry p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2 := by
  let P := (List (List QPair) × List (List QPair)) × (ℕ × ℕ × ℕ)
  have hA : Primrec fun q : P × (QPair × ℕ) ↦ (q.1.1.1.getD q.1.2.2.1 []).getD q.2.2 (0, 1) :=
    (Primrec.list_getD ((0 : ℤ), (1 : ℕ))).comp
      ((Primrec.list_getD ([] : List QPair)).comp
        (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))
      (Primrec.snd.comp Primrec.snd)
  have hB : Primrec fun q : P × (QPair × ℕ) ↦ (q.1.1.2.getD q.2.2 []).getD q.1.2.2.2 (0, 1) :=
    (Primrec.list_getD ((0 : ℤ), (1 : ℕ))).comp
      ((Primrec.list_getD ([] : List QPair)).comp
        (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) (Primrec.snd.comp Primrec.snd))
      (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
  have hstep : Primrec fun q : P × (QPair × ℕ) ↦
      qAdd q.2.1 (qMul ((q.1.1.1.getD q.1.2.2.1 []).getD q.2.2 (0, 1))
        ((q.1.1.2.getD q.2.2 []).getD q.1.2.2.2 (0, 1))) :=
    primrec_qAdd.comp (Primrec.fst.comp Primrec.snd) (primrec_qMul.comp hA hB)
  exact Primrec.list_foldl
    (Primrec.list_range.comp (Primrec.fst.comp Primrec.snd))
    (Primrec.const ((0 : ℤ), (1 : ℕ))) hstep.to₂

private lemma primrec_qRowL1Norm :
    Primrec fun p : List (List QPair) × (ℕ × ℕ) ↦ qRowL1Norm p.1 p.2.1 p.2.2 := by
  let P := List (List QPair) × (ℕ × ℕ)
  have hentry : Primrec fun q : P × (QPair × ℕ) ↦ (q.1.1.getD q.1.2.2 []).getD q.2.2 (0, 1) :=
    (Primrec.list_getD ((0 : ℤ), (1 : ℕ))).comp
      ((Primrec.list_getD ([] : List QPair)).comp (Primrec.fst.comp Primrec.fst)
        (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
      (Primrec.snd.comp Primrec.snd)
  have hstep : Primrec fun q : P × (QPair × ℕ) ↦
      qAdd q.2.1 (qAbs ((q.1.1.getD q.1.2.2 []).getD q.2.2 (0, 1))) :=
    primrec_qAdd.comp (Primrec.fst.comp Primrec.snd) (primrec_qAbs.comp hentry)
  exact Primrec.list_foldl
    (Primrec.list_range.comp (Primrec.fst.comp Primrec.snd))
    (Primrec.const ((0 : ℤ), (1 : ℕ))) hstep.to₂

private lemma primrec_computeFinalBoxBound : Primrec₂ computeFinalBoxBound := by
  let P := List (List ℤ) × CompanionCert
  have hL : Primrec fun p : P ↦ p.1 := Primrec.fst
  have hn : Primrec fun p : P ↦ p.1.length := Primrec.list_length.comp hL
  have hv₀ : Primrec fun p : P ↦ p.2.1 := Primrec.fst.comp Primrec.snd
  have hfac : Primrec fun p : P ↦ p.2.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hb : Primrec fun p : P ↦ p.2.2.2.1.1.2 :=
    Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
  have hLe : Primrec fun p : P ↦ p.2.2.2.2.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))))
  have hr : Primrec fun p : P ↦ (nonOmittedCenters p.2.2.1).length :=
    Primrec.list_length.comp (primrec_nonOmittedCenters.comp hfac)
  have hΔ : Primrec fun p : P ↦
      (PaperLib.Matrix.listDet (PaperLib.Matrix.listKrylov p.1 p.2.1)).natAbs :=
    Computability.primrec_int_natAbs.comp
      (PaperLib.Matrix.primrec_listDet.comp (PaperLib.Matrix.primrec_listKrylov.comp hL hv₀))
  have hf : Primrec fun p : P ↦ factorProdPoly p.2.2.1 := primrec_factorProdPoly.comp hfac
  have hfr : Primrec fun p : P ↦ factorRedPoly p.2.2.1 := primrec_factorRedPoly.comp hfac
  have he : Primrec fun p : P ↦ factorMaxExp p.2.2.1 := primrec_factorMaxExp.comp hfac
  have hM : Primrec fun p : P ↦
      natPow (PaperLib.Matrix.listDet (PaperLib.Matrix.listKrylov p.1 p.2.1)).natAbs
        (p.1.length - 1) :=
    primrec_natPow.comp hΔ (Primrec.nat_sub.comp hn (Primrec.const 1))
  have hBroot : Primrec fun p : P ↦
      natPow (PaperLib.Matrix.listDet (PaperLib.Matrix.listKrylov p.1 p.2.1)).natAbs
        (p.1.length - 1) *
      natPow 3 (p.1.length * (nonOmittedCenters p.2.2.1).length * p.2.2.2.2.2.2.2) :=
    Primrec.nat_mul.comp hM
      (primrec_natPow.comp (Primrec.const 3)
        (Primrec.nat_mul.comp (Primrec.nat_mul.comp hn hr) hLe))
  have hB₀ : Primrec fun p : P ↦
      lagrangeBoundL (factorRedPoly p.2.2.1) p.2.2.2.1.1.2
        (natPow (PaperLib.Matrix.listDet (PaperLib.Matrix.listKrylov p.1 p.2.1)).natAbs
          (p.1.length - 1) *
        natPow 3 (p.1.length * (nonOmittedCenters p.2.2.1).length * p.2.2.2.2.2.2.2)) :=
    primrec_lagrangeBoundL.comp (Primrec.pair (Primrec.pair hfr hb) hBroot)
  have hB₁ : Primrec fun p : P ↦
      nilpotentBoundL (factorProdPoly p.2.2.1) (factorRedPoly p.2.2.1)
        (factorMaxExp p.2.2.1)
        (natPow (PaperLib.Matrix.listDet (PaperLib.Matrix.listKrylov p.1 p.2.1)).natAbs
          (p.1.length - 1))
        (lagrangeBoundL (factorRedPoly p.2.2.1) p.2.2.2.1.1.2
          (natPow (PaperLib.Matrix.listDet (PaperLib.Matrix.listKrylov p.1 p.2.1)).natAbs
            (p.1.length - 1) *
          natPow 3 (p.1.length * (nonOmittedCenters p.2.2.1).length * p.2.2.2.2.2.2.2))) :=
    primrec_nilpotentBoundL.comp (Primrec.pair (Primrec.pair hf hfr)
      (Primrec.pair he (Primrec.pair hM hB₀)))
  have hMA : Primrec fun p : P ↦ matNormInfL p.1 := primrec_matNormInfL.comp hL
  have hMv₀ : Primrec fun p : P ↦ polyNormInfL p.2.1 := primrec_polyNormInfL.comp hv₀
  exact Primrec₂.mk <| Primrec.nat_mul.comp
    (Primrec.nat_mul.comp (Primrec.nat_mul.comp hn hB₁)
      (primrec_natPow.comp
        (primrec_natMax.comp (Primrec.const 1) (Primrec.nat_mul.comp hn hMA)) hn))
    hMv₀

private lemma computablePred_or {α : Type*} [Primcodable α] {p q : α → Prop}
    (hp : ComputablePred p) (hq : ComputablePred q) :
    ComputablePred fun a ↦ p a ∨ q a :=
  (hp.not.and hq.not).not.of_eq fun _ ↦ by tauto

private lemma computablePred_comp {α β : Type*} [Primcodable α] [Primcodable β]
    {p : β → Prop} {f : α → β} (hp : ComputablePred p) (hf : Computable f) :
    ComputablePred fun a ↦ p (f a) := by
  obtain ⟨g, hg, hpg⟩ := ComputablePred.computable_iff.mp hp
  refine ComputablePred.computable_iff.mpr ⟨fun a ↦ g (f a), hg.comp hf, ?_⟩
  funext a
  exact congrFun hpg (f a)

private lemma computablePred_imp {α : Type*} [Primcodable α] {p q : α → Prop}
    (hp : ComputablePred p) (hq : ComputablePred q) :
    ComputablePred fun a ↦ p a → q a :=
  (computablePred_or hp.not hq).of_eq fun _ ↦ imp_iff_not_or.symm

private lemma computablePred_factorCertValid : ComputablePred FactorCertValid := by
  have hp : Primrec fun fc : FactorCert ↦ fc.1.1 := Primrec.fst.comp Primrec.fst
  have he : Primrec fun fc : FactorCert ↦ fc.1.2 := Primrec.snd.comp Primrec.fst
  have hδ : Primrec fun fc : FactorCert ↦ fc.2.1 := Primrec.fst.comp Primrec.snd
  have hre : Primrec fun fc : FactorCert ↦ fc.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hcx : Primrec fun fc : FactorCert ↦ fc.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hd : Primrec fun fc : FactorCert ↦ fc.1.1.length - 1 :=
    Primrec.nat_sub.comp (Primrec.list_length.comp hp) (Primrec.const 1)
  have h1 : ComputablePred fun fc : FactorCert ↦ 2 ≤ fc.1.1.length :=
    (Primrec.nat_le.comp (Primrec.const 2) (Primrec.list_length.comp hp)).computablePred
  have h2 : ComputablePred fun fc : FactorCert ↦ fc.1.1.getD (fc.1.1.length - 1) 0 = 1 :=
    (Primrec.eq.comp
      ((Primrec.list_getD (0 : ℤ)).comp hp hd) (Primrec.const (1 : ℤ))).computablePred
  have h3 : ComputablePred fun fc : FactorCert ↦ 1 ≤ fc.1.2 :=
    (Primrec.nat_le.comp (Primrec.const 1) he).computablePred
  have h4 : ComputablePred fun fc : FactorCert ↦ qValid fc.2.1 :=
    (primrecPred_qValid.comp hδ).computablePred
  have h5 : ComputablePred fun fc : FactorCert ↦ qLt (0, 1) fc.2.1 :=
    (primrecRel_qLt.comp (Primrec.const ((0 : ℤ), (1 : ℕ))) hδ).computablePred
  have h6 : ComputablePred fun fc : FactorCert ↦ qLe fc.2.1 (1, 1) :=
    (primrecRel_qLe.comp hδ (Primrec.const ((1 : ℤ), (1 : ℕ)))).computablePred
  have h7 : ComputablePred fun fc : FactorCert ↦ ∀ x ∈ fc.2.2.1, qValid x :=
    PaperLib.Matrix.computablePred_forall_mem_list hre.to_comp
      (primrecPred_qValid.comp Primrec.snd).computablePred
  have h8 : ComputablePred fun fc : FactorCert ↦
      ∀ w ∈ fc.2.2.2, cqValid w ∧ qLe fc.2.1 w.2 :=
    PaperLib.Matrix.computablePred_forall_mem_list hcx.to_comp
      ((primrecPred_cqValid.comp Primrec.snd).and
        (primrecRel_qLe.comp (hδ.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))).computablePred
  have h9 : ComputablePred fun fc : FactorCert ↦
      fc.2.2.1.length + 2 * fc.2.2.2.length = fc.1.1.length - 1 :=
    (Primrec.eq.comp
      (Primrec.nat_add.comp (Primrec.list_length.comp hre)
        (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.list_length.comp hcx))) hd).computablePred
  have h10 : ComputablePred fun fc : FactorCert ↦ 1 ≤ fc.2.2.1.length + fc.2.2.2.length :=
    (Primrec.nat_le.comp (Primrec.const 1)
      (Primrec.nat_add.comp (Primrec.list_length.comp hre)
        (Primrec.list_length.comp hcx))).computablePred
  have hsep_in : ComputablePred fun q : (FactorCert × ℕ) × ℕ ↦
      q.1.2 < q.2 →
        qLe (qMul (4, 1) (qMul q.1.1.2.1 q.1.1.2.1))
          (cqNormSq (cqSub ((factorAllCenters q.1.1).getD q.1.2 (cqOfInt 0))
            ((factorAllCenters q.1.1).getD q.2 (cqOfInt 0)))) :=
    computablePred_imp
      (Primrec.nat_lt.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).computablePred
      (primrecRel_qLe.comp
        (primrec_qMul.comp (Primrec.const ((4 : ℤ), (1 : ℕ)))
          (primrec_qMul.comp (hδ.comp (Primrec.fst.comp Primrec.fst))
            (hδ.comp (Primrec.fst.comp Primrec.fst))))
        (primrec_cqNormSq.comp
          (primrec_cqSub.comp
            ((Primrec.list_getD (cqOfInt 0)).comp
              (primrec_factorAllCenters.comp (Primrec.fst.comp Primrec.fst))
              (Primrec.snd.comp Primrec.fst))
            ((Primrec.list_getD (cqOfInt 0)).comp
              (primrec_factorAllCenters.comp (Primrec.fst.comp Primrec.fst))
              Primrec.snd)))).computablePred
  have h11 : ComputablePred fun fc : FactorCert ↦
      ∀ i ∈ List.range (fc.1.1.length - 1), ∀ j ∈ List.range (fc.1.1.length - 1),
        i < j → qLe (qMul (4, 1) (qMul fc.2.1 fc.2.1))
          (cqNormSq (cqSub ((factorAllCenters fc).getD i (cqOfInt 0))
            ((factorAllCenters fc).getD j (cqOfInt 0)))) :=
    PaperLib.Matrix.computablePred_forall_mem_list (Primrec.list_range.comp hd).to_comp
      (PaperLib.Matrix.computablePred_forall_mem_list
        (Primrec.list_range.comp (hd.comp Primrec.fst)).to_comp hsep_in)
  have h12 : ComputablePred fun fc : FactorCert ↦
      ∀ c ∈ factorAllCenters fc,
        qLt (cqNormSq (polyEvalCQ fc.1.1 c)) (qPow (qMul fc.2.1 fc.2.1) (fc.1.1.length - 1)) :=
    PaperLib.Matrix.computablePred_forall_mem_list primrec_factorAllCenters.to_comp
      (primrecRel_qLt.comp
        (primrec_cqNormSq.comp (primrec_polyEvalCQ.comp (hp.comp Primrec.fst) Primrec.snd))
        (primrec_qPow.comp (primrec_qMul.comp (hδ.comp Primrec.fst) (hδ.comp Primrec.fst))
          (hd.comp Primrec.fst))).computablePred
  exact h1.and (h2.and (h3.and (h4.and (h5.and (h6.and (h7.and (h8.and
    (h9.and (h10.and (h11.and h12))))))))))

private lemma computablePred_logEntryValid :
    ComputablePred fun p : (PolyList × CQPair × QPair × ℕ × ℕ) × LogEntryCert ↦
      LogEntryValid p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2 p.2 := by
  let P := (PolyList × CQPair × QPair × ℕ × ℕ) × LogEntryCert
  have hu : Primrec fun p : P ↦ p.1.1 := Primrec.fst.comp Primrec.fst
  have hc : Primrec fun p : P ↦ p.1.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hδ : Primrec fun p : P ↦ p.1.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hR : Primrec fun p : P ↦ p.1.2.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
  have hLe : Primrec fun p : P ↦ p.1.2.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
  have hrLo : Primrec fun p : P ↦ p.2.1.1 := Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
  have hrHi : Primrec fun p : P ↦ p.2.1.2 := Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
  have hlLo : Primrec fun p : P ↦ p.2.2.1.1 :=
    Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
  have hlHi : Primrec fun p : P ↦ p.2.2.1.2 :=
    Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
  have hN : Primrec fun p : P ↦ p.2.2.2 := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hlip : Primrec fun p : P ↦ qMul (qNat (polyLipBoundL p.1.1 p.1.2.2.2.1)) p.1.2.2.1 :=
    primrec_qMul.comp (primrec_qNat.comp (primrec_polyLipBoundL.comp hu hR)) hδ
  have hev : Primrec fun p : P ↦ cqNormSq (polyEvalCQ p.1.1 p.1.2.1) :=
    primrec_cqNormSq.comp (primrec_polyEvalCQ.comp hu hc)
  have hloSub : Primrec fun p : P ↦ qSub (1, 1) (qDivN p.2.2.1.1 p.2.2.2) :=
    primrec_qSub.comp (Primrec.const ((1 : ℤ), (1 : ℕ))) (primrec_qDivN.comp hlLo hN)
  have hhiAdd : Primrec fun p : P ↦ qAdd (1, 1) (qDivN p.2.2.1.2 p.2.2.2) :=
    primrec_qAdd.comp (Primrec.const ((1 : ℤ), (1 : ℕ))) (primrec_qDivN.comp hlHi hN)
  refine ((primrecPred_qValid.comp hrLo).and
    ((primrecRel_qLt.comp (Primrec.const ((0 : ℤ), (1 : ℕ))) hrLo).and
    ((primrecPred_qValid.comp hrHi).and
    ((primrecPred_qValid.comp hlLo).and
    ((primrecPred_qValid.comp hlHi).and
    ((Primrec.nat_le.comp (Primrec.const 1) hN).and
    ((primrecRel_qLe.comp
        (primrec_qMul.comp (primrec_qAdd.comp hrLo hlip) (primrec_qAdd.comp hrLo hlip)) hev).and
    ((primrecRel_qLe.comp hlip hrHi).and
    ((primrecRel_qLe.comp hev
        (primrec_qMul.comp (primrec_qSub.comp hrHi hlip) (primrec_qSub.comp hrHi hlip))).and
    ((primrecRel_qLt.comp (Primrec.const ((0 : ℤ), (1 : ℕ))) hloSub).and
    ((primrecRel_qLe.comp (Primrec.const ((1 : ℤ), (1 : ℕ)))
        (primrec_qMul.comp hrLo (primrec_qPow.comp hloSub hN))).and
    ((primrecRel_qLe.comp (Primrec.const ((0 : ℤ), (1 : ℕ))) hhiAdd).and
    ((primrecRel_qLe.comp hrHi (primrec_qPow.comp hhiAdd hN)).and
    ((primrecRel_qLe.comp (primrec_qAbs.comp hlLo) (primrec_qNat.comp hLe)).and
    (primrecRel_qLe.comp (primrec_qAbs.comp hlHi)
      (primrec_qNat.comp hLe)))))))))))))))).computablePred

private lemma computablePred_invCertValid :
    ComputablePred fun p : (ℕ × List (List LogEntryCert)) × InvCert ↦
      InvCertValid p.1.1 p.1.2 p.2 := by
  let P := (ℕ × List (List LogEntryCert)) × InvCert
  have hr : Primrec fun p : P ↦ p.1.1 := Primrec.fst.comp Primrec.fst
  have hlb : Primrec fun p : P ↦ p.1.2 := Primrec.snd.comp Primrec.fst
  have hQ : Primrec fun p : P ↦ p.2.1.1 := Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
  have hQi : Primrec fun p : P ↦ p.2.1.2 := Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
  have hε : Primrec fun p : P ↦ p.2.2 := Primrec.snd.comp Primrec.snd
  have h1 : ComputablePred fun p : P ↦ qValid p.2.2 := (primrecPred_qValid.comp hε).computablePred
  have h2 : ComputablePred fun p : P ↦ qLt (0, 1) p.2.2 :=
    (primrecRel_qLt.comp (Primrec.const ((0 : ℤ), (1 : ℕ))) hε).computablePred
  have h3 : ComputablePred fun p : P ↦ p.2.1.1.length = p.1.1 :=
    (Primrec.eq.comp (Primrec.list_length.comp hQ) hr).computablePred
  have h4 : ComputablePred fun p : P ↦ p.2.1.2.length = p.1.1 :=
    (Primrec.eq.comp (Primrec.list_length.comp hQi) hr).computablePred
  have hrowValid : ComputablePred fun q : P × List QPair ↦
      q.2.length = q.1.1.1 ∧ ∀ x ∈ q.2, qValid x :=
    (Primrec.eq.comp
      (Primrec.list_length.comp Primrec.snd) (hr.comp Primrec.fst)).computablePred.and
      (PaperLib.Matrix.computablePred_forall_mem_list Computable.snd
        (primrecPred_qValid.comp Primrec.snd).computablePred)
  have h5 : ComputablePred fun p : P ↦ ∀ row ∈ p.2.1.1, row.length = p.1.1 ∧ ∀ x ∈ row, qValid x :=
    PaperLib.Matrix.computablePred_forall_mem_list hQ.to_comp hrowValid
  have h6 : ComputablePred fun p : P ↦ ∀ row ∈ p.2.1.2, row.length = p.1.1 ∧ ∀ x ∈ row, qValid x :=
    PaperLib.Matrix.computablePred_forall_mem_list hQi.to_comp hrowValid
  have hprod_in : ComputablePred fun q : (P × ℕ) × ℕ ↦
      qEq (qMatMulEntry q.1.1.2.1.2 q.1.1.2.1.1 q.1.1.1.1 q.1.2 q.2)
        (if q.1.2 = q.2 then (1, 1) else (0, 1)) :=
    (primrecRel_qEq.comp
      (primrec_qMatMulEntry.comp
        (Primrec.pair
          (Primrec.pair (hQi.comp (Primrec.fst.comp Primrec.fst))
            (hQ.comp (Primrec.fst.comp Primrec.fst)))
          (Primrec.pair (hr.comp (Primrec.fst.comp Primrec.fst))
            (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd))))
      (Primrec.ite (Primrec.eq.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
        (Primrec.const ((1 : ℤ), (1 : ℕ)))
        (Primrec.const ((0 : ℤ), (1 : ℕ))))).computablePred
  have h7 : ComputablePred fun p : P ↦
      ∀ i ∈ List.range p.1.1, ∀ j ∈ List.range p.1.1,
        qEq (qMatMulEntry p.2.1.2 p.2.1.1 p.1.1 i j) (if i = j then (1, 1) else (0, 1)) :=
    PaperLib.Matrix.computablePred_forall_mem_list (Primrec.list_range.comp hr).to_comp
      (PaperLib.Matrix.computablePred_forall_mem_list
        (Primrec.list_range.comp (hr.comp Primrec.fst)).to_comp hprod_in)
  let defLE : LogEntryCert := (((1, 1), (1, 1)), ((0, 1), (0, 1)), 1)
  have hle_get : Primrec fun q : (P × ℕ) × ℕ ↦
      ((q.1.1.1.2.getD q.1.2 []).getD q.2 defLE) :=
    (Primrec.list_getD defLE).comp
      ((Primrec.list_getD ([] : List LogEntryCert)).comp
        (hlb.comp (Primrec.fst.comp Primrec.fst)) (Primrec.snd.comp Primrec.fst))
      Primrec.snd
  have hq_get : Primrec fun q : (P × ℕ) × ℕ ↦
      ((q.1.1.2.1.1.getD q.1.2 []).getD q.2 (0, 1)) :=
    (Primrec.list_getD ((0 : ℤ), (1 : ℕ))).comp
      ((Primrec.list_getD ([] : List QPair)).comp
        (hQ.comp (Primrec.fst.comp Primrec.fst)) (Primrec.snd.comp Primrec.fst))
      Primrec.snd
  have herr_in : ComputablePred fun q : (P × ℕ) × ℕ ↦
      let le := (q.1.1.1.2.getD q.1.2 []).getD q.2 defLE
      let qij := (q.1.1.2.1.1.getD q.1.2 []).getD q.2 (0, 1)
      qLe (qAbs (qSub le.2.1.1 qij)) q.1.1.2.2 ∧ qLe (qAbs (qSub le.2.1.2 qij)) q.1.1.2.2 :=
    ((primrecRel_qLe.comp
        (primrec_qAbs.comp (primrec_qSub.comp
          (Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp hle_get))) hq_get))
        (hε.comp (Primrec.fst.comp Primrec.fst))).and
      (primrecRel_qLe.comp
        (primrec_qAbs.comp (primrec_qSub.comp
          (Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp hle_get))) hq_get))
        (hε.comp (Primrec.fst.comp Primrec.fst)))).computablePred
  have h8 : ComputablePred fun p : P ↦
      ∀ i ∈ List.range p.1.1, ∀ j ∈ List.range p.1.1,
        let le := (p.1.2.getD i []).getD j defLE
        let qij := (p.2.1.1.getD i []).getD j (0, 1)
        qLe (qAbs (qSub le.2.1.1 qij)) p.2.2 ∧ qLe (qAbs (qSub le.2.1.2 qij)) p.2.2 :=
    PaperLib.Matrix.computablePred_forall_mem_list (Primrec.list_range.comp hr).to_comp
      (PaperLib.Matrix.computablePred_forall_mem_list
        (Primrec.list_range.comp (hr.comp Primrec.fst)).to_comp herr_in)
  have h9 : ComputablePred fun p : P ↦
      ∀ i ∈ List.range p.1.1,
        qLt (qMul (qMul (qNat p.1.1) p.2.2) (qRowL1Norm p.2.1.2 p.1.1 i)) (1, 1) :=
    PaperLib.Matrix.computablePred_forall_mem_list (Primrec.list_range.comp hr).to_comp
      (primrecRel_qLt.comp
        (primrec_qMul.comp
          (primrec_qMul.comp (primrec_qNat.comp (hr.comp Primrec.fst)) (hε.comp Primrec.fst))
          (primrec_qRowL1Norm.comp
            (Primrec.pair (hQi.comp Primrec.fst)
              (Primrec.pair (hr.comp Primrec.fst) Primrec.snd))))
        (Primrec.const ((1 : ℤ), (1 : ℕ)))).computablePred
  exact h1.and (h2.and (h3.and (h4.and (h5.and (h6.and (h7.and (h8.and h9)))))))

private lemma primrec_listSumNat : Primrec (List.sum : List ℕ → ℕ) :=
  (Primrec.list_foldl Primrec.id (Primrec.const 0)
    (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂).of_eq
    fun l ↦ by
      have h := foldl_add_nat_eq_sum l id 0
      simpa using h

/-- `CertValid` is a computable predicate on `(L, cert)`. -/
theorem computablePred_certValid :
    ComputablePred fun p : List (List ℤ) × CompanionCert ↦ CertValid p.1 p.2 := by
  let P := List (List ℤ) × CompanionCert
  have hL : Primrec fun p : P ↦ p.1 := Primrec.fst
  have hn : Primrec fun p : P ↦ p.1.length := Primrec.list_length.comp hL
  have hv₀ : Primrec fun p : P ↦ p.2.1 := Primrec.fst.comp Primrec.snd
  have hfac : Primrec fun p : P ↦ p.2.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have ha : Primrec fun p : P ↦ p.2.2.2.1.1.1 :=
    Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
  have hb : Primrec fun p : P ↦ p.2.2.2.1.1.2 :=
    Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
  have hc : Primrec fun p : P ↦ p.2.2.2.1.2 :=
    Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  have hu : Primrec fun p : P ↦ p.2.2.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  have hlb : Primrec fun p : P ↦ p.2.2.2.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
      (Primrec.snd.comp Primrec.snd))))
  have hic : Primrec fun p : P ↦ p.2.2.2.2.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))))
  have hLe : Primrec fun p : P ↦ p.2.2.2.2.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))))
  have hf : Primrec fun p : P ↦ factorProdPoly p.2.2.1 := primrec_factorProdPoly.comp hfac
  have hfr : Primrec fun p : P ↦ factorRedPoly p.2.2.1 := primrec_factorRedPoly.comp hfac
  have hpl : Primrec fun p : P ↦ nonOmittedCenters p.2.2.1 := primrec_nonOmittedCenters.comp hfac
  have hr : Primrec fun p : P ↦ (nonOmittedCenters p.2.2.1).length :=
    Primrec.list_length.comp hpl
  have hB : Primrec fun p : P ↦ computeFinalBoxBound p.1 p.2 :=
    primrec_computeFinalBoxBound.comp Primrec.fst Primrec.snd
  have c1 : ComputablePred fun p : P ↦ PaperLib.Matrix.IsUnimodularList p.1 :=
    (PaperLib.Matrix.primrecPred_isUnimodularList.comp hL).computablePred
  have c2 : ComputablePred fun p : P ↦ 1 ≤ p.1.length :=
    (Primrec.nat_le.comp (Primrec.const 1) hn).computablePred
  have c3 : ComputablePred fun p : P ↦ p.2.1.length = p.1.length :=
    (Primrec.eq.comp (Primrec.list_length.comp hv₀) hn).computablePred
  have c4 : ComputablePred fun p : P ↦
      PaperLib.Matrix.listDet (PaperLib.Matrix.listKrylov p.1 p.2.1) ≠ 0 :=
    (Primrec.eq.comp (PaperLib.Matrix.primrec_listDet.comp
      (PaperLib.Matrix.primrec_listKrylov.comp hL hv₀)) (Primrec.const (0 : ℤ))).not.computablePred
  have c5 : ComputablePred fun p : P ↦ 1 ≤ p.2.2.1.length :=
    (Primrec.nat_le.comp (Primrec.const 1) (Primrec.list_length.comp hfac)).computablePred
  have c6 : ComputablePred fun p : P ↦ ∀ fc ∈ p.2.2.1, FactorCertValid fc :=
    PaperLib.Matrix.computablePred_forall_mem_list hfac.to_comp
      (computablePred_comp computablePred_factorCertValid Computable.snd)
  have c7 : ComputablePred fun p : P ↦
      (p.2.2.1.map fun fc ↦ (fc.1.1.length - 1) * fc.1.2).sum = p.1.length :=
    (Primrec.eq.comp
      (primrec_listSumNat.comp
        (Primrec.list_map hfac
          (Primrec.nat_mul.comp
            (Primrec.nat_sub.comp (Primrec.list_length.comp
              (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))) (Primrec.const 1))
            (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))).to₂)) hn).computablePred
  have c8 : ComputablePred fun p : P ↦
      ∀ k ∈ List.range p.1.length,
        signPow p.1.length *
          PaperLib.Matrix.listDet (PaperLib.Matrix.listShiftDiag p.1 (Int.ofNat k)) =
          polyEvalZ (factorProdPoly p.2.2.1) (Int.ofNat k) :=
    PaperLib.Matrix.computablePred_forall_mem_list (Primrec.list_range.comp hn).to_comp
      (Primrec.eq.comp
        (Computability.primrec_int_mul.comp (primrec_signPow.comp (hn.comp Primrec.fst))
          (PaperLib.Matrix.primrec_listDet.comp
            (PaperLib.Matrix.primrec_listShiftDiag.comp (hL.comp Primrec.fst)
              (Computability.primrec_int_ofNat.comp Primrec.snd))))
        (primrec_polyEvalZ.comp (hf.comp Primrec.fst)
          (Computability.primrec_int_ofNat.comp Primrec.snd))).computablePred
  have c9 : ComputablePred fun p : P ↦ 1 ≤ p.2.2.2.1.2 :=
    (Primrec.nat_le.comp (Primrec.const 1) hc).computablePred
  have c10 : ComputablePred fun p : P ↦
      polyEqL (polyAddL (polyMulL p.2.2.2.1.1.1 (factorRedPoly p.2.2.1))
        (polyMulL p.2.2.2.1.1.2 (polyDerivL (factorRedPoly p.2.2.1))))
        [Int.ofNat p.2.2.2.1.2] :=
    computablePred_comp computablePred_polyEqL
      (Primrec.pair
        (primrec_polyAddL.comp (primrec_polyMulL.comp ha hfr)
          (primrec_polyMulL.comp hb (primrec_polyDerivL.comp hfr)))
        (Primrec.list_cons.comp (Computability.primrec_int_ofNat.comp hc)
          (Primrec.const ([] : PolyList)))).to_comp
  have c11 : ComputablePred fun p : P ↦ p.2.2.2.2.1.length = (nonOmittedCenters p.2.2.1).length :=
    (Primrec.eq.comp (Primrec.list_length.comp hu) hr).computablePred
  have c12 : ComputablePred fun p : P ↦
      ∀ uvq ∈ p.2.2.2.2.1,
        polyEqL (polyMulL uvq.1 uvq.2.1)
          (polyAddL [1] (polyMulL uvq.2.2 (factorProdPoly p.2.2.1))) :=
    PaperLib.Matrix.computablePred_forall_mem_list hu.to_comp
      (computablePred_comp computablePred_polyEqL
        (Primrec.pair
          (primrec_polyMulL.comp (Primrec.fst.comp Primrec.snd)
            (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
          (primrec_polyAddL.comp (Primrec.const ([1] : PolyList))
            (primrec_polyMulL.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
              (hf.comp Primrec.fst)))).to_comp)
  have c13 : ComputablePred fun p : P ↦
      p.2.2.2.2.2.1.length = (nonOmittedCenters p.2.2.1).length :=
    (Primrec.eq.comp (Primrec.list_length.comp hlb) hr).computablePred
  have c14 : ComputablePred fun p : P ↦
      ∀ row ∈ p.2.2.2.2.2.1, row.length = (nonOmittedCenters p.2.2.1).length :=
    PaperLib.Matrix.computablePred_forall_mem_list hlb.to_comp
      (Primrec.eq.comp (Primrec.list_length.comp Primrec.snd) (hr.comp Primrec.fst)).computablePred
  let defLE : LogEntryCert := (((1, 1), (1, 1)), ((0, 1), (0, 1)), 1)
  have hlog_in : ComputablePred fun q : (P × ℕ) × ℕ ↦
      let u := (q.1.1.2.2.2.2.1.getD q.1.2 ([], [], [])).1
      let pl := (nonOmittedCenters q.1.1.2.2.1).getD q.2 (cqOfInt 0, (1, 1), 2)
      let le := (q.1.1.2.2.2.2.2.1.getD q.1.2 []).getD q.2 defLE
      LogEntryValid u pl.1 pl.2.1 pl.2.2 q.1.1.2.2.2.2.2.2.2 le := by
    have h1 : Primrec fun q : (P × ℕ) × ℕ ↦ (q.1.1.2.2.2.2.1.getD q.1.2 ([], [], [])).1 :=
      Primrec.fst.comp ((Primrec.list_getD (([] : PolyList), ([] : PolyList), ([] : PolyList))).comp
        (hu.comp (Primrec.fst.comp Primrec.fst)) (Primrec.snd.comp Primrec.fst))
    have h2 : Primrec fun q : (P × ℕ) × ℕ ↦
        (nonOmittedCenters q.1.1.2.2.1).getD q.2 (cqOfInt 0, (1, 1), 2) :=
      (Primrec.list_getD (cqOfInt 0, ((1 : ℤ), (1 : ℕ)), (2 : ℕ))).comp
        (hpl.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd
    have h3 : Primrec fun q : (P × ℕ) × ℕ ↦
        (q.1.1.2.2.2.2.2.1.getD q.1.2 []).getD q.2 defLE :=
      (Primrec.list_getD defLE).comp
        ((Primrec.list_getD ([] : List LogEntryCert)).comp
          (hlb.comp (Primrec.fst.comp Primrec.fst)) (Primrec.snd.comp Primrec.fst))
        Primrec.snd
    exact computablePred_comp computablePred_logEntryValid
      (Primrec.pair
        (Primrec.pair h1 (Primrec.pair (Primrec.fst.comp h2)
          (Primrec.pair (Primrec.fst.comp (Primrec.snd.comp h2))
            (Primrec.pair (Primrec.snd.comp (Primrec.snd.comp h2))
              (hLe.comp (Primrec.fst.comp Primrec.fst)))))) h3).to_comp
  have c15 : ComputablePred fun p : P ↦
      ∀ i ∈ List.range (nonOmittedCenters p.2.2.1).length,
        ∀ j ∈ List.range (nonOmittedCenters p.2.2.1).length,
          let u := (p.2.2.2.2.1.getD i ([], [], [])).1
          let pl := (nonOmittedCenters p.2.2.1).getD j (cqOfInt 0, (1, 1), 2)
          let le := (p.2.2.2.2.2.1.getD i []).getD j defLE
          LogEntryValid u pl.1 pl.2.1 pl.2.2 p.2.2.2.2.2.2.2 le :=
    PaperLib.Matrix.computablePred_forall_mem_list (Primrec.list_range.comp hr).to_comp
      (PaperLib.Matrix.computablePred_forall_mem_list
        (Primrec.list_range.comp (hr.comp Primrec.fst)).to_comp hlog_in)
  have c16 : ComputablePred fun p : P ↦
      InvCertValid (nonOmittedCenters p.2.2.1).length p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 :=
    computablePred_comp computablePred_invCertValid (Primrec.pair (Primrec.pair hr hlb) hic).to_comp
  have hbox : Computable fun p : P ↦
      PaperLib.Matrix.listBox (-(Int.ofNat (computeFinalBoxBound p.1 p.2)))
        (2 * computeFinalBoxBound p.1 p.2 + 1) p.1.length :=
    (PaperLib.Matrix.primrec_listBox.comp
      (Primrec.pair
        (Primrec.pair (Computability.primrec_int_neg.comp (Computability.primrec_int_ofNat.comp hB))
          (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) hB)))
        hn)).to_comp
  have hdet_ne : ComputablePred fun q : P × List ℤ ↦
      PaperLib.Matrix.listDet (PaperLib.Matrix.listKrylov q.1.1 q.2) ≠ 1 ∧
        PaperLib.Matrix.listDet (PaperLib.Matrix.listKrylov q.1.1 q.2) ≠ -1 := by
    have hd : Primrec fun q : P × List ℤ ↦
        PaperLib.Matrix.listDet (PaperLib.Matrix.listKrylov q.1.1 q.2) :=
      PaperLib.Matrix.primrec_listDet.comp
        (PaperLib.Matrix.primrec_listKrylov.comp (hL.comp Primrec.fst) Primrec.snd)
    exact ((Primrec.eq.comp hd (Primrec.const (1 : ℤ))).not.and
      (Primrec.eq.comp hd (Primrec.const (-1 : ℤ))).not).computablePred
  have c17 : ComputablePred fun p : P ↦
      ∀ v ∈ PaperLib.Matrix.listBox (-(Int.ofNat (computeFinalBoxBound p.1 p.2)))
          (2 * computeFinalBoxBound p.1 p.2 + 1) p.1.length,
        PaperLib.Matrix.listDet (PaperLib.Matrix.listKrylov p.1 v) ≠ 1 ∧
          PaperLib.Matrix.listDet (PaperLib.Matrix.listKrylov p.1 v) ≠ -1 :=
    PaperLib.Matrix.computablePred_forall_mem_list hbox hdet_ne
  exact c1.and (c2.and (c3.and (c4.and (c5.and (c6.and (c7.and (c8.and
    (c9.and (c10.and (c11.and (c12.and (c13.and (c14.and (c15.and (c16.and c17)))))))))))))))

/-- Existence of a valid `CompanionCert` for a list-encoded matrix `L` is recursively enumerable
(`REPred`). -/
theorem rePred_exists_certValid :
    REPred fun L : List (List ℤ) ↦ ∃ cert : CompanionCert, CertValid L cert := by
  have hcomp : ComputablePred fun r : (List (List ℤ) × ℕ) × CompanionCert ↦
      CertValid r.1.1 r.2 :=
    computablePred_comp computablePred_certValid
      (Computable.pair (Computable.fst.comp Computable.fst) Computable.snd)
  have hdec : ComputablePred fun q : List (List ℤ) × ℕ ↦
      ∃ cert : CompanionCert, Encodable.decode q.2 = some cert ∧ CertValid q.1 cert :=
    ComputablePred.exists_eq_some_and (Computable.decode.comp Computable.snd) hcomp
  refine (ComputablePred.rePred_exists
    (p := fun L k ↦ ∃ cert : CompanionCert, Encodable.decode k = some cert ∧ CertValid L cert)
    hdec).of_eq fun L ↦ ?_
  constructor
  · rintro ⟨k, cert, _, h⟩; exact ⟨cert, h⟩
  · rintro ⟨cert, h⟩; exact ⟨Encodable.encode cert, cert, Encodable.encodek cert, h⟩

/-- The empty factor list has no non-omitted centers. -/
@[simp] theorem nonOmittedCenters_nil : nonOmittedCenters [] = [] := rfl

/-- Definitional expansion of `factorAllCenters`. -/
theorem factorAllCenters_def (fc : FactorCert) :
    factorAllCenters fc = fc.2.2.1.map cqOfReal ++ fc.2.2.2 ++ fc.2.2.2.map cqConj := rfl

/-- Definitional expansion of `nonOmittedCenters`. -/
theorem nonOmittedCenters_def (factors : List FactorCert) :
    nonOmittedCenters factors =
      (factors.map fun fc ↦
        ((fc.2.2.1.map cqOfReal ++ fc.2.2.2).tail).map fun c ↦
          (c, fc.2.1, 2 + polyNormInfL fc.1.1)).flatten := rfl

/-- Definitional expansion of `factorProdPoly`. -/
theorem factorProdPoly_def (factors : List FactorCert) :
    factorProdPoly factors = polyProdL (factors.map fun fc ↦ polyPowL fc.1.1 fc.1.2) := rfl

/-- Definitional expansion of `factorRedPoly`. -/
theorem factorRedPoly_def (factors : List FactorCert) :
    factorRedPoly factors = polyProdL (factors.map fun fc ↦ fc.1.1) := rfl

/-- Definitional expansion of `qMatMulEntry`. -/
theorem qMatMulEntry_def (A B : List (List QPair)) (r i j : ℕ) :
    qMatMulEntry A B r i j =
      (List.range r).foldl
        (fun acc k ↦ qAdd acc (qMul ((A.getD i []).getD k (0, 1)) ((B.getD k []).getD j (0, 1))))
        (0, 1) := rfl

/-- Definitional expansion of `qRowL1Norm`. -/
theorem qRowL1Norm_def (A : List (List QPair)) (r i : ℕ) :
    qRowL1Norm A r i =
      (List.range r).foldl (fun acc k ↦ qAdd acc (qAbs ((A.getD i []).getD k (0, 1))))
        (0, 1) := rfl

/-- Definitional expansion of `computeFinalBoxBound`. -/
theorem computeFinalBoxBound_def (L : List (List ℤ)) (cert : CompanionCert) :
    computeFinalBoxBound L cert =
      let n := L.length
      let v₀ := cert.1
      let factors := cert.2.1
      let b := cert.2.2.1.1.2
      let L_entry := cert.2.2.2.2.2.2
      let r := (nonOmittedCenters factors).length
      let Δ := (PaperLib.Matrix.listDet (PaperLib.Matrix.listKrylov L v₀)).natAbs
      let f := factorProdPoly factors
      let fRed := factorRedPoly factors
      let eMax := factorMaxExp factors
      let M := natPow Δ (n - 1)
      let B_root := M * natPow 3 (n * r * L_entry)
      let B₀ := lagrangeBoundL fRed b B_root
      let B₁ := nilpotentBoundL f fRed eMax M B₀
      let M_A := matNormInfL L
      let M_v₀ := polyNormInfL v₀
      n * B₁ * natPow (max 1 (n * M_A)) n * M_v₀ := rfl

end CompanionCertPred

end PaperLib.FreeByCyclic
