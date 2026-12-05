module

public import PaperLib.Analysis.VonNeumannAlgebra.TypeClasses
public import PaperLib.Analysis.OperatorAlgebraClassification.FactorProjection

import PaperLib.Analysis.VonNeumannAlgebra.ProperlyInfiniteHalving
import PaperLib.Analysis.VonNeumannAlgebra.CentralTypeDecomposition
import PaperLib.Analysis.VonNeumannAlgebra.UnitaryBorelLog
import PaperLib.Analysis.OperatorAlgebraClassification.AbelianCorner
import PaperLib.Analysis.OperatorAlgebraClassification.NormalTrace
import PaperLib.Analysis.OperatorAlgebraClassification.TypeIIInftyPartition.CantorBernstein
import PaperLib.Analysis.OperatorAlgebraClassification.DixmierAverage
import Mathlib.Order.Zorn

/-!
# Monotone Subequivalence and Reducing Halving for Unitaries

Develops the projection-comparison and spectral-median machinery underlying Fillmore's theorem
(P. A. Fillmore, *On products of symmetries*, Canad. J. Math. 18 (1966), 897–900):

## Main results

* `PaperLib.VonNeumannAlgebra.murrayVonNeumannSubequiv_projSupFamily_of_monotone`: the supremum of
  a monotone increasing sequence of projections each Murray–von Neumann subequivalent to a fixed
  projection `A` is itself subequivalent to `A`.
* `PaperLib.VonNeumannAlgebra.exists_reducing_halving_of_isProperlyInfinite`: every unitary in a
  properly infinite concrete von Neumann algebra commutes with a projection `E` satisfying
  `E ~ 1 - E ~ 1`.
* `PaperLib.VonNeumannAlgebra.exists_countable_reducing_partition_of_isProperlyInfinite`: every
  unitary in a properly infinite concrete von Neumann algebra commutes with a countable orthogonal
  partition of unity `(f n)` with `f n ~ 1` for every `n`.

## References

* P. A. Fillmore, *On products of symmetries*, Canad. J. Math. 18 (1966), 897–900.
-/

open scoped ComplexOrder InnerProductSpace
open TauCeti StarProjection

namespace PaperLib.VonNeumannAlgebra

open _root_.VonNeumannAlgebra

public section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

local infix:50 " ≤ₚ " => ProjLe
local infix:50 " ≾ₘ " => MurrayVonNeumannSubequiv
local infix:50 " ~ₘ " => MurrayVonNeumannEquiv

private abbrev IsP {M : VonNeumannAlgebra H} (p : M) := IsStarProjection p

private abbrev IsCP {M : VonNeumannAlgebra H} (z : M) := IsCentralStarProjection z

/-! ### Section 1: Projection, Central, Corner, and Spectral Helpers -/

section Helpers

variable {M : VonNeumannAlgebra H}
private lemma pIdem {p : M} (hp : IsP p) : p * p = p := hp.isIdempotentElem.eq

private lemma pStar {p : M} (hp : IsP p) : star p = p := hp.isSelfAdjoint.star_eq

private lemma supP {ι : Type*} (p : ι → M) : IsP (projSupFamily p) :=
  isStarProjection_projSupFamily p

private lemma leSup {ι : Type*} (p : ι → M) (hp : ∀ i, IsP (p i)) (i : ι) :
    p i ≤ₚ projSupFamily p := projLe_projSupFamily p hp i

private lemma supLe {ι : Type*} {p : ι → M} {q : M} (hp : ∀ i, IsP (p i))
    (hq : IsP q) (h : ∀ i, p i ≤ₚ q) : projSupFamily p ≤ₚ q :=
  projSupFamily_projLe hp hq h

private lemma pLeOne {p : M} : p ≤ₚ (1 : M) := projLe_iff.mpr (mul_one p)

private lemma pLeZero {p : M} : p ≤ₚ (0 : M) ↔ p = 0 := by rw [projLe_iff, mul_zero]; exact eq_comm

private lemma orthSymm {p q : M} (hp : IsP p) (hq : IsP q)
    (h : p * q = 0) : q * p = 0 := mul_eq_zero_symm_of_isStarProjection hp hq h

private lemma pAddL {p q : M} (hp : IsP p) (h : p * q = 0) : p ≤ₚ p + q :=
  projLe_iff.mpr <| by rw [mul_add, pIdem hp, h, add_zero]

private lemma pAddR {p q : M} (hp : IsP p) (hq : IsP q) (h : p * q = 0) : q ≤ₚ p + q :=
  projLe_iff.mpr <| by rw [mul_add, orthSymm hp hq h, pIdem hq, zero_add]

private lemma pSubS {p q : M} (hq : IsP q) (h : p ≤ₚ q) : q - p ≤ₚ q :=
  projLe_iff.mpr <| by rw [sub_mul, pIdem hq, h.mul_eq]

private lemma pSubP {p q : M} (hp : IsP p) (hq : IsP q) (h : p ≤ₚ q) :
    IsP (q - p) := h.isStarProjection_sub hp hq

private lemma pAddLe {p q r : M} (hp : p ≤ₚ r) (hq : q ≤ₚ r) : p + q ≤ₚ r :=
  projLe_iff.mpr <| by rw [add_mul, hp.mul_eq, hq.mul_eq]

private lemma pSubLe {p q r : M} (hp : IsP p) (hq : IsP q)
    (hr : IsP r) (hpq : p ≤ₚ q) (hqr : q ≤ₚ r) : r - q ≤ₚ r - p := by
  rw [projLe_iff, mul_sub, sub_mul, sub_mul, pIdem hr, hqr.mul_eq,
    (hpq.trans hqr).mul_eq_right hp hr, hpq.mul_eq_right hp hq]; abel

private lemma orthLe {p q r s : M} (hq : IsP q) (hs : IsP s)
    (hpr : p ≤ₚ r) (hqs : q ≤ₚ s) (hrs : r * s = 0) : p * q = 0 := by
  rw [← hpr.mul_eq, ← hqs.mul_eq_right hq hs, mul_assoc p r, ← mul_assoc r, hrs]; simp

private lemma cOne : IsCP (1 : M) := isCentralStarProjection_one

private lemma c1Sub {z : M} (hz : IsCP z) : IsCP (1 - z) :=
  ⟨pSubP hz.1 (.one M) pLeOne, fun x ↦ by rw [mul_sub, sub_mul, mul_one, one_mul, hz.2 x]⟩

private lemma cMul {z w : M} (hz : IsCP z) (hw : IsCP w) : IsCP (z * w) :=
  ⟨hz.isStarProjection_mul hw.1,
   fun x ↦ by rw [← mul_assoc, hz.2 x, mul_assoc, hw.2 x, ← mul_assoc]⟩

private lemma cSub {z w : M} (hz : IsCP z) (hw : IsCP w) (hwz : w ≤ₚ z) : IsCP (z - w) :=
  ⟨pSubP hw.1 hz.1 hwz, fun x ↦ by rw [mul_sub, sub_mul, hz.2 x, hw.2 x]⟩

private lemma cAdd {z w : M} (hz : IsCP z) (hw : IsCP w) (hzw : z * w = 0) : IsCP (z + w) :=
  ⟨hz.1.add hw.1 hzw, fun x ↦ by rw [mul_add, add_mul, hz.2 x, hw.2 x]⟩

private lemma cMulP {z p : M} (hz : IsCP z) (hp : IsP p) :
    IsP (z * p) := hz.isStarProjection_mul hp

private lemma cMulLeR {z p : M} (_hz : IsCP z) (hp : IsP p) :
    z * p ≤ₚ p := projLe_iff.mpr <| by rw [mul_assoc, pIdem hp]

private lemma cMulLeL {z p : M} (hz : IsCP z) : z * p ≤ₚ z :=
  projLe_iff.mpr <| by rw [mul_assoc, hz.2 p, ← mul_assoc, pIdem hz.1]

private lemma cMulLe {z p q : M} (hz : IsCP z) (hpq : p ≤ₚ q) :
    z * p ≤ₚ z * q := projLe_iff.mpr <| by
  rw [← mul_assoc (z * p) z q, mul_assoc z p z, hz.2 p, ← mul_assoc z z p, pIdem hz.1,
    mul_assoc, hpq.mul_eq]

private lemma cMulMul {z : M} (hz : IsCP z) (a b : M) : (z * a) * (z * b) = z * (a * b) := by
  rw [mul_assoc z, ← mul_assoc a, hz.2 a, mul_assoc z, ← mul_assoc z, pIdem hz.1]

private lemma cOrth {c₁ c₂ a b : M} (hc₂ : IsCP c₂) (h12 : c₁ * c₂ = 0) :
    (c₁ * a) * (c₂ * b) = 0 := by
  rw [mul_assoc c₁, ← mul_assoc a, hc₂.2 a, mul_assoc c₂, ← mul_assoc c₁, h12, zero_mul]

private lemma cMulO {c₁ c₂ a b : M} (hc₂ : IsCP c₂) (hab : a * b = 0) :
    (c₁ * a) * (c₂ * b) = 0 := by
  rw [mul_assoc c₁, ← mul_assoc a, hc₂.2 a, mul_assoc c₂, ← mul_assoc c₁, hab, mul_zero]

private lemma commStar {U x : M} (hU : U ∈ unitary M) (h : Commute U x) : Commute (star U) x := by
  rw [Unitary.mem_iff] at hU; change star U * x = x * star U
  calc star U * x = star U * (x * U) * star U := by
        rw [mul_assoc (star U), mul_assoc, hU.2, mul_one]
    _ = (star U * U) * x * star U := by rw [← h.eq]; simp only [mul_assoc]
    _ = x * star U := by rw [hU.1, one_mul]

private lemma subOfLeSubLe {a b c d : M} (ha : IsP a) (hb : IsP b)
    (hc : IsP c) (hab : a ≤ₚ b) (hbc : b ≾ₘ c) (hcd : c ≤ₚ d) : a ≾ₘ d :=
  ((hab.murrayVonNeumannSubequiv ha).trans ha hb hbc).trans ha hc (hcd.murrayVonNeumannSubequiv hc)

private lemma eqOfLeEq {a b z : M} (ha : IsP a) (hb : IsP b)
    (hz : IsP z) (haz : a ≤ₚ z) (hba : b ≤ₚ a) (hbz : b ~ₘ z) : a ~ₘ z :=
  (murrayVonNeumannEquiv_of_projLe_of_projLe hz ha hb hba haz hbz.symm).symm

private lemma conjSubOfEq {p q r : M} (hp : IsP p) (hq : IsP q)
    (hr : IsP r) (hrp : r ≤ₚ p) (h : p ~ₘ q) :
    ∃ r' : M, IsP r' ∧ r' ≤ₚ q ∧ r ~ₘ r' ∧ p - r ~ₘ q - r' := by
  let v := h.normalizedWitness; have hs := h.star_normalizedWitness_mul_self hp hq
  have hg := h.normalizedWitness_mul_star_self hp hq; have hrw : r ≤ₚ star v * v := hs.symm ▸ hrp
  have heq : v * (p - r) * star v = q - v * r * star v := by
    rw [mul_sub, sub_mul, h.normalizedWitness_mul_right hp, hg]
  exact ⟨v * r * star v, isStarProjection_conj_of_projLe hr hrw,
    hg ▸ projLe_conj_mul_star_self (hs.symm ▸ hp), murrayVonNeumannEquiv_conj_of_projLe hr hrw,
    heq ▸ murrayVonNeumannEquiv_conj_of_projLe (pSubP hr hp hrp) (hs.symm ▸ pSubS hp hrp)⟩

private lemma finOfEq {p q : M} (hp : IsFiniteProjection p) (hq : IsP q) (h : p ~ₘ q) :
    IsFiniteProjection q := ⟨hq, fun r hr hrq hqr ↦ by
  obtain ⟨r', hr', hr'p, hrr', hsub⟩ := conjSubOfEq hq hp.1 hr hrq h.symm
  rw [hp.eq_of_projLe_of_equiv hr' hr'p ((h.trans hp.1 hq hr hqr).trans hp.1 hr hr' hrr'),
    sub_self] at hsub
  exact (sub_eq_zero.mp ((murrayVonNeumannEquiv_zero_right_iff (pSubP hr hq hrq)).mp hsub)).symm⟩

private lemma finOfSub {p q : M} (hq : IsFiniteProjection q) (hp : IsP p)
    (h : p ≾ₘ q) : IsFiniteProjection p :=
  finOfEq ⟨h.isStarProjection_subproj, fun r hr hrp hpr ↦ by
    have hs := h.isStarProjection_subproj; have hsq := h.projLe_subproj
    have hc := pSubP hs hq.1 hsq
    have hro : r * (q - h.subproj) = 0 := orthLe hc hc hrp (projLe_refl hc) (hsq.mul_sub hs)
    have hsum := hpr.add hs hc hr hc (hsq.mul_sub hs) hro (murrayVonNeumannEquiv_refl hc)
    rw [show h.subproj + (q - h.subproj) = q by abel] at hsum
    exact add_right_cancel ((hq.eq_of_projLe_of_equiv (hr.add hc hro)
      (pAddLe (hrp.trans hsq) (pSubS hq.1 hsq)) hsum).trans (by abel))⟩
    hp h.murrayVonNeumannEquiv_subproj.symm

private lemma commSup {ι : Type*} {p : ι → M} {x : M} (hx : ∀ i, Commute x (p i))
    (hxs : ∀ i, Commute (star x) (p i)) : Commute x (projSupFamily p) := by
  let U : Submodule ℂ H := (⨆ i, (p i : H →L[ℂ] H).range.topologicalClosure).topologicalClosure
  have hUcl : IsClosed (U : Set H) := Submodule.isClosed_topologicalClosure _
  have hP_mul (y : H →L[ℂ] H) (hy : ∀ i, Commute y (p i : H →L[ℂ] H)) :
      U.starProjection * y * U.starProjection = y * U.starProjection := by
    have hinv : U ≤ U.comap y.toLinearMap := Submodule.topologicalClosure_minimal _
      (iSup_le fun i ↦ Submodule.topologicalClosure_minimal (p i : H →L[ℂ] H).range
        (by rintro _ ⟨w, rfl⟩; change (y * (p i : H →L[ℂ] H)) w ∈ U
            rw [DFunLike.congr_fun (hy i).eq w]
            exact Submodule.le_topologicalClosure _ <| le_iSup
              (fun j ↦ (p j : H →L[ℂ] H).range.topologicalClosure) i <|
                Submodule.le_topologicalClosure _ ⟨y w, rfl⟩)
        (hUcl.preimage y.continuous)) (hUcl.preimage y.continuous)
    ext v; exact Submodule.starProjection_eq_self_iff.mpr
      (hinv (Submodule.starProjection_apply_mem U v))
  have hPeq : (projSupFamily p : H →L[ℂ] H) = U.starProjection := projSupFamily_def p
  have hPx' : U.starProjection * x.1 * U.starProjection = U.starProjection * x.1 := by
    have h := congrArg star (hP_mul (star x).1 fun i ↦ congrArg Subtype.val (hxs i))
    have hPs : star U.starProjection = U.starProjection :=
      hPeq ▸ congrArg Subtype.val (pStar (supP p))
    simp only [star_mul, hPs, mul_assoc] at h
    rwa [show star (star x : M).1 = x.1 from congrArg Subtype.val (star_star x)] at h
  apply Subtype.ext
  change x.1 * (projSupFamily p : H →L[ℂ] H) = (projSupFamily p : H →L[ℂ] H) * x.1
  rw [hPeq, ← hP_mul x.1 fun i ↦ congrArg Subtype.val (hx i), hPx']

private lemma cSup {ι : Type*} {c : ι → M} (hc : ∀ i, IsCP (c i)) : IsCP (projSupFamily c) :=
  ⟨supP c, fun x ↦ commSup (fun i ↦ (hc i).2 x) (fun i ↦ (hc i).2 (star x))⟩

private lemma cMulSup {ι : Type*} {z : M} (hz : IsCP z) {p : ι → M}
    (hp : ∀ i, IsP (p i)) : z * projSupFamily p = projSupFamily (fun i ↦ z * p i) := by
  have h1z := c1Sub hz; have hzp (i : ι) := cMulP hz (hp i)
  set A := projSupFamily (fun i ↦ z * p i); set B := (1 - z) * projSupFamily p
  have hA := supP (fun i ↦ z * p i); have hB := cMulP h1z (supP p)
  have hAz : A ≤ₚ z := supLe hzp hz.1 fun _ ↦ cMulLeL hz
  have hAB : A * B = 0 := orthLe hB h1z.1 hAz (cMulLeL h1z) (pLeOne.mul_sub hz.1)
  have hle2 : z * projSupFamily p ≤ₚ A := by
    have h := cMulLe hz <| supLe hp (hA.add hB hAB) fun i ↦ by
      rw [show p i = z * p i + (1 - z) * p i by rw [← add_mul, add_sub_cancel, one_mul]]
      exact pAddLe ((leSup _ hzp i).trans (pAddL hA hAB))
        ((cMulLe h1z (leSup p hp i)).trans (pAddR hA hB hAB))
    rwa [mul_add, hAz.mul_eq_right hA hz.1, show z * B = 0 by
      dsimp only [B]; rw [← mul_assoc, pLeOne.mul_sub hz.1, zero_mul], add_zero] at h
  exact hle2.antisymm (cMulP hz (supP p)) hA
    (supLe hzp (cMulP hz (supP p)) fun i ↦ cMulLe hz (leSup p hp i))

private lemma supCMulOrth {ι : Type*} {c : ι → M} (hc : ∀ i, IsCP (c i))
    (ho : ∀ i j, i ≠ j → c i * c j = 0) {p : M} (hp : IsP p) :
    projSupFamily c * p = projSupFamily (fun i ↦ c i * p) := by
  apply Subtype.ext; ext x
  exact (projSupFamily_hasSum_of_pairwise_mul_eq_zero c (fun i ↦ (hc i).1) ho (p.1 x)).unique
    (projSupFamily_hasSum_of_pairwise_mul_eq_zero (fun i ↦ c i * p) (fun i ↦ cMulP (hc i) hp)
      (fun i j hne ↦ cOrth (hc j) (ho i j hne)) x)

private lemma supAddEq {ι : Type*} {a b : ι → M} (ha : ∀ i, IsP (a i))
    (hb : ∀ i, IsP (b i)) (hab : ∀ i j, a i * b j = 0) : projSupFamily a * projSupFamily b = 0 ∧
    projSupFamily a + projSupFamily b = projSupFamily (fun i ↦ a i + b i) := by
  have hA := supP a; have hB := supP b
  have ho : projSupFamily a * projSupFamily b = 0 := projSupFamily_mul_eq_zero ha hB fun i ↦
    orthSymm hB (ha i)
      (projSupFamily_mul_eq_zero hb (ha i) fun j ↦ orthSymm (ha i) (hb j) (hab i j))
  have hab_p (i : ι) := (ha i).add (hb i) (hab i i)
  refine ⟨ho, (pAddLe (supLe ha (supP _) fun i ↦ (pAddL (ha i) (hab i i)).trans (leSup _ hab_p i))
    (supLe hb (supP _) fun i ↦ (pAddR (ha i) (hb i) (hab i i)).trans (leSup _ hab_p i))).antisymm
    (hA.add hB ho) (supP _) (supLe hab_p (hA.add hB ho) fun i ↦
      pAddLe ((leSup a ha i).trans (pAddL hA ho)) ((leSup b hb i).trans (pAddR hA hB ho)))⟩

private lemma subSup {ι : Type*} {p q : ι → M} (hp : ∀ i, IsP (p i))
    (hq : ∀ i, IsP (q i)) (hpo : ∀ i j, i ≠ j → p i * p j = 0)
    (hqo : ∀ i j, i ≠ j → q i * q j = 0) (hsub : ∀ i, p i ≾ₘ q i) :
    projSupFamily p ≾ₘ projSupFamily q :=
  ⟨projSupFamily (fun i ↦ (hsub i).subproj), supP _,
    supLe (fun i ↦ (hsub i).isStarProjection_subproj) (supP q)
      (fun i ↦ (hsub i).projLe_subproj.trans (leSup q hq i)),
    murrayVonNeumannEquiv_projSupFamily_of_equiv (Equiv.refl ι) hp
      (fun i ↦ (hsub i).isStarProjection_subproj) hpo
      (fun i j h ↦ orthLe (hsub j).isStarProjection_subproj (hq j)
        (hsub i).projLe_subproj (hsub j).projLe_subproj (hqo i j h))
      (fun i ↦ (hsub i).murrayVonNeumannEquiv_subproj)⟩

private lemma subOfCentralCover {ι : Type*} {u : ι → M} {z p q : M}
    (hu : ∀ i, IsCP (u i)) (huo : ∀ i j, i ≠ j → u i * u j = 0)
    (hsup : projSupFamily u = z) (hp : IsP p) (hq : IsP q)
    (hsub : ∀ i, u i * p ≾ₘ u i * q) : z * p ≾ₘ z * q := by
  rw [← hsup, supCMulOrth hu huo hp, supCMulOrth hu huo hq]
  exact subSup (fun i ↦ cMulP (hu i) hp) (fun i ↦ cMulP (hu i) hq)
    (fun i j h ↦ cOrth (hu j) (huo i j h)) (fun i j h ↦ cOrth (hu j) (huo i j h)) hsub

private lemma supMonoDiffs {B : ℕ → M} (hB : ∀ m, IsP (B m)) (hmono : ∀ m, B m ≤ₚ B (m + 1)) :
    let dB : ℕ → M := fun m ↦ match m with | 0 => B 0 | k + 1 => B (k + 1) - B k
    (∀ m, IsP (dB m)) ∧ (∀ i j, i ≠ j → dB i * dB j = 0) ∧
    (∀ m, dB m ≤ₚ B m) ∧ projSupFamily dB = projSupFamily B := by
  intro dB
  have hle (m n) (h : m ≤ n) : B m ≤ₚ B n := by
    induction h with | refl => exact projLe_refl (hB m) | step _ ih => exact ih.trans (hmono _)
  have hp (m : ℕ) : IsP (dB m) := by
    cases m with | zero => exact hB 0 | succ k => exact pSubP (hB k) (hB _) (hmono k)
  have hdl (m : ℕ) : dB m ≤ₚ B m := by
    cases m with | zero => exact projLe_refl (hB 0) | succ k => exact pSubS (hB _) (hmono k)
  have hlt (i j) (hij : i < j) : dB i * dB j = 0 := by
    rcases j with _ | k; · omega
    exact orthLe (hp (k + 1)) (hp (k + 1)) ((hdl i).trans (hle i k (Nat.lt_succ_iff.mp hij)))
      (projLe_refl (hp (k + 1))) ((hmono k).mul_sub (hB k))
  have hsum (n : ℕ) : ∑ k ∈ Finset.range (n + 1), dB k = B n := by
    induction n with
    | zero => simp [dB]
    | succ k ih => rw [Finset.sum_range_succ, ih]; change B k + (B (k + 1) - B k) = B (k + 1); abel
  exact ⟨hp, fun i j hne ↦ (lt_or_gt_of_ne hne).elim (hlt i j) fun h ↦
      orthSymm (hp j) (hp i) (hlt j i h), hdl,
    (supLe hp (supP B) fun m ↦ (hdl m).trans (leSup B hB m)).antisymm (supP dB) (supP B)
      (supLe hB (supP dB) fun n ↦ by
        rw [← hsum n, projLe_iff, Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ ↦ (leSup dB hp k).mul_eq)⟩

private lemma existsMaxOrthCentral (P : M → Prop) : ∃ Z : Set M, (∀ c ∈ Z, IsCP c ∧ c ≠ 0 ∧ P c) ∧
    (Z.Pairwise fun c₁ c₂ ↦ c₁ * c₂ = 0) ∧ IsCP (projSupFamily (fun c : Z ↦ (c : M))) ∧
    ∀ c : M, IsCP c → c ≠ 0 → c ≤ₚ 1 - projSupFamily (fun d : Z ↦ (d : M)) → ¬ P c := by
  let Q : Set (Set M) :=
    {Z | (∀ c ∈ Z, IsCP c ∧ c ≠ 0 ∧ P c) ∧ Z.Pairwise fun c₁ c₂ ↦ c₁ * c₂ = 0}
  obtain ⟨Z, hZQ, hZmax⟩ := zorn_subset Q fun ch hch hchain ↦
    ⟨⋃₀ ch, ⟨fun c ⟨T, hT, hcT⟩ ↦ (hch hT).1 c hcT,
      fun c₁ ⟨T₁, hT₁, hc₁⟩ c₂ ⟨T₂, hT₂, hc₂⟩ hne ↦ (hchain.total hT₁ hT₂).elim
        (fun h ↦ (hch hT₂).2 (h hc₁) hc₂ hne) (fun h ↦ (hch hT₁).2 hc₁ (h hc₂) hne)⟩,
      fun _ hT ↦ Set.subset_sUnion_of_mem hT⟩
  have hz := cSup fun c : Z ↦ (hZQ.1 c.1 c.2).1
  refine ⟨Z, hZQ.1, hZQ.2, hz, fun c hc hc0 hcle hPc ↦ ?_⟩
  have ho (d : M) (hdZ : d ∈ Z) : c * d = 0 ∧ d * c = 0 := by
    have hd := (hZQ.1 d hdZ).1; have h1 := orthLe hd.1 hz.1 hcle
      (leSup (fun w : Z ↦ (w : M)) (fun w : Z ↦ (hZQ.1 w.1 w.2).1.1) ⟨d, hdZ⟩)
      (pLeOne.sub_mul hz.1 (.one M))
    exact ⟨h1, orthSymm hc.1 hd.1 h1⟩
  have hins : insert c Z ∈ Q := ⟨fun d hd ↦ hd.elim (fun h ↦ h ▸ ⟨hc, hc0, hPc⟩) (hZQ.1 d), by
    rintro d₁ (rfl | h₁) d₂ (rfl | h₂) hne
    · exact absurd rfl hne
    · exact (ho d₂ h₂).1
    · exact (ho d₁ h₁).2
    · exact hZQ.2 h₁ h₂ hne⟩
  exact (fun hm ↦ hc0 (by have h := (ho c hm).1; rwa [pIdem hc.1] at h))
    (hZmax hins (Set.subset_insert c Z) (Set.mem_insert c Z))

private noncomputable abbrev cAlg {p : M} (hp : IsP p) :=
  cornerVonNeumannAlgebra M p.2 (isStarProjection_coe hp)

private noncomputable abbrev cEmb {p : M} (hp : IsP p) :=
  cornerEmbed M p.2 (isStarProjection_coe hp)

private lemma cEmb0 {p : M} (hp : IsP p) : cEmb hp 0 = 0 := Subtype.ext (liftCornerOp_zero p.1)

private lemma cEmb1 {p : M} (hp : IsP p) : cEmb hp 1 = p :=
  Subtype.ext (liftCornerOp_one (isStarProjection_coe hp))

private lemma cEmbAdd {p : M} (hp : IsP p) (x y : cAlg hp) :
    cEmb hp (x + y) = cEmb hp x + cEmb hp y := Subtype.ext (liftCornerOp_add p.1 x.1 y.1)

private lemma cEmbMul {p : M} (hp : IsP p) (x y : cAlg hp) :
    cEmb hp (x * y) = cEmb hp x * cEmb hp y := Subtype.ext (liftCornerOp_mul p.1 x.1 y.1)

private lemma cEmbStar {p : M} (hp : IsP p) (x : cAlg hp) :
    cEmb hp (star x) = star (cEmb hp x) := Subtype.ext (liftCornerOp_star p.1 x.1)

private lemma cEmbSub {p : M} (hp : IsP p) (x y : cAlg hp) :
    cEmb hp (x - y) = cEmb hp x - cEmb hp y :=
  eq_sub_of_add_eq (by rw [← cEmbAdd hp, sub_add_cancel])

private lemma cEmbProj {p : M} (hp : IsP p) {e : cAlg hp} (he : IsP e) : IsP (cEmb hp e) :=
  ⟨by change _ * _ = _; rw [← cEmbMul hp, pIdem he],
   by change star _ = _; rw [← cEmbStar hp, pStar he]⟩

private lemma cEmbLe {p : M} (hp : IsP p) (x : cAlg hp) : cEmb hp x ≤ₚ p := projLe_iff.mpr <| by
    calc cEmb hp x * p = cEmb hp x * cEmb hp 1 := by rw [cEmb1 hp]
      _ = cEmb hp x := by rw [← cEmbMul hp, mul_one]

private lemma cEmbCent {z : M} (hz : IsCP z) {w : cAlg hz.1}
    (hw : IsCP w) : IsCP (cEmb hz.1 w) := by
  have hle := cEmbLe hz.1 w; refine ⟨cEmbProj hz.1 hw.1, fun x ↦ ?_⟩
  let xc : cAlg hz.1 := ⟨compressOp z.1 x.1,
    compressOp_mem_cornerVonNeumannAlgebra (hpM := z.2) (hp := isStarProjection_coe hz.1) x.2⟩
  have hιxc : cEmb hz.1 xc = z * x :=
    (Subtype.ext (liftCornerOp_compressOp (isStarProjection_coe hz.1) x.1)).trans
      (by change z * x * z = _; rw [mul_assoc, hz.2 x, ← mul_assoc, pIdem hz.1])
  calc x * cEmb hz.1 w = x * (z * cEmb hz.1 w) := by rw [hle.mul_eq_right (cEmbProj hz.1 hw.1) hz.1]
    _ = cEmb hz.1 xc * cEmb hz.1 w := by rw [← mul_assoc, hz.2 x, hιxc]
    _ = cEmb hz.1 (xc * w) := (cEmbMul hz.1 xc w).symm
    _ = cEmb hz.1 (w * xc) := congrArg (cEmb hz.1) (hw.2 xc)
    _ = cEmb hz.1 w * x := by rw [cEmbMul hz.1, hιxc, ← mul_assoc, hle.mul_eq]

private lemma cornerPropInf {p : M} (hp : IsP p) (hp0 : p ≠ 0)
    (hinf : ∀ c : M, IsCP c → c * p ≠ 0 → IsInfiniteProjection (c * p)) :
    (cAlg hp).IsProperlyInfinite := by
  have hinj := cornerEmbed_injective M p.2 (isStarProjection_coe hp)
  let comp (x : M) : cAlg hp := ⟨compressOp p.1 x.1,
    compressOp_mem_cornerVonNeumannAlgebra (hpM := p.2) (hp := isStarProjection_coe hp) x.2⟩
  have hcomp (x : M) : cEmb hp (comp x) = p * x * p :=
    Subtype.ext (liftCornerOp_compressOp (isStarProjection_coe hp) x.1)
  refine isProperlyInfinite_iff.mpr
    ⟨⟨⟨1, 0, fun h ↦ hp0 (by rw [← cEmb1 hp, h, cEmb0 hp])⟩⟩, fun w hw hw0 ↦ ?_⟩
  let q : M := cEmb hp w; have hq := cEmbProj hp hw.1
  have hq0 : q ≠ 0 := fun h ↦ hw0 (hinj (h.trans (cEmb0 hp).symm))
  have hqp : q ≤ₚ p := cEmbLe hp w
  have hqc (x : M) : q * (p * x * p) = (p * x * p) * q := by
    calc q * (p * x * p) = cEmb hp (w * comp x) := by rw [cEmbMul hp, hcomp x]
      _ = (p * x * p) * q := by rw [← hw.2 (comp x), cEmbMul hp, hcomp x]
  let c : M := centralSupport M q; have hc := isCentralStarProjection_centralSupport M q
  have hqcp : q ≤ₚ c * p := projLe_iff.mpr <| by
    rw [← mul_assoc, hc.2 q, mul_centralSupport_eq_self M q, hqp.mul_eq]
  have hcpq : c * p = q := by
    let r : M := c * p - q; have hr := pSubP hq (cMulP hc hp) hqcp
    have hrp := (pSubS (cMulP hc hp) hqcp).trans (cMulLeR hc hp)
    have hrc := (pSubS (cMulP hc hp) hqcp).trans (cMulLeL hc)
    have hrc0 : r * c = 0 := mul_centralSupport_eq_zero_of_forall_mul_mul_eq_zero M hr fun x ↦ by
      calc r * x * q = (r * p) * x * (p * q) := by rw [hrp.mul_eq, hqp.mul_eq_right hq hp]
        _ = r * ((p * x * p) * q) := by simp only [mul_assoc]
        _ = 0 := by rw [← hqc x, ← mul_assoc, hqcp.sub_mul hq (cMulP hc hp), zero_mul]
    exact sub_eq_zero.mp (by rw [← hrc.mul_eq, hrc0])
  obtain ⟨-, q', hq', hq'q, hqq', hq'ne⟩ :=
    isInfiniteProjection_iff_exists.mp (hcpq ▸ hinf c hc (hcpq.symm ▸ hq0))
  let v := hqq'.normalizedWitness; have hq'p := hq'q.trans hqp
  have hιw' : cEmb hp (comp q') = q' := by rw [hcomp q', hq'p.mul_eq_right hq' hp, hq'p.mul_eq]
  have hιvc : cEmb hp (comp v) = v := by
    calc cEmb hp (comp v) = p * (q' * v * q) * p := by
          rw [hqq'.left_mul_normalizedWitness hq', hqq'.normalizedWitness_mul_right hq, hcomp v]
      _ = (p * q') * v * (q * p) := by simp only [mul_assoc]
      _ = v := by rw [hq'p.mul_eq_right hq' hp, hqp.mul_eq,
          hqq'.left_mul_normalizedWitness hq', hqq'.normalizedWitness_mul_right hq]
  exact isInfiniteProjection_iff_exists.mpr ⟨hw.1, comp q',
    ⟨hinj (by rw [cEmbMul hp, hιw', pIdem hq']), hinj (by rw [cEmbStar hp, hιw', pStar hq'])⟩,
    projLe_iff.mpr (hinj (by rw [cEmbMul hp, hιw']; exact hq'q.mul_eq)),
    ⟨comp v,
      hinj (by rw [cEmbMul hp, cEmbStar hp, hιvc];
               exact hqq'.star_normalizedWitness_mul_self hq hq'),
      hinj (by rw [cEmbMul hp, cEmbStar hp, hιvc, hιw'];
               exact hqq'.normalizedWitness_mul_star_self hq hq')⟩,
    fun h ↦ hq'ne (hιw'.symm.trans (congrArg (cEmb hp) h))⟩

private lemma cornerHalving {p : M} (hp : IsP p) (hp0 : p ≠ 0)
    (hinf : ∀ c : M, IsCP c → c * p ≠ 0 → IsInfiniteProjection (c * p)) :
    ∃ p₁ p₂ : M, IsP p₁ ∧ IsP p₂ ∧ p₁ * p₂ = 0 ∧ p₁ + p₂ = p ∧ p₁ ~ₘ p₂ ∧ p₁ ~ₘ p := by
  obtain ⟨e₁, e₂, he₁, he₂, h12, hadd, h12e, h1e⟩ :=
    exists_properlyInfinite_halving (cornerPropInf hp hp0 hinf)
  have h1e' := h1e.map (cEmb hp); rw [cEmb1 hp] at h1e'
  exact ⟨cEmb hp e₁, cEmb hp e₂, cEmbProj hp he₁, cEmbProj hp he₂,
    by rw [← cEmbMul hp, h12, cEmb0 hp], by rw [← cEmbAdd hp, hadd, cEmb1 hp],
    h12e.map (cEmb hp), h1e'⟩

private lemma cornerCountable {p : M} (hp : IsP p) (hp0 : p ≠ 0)
    (hinf : ∀ c : M, IsCP c → c * p ≠ 0 → IsInfiniteProjection (c * p)) :
    ∃ f : ℕ → M, (∀ n, IsP (f n)) ∧ (∀ i j, i ≠ j → f i * f j = 0) ∧
    projSupFamily f = p ∧ (∀ n, f n ~ₘ p) := by
  obtain ⟨g, hg, hgo, hgs, hge⟩ :=
    exists_countable_orthog_equiv_one_of_isProperlyInfinite (cornerPropInf hp hp0 hinf)
  refine ⟨fun n ↦ cEmb hp (g n), fun n ↦ cEmbProj hp (hg n),
    fun i j h ↦ by rw [← cEmbMul hp, hgo i j h, cEmb0 hp], ?_,
    fun n ↦ by have h := (hge n).map (cEmb hp); rwa [cEmb1 hp] at h⟩
  refine (?_ : projSupFamily (fun n ↦ cEmb hp (g n)) = cEmb hp 1).trans (cEmb1 hp)
  rw [← hgs]; apply Subtype.ext; ext x
  exact (((projSupFamily_hasSum_of_pairwise_mul_eq_zero g hg hgo
    ((cornerSubspace p.1).orthogonalProjectionOnto x)).map
    (cornerSubspace p.1).subtypeL.toAddMonoidHom (cornerSubspace p.1).subtypeL.continuous).unique
    (projSupFamily_hasSum_of_pairwise_mul_eq_zero (fun i ↦ cEmb hp (g i))
      (fun i ↦ cEmbProj hp (hg i)) (fun i j h ↦ by rw [← cEmbMul hp, hgo i j h, cEmb0 hp]) x)).symm

private lemma cornerCompressU {p U : M} (hp : IsP p) (hU : U ∈ unitary M) (hUp : Commute U p) :
    ∃ Up : cAlg hp, Up ∈ unitary (cAlg hp) ∧ cEmb hp Up = p * U ∧
    ∀ E : cAlg hp, IsP E → Commute Up E → Commute U (cEmb hp E) := by
  let Up : cAlg hp := ⟨compressOp p.1 U.1,
    compressOp_mem_cornerVonNeumannAlgebra (hpM := p.2) (hp := isStarProjection_coe hp) U.2⟩
  have hιUp : cEmb hp Up = p * U :=
    (Subtype.ext (liftCornerOp_compressOp (isStarProjection_coe hp) U.1)).trans
      (by change p * U * p = _; rw [mul_assoc, hUp.eq, ← mul_assoc, pIdem hp])
  have hιUp_s : cEmb hp (star Up) = star U * p := by rw [cEmbStar hp, hιUp, star_mul, pStar hp]
  have hinj := cornerEmbed_injective M p.2 (isStarProjection_coe hp)
  have hU' : Up ∈ unitary (cAlg hp) := by
    rw [Unitary.mem_iff] at hU ⊢; refine ⟨hinj ?_, hinj ?_⟩
    · rw [cEmbMul hp, hιUp_s, hιUp, cEmb1 hp]
      calc star U * p * (p * U) = star U * (p * p) * U := by simp only [mul_assoc]
        _ = (star U * U) * p := by rw [pIdem hp, mul_assoc, ← hUp.eq, ← mul_assoc]
        _ = p := by rw [hU.1, one_mul]
    · rw [cEmbMul hp, hιUp, hιUp_s, cEmb1 hp]
      calc p * U * (star U * p) = p * (U * star U) * p := by simp only [mul_assoc]
        _ = p := by rw [hU.2, mul_one, pIdem hp]
  refine ⟨Up, hU', hιUp, fun E hE hUpE ↦ ?_⟩
  have hEp := cEmbLe hp E; change U * cEmb hp E = cEmb hp E * U
  calc U * cEmb hp E = U * (p * cEmb hp E) := by rw [hEp.mul_eq_right (cEmbProj hp hE) hp]
    _ = cEmb hp Up * cEmb hp E := by rw [← mul_assoc, hUp.eq, hιUp]
    _ = cEmb hp (Up * E) := (cEmbMul hp Up E).symm
    _ = cEmb hp (E * Up) := congrArg (cEmb hp) hUpE.eq
    _ = cEmb hp E * cEmb hp Up := cEmbMul hp E Up
    _ = cEmb hp E * U := by rw [hιUp, ← mul_assoc, hEp.mul_eq]

private lemma spLeConj {x r : M} (hx : 0 ≤ x) (hr : IsP r) {t : ℝ}
    (hle : r ≤ₚ spectralProjLe x hx t) : r * x * r ≤ (t : ℂ) • r := by
  have h := star_right_conjugate_le_of_le (u := r) (spectralProjLe_mul_le x hx t)
  rwa [pStar hr, ← mul_assoc, ← mul_assoc, hle.mul_eq, mul_assoc (r * x),
    hle.mul_eq_right hr (isStarProjection_spectralProjLe x hx t),
    mul_smul_comm, smul_mul_assoc, hle.mul_eq, pIdem hr] at h

private lemma spGtConj {x r : M} (hx : 0 ≤ x) (hr : IsP r) {t : ℝ}
    (hle : r ≤ₚ spectralProjGt x hx t) : (t : ℂ) • r ≤ r * x * r := by
  have h := star_right_conjugate_le_of_le (u := r) (le_spectralProjGt_mul x hx t)
  rwa [pStar hr, ← mul_assoc, ← mul_assoc, hle.mul_eq, mul_assoc (r * x),
    hle.mul_eq_right hr (isStarProjection_spectralProjGt x hx t),
    mul_smul_comm, smul_mul_assoc, hle.mul_eq, pIdem hr] at h

private lemma le1SubSpLe {x : M} (hx : 0 ≤ x) {s t : ℝ} (hst : s ≤ t) :
    1 - spectralProjLe x hx t ≤ₚ 1 - spectralProjLe x hx s := by
  simpa only [spectralProjGt_def] using projLe_spectralProjGt hx hst

end Helpers

/-! ### Section 2: Monotone Limit of Murray–von Neumann Subequivalence -/

section MonotoneSubequiv

variable {M : VonNeumannAlgebra H}

/-- If `B : ℕ → M` is a monotone increasing sequence of projections in a concrete von Neumann
algebra `M` and `B m ≾ A` for every `m : ℕ`, then `projSupFamily B ≾ A`. -/
theorem murrayVonNeumannSubequiv_projSupFamily_of_monotone
    {A : M} (hA : IsStarProjection A) {B : ℕ → M} (hB : ∀ m, IsStarProjection (B m))
    (hmono : ∀ m, ProjLe (B m) (B (m + 1))) (hsub : ∀ m, MurrayVonNeumannSubequiv (B m) A) :
    MurrayVonNeumannSubequiv (projSupFamily B) A := by
  obtain ⟨Z, hZ, _, hzFin, hZmax⟩ := existsMaxOrthCentral (fun c : M ↦ IsFiniteProjection (c * A))
  let zFin : M := projSupFamily (fun c : Z ↦ (c : M)); let zInf : M := 1 - zFin
  have hzInf := c1Sub hzFin; have hzFA := cMulP hzFin hA
  have hzFin_fin : IsFiniteProjection (zFin * A) := ⟨hzFA, fun q hq hqle heq ↦ by
    have hr := hqle.isStarProjection_sub hq hzFA
    have hzr : zFin * (zFin * A - q) = 0 := projSupFamily_mul_eq_zero
      (fun c : Z ↦ (hZ c.1 c.2).1.1) hr fun c ↦ by
        have hc := (hZ c.1 c.2).1
        have hceq : c.1 * (zFin * A) = c.1 * A := by
          rw [← mul_assoc, (leSup (fun d : Z ↦ (d : M)) (fun d : Z ↦ (hZ d.1 d.2).1.1) c).mul_eq]
        rw [mul_sub, hceq, (hZ c.1 c.2).2.2.eq_of_projLe_of_equiv (cMulP hc hq)
          (hceq ▸ cMulLe hc hqle) (hceq ▸ hc.murrayVonNeumannEquiv_mul heq), sub_self]
    have hrle := (pSubS hzFA hqle).trans (cMulLeL hzFin)
    exact (sub_eq_zero.mp (by rw [← hrle.mul_eq_right hr hzFin.1, hzr])).symm⟩
  have hzInf_inf (c : M) (hc : IsCP c) (hc0 : c * (zInf * A) ≠ 0) :
      IsInfiniteProjection (c * (zInf * A)) :=
    isInfiniteProjection_iff.mpr ⟨cMulP hc (cMulP hzInf hA), fun hfin ↦
      hZmax (c * zInf) (cMul hc hzInf) (fun h ↦ hc0 (by rw [← mul_assoc, h, zero_mul]))
        (cMulLeR hc hzInf.1) ((mul_assoc c zInf A).symm ▸ hfin)⟩
  let dB : ℕ → M := fun m ↦ match m with | 0 => B 0 | k + 1 => B (k + 1) - B k
  obtain ⟨hdB_p, hdB_o, hdB_le, hdB_sup⟩ := supMonoDiffs hB hmono
  have hfin_sub : zFin * projSupFamily B ≾ₘ zFin * A := by
    let P (m : ℕ) (a : M) : Prop := IsP a ∧ a ≤ₚ zFin * A ∧ zFin * B m ~ₘ a
    have hbase : ∃ a : M, P 0 a := by
      obtain ⟨r, h1, h2, h3⟩ := hzFin.murrayVonNeumannSubequiv_mul (hsub 0); exact ⟨r, h1, h2, h3⟩
    have hstep (m : ℕ) (a : M) (hPa : P m a) :
        ∃ a' : M, P (m + 1) a' ∧ a ≤ₚ a' ∧ zFin * (B (m + 1) - B m) ~ₘ a' - a := by
      rcases hPa with ⟨ha, ha_le, hBa⟩
      obtain ⟨A', hA', hA'_le, hB1A'⟩ := hzFin.murrayVonNeumannSubequiv_mul (hsub (m + 1))
      have hzBm := cMulP hzFin (hB m); have hzBm1 := cMulP hzFin (hB (m + 1))
      obtain ⟨A'_m, hA'_m, hA'_m_le, hBmA', hdiff⟩ :=
        conjSubOfEq hzBm1 hA' hzBm (cMulLe hzFin (hmono m)) hB1A'
      rw [← mul_sub] at hdiff
      have hcomp := murrayVonNeumannEquiv_sub_of_isFiniteProjection_general hzFin_fin hzFA hA'_m ha
        (hA'_m_le.trans hA'_le) ha_le (murrayVonNeumannEquiv_refl hzFA)
        (hBmA'.symm.trans hA'_m hzBm ha hBa)
      have hA'sub := hA'_m_le.isStarProjection_sub hA'_m hA'
      have hzA1 := (hA'_m_le.trans hA'_le).isStarProjection_sub hA'_m hzFA
      have hzA2 := ha_le.isStarProjection_sub ha hzFA
      have hsub_A' : A' - A'_m ≤ₚ zFin * A - A'_m := by
        rw [projLe_iff, mul_sub, sub_mul, sub_mul, hA'_le.mul_eq, hA'_m_le.mul_eq_right hA'_m hA',
          (hA'_m_le.trans hA'_le).mul_eq, pIdem hA'_m]; abel
      obtain ⟨D, hD, hD_le, hD_eq', -⟩ := conjSubOfEq hzA1 hzA2 hA'sub hsub_A' hcomp
      have haD : a * D = 0 := orthLe hD hzA2 (projLe_refl ha) hD_le (ha_le.mul_sub ha)
      have hD_eq := hdiff.trans (cMulP hzFin (hdB_p (m + 1))) hA'sub hD hD_eq'
      refine ⟨a + D, ⟨ha.add hD haD, pAddLe ha_le (hD_le.trans (pSubS hzFA ha_le)), ?_⟩,
        pAddL ha haD, by simpa using hD_eq⟩
      rw [show zFin * B (m + 1) = zFin * B m + zFin * (B (m + 1) - B m) by rw [mul_sub]; abel]
      exact hBa.add hzBm (cMulP hzFin (hdB_p (m + 1))) ha hD
        (by rw [cMulMul hzFin, (hmono m).mul_sub (hB m), mul_zero]) haD hD_eq
    let seq : ∀ m : ℕ, {a : M // P m a} := fun m ↦ Nat.rec ⟨hbase.choose, hbase.choose_spec⟩
      (fun k x ↦ ⟨(hstep k x.1 x.2).choose, (hstep k x.1 x.2).choose_spec.1⟩) m
    let dA : ℕ → M := fun m ↦ match m with | 0 => (seq 0).1 | k + 1 => (seq (k + 1)).1 - (seq k).1
    obtain ⟨hdA_p, hdA_o, hdA_le, _⟩ :=
      supMonoDiffs (fun m ↦ (seq m).2.1) (fun m ↦ (hstep m (seq m).1 (seq m).2).choose_spec.2.1)
    rw [← hdB_sup, cMulSup hzFin hdB_p]
    refine ⟨projSupFamily dA, supP dA, supLe hdA_p hzFA (fun m ↦ (hdA_le m).trans (seq m).2.2.1),
      murrayVonNeumannEquiv_projSupFamily_of_equiv (Equiv.refl ℕ) (fun m ↦ cMulP hzFin (hdB_p m))
        hdA_p (fun i j h ↦ by rw [cMulMul hzFin, hdB_o i j h, mul_zero]) hdA_o fun m ↦ ?_⟩
    cases m with
    | zero => exact (seq 0).2.2.2
    | succ k => exact (hstep k (seq k).1 (seq k).2).choose_spec.2.2
  have hinf_sub : zInf * projSupFamily B ≾ₘ zInf * A := by
    by_cases h0 : zInf * A = 0
    · have hB0 (m : ℕ) : zInf * B m = 0 :=
        (murrayVonNeumannSubequiv_zero_right_iff (cMulP hzInf (hB m))).mp
          (h0 ▸ hzInf.murrayVonNeumannSubequiv_mul (hsub m))
      rw [cMulSup hzInf hB, pLeZero.mp (supLe (fun m ↦ cMulP hzInf (hB m)) (.zero M)
        fun m ↦ pLeZero.mpr (hB0 m)), h0]; exact murrayVonNeumannSubequiv_refl (.zero M)
    · obtain ⟨Hs, hHs, hHso, hHss, hHse⟩ := cornerCountable (cMulP hzInf hA) h0 hzInf_inf
      rw [← hdB_sup, cMulSup hzInf hdB_p, ← hHss]
      exact subSup (fun m ↦ cMulP hzInf (hdB_p m)) hHs
        (fun i j h ↦ by rw [cMulMul hzInf, hdB_o i j h, mul_zero]) hHso fun m ↦
          (((cMulLe hzInf (hdB_le m)).murrayVonNeumannSubequiv (cMulP hzInf (hdB_p m))).trans
            (cMulP hzInf (hdB_p m)) (cMulP hzInf (hB m))
              (hzInf.murrayVonNeumannSubequiv_mul (hsub m))).trans
            (cMulP hzInf (hdB_p m)) (cMulP hzInf hA)
              ((hHse m).symm.murrayVonNeumannSubequiv (hHs m))
  simpa [← add_mul, zInf] using hfin_sub.add (cMulP hzFin (supP B)) (cMulP hzInf (supP B)) hzFA
    (cMulP hzInf hA) (cOrth hzInf (pLeOne.mul_sub hzFin.1))
    (cOrth hzInf (pLeOne.mul_sub hzFin.1)) hinf_sub

end MonotoneSubequiv

/-! ### Section 3: Properly-Infinite Dichotomy and Greedy Balancing -/

section DichotomyAndGreedy

variable {M : VonNeumannAlgebra H}
private lemma eqCentralOfAddSub (hM : M.IsProperlyInfinite) {z p q : M} (hz : IsCP z) (hp : IsP p)
    (hq : IsP q) (hpq : p * q = 0) (hsum : p + q = z) (hsub : p ≾ₘ q) : q ~ₘ z := by
  by_cases hz0 : z = 0
  · have hq0' : q = 0 := pLeZero.mp (hz0 ▸ hsum ▸ pAddR hp hq hpq)
    rw [hq0', hz0]; exact murrayVonNeumannEquiv_refl (.zero M)
  have hq0 : q ≠ 0 := fun h ↦
    hz0 (by rw [← hsum, (murrayVonNeumannSubequiv_zero_right_iff hp).mp (h ▸ hsub), h, add_zero])
  obtain ⟨q₁, q₂, hq₁, hq₂, h12, hadd, hq12, hq₁q⟩ := cornerHalving hq hq0 fun c hc hcq0 ↦
    isInfiniteProjection_iff.mpr ⟨cMulP hc hq, fun hfin ↦
      (hM.isInfiniteProjection_of_central (cMul hc hz) (fun h ↦ hcq0 <| pLeZero.mp <| by
        rw [← h]; exact cMulLe hc (hsum ▸ pAddR hp hq hpq))).not_isFiniteProjection <| by
        rw [← hsum, mul_add]
        exact isFiniteProjection_add_general (finOfSub hfin (cMulP hc hp)
          (hc.murrayVonNeumannSubequiv_mul hsub)) hfin (by rw [cMulMul hc, hpq, mul_zero])⟩
  have h1 := (hsub.trans hp hq (hq₁q.symm.murrayVonNeumannSubequiv hq₁)).add hp hq hq₁ hq₂ hpq h12
    ((hq12.symm.trans hq₂ hq₁ hq hq₁q).symm.murrayVonNeumannSubequiv hq₂)
  rw [hsum, hadd] at h1
  exact murrayVonNeumannEquiv_of_subequiv_of_subequiv hq hz.1
    ((hsum ▸ pAddR hp hq hpq).murrayVonNeumannSubequiv hq) h1

private lemma propInfDichotomy (hM : M.IsProperlyInfinite) {z p q : M} (hz : IsCP z) (hp : IsP p)
    (hq : IsP q) (hpq : p * q = 0) (hsum : p + q = z) :
    ∃ c : M, IsCP c ∧ c * q ~ₘ c * z ∧ (1 - c) * p ~ₘ (1 - c) * z := by
  obtain ⟨c, hc, h1, h2⟩ := generalized_projection_comparison M hp hq; have h1c := c1Sub hc
  exact ⟨c, hc, eqCentralOfAddSub hM (cMul hc hz) (cMulP hc hp) (cMulP hc hq)
      (by rw [cMulMul hc, hpq, mul_zero]) (by rw [← mul_add, hsum]) h1,
    eqCentralOfAddSub hM (cMul h1c hz) (cMulP h1c hq) (cMulP h1c hp)
      (by rw [cMulMul h1c, orthSymm hp hq hpq, mul_zero]) (by rw [← mul_add, add_comm, hsum]) h2⟩

private lemma conjSplit {z p q : M} (hz : IsP z) (hp : IsP p) (hq : IsP q) (hpq : p * q = 0)
    (hsum : p + q ~ₘ z) :
    ∃ p' q' : M, IsP p' ∧ IsP q' ∧ p' * q' = 0 ∧ p' + q' = z ∧ p ~ₘ p' ∧ q ~ₘ q' := by
  obtain ⟨p', hp', hp'z, hpp', hsub⟩ := conjSubOfEq (hp.add hq hpq) hz hp (pAddL hp hpq) hsum
  exact ⟨p', z - p', hp', pSubP hp' hz hp'z, hp'z.mul_sub hp', by abel, hpp',
    by simpa only [add_sub_cancel_left] using hsub⟩

private lemma eqCentralOfNotRight (hM : M.IsProperlyInfinite) {z p q : M} (hz : IsCP z)
    (hp : IsP p) (hq : IsP q) (hpq : p * q = 0) (hsum : p + q ~ₘ z)
    (hno : ∀ z' : M, IsCP z' → z' ≠ 0 → z' ≤ₚ z → ¬ (z' * q ~ₘ z')) : p ~ₘ z := by
  obtain ⟨p', q', hp', hq', hp'q', hadd', hpp', hqq'⟩ := conjSplit hz.1 hp hq hpq hsum
  obtain ⟨c, hc, hcq', h1cp'⟩ := propInfDichotomy hM hz hp' hq' hp'q' hadd'
  have hcz0 : c * z = 0 := by
    by_contra hne
    have hcz := cMul hc hz; have hq'z : q' ≤ₚ z := hadd' ▸ pAddR hp' hq' hp'q'
    exact hno (c * z) hcz hne (cMulLeR hc hz.1) ((hcz.murrayVonNeumannEquiv_mul hqq').trans
      (cMulP hcz hq) (cMulP hcz hq') hcz.1
      ((by rw [mul_assoc, hq'z.mul_eq_right hq' hz.1] : (c * z) * q' = c * q').symm ▸ hcq'))
  have hcp'0 : c * p' = 0 := pLeZero.mp <| by rw [← hcz0]; exact cMulLe hc (hadd' ▸ pAddL hp' hp'q')
  rw [show (1 - c) * z = z by rw [sub_mul, one_mul, hcz0, sub_zero],
    show (1 - c) * p' = p' by rw [sub_mul, one_mul, hcp'0, sub_zero]] at h1cp'
  exact hpp'.trans hp hp' hz.1 h1cp'

private lemma greedyBalanceOneSide {z : M} (hz : IsCP z) {R c : ℕ → M} (hR : ∀ k, IsP (R k))
    (hRo : ∀ i j, i ≠ j → R i * R j = 0) (hRle : ∀ k, R k ≤ₚ z) (hc : ∀ k, IsCP (c k))
    (htail : ∀ k, projSupFamily (fun m ↦ R (k + m)) ~ₘ z)
    (hcomp : ∀ k, ((1 - c k) * ∑ i ∈ Finset.range k, (1 - c i) * R i) ≾ₘ
      ((1 - c k) * ∑ i ∈ Finset.range k, c i * R i)) :
    projSupFamily (fun k ↦ (1 - c k) * R k) ≾ₘ projSupFamily (fun k ↦ c k * R k) := by
  let Aseq (k : ℕ) := ∑ i ∈ Finset.range k, c i * R i
  let Bseq (k : ℕ) := ∑ i ∈ Finset.range k, (1 - c i) * R i
  let A := projSupFamily (fun k ↦ c k * R k); let B := projSupFamily (fun k ↦ (1 - c k) * R k)
  have hcR (k : ℕ) := cMulP (hc k) (hR k); have h1cR (k : ℕ) := cMulP (c1Sub (hc k)) (hR k)
  have hA := supP (fun k ↦ c k * R k); have hB := supP (fun k ↦ (1 - c k) * R k)
  have hAz : A ≤ₚ z := supLe hcR hz.1 fun k ↦ (cMulLeR (hc k) (hR k)).trans (hRle k)
  have hBz : B ≤ₚ z := supLe h1cR hz.1 fun k ↦ (cMulLeR (c1Sub (hc k)) (hR k)).trans (hRle k)
  have hAp (k : ℕ) : IsP (Aseq k) :=
    isStarProjection_finset_sum _ _ (fun i _ ↦ hcR i) (fun i _ j _ h ↦ cMulO (hc j) (hRo i j h))
  have hBp (k : ℕ) : IsP (Bseq k) := isStarProjection_finset_sum _ _
    (fun i _ ↦ h1cR i) (fun i _ j _ h ↦ cMulO (c1Sub (hc j)) (hRo i j h))
  have hAle (k : ℕ) : Aseq k ≤ₚ A := projLe_iff.mpr <| by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ (leSup _ hcR i).mul_eq
  have hmemB {n i : ℕ} (hi : i < n) : (1 - c i) * R i ≤ₚ Bseq n := projLe_finset_sum
    (s := Finset.range n) (p := fun j ↦ (1 - c j) * R j) (fun j _ ↦ h1cR j)
    (fun j _ l _ h ↦ cMulO (c1Sub (hc l)) (hRo j l h)) (Finset.mem_range.mpr hi)
  have hBm (m n) (hmn : m ≤ n) : Bseq m ≤ₚ Bseq n := projLe_iff.mpr <| by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i hi ↦
      (hmemB (lt_of_lt_of_le (Finset.mem_range.mp hi) hmn)).mul_eq
  have hBsup : projSupFamily Bseq = B := (supLe hBp hB fun k ↦ projLe_iff.mpr <| by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ (leSup _ h1cR i).mul_eq).antisymm
      (supP Bseq) hB (supLe h1cR (supP Bseq) fun k ↦ (hmemB (Nat.lt_succ_self k)).trans
        (leSup Bseq hBp _))
  let s (k : ℕ) := projSupFamily (fun m ↦ 1 - c (k + m))
  have hsc (k : ℕ) := cSup fun m ↦ c1Sub (hc (k + m))
  let d (k : ℕ) := z * (1 - s k); have hdc (k : ℕ) := cMul hz (c1Sub (hsc k))
  have hdm (k : ℕ) : d k ≤ₚ d (k + 1) := cMulLe hz <| pSubLe (hsc (k + 1)).1 (hsc k).1 (.one M)
    (supLe (fun m ↦ (c1Sub (hc (k + 1 + m))).1) (hsc k).1 fun m ↦ by
      simpa only [show k + (m + 1) = k + 1 + m by omega] using
        leSup (fun j ↦ 1 - c (k + j)) (fun j ↦ (c1Sub (hc (k + j))).1) (m + 1)) pLeOne
  let d_inf := projSupFamily d; have hd_inf_c := cSup hdc
  have hd_inf_le : d_inf ≤ₚ z := supLe (fun k ↦ (hdc k).1) hz.1 fun _ ↦ cMulLeL hz
  have hd_sub (k : ℕ) : d k * B ≾ₘ d k * A := by
    have hdck (m : ℕ) : d k * c (k + m) = d k := by
      have h0 : d k * (1 - c (k + m)) = 0 := orthLe (c1Sub (hc (k + m))).1 (hsc k).1
        (cMulLeR hz (c1Sub (hsc k)).1) (leSup _ (fun j ↦ (c1Sub (hc (k + j))).1) m)
        (pLeOne.sub_mul (hsc k).1 (.one M))
      rw [mul_sub, mul_one] at h0; exact (sub_eq_zero.mp h0).symm
    have hGk_le : d k * projSupFamily (fun m ↦ R (k + m)) ≤ₚ d k * A := by
      rw [cMulSup (hdc k) (fun m ↦ hR (k + m))]
      refine supLe (fun m ↦ cMulP (hdc k) (hR (k + m))) (cMulP (hdc k) hA) fun m ↦ ?_
      rw [show d k * R (k + m) = d k * (c (k + m) * R (k + m)) by rw [← mul_assoc, hdck m]]
      exact cMulLe (hdc k) (leSup _ hcR (k + m))
    have hdk_eq := ((cMulLeL hz).mul_eq ▸ (hdc k).murrayVonNeumannEquiv_mul (htail k)).symm
    have hGkp := cMulP (hdc k) (supP (fun m ↦ R (k + m)))
    exact subOfLeSubLe (cMulP (hdc k) hB) (hdc k).1 hGkp (cMulLeL (hdc k))
      (hdk_eq.murrayVonNeumannSubequiv hGkp) hGk_le
  let dd : ℕ → M := fun k ↦ match k with | 0 => d 0 | n + 1 => d (n + 1) - d n
  obtain ⟨_, hddo, hddl, hdds⟩ := supMonoDiffs (fun k ↦ (hdc k).1) hdm
  have hddc (k : ℕ) : IsCP (dd k) := by
    cases k with | zero => exact hdc 0 | succ n => exact cSub (hdc _) (hdc n) (hdm n)
  have hd_inf_sub : d_inf * B ≾ₘ d_inf * A := subOfCentralCover hddc hddo hdds hB hA fun k ↦ by
    rw [show dd k * B = dd k * (d k * B) by rw [← mul_assoc, (hddl k).mul_eq],
      show dd k * A = dd k * (d k * A) by rw [← mul_assoc, (hddl k).mul_eq]]
    exact (hddc k).murrayVonNeumannSubequiv_mul (hd_sub k)
  let e := z - d_inf; have hec := cSub hz hd_inf_c hd_inf_le; have hele := pSubS hz.1 hd_inf_le
  have hedk (k : ℕ) : e * d k = 0 := orthLe (hdc k).1 hd_inf_c.1 (projLe_refl hec.1)
    (leSup d (fun j ↦ (hdc j).1) k) (hd_inf_le.sub_mul hd_inf_c.1 hz.1)
  have heBseq (m : ℕ) : e * Bseq m ≾ₘ e * A := by
    let w (j : ℕ) := e * (1 - c (m + j)); have hwc (j : ℕ) := cMul hec (c1Sub (hc (m + j)))
    have hws : projSupFamily w = e := by
      rw [← cMulSup hec (fun j ↦ (c1Sub (hc (m + j))).1)]
      have h0 : e * (1 - s m) = 0 := by
        have h1 : e * z = e := hele.mul_eq
        rw [← h1, mul_assoc]; exact hedk m
      rw [mul_sub, mul_one] at h0; exact (sub_eq_zero.mp h0).symm
    let S : ℕ → M := Nat.rec 0 (fun j acc ↦ acc + (1 - acc) * w j)
    have hS (j : ℕ) : IsCP (S j) ∧ S j ≤ₚ e ∧ S j ≤ₚ S (j + 1) := by
      induction j with
      | zero => exact ⟨⟨.zero M, fun x ↦ by change x * 0 = 0 * x; rw [mul_zero, zero_mul]⟩,
          projLe_iff.mpr (zero_mul e), projLe_iff.mpr (zero_mul _)⟩
      | succ k ih =>
        have h1S := c1Sub ih.1
        have hSk1 := cAdd ih.1 (cMul h1S (hwc k))
          (by rw [← mul_assoc, pLeOne.mul_sub ih.1.1, zero_mul])
        exact ⟨hSk1, pAddLe ih.2.1 ((cMulLeR h1S (hwc k).1).trans (cMulLeL hec)),
          pAddL hSk1.1 (by rw [← mul_assoc, pLeOne.mul_sub hSk1.1, zero_mul])⟩
    let u (j : ℕ) := (1 - S j) * w j; have huc (j : ℕ) := cMul (c1Sub (hS j).1) (hwc j)
    have huo (i j) (h : i ≠ j) : u i * u j = 0 := by
      obtain ⟨_, hdSo, _, _⟩ := supMonoDiffs (fun j ↦ (hS j).1.1) (fun j ↦ (hS j).2.2)
      have heq (k : ℕ) : u k = S (k + 1) - S k := by
        change (1 - S k) * w k = (S k + (1 - S k) * w k) - S k; abel
      simpa only [← heq] using hdSo (i + 1) (j + 1) (by omega)
    have hus : projSupFamily u = e := by
      have hSle (j : ℕ) : S j ≤ₚ projSupFamily u := by
        induction j with
        | zero => exact projLe_iff.mpr (zero_mul _)
        | succ k ih => exact pAddLe ih (leSup u (fun l ↦ (huc l).1) k)
      refine (supLe (fun j ↦ (huc j).1) hec.1 fun j ↦
        (cMulLeR (c1Sub (hS j).1) (hwc j).1).trans (cMulLeL hec)).antisymm (supP u) hec.1 ?_
      rw [← hws]; refine supLe (fun j ↦ (hwc j).1) (supP u) fun j ↦ ?_
      rw [show w j = S j * w j + (1 - S j) * w j by rw [← add_mul, add_sub_cancel, one_mul]]
      exact pAddLe ((cMulLeL (hS j).1).trans (hSle j)) (leSup u (fun l ↦ (huc l).1) j)
    refine subOfCentralCover huc huo hus (hBp m) hA fun j ↦ ?_
    have huj : u j ≤ₚ 1 - c (m + j) :=
      (cMulLeR (c1Sub (hS j).1) (hwc j).1).trans (cMulLeR hec (c1Sub (hc (m + j))).1)
    exact subOfLeSubLe (cMulP (huc j) (hBp m)) (cMulP (huc j) (hBp (m + j)))
      (cMulP (huc j) (hAp (m + j))) (cMulLe (huc j) (hBm m (m + j) (Nat.le_add_right m j)))
      (by rw [show u j * Bseq (m + j) = u j * ((1 - c (m + j)) * Bseq (m + j)) by
                rw [← mul_assoc, huj.mul_eq],
              show u j * Aseq (m + j) = u j * ((1 - c (m + j)) * Aseq (m + j)) by
                rw [← mul_assoc, huj.mul_eq]]
          exact (huc j).murrayVonNeumannSubequiv_mul (hcomp (m + j)))
      (cMulLe (huc j) (hAle (m + j)))
  have he_sub : e * B ≾ₘ e * A := by
    rw [← hBsup, cMulSup hec hBp]
    exact murrayVonNeumannSubequiv_projSupFamily_of_monotone (cMulP hec hA)
      (fun m ↦ cMulP hec (hBp m)) (fun m ↦ cMulLe hec (hBm m (m + 1) (Nat.le_succ m))) heBseq
  have hsum := hd_inf_sub.add (cMulP hd_inf_c hB) (cMulP hec hB) (cMulP hd_inf_c hA) (cMulP hec hA)
    (cOrth hec (hd_inf_le.mul_sub hd_inf_c.1)) (cOrth hec (hd_inf_le.mul_sub hd_inf_c.1)) he_sub
  rwa [← add_mul, ← add_mul, show d_inf + e = z by dsimp only [e]; abel,
    hBz.mul_eq_right hB hz.1, hAz.mul_eq_right hA hz.1] at hsum

private lemma existsGreedyBalance (hM : M.IsProperlyInfinite) {z U : M} (hz : IsCP z)
    (hU : U ∈ unitary M) {R : ℕ → M} (hR : ∀ k, IsP (R k)) (hRo : ∀ i j, i ≠ j → R i * R j = 0)
    (hRle : ∀ k, R k ≤ₚ z) (hRc : ∀ k, Commute U (R k)) (hRsup : projSupFamily R ~ₘ z)
    (htail : ∀ k, projSupFamily (fun m ↦ R (k + m)) ~ₘ z) :
    ∃ A B : M, IsP A ∧ IsP B ∧ A * B = 0 ∧ A ≤ₚ z ∧ B ≤ₚ z ∧ Commute U A ∧ Commute U B ∧
      A + B = projSupFamily R ∧ A ~ₘ z ∧ B ~ₘ z := by
  let Inv (k : ℕ) (p : M × M) : Prop :=
    IsP p.1 ∧ IsP p.2 ∧ (∀ i, k ≤ i → p.1 * R i = 0 ∧ p.2 * R i = 0)
  have hstep (k : ℕ) (p : M × M) (hp : Inv k p) : ∃ c : M, IsCP c ∧ c * p.1 ≾ₘ c * p.2 ∧
      (1 - c) * p.2 ≾ₘ (1 - c) * p.1 ∧ Inv (k + 1) (p.1 + c * R k, p.2 + (1 - c) * R k) := by
    obtain ⟨c, hc, h1, h2⟩ := generalized_projection_comparison M hp.1 hp.2.1; have h1c := c1Sub hc
    exact ⟨c, hc, h1, h2,
      hp.1.add (cMulP hc (hR k))
        (by rw [← mul_assoc, hc.2 p.1, mul_assoc, (hp.2.2 k le_rfl).1, mul_zero]),
      hp.2.1.add (cMulP h1c (hR k))
        (by rw [← mul_assoc, h1c.2 p.2, mul_assoc, (hp.2.2 k le_rfl).2, mul_zero]),
      fun i hi ↦
        ⟨by rw [add_mul, (hp.2.2 i (by omega)).1, zero_add, mul_assoc, hRo k i (by omega),
              mul_zero],
         by rw [add_mul, (hp.2.2 i (by omega)).2, zero_add, mul_assoc, hRo k i (by omega),
              mul_zero]⟩⟩
  let seq : ∀ k : ℕ, {p : M × M // Inv k p} := fun k ↦ Nat.rec
    ⟨(0, 0), .zero M, .zero M, fun _ _ ↦ ⟨zero_mul _, zero_mul _⟩⟩
    (fun k s ↦ let c := (hstep k s.1 s.2).choose
      ⟨(s.1.1 + c * R k, s.1.2 + (1 - c) * R k), (hstep k s.1 s.2).choose_spec.2.2.2⟩) k
  let c (k : ℕ) := (hstep k (seq k).1 (seq k).2).choose
  have hc (k : ℕ) := (hstep k (seq k).1 (seq k).2).choose_spec.1
  have hsum (k : ℕ) : (seq k).1.1 = ∑ i ∈ Finset.range k, c i * R i ∧
      (seq k).1.2 = ∑ i ∈ Finset.range k, (1 - c i) * R i := by
    induction k with
    | zero => simp [seq]
    | succ k ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ← ih.1, ← ih.2]; exact ⟨rfl, rfl⟩
  let A := projSupFamily (fun k ↦ c k * R k); let B := projSupFamily (fun k ↦ (1 - c k) * R k)
  have hcR (k : ℕ) := cMulP (hc k) (hR k); have h1cR (k : ℕ) := cMulP (c1Sub (hc k)) (hR k)
  obtain ⟨hABo, hABa⟩ := supAddEq hcR h1cR fun i j ↦ by
    by_cases hij : i = j
    · subst hij; exact cOrth (c1Sub (hc i)) (pLeOne.mul_sub (hc i).1)
    · exact cMulO (c1Sub (hc j)) (hRo i j hij)
  have hABs : A + B = projSupFamily R := by
    rw [hABa]; congr 1; funext k; rw [← add_mul, add_sub_cancel, one_mul]
  have hBA : B ≾ₘ A := greedyBalanceOneSide hz hR hRo hRle hc htail fun k ↦ by
    rw [← (hsum k).1, ← (hsum k).2]; exact (hstep k (seq k).1 (seq k).2).choose_spec.2.2.1
  have hAB : A ≾ₘ B := by
    simpa only [sub_sub_cancel] using
      greedyBalanceOneSide hz hR hRo hRle (fun k ↦ c1Sub (hc k)) htail fun k ↦ by
        simp only [sub_sub_cancel]; rw [← (hsum k).1, ← (hsum k).2]
        exact (hstep k (seq k).1 (seq k).2).choose_spec.2.1
  have hA := supP (fun k ↦ c k * R k); have hB := supP (fun k ↦ (1 - c k) * R k)
  have hABe := murrayVonNeumannEquiv_of_subequiv_of_subequiv hA hB hAB hBA
  obtain ⟨p', q', hp', hq', hp'q', hadd', hpp', hqq'⟩ :=
    conjSplit hz.1 hA hB hABo (hABs.symm ▸ hRsup)
  have hBz := hqq'.trans hB hq' hz.1 <| eqCentralOfAddSub hM hz hp' hq' hp'q' hadd'
    (((hpp'.symm.trans hp' hA hB hABe).trans hp' hB hq' hqq').murrayVonNeumannSubequiv hq')
  exact ⟨A, B, hA, hB, hABo, supLe hcR hz.1 (fun k ↦ (cMulLeR (hc k) (hR k)).trans (hRle k)),
    supLe h1cR hz.1 (fun k ↦ (cMulLeR (c1Sub (hc k)) (hR k)).trans (hRle k)),
    commSup (fun k ↦ Commute.mul_right ((hc k).2 U) (hRc k))
      (fun k ↦ Commute.mul_right ((hc k).2 (star U)) (commStar hU (hRc k))),
    commSup (fun k ↦ Commute.mul_right ((c1Sub (hc k)).2 U) (hRc k))
      (fun k ↦ Commute.mul_right ((c1Sub (hc k)).2 (star U)) (commStar hU (hRc k))),
    hABs, hABe.trans hA hB hz.1 hBz, hBz⟩

end DichotomyAndGreedy

/-! ### Section 4: Local and Global Reducing Halving for Unitaries -/

section ReducingHalving

variable {M : VonNeumannAlgebra H}
private lemma existsMaxCentralSub {p : M} (hp : IsP p) : ∃ z : M, IsCP z ∧ z * p ≾ₘ z * (1 - p) ∧
    (1 - z) * (1 - p) ≾ₘ (1 - z) * p ∧ ∀ c : M, IsCP c → c * p ≾ₘ c * (1 - p) → c ≤ₚ z := by
  have h1p := pSubP hp (.one M) pLeOne
  obtain ⟨Z, hZ, hZo, hz, hZmax⟩ := existsMaxOrthCentral (fun c : M ↦ c * p ≾ₘ c * (1 - p))
  let z : M := projSupFamily (fun c : Z ↦ (c : M)); have h1z := c1Sub hz
  have hzp := subOfCentralCover (fun c : Z ↦ (hZ c.1 c.2).1)
    (fun c₁ c₂ h ↦ hZo c₁.2 c₂.2 (fun he ↦ h (Subtype.ext he))) rfl hp h1p
    (fun c : Z ↦ (hZ c.1 c.2).2.2)
  have hmax (c : M) (hc : IsCP c) (hsub : c * p ≾ₘ c * (1 - p)) : c ≤ₚ z := by
    have hc'0 : c * (1 - z) = 0 := by
      by_contra hne
      exact hZmax (c * (1 - z)) (cMul hc h1z) hne (cMulLeR hc h1z.1) <| by
        rw [h1z.2 c, mul_assoc, mul_assoc]; exact h1z.murrayVonNeumannSubequiv_mul hsub
    rw [mul_sub, mul_one] at hc'0; exact projLe_iff.mpr (sub_eq_zero.mp hc'0).symm
  obtain ⟨d, hd, h1, h2⟩ := generalized_projection_comparison M (cMulP h1z hp) (cMulP h1z h1p)
  have hd_le := hmax (d * (1 - z)) (cMul hd h1z) (by rwa [mul_assoc, mul_assoc])
  have hd1z0 : d * (1 - z) = 0 := by
    have h := orthLe hz.1 hz.1 (cMulLeR hd h1z.1) (projLe_refl hz.1) (pLeOne.sub_mul hz.1 (.one M))
    rwa [hd_le.mul_eq] at h
  exact ⟨z, hz, hzp, by rwa [← mul_assoc, ← mul_assoc,
    show (1 - d) * (1 - z) = 1 - z by rw [sub_mul, one_mul, hd1z0, sub_zero]] at h2, hmax⟩

private lemma spectralMedianComm {H_op : M} (hHsa : IsSelfAdjoint H_op) (hH0 : 0 ≤ H_op)
    {w : ℕ → ℕ → M} (hwc : ∀ n k, IsCP (w n k)) (hwo : ∀ n i j, i ≠ j → w n i * w n j = 0)
    (hws : ∀ n, ∑ k ∈ Finset.range (2 ^ (n + 1)), w n k = 1)
    {F_lt F_gt : ℕ → M} (hFlt : ∀ n, IsP (F_lt n)) (hFgt : ∀ n, IsP (F_gt n))
    (hwkL : ∀ n k, k < 2 ^ (n + 1) →
      w n k * F_lt n = w n k * spectralProjLe H_op hH0 (((k : ℝ) - 1) / (2 : ℝ) ^ n - 1))
    (hwkG : ∀ n k, k < 2 ^ (n + 1) →
      w n k * F_gt n = w n k * (1 - spectralProjLe H_op hH0 (((k : ℝ) + 2) / (2 : ℝ) ^ n - 1)))
    (hHL : ∀ n, Commute H_op (F_lt n)) (hHG : ∀ n, Commute H_op (F_gt n))
    (hQlg : projSupFamily F_lt * projSupFamily F_gt = 0) {r : M} (hr : IsP r)
    (hrQ : r ≤ₚ 1 - (projSupFamily F_lt + projSupFamily F_gt)) : Commute H_op r := by
  let Q_eq := 1 - (projSupFamily F_lt + projSupFamily F_gt)
  have hQlgP := (supP F_lt).add (supP F_gt) hQlg; have hQeq := pSubP hQlgP (.one M) pLeOne
  have hHQeq : Commute H_op Q_eq := (Commute.one_right H_op).sub_right <|
    (commSup hHL fun n ↦ by rw [hHsa.star_eq]; exact hHL n).add_right
      (commSup hHG fun n ↦ by rw [hHsa.star_eq]; exact hHG n)
  have hQL (n : ℕ) : Q_eq * F_lt n = 0 := orthLe (hFlt n) hQlgP (projLe_refl hQeq)
    ((leSup F_lt hFlt n).trans (pAddL (supP F_lt) hQlg)) (pLeOne.sub_mul hQlgP (.one M))
  have hQG (n : ℕ) : Q_eq * F_gt n = 0 := orthLe (hFgt n) hQlgP (projLe_refl hQeq)
    ((leSup F_gt hFgt n).trans (pAddR (supP F_lt) (supP F_gt) hQlg)) (pLeOne.sub_mul hQlgP (.one M))
  have hbound (n : ℕ) : ‖H_op * r - r * H_op‖ ≤ (4 * ‖r‖) * ((2 : ℝ)⁻¹ ^ n) := by
    let I := Finset.range (2 ^ (n + 1)); let g (k : ℕ) : ℝ := (k : ℝ) / (2 : ℝ) ^ n - 1
    let ε : ℝ := 2 * (2 : ℝ)⁻¹ ^ n; let Tn : M := ∑ k ∈ I, ((g k : ℝ) : ℂ) • w n k
    have hTnc (x : M) : x * Tn = Tn * x := by
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_smul_comm, smul_mul_assoc, (hwc n k).2 x]
    have hTnsa : IsSelfAdjoint Tn := by
      rw [IsSelfAdjoint]; dsimp only [Tn]; rw [star_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [star_smul, Complex.star_def, Complex.conj_ofReal, pStar (hwc n k).1]
    let Dn : M := Q_eq * (H_op - Tn) * Q_eq
    have hDn : ‖Dn‖ ≤ ε := by
      have hdec : Dn = ∑ k ∈ I, (w n k * Q_eq) * (H_op - Tn) * (w n k * Q_eq) := by
        rw [show Dn = ∑ k ∈ I, w n k * Dn by rw [← Finset.sum_mul, hws n, one_mul]]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp only [Dn]
        calc w n k * (Q_eq * (H_op - Tn) * Q_eq)
            = (w n k * w n k) * (Q_eq * (H_op - Tn) * Q_eq) := by rw [pIdem (hwc n k).1]
          _ = w n k * (w n k * (Q_eq * (H_op - Tn)) * Q_eq) := by simp only [mul_assoc]
          _ = w n k * ((Q_eq * (H_op - Tn)) * w n k * Q_eq) := by
              rw [← (hwc n k).2 (Q_eq * (H_op - Tn))]
          _ = (w n k * Q_eq) * (H_op - Tn) * (w n k * Q_eq) := by simp only [mul_assoc]
      have hkp (k : ℕ) (hk : k < 2 ^ (n + 1)) :
          -((ε : ℂ) • (w n k * Q_eq)) ≤ (w n k * Q_eq) * (H_op - Tn) * (w n k * Q_eq) ∧
          (w n k * Q_eq) * (H_op - Tn) * (w n k * Q_eq) ≤ (ε : ℂ) • (w n k * Q_eq) := by
        set rk := w n k * Q_eq; have hrk := cMulP (hwc n k) hQeq
        have hTnk : w n k * Tn = ((g k : ℝ) : ℂ) • w n k := by
          dsimp only [Tn]; rw [Finset.mul_sum, Finset.sum_eq_single k]
          · rw [mul_smul_comm, pIdem (hwc n k).1]
          · intro j _ hjk; rw [mul_smul_comm, hwo n k j (Ne.symm hjk), smul_zero]
          · intro h; exact absurd (Finset.mem_range.mpr hk) h
        have hrkT : rk * Tn * rk = ((g k : ℝ) : ℂ) • rk := by
          dsimp only [rk]; rw [mul_assoc (w n k), hTnc Q_eq, ← mul_assoc (w n k) Tn, hTnk]
          rw [smul_mul_assoc, smul_mul_assoc]; congr 1
          calc w n k * Q_eq * (w n k * Q_eq)
              = w n k * (Q_eq * w n k) * Q_eq := by simp only [mul_assoc]
            _ = (w n k * w n k) * (Q_eq * Q_eq) := by rw [(hwc n k).2 Q_eq]; simp only [mul_assoc]
            _ = w n k * Q_eq := by rw [pIdem (hwc n k).1, pIdem hQeq]
        have hrk_gt : rk ≤ₚ spectralProjGt H_op hH0 (((k : ℝ) - 1) / (2 : ℝ) ^ n - 1) :=
          projLe_iff.mpr <| by
            rw [spectralProjGt_def, mul_sub, mul_one]; refine sub_eq_self.mpr ?_
            dsimp only [rk]; rw [← (hwc n k).2 Q_eq, mul_assoc, ← hwkL n k hk, ← mul_assoc,
              (hwc n k).2 Q_eq, mul_assoc, hQL n, mul_zero]
        have hrk_le : rk ≤ₚ spectralProjLe H_op hH0 (((k : ℝ) + 2) / (2 : ℝ) ^ n - 1) :=
          projLe_iff.mpr <| (sub_eq_zero.mp <| by
            rw [← mul_one_sub]; dsimp only [rk]; rw [← (hwc n k).2 Q_eq, mul_assoc, ← hwkG n k hk,
              ← mul_assoc, (hwc n k).2 Q_eq, mul_assoc, hQG n, mul_zero]).symm
        rw [mul_sub rk H_op Tn, sub_mul (rk * H_op) (rk * Tn) rk, hrkT]
        refine ⟨le_trans ?_ (sub_le_sub_right (spGtConj hH0 hrk hrk_gt) _),
          le_trans (sub_le_sub_right (spLeConj hH0 hrk hrk_le) _) ?_⟩
        · rw [← sub_smul, ← Complex.ofReal_sub, ← neg_smul, ← Complex.ofReal_neg]
          exact smul_le_smul_of_nonneg (by
            dsimp only [g, ε]; rw [inv_pow, ← div_eq_mul_inv, sub_div]
            have h2 : (2 : ℝ) / (2 : ℝ) ^ n = 2 * (1 / (2 : ℝ) ^ n) := by ring
            linarith [show (0 : ℝ) ≤ 1 / (2 : ℝ) ^ n by positivity]) (isStarProjection_nonneg hrk)
        · rw [← sub_smul, ← Complex.ofReal_sub]
          exact smul_le_smul_of_nonneg (by
            dsimp only [g, ε]; rw [inv_pow, ← div_eq_mul_inv, add_div]; linarith)
            (isStarProjection_nonneg hrk)
      have hsum_eq : ∑ k ∈ I, w n k * Q_eq = Q_eq := by rw [← Finset.sum_mul, hws n, one_mul]
      refine norm_le_of_neg_smul_le_of_le_smul (by
          rw [IsSelfAdjoint]; dsimp only [Dn]
          rw [star_mul, star_mul, pStar hQeq, (hHsa.sub hTnsa).star_eq, mul_assoc])
        (by positivity) ?_ ?_
      · refine (neg_le_neg
          (smul_le_smul_of_le (by positivity) (isStarProjection_le_one hQeq))).trans ?_
        change -((ε : ℂ) • Q_eq) ≤ Dn
        rw [← hsum_eq, Finset.smul_sum, ← Finset.sum_neg_distrib, hdec]
        exact Finset.sum_le_sum fun k hk ↦ (hkp k (Finset.mem_range.mp hk)).1
      · exact (by rw [hdec]; exact Finset.sum_le_sum fun k hk ↦ (hkp k (Finset.mem_range.mp hk)).2
          : Dn ≤ ∑ k ∈ I, (ε : ℂ) • (w n k * Q_eq)).trans
          (by rw [← Finset.smul_sum, hsum_eq]
              exact smul_le_smul_of_le (by positivity) (isStarProjection_le_one hQeq))
    have hcomm_eq : H_op * r - r * H_op = Dn * r - r * Dn := by
      have hQc := (hHQeq.sub_left (Commute.symm (hTnc Q_eq))).eq
      have h1 : Dn * r = (H_op - Tn) * r := by
        dsimp only [Dn]
        rw [mul_assoc, hrQ.mul_eq_right hr hQeq, ← hQc, mul_assoc, hrQ.mul_eq_right hr hQeq]
      have h2 : r * Dn = r * (H_op - Tn) := by
        dsimp only [Dn]
        rw [← mul_assoc, ← mul_assoc, hrQ.mul_eq, mul_assoc, hQc, ← mul_assoc, hrQ.mul_eq]
      rw [h1, h2, sub_mul, mul_sub, hTnc r]; abel
    rw [hcomm_eq]
    calc ‖Dn * r - r * Dn‖ ≤ ‖Dn‖ * ‖r‖ + ‖r‖ * ‖Dn‖ :=
          (norm_sub_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ ≤ ε * ‖r‖ + ‖r‖ * ε := by gcongr
      _ = (4 * ‖r‖) * (2 : ℝ)⁻¹ ^ n := by dsimp only [ε]; ring
  exact sub_eq_zero.mp <| norm_le_zero_iff.mp <| ge_of_tendsto (by simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).const_mul (4 * ‖r‖))
    (Filter.Eventually.of_forall hbound)

private lemma existsSpectralMedianSplit {U : M} (hU : U ∈ unitary M) :
    ∃ F_lt F_gt : ℕ → M, (∀ n, IsP (F_lt n)) ∧ (∀ n, IsP (F_gt n)) ∧
    (∀ n, F_lt n ≤ₚ F_lt (n + 1)) ∧ (∀ n, F_gt n ≤ₚ F_gt (n + 1)) ∧
    (∀ n, Commute U (F_lt n)) ∧ (∀ n, Commute U (F_gt n)) ∧
    (∀ n, F_lt n ≾ₘ 1 - F_lt n) ∧ (∀ n, F_gt n ≾ₘ 1 - F_gt n) ∧
    projSupFamily F_lt * projSupFamily F_gt = 0 ∧
    ∀ r : M, IsP r → r ≤ₚ 1 - (projSupFamily F_lt + projSupFamily F_gt) → Commute U r := by
  obtain ⟨H_op, hHsa, hH0, hH1, -, -, hHexp⟩ := exists_unitary_borelLog_spectrum_Icc hU
  let P (t : ℝ) := spectralProjLe H_op hH0 t
  have hP (t : ℝ) := isStarProjection_spectralProjLe H_op hH0 t
  have h1P (t : ℝ) := pSubP (hP t) (.one M) pLeOne
  have hHP (t : ℝ) : Commute H_op (P t) := commute_spectralProjLe H_op hH0 t
  choose z hzc hz_sub h1z_sub hz_max using fun t ↦ existsMaxCentralSub (hP t)
  have hz_anti : ∀ {s t : ℝ}, s ≤ t → z t ≤ₚ z s := fun {s t} hst ↦
    hz_max s (z t) (hzc t) <| subOfLeSubLe (cMulP (hzc t) (hP s)) (cMulP (hzc t) (hP t))
      (cMulP (hzc t) (h1P t)) (cMulLe (hzc t) (projLe_spectralProjLe hH0 hst)) (hz_sub t)
      (cMulLe (hzc t) (le1SubSpLe hH0 hst))
  have hz1 : z 1 = 0 := by
    have hP1 : spectralProjLe H_op hH0 1 = 1 :=
      spectralProjLe_eq_one_of_le hH0 (by simpa only [Complex.ofReal_one, one_smul] using hH1)
    have h := hz_sub 1; rw [hP1, sub_self, mul_one, mul_zero] at h
    exact (murrayVonNeumannSubequiv_zero_right_iff (hzc 1).1).mp h
  have hzm1 : z (-1) = 1 := by
    have hPneg1 : spectralProjLe H_op hH0 (-1) = 0 := by
      have h0 : (0 : M) ≤ P (-1) * H_op * P (-1) := by
        have h := star_right_conjugate_le_of_le (u := P (-1)) hH0
        rwa [mul_zero, zero_mul, pStar (hP (-1))] at h
      have h1 := h0.trans (spLeConj hH0 (hP (-1)) (projLe_refl (hP (-1))))
      rw [Complex.ofReal_neg, Complex.ofReal_one, neg_smul, one_smul] at h1
      exact le_antisymm (neg_nonneg.mp h1) (isStarProjection_nonneg (hP (-1)))
    exact pLeOne.antisymm (hzc (-1)).1 (.one M) <| hz_max (-1) 1 cOne <| by
      rw [hPneg1, mul_zero]; exact (projLe_iff.mpr (zero_mul _)).murrayVonNeumannSubequiv (.zero M)
  let g (n k : ℕ) : ℝ := (k : ℝ) / (2 : ℝ) ^ n - 1; let w (n k : ℕ) := z (g n k) - z (g n (k + 1))
  have hstep (n k : ℕ) : g n k ≤ g n (k + 1) := sub_le_sub_right
    (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) (by positivity)) 1
  have hwc (n k : ℕ) := cSub (hzc _) (hzc _) (hz_anti (hstep n k))
  have hwo (n : ℕ) : ∀ i j, i ≠ j → w n i * w n j = 0 := fun i j hne ↦ by
    have hlt (a b : ℕ) (hab : a < b) : w n a * w n b = 0 :=
      orthLe (hwc n b).1 (hzc _).1 (projLe_refl (hwc n a).1)
        ((pSubS (hzc _).1 (hz_anti (hstep n b))).trans (hz_anti (sub_le_sub_right
          (div_le_div_of_nonneg_right (by exact_mod_cast hab) (by positivity)) 1)))
        ((hz_anti (hstep n a)).sub_mul (hzc _).1 (hzc _).1)
    exact (lt_or_gt_of_ne hne).elim (hlt i j) fun h ↦ orthSymm (hwc n j).1 (hwc n i).1 (hlt j i h)
  have hws (n : ℕ) : ∑ k ∈ Finset.range (2 ^ (n + 1)), w n k = 1 := by
    have hg0 : g n 0 = -1 := by simp [g]
    have hg1 : g n (2 ^ (n + 1)) = 1 := by
      dsimp only [g]; push_cast; rw [pow_succ]; field_simp; ring
    simpa only [hg0, hg1, hzm1, hz1, sub_zero] using
      Finset.sum_range_sub' (fun k ↦ z (g n k)) (2 ^ (n + 1))
  have h2pow (m : ℕ) (x : ℝ) : x / (2 : ℝ) ^ m = (2 * x) / (2 : ℝ) ^ (m + 1) := by
    rw [pow_succ]; field_simp
  have hw_split (n k : ℕ) : w n k = w (n + 1) (2 * k) + w (n + 1) (2 * k + 1) := by
    dsimp only [w, g]; rw [h2pow n k, h2pow n (k + 1 : ℕ)]
    rw [show ((2 * k : ℕ) : ℝ) = 2 * (k : ℝ) by push_cast; ring,
      show (((2 * k + 1 + 1 : ℕ) : ℝ)) = 2 * ((k + 1 : ℕ) : ℝ) by push_cast; ring]; abel
  let a (n k : ℕ) : ℝ := ((k : ℝ) - 1) / (2 : ℝ) ^ n - 1
  let b (n k : ℕ) : ℝ := ((k : ℝ) + 2) / (2 : ℝ) ^ n - 1
  let F_lt (n : ℕ) : M := ∑ k ∈ Finset.range (2 ^ (n + 1)), w n k * P (a n k)
  let F_gt (n : ℕ) : M := ∑ k ∈ Finset.range (2 ^ (n + 1)), w n k * (1 - P (b n k))
  have hFlt (n : ℕ) : IsP (F_lt n) := isStarProjection_finset_sum _ _
    (fun k _ ↦ cMulP (hwc n k) (hP _)) (fun i _ j _ h ↦ cOrth (hwc n j) (hwo n i j h))
  have hFgt (n : ℕ) : IsP (F_gt n) := isStarProjection_finset_sum _ _
    (fun k _ ↦ cMulP (hwc n k) (h1P _)) (fun i _ j _ h ↦ cOrth (hwc n j) (hwo n i j h))
  have hsum_m (q : ℕ → ℕ → M) (hq : ∀ n k, IsP (q n k))
      (h2k : ∀ n k, k < 2 ^ (n + 1) → q n k ≤ₚ q (n + 1) (2 * k))
      (h2k1 : ∀ n k, k < 2 ^ (n + 1) → q n k ≤ₚ q (n + 1) (2 * k + 1)) (n : ℕ) :
      (∑ k ∈ Finset.range (2 ^ (n + 1)), w n k * q n k) ≤ₚ
        (∑ k ∈ Finset.range (2 ^ (n + 2)), w (n + 1) k * q (n + 1) k) := by
    rw [projLe_iff, Finset.sum_mul]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' := Finset.mem_range.mp hk
    have hp (j : ℕ) (hj : j < 2 ^ (n + 2)) (hle : q n k ≤ₚ q (n + 1) j) :=
      (cMulLe (hwc (n + 1) j) hle).trans (projLe_finset_sum (s := Finset.range (2 ^ (n + 2)))
        (p := fun i ↦ w (n + 1) i * q (n + 1) i) (fun i _ ↦ cMulP (hwc _ i) (hq _ i))
        (fun i _ l _ h ↦ cOrth (hwc _ l) (hwo _ i l h)) (Finset.mem_range.mpr hj))
    exact (show w n k * q n k ≤ₚ _ by
      rw [hw_split n k, add_mul]
      exact pAddLe (hp (2 * k) (by rw [pow_succ]; omega) (h2k n k hk'))
        (hp (2 * k + 1) (by rw [pow_succ]; omega) (h2k1 n k hk'))).mul_eq
  have hFlt_m (n : ℕ) : F_lt n ≤ₚ F_lt (n + 1) := hsum_m (fun m k ↦ P (a m k)) (fun _ _ ↦ hP _)
    (fun m _ _ ↦ projLe_spectralProjLe hH0
      (by dsimp only [a]; rw [h2pow m]; gcongr; push_cast; linarith))
    (fun m _ _ ↦ projLe_spectralProjLe hH0
      (by dsimp only [a]; rw [h2pow m]; gcongr; push_cast; linarith)) n
  have hFgt_m (n : ℕ) : F_gt n ≤ₚ F_gt (n + 1) := hsum_m (fun m k ↦ 1 - P (b m k)) (fun _ _ ↦ h1P _)
    (fun m _ _ ↦ le1SubSpLe hH0 (by dsimp only [b]; rw [h2pow m]; gcongr; push_cast; linarith))
    (fun m _ _ ↦ le1SubSpLe hH0 (by dsimp only [b]; rw [h2pow m]; gcongr; push_cast; linarith)) n
  have hpart (n : ℕ) {p q : M} (hp : IsP p) (hq : IsP q)
      (hk : ∀ k < 2 ^ (n + 1), w n k * p ≾ₘ w n k * q) : p ≾ₘ q := by
    have hsup : projSupFamily (fun k : Fin (2 ^ (n + 1)) ↦ w n k.1) = 1 :=
      pLeOne.antisymm (supP _) (.one M) <| by
        rw [← hws n, projLe_iff, Finset.sum_mul]
        exact Finset.sum_congr rfl fun k hkn ↦ (leSup (fun j : Fin (2 ^ (n + 1)) ↦ w n j.1)
          (fun j ↦ (hwc n j.1).1) ⟨k, Finset.mem_range.mp hkn⟩).mul_eq
    simpa only [one_mul] using subOfCentralCover (fun k : Fin (2 ^ (n + 1)) ↦ hwc n k.1)
      (fun i j h ↦ hwo n i.1 j.1 (fun he ↦ h (Fin.ext he))) hsup hp hq fun k ↦ hk k.1 k.2
  have hwk (q : ℕ → M) (n k : ℕ) (hk : k < 2 ^ (n + 1)) :
      w n k * ∑ j ∈ Finset.range (2 ^ (n + 1)), w n j * q j = w n k * q k := by
    rw [Finset.mul_sum, Finset.sum_eq_single k]
    · rw [← mul_assoc, pIdem (hwc n k).1]
    · intro j _ hjk; rw [← mul_assoc, hwo n k j (Ne.symm hjk), zero_mul]
    · intro h; exact absurd (Finset.mem_range.mpr hk) h
  have hFlt_s (n : ℕ) : F_lt n ≾ₘ 1 - F_lt n :=
    hpart n (hFlt n) (pSubP (hFlt n) (.one M) pLeOne) fun k hk ↦ by
      rw [mul_sub, mul_one, hwk _ n k hk, ← mul_one_sub]
      set t : ℝ := g n k; have hle : a n k ≤ t := sub_le_sub_right (by gcongr; linarith) 1
      have hwz : w n k ≤ₚ z t := pSubS (hzc t).1 (hz_anti (hstep n k))
      exact subOfLeSubLe (cMulP (hwc n k) (hP _)) (cMulP (hwc n k) (hP t)) (cMulP (hwc n k) (h1P t))
        (cMulLe (hwc n k) (projLe_spectralProjLe hH0 hle))
        (by rw [show w n k * P t = w n k * (z t * P t) by rw [← mul_assoc, hwz.mul_eq],
              show w n k * (1 - P t) = w n k * (z t * (1 - P t)) by rw [← mul_assoc, hwz.mul_eq]]
            exact (hwc n k).murrayVonNeumannSubequiv_mul (hz_sub t))
        (cMulLe (hwc n k) (le1SubSpLe hH0 hle))
  have hFgt_s (n : ℕ) : F_gt n ≾ₘ 1 - F_gt n :=
    hpart n (hFgt n) (pSubP (hFgt n) (.one M) pLeOne) fun k hk ↦ by
      rw [mul_sub, mul_one, hwk _ n k hk,
        show w n k - w n k * (1 - P (b n k)) = w n k * P (b n k) by
          rw [mul_sub, mul_one, sub_sub_cancel]]
      set s : ℝ := g n (k + 1)
      have hle : s ≤ b n k := sub_le_sub_right (by gcongr; push_cast; linarith) 1
      have hw1z : w n k ≤ₚ 1 - z s := projLe_iff.mpr <| by
        rw [mul_sub, mul_one, (hz_anti (hstep n k)).sub_mul (hzc s).1 (hzc _).1, sub_zero]
      exact subOfLeSubLe (cMulP (hwc n k) (h1P _)) (cMulP (hwc n k) (h1P s))
        (cMulP (hwc n k) (hP s)) (cMulLe (hwc n k) (le1SubSpLe hH0 hle))
        (by rw [show w n k * (1 - P s) = w n k * ((1 - z s) * (1 - P s)) by
                  rw [← mul_assoc, hw1z.mul_eq],
                show w n k * P s = w n k * ((1 - z s) * P s) by rw [← mul_assoc, hw1z.mul_eq]]
            exact (hwc n k).murrayVonNeumannSubequiv_mul (h1z_sub s))
        (cMulLe (hwc n k) (projLe_spectralProjLe hH0 hle))
  have hQlg : projSupFamily F_lt * projSupFamily F_gt = 0 := by
    have hLG (n : ℕ) : F_lt n * F_gt n = 0 := by
      dsimp only [F_lt]; rw [Finset.sum_mul]; refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [← (hwc n k).2 (P (a n k)), mul_assoc, hwk _ n k (Finset.mem_range.mp hk),
        ← mul_assoc, (hwc n k).2 (P (a n k)), mul_assoc,
        orthLe (h1P (b n k)) (h1P (b n k))
          (projLe_spectralProjLe hH0 (sub_le_sub_right (by gcongr; linarith) 1))
          (projLe_refl (h1P (b n k))) (pLeOne.mul_sub (hP (b n k))), mul_zero]
    have hml (i j) (h : i ≤ j) : F_lt i ≤ₚ F_lt j := by
      induction h with | refl => exact projLe_refl (hFlt i) | step _ ih => exact ih.trans (hFlt_m _)
    have hmg (i j) (h : i ≤ j) : F_gt i ≤ₚ F_gt j := by
      induction h with | refl => exact projLe_refl (hFgt i) | step _ ih => exact ih.trans (hFgt_m _)
    exact projSupFamily_mul_eq_zero hFlt (supP F_gt) fun m₁ ↦
      orthSymm (supP F_gt) (hFlt m₁) <| projSupFamily_mul_eq_zero hFgt (hFlt m₁) fun m₂ ↦
        orthSymm (hFlt m₁) (hFgt m₂) <| orthLe (hFgt m₂) (hFgt (max m₁ m₂))
          (hml m₁ _ (le_max_left _ _)) (hmg m₂ _ (le_max_right _ _)) (hLG _)
  have hHL (n : ℕ) : Commute H_op (F_lt n) :=
    Commute.sum_right _ _ _ fun k _ ↦ Commute.mul_right ((hwc n k).2 H_op) (hHP _)
  have hHG (n : ℕ) : Commute H_op (F_gt n) := Commute.sum_right _ _ _ fun k _ ↦
    Commute.mul_right ((hwc n k).2 H_op) ((Commute.one_right H_op).sub_right (hHP _))
  exact ⟨F_lt, F_gt, hFlt, hFgt, hFlt_m, hFgt_m,
    fun n ↦ hHexp ▸ ((hHL n).smul_left _).exp_left, fun n ↦ hHexp ▸ ((hHG n).smul_left _).exp_left,
    hFlt_s, hFgt_s, hQlg, fun r hr hrQ ↦
    hHexp ▸ ((spectralMedianComm hHsa hH0 hwc hwo hws hFlt hFgt
      (fun n k hk ↦ hwk (fun j ↦ P (a n j)) n k hk)
      (fun n k hk ↦ hwk (fun j ↦ 1 - P (b n j)) n k hk) hHL hHG hQlg hr hrQ).smul_left _).exp_left⟩

private lemma reducingHalvingOfTail (hM : M.IsProperlyInfinite) {z₁ U : M}
    (hz₁ : IsCP z₁) (hU : U ∈ unitary M) {F : ℕ → M}
    (hF : ∀ k, IsP (F k)) (hFle : ∀ k, F k ≤ₚ z₁) (hFm : ∀ k, F k ≤ₚ F (k + 1))
    (hFc : ∀ k, Commute U (F k)) (hFsub : ∀ k, F k ≾ₘ z₁ - F k) (hQeq : projSupFamily F ~ₘ z₁)
    (hno : ∀ z' : M, IsCP z' → z' ≠ 0 → z' ≤ₚ z₁ → ¬ (z' * (z₁ - projSupFamily F) ~ₘ z')) :
    ∃ E : M, IsP E ∧ E ≤ₚ z₁ ∧ Commute U E ∧ E ~ₘ z₁ ∧ z₁ - E ~ₘ z₁ := by
  let Q := projSupFamily F; have hQ := supP F; have hQz₁ : Q ≤ₚ z₁ := supLe hF hz₁.1 hFle
  let R : ℕ → M := fun m ↦ match m with | 0 => F 0 | k + 1 => F (k + 1) - F k
  obtain ⟨hR, hRo, hRleF, hRsup⟩ := supMonoDiffs hF hFm
  have hRc (k : ℕ) : Commute U (R k) := by
    cases k with | zero => exact hFc 0 | succ m => exact (hFc (m + 1)).sub_right (hFc m)
  have hFsum (m : ℕ) : ∑ i ∈ Finset.range (m + 1), R i = F m := by
    induction m with
    | zero => simp [R]
    | succ n ih => rw [Finset.sum_range_succ, ih]; change F n + (F (n + 1) - F n) = F (n + 1); abel
  have htail (k : ℕ) : projSupFamily (fun m ↦ R (k + m)) ~ₘ z₁ := by
    cases k with
    | zero => simpa only [zero_add] using hRsup.symm ▸ hQeq
    | succ m =>
      let G := projSupFamily (fun j ↦ R (m + 1 + j)); have hG := supP (fun j ↦ R (m + 1 + j))
      have hFmG : F m * G = 0 := by
        rw [← hFsum m, Finset.sum_mul]
        exact Finset.sum_eq_zero fun i hi ↦ orthSymm hG (hR i)
          (projSupFamily_mul_eq_zero (fun j ↦ hR (m + 1 + j)) (hR i) fun j ↦
            hRo (m + 1 + j) i (by have := Finset.mem_range.mp hi; omega))
      have hFmG_eq : F m + G = Q :=
        (pAddLe (leSup F hF m) (supLe (fun j ↦ hR (m + 1 + j)) hQ fun j ↦
          (hRleF (m + 1 + j)).trans (leSup F hF _))).antisymm ((hF m).add hG hFmG) hQ <| by
          change projSupFamily F ≤ₚ F m + G; rw [← hRsup]
          refine supLe hR ((hF m).add hG hFmG) fun i ↦ ?_
          by_cases hi : i < m + 1
          · exact (hFsum m ▸ projLe_finset_sum (s := Finset.range (m + 1)) (p := R) (fun j _ ↦ hR j)
              (fun j _ l _ h ↦ hRo j l h) (Finset.mem_range.mpr hi)).trans (pAddL (hF m) hFmG)
          · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hi)
            exact (leSup (fun l ↦ R (m + 1 + l)) (fun l ↦ hR (m + 1 + l)) j).trans
              (pAddR (hF m) hG hFmG)
      have hGQ : G ≤ₚ Q := hFmG_eq ▸ pAddR (hF m) hG hFmG
      have hGQo : G * (z₁ - Q) = 0 := orthLe (pSubP hQ hz₁.1 hQz₁) (pSubP hQ hz₁.1 hQz₁)
        hGQ (projLe_refl (pSubP hQ hz₁.1 hQz₁)) (hQz₁.mul_sub hQ)
      exact eqCentralOfNotRight hM hz₁ hG (pSubP hQ hz₁.1 hQz₁) hGQo
        ((show G + (z₁ - Q) = z₁ - F m by rw [← hFmG_eq]; abel).symm ▸
          eqCentralOfAddSub hM hz₁ (hF m) (pSubP (hF m) hz₁.1 (hFle m))
            ((hFle m).mul_sub (hF m)) (by abel) (hFsub m)) hno
  obtain ⟨A, B, hA, hB, hAB, hAz₁, hBz₁, hUA, -, _, hAz, hBz⟩ := existsGreedyBalance hM hz₁ hU hR
    hRo (fun k ↦ (hRleF k).trans (hFle k)) hRc (hRsup.symm ▸ hQeq) htail
  have hBle : B ≤ₚ z₁ - A := by rw [projLe_iff, mul_sub, hBz₁.mul_eq, orthSymm hA hB hAB, sub_zero]
  exact ⟨A, hA, hAz₁, hUA, hAz, eqOfLeEq (pSubP hA hz₁.1 hAz₁) hB hz₁.1 (pSubS hz₁.1 hAz₁) hBle hBz⟩

private lemma existsLocalHalving (hM : M.IsProperlyInfinite) {U : M} (hU : U ∈ unitary M) :
    ∃ z E : M, IsCP z ∧ z ≠ 0 ∧ IsP E ∧ E ≤ₚ z ∧ Commute U E ∧ E ~ₘ z ∧ z - E ~ₘ z := by
  obtain ⟨F_lt, F_gt, hFlt, hFgt, hFltm, hFgtm, hUL, hUG, hFltS, hFgtS, hQlg, hQeqC⟩ :=
    existsSpectralMedianSplit hU
  let Q_lt := projSupFamily F_lt; let Q_gt := projSupFamily F_gt; let Q_eq := 1 - (Q_lt + Q_gt)
  have hQlt := supP F_lt; have hQgt := supP F_gt
  have hQeq := pSubP (hQlt.add hQgt hQlg) (.one M) pLeOne
  have hUQl := commSup hUL fun m ↦ commStar hU (hUL m)
  have hUQg := commSup hUG fun m ↦ commStar hU (hUG m)
  have hQeg : Q_eq * Q_gt = 0 := orthLe hQgt (hQlt.add hQgt hQlg) (projLe_refl hQeq)
    (pAddR hQlt hQgt hQlg) (pLeOne.sub_mul (hQlt.add hQgt hQlg) (.one M))
  have hQle : Q_lt * Q_eq = 0 := orthLe hQeq hQeq (pAddL hQlt hQlg) (projLe_refl hQeq)
    (pLeOne.mul_sub (hQlt.add hQgt hQlg))
  by_cases hC1 : ∃ z : M, IsCP z ∧ z ≠ 0 ∧ z * Q_eq ~ₘ z
  · obtain ⟨z, hz, hz0, hzQ⟩ := hC1
    have hzQ0 : z * Q_eq ≠ 0 :=
      fun h ↦ hz0 ((murrayVonNeumannEquiv_zero_left_iff hz.1).mp (h ▸ hzQ))
    obtain ⟨H₁, H₂, hH₁, hH₂, h12, hadd, h12e, hH₁e⟩ := cornerHalving (cMulP hz hQeq) hzQ0
      fun c hc hc0 ↦ isInfiniteProjection_iff.mpr ⟨cMulP hc (cMulP hz hQeq), fun hfin ↦
        (hM.isInfiniteProjection_of_central (cMul hc hz)
          (fun h ↦ hc0 (by rw [← mul_assoc, h, zero_mul]))).not_isFiniteProjection
          (finOfEq hfin (cMul hc hz).1 (hc.murrayVonNeumannEquiv_mul hzQ))⟩
    have hH₁Q : H₁ ≤ₚ Q_eq := (hadd ▸ pAddL hH₁ h12).trans (cMulLeR hz hQeq)
    have hzQH₁ : (z * Q_lt) * H₁ = 0 := orthLe hH₁ hQeq (cMulLeR hz hQlt) hH₁Q hQle
    let E := z * Q_lt + H₁; have hE := (cMulP hz hQlt).add hH₁ hzQH₁
    have hEz : E ≤ₚ z := pAddLe (cMulLeL hz) ((hadd ▸ pAddL hH₁ h12).trans (cMulLeL hz))
    have hH₂le : H₂ ≤ₚ z - E := by
      have hH₂z := (hadd ▸ pAddR hH₁ hH₂ h12).trans (cMulLeL hz)
      have hH₂Q := (hadd ▸ pAddR hH₁ hH₂ h12).trans (cMulLeR hz hQeq)
      rw [projLe_iff, mul_sub, hH₂z.mul_eq]; dsimp only [E]
      rw [mul_add, orthLe (cMulP hz hQlt) hQlt hH₂Q (cMulLeR hz hQlt) (orthSymm hQlt hQeq hQle),
        orthSymm hH₁ hH₂ h12, add_zero, sub_zero]
    exact ⟨z, E, hz, hz0, hE, hEz, (Commute.mul_right (hz.2 U) hUQl).add_right (hQeqC H₁ hH₁ hH₁Q),
      eqOfLeEq hE hH₁ hz.1 hEz (pAddR (cMulP hz hQlt) hH₁ hzQH₁)
        (hH₁e.trans hH₁ (cMulP hz hQeq) hz.1 hzQ),
      eqOfLeEq (pSubP hE hz.1 hEz) hH₂ hz.1 (pSubS hz.1 hEz) hH₂le
        ((h12e.symm.trans hH₂ hH₁ (cMulP hz hQeq) hH₁e).trans hH₂ (cMulP hz hQeq) hz.1 hzQ)⟩
  have hside : ∀ {F : ℕ → M} {R : M}, (∀ m, IsP (F m)) → (∀ m, F m ≤ₚ F (m + 1)) →
      (∀ m, Commute U (F m)) → (∀ m, F m ≾ₘ 1 - F m) → IsP R →
      projSupFamily F * R = 0 → projSupFamily F + R = 1 →
      (∃ z : M, IsCP z ∧ z ≠ 0 ∧ z * projSupFamily F ~ₘ z ∧ z * R ~ₘ z) ∨
      (∃ z₁ E : M, IsCP z₁ ∧ z₁ ≠ 0 ∧ IsP E ∧ E ≤ₚ z₁ ∧
        Commute U E ∧ E ~ₘ z₁ ∧ z₁ - E ~ₘ z₁) ∨ (R ~ₘ 1) :=
    fun {F R} hF hFm hUF hsub hR hFR hsum ↦ by
      by_cases hC : ∃ z : M, IsCP z ∧ z ≠ 0 ∧ z * projSupFamily F ~ₘ z ∧ z * R ~ₘ z
      · exact Or.inl hC
      obtain ⟨c, hc, hcr, h1cl⟩ := propInfDichotomy hM cOne (supP F) hR hFR hsum
      by_cases h1c : 1 - c ≠ 0
      · let z₁ := 1 - c; have hz₁ := c1Sub hc
        have hz₁Q : z₁ * projSupFamily F ~ₘ z₁ := by simpa only [mul_one] using h1cl
        have hsup : projSupFamily (fun m ↦ z₁ * F m) = z₁ * projSupFamily F := (cMulSup hz₁ hF).symm
        obtain ⟨E, hE, hEz₁, hUE, hEz, hcomp⟩ := reducingHalvingOfTail hM hz₁ hU
          (fun m ↦ cMulP hz₁ (hF m)) (fun _ ↦ cMulLeL hz₁) (fun m ↦ cMulLe hz₁ (hFm m))
          (fun m ↦ Commute.mul_right (hz₁.2 U) (hUF m))
          (fun m ↦ by rw [← mul_one_sub]; exact hz₁.murrayVonNeumannSubequiv_mul (hsub m))
          (hsup.symm ▸ hz₁Q) fun z' hz' hz'0 hz'le heq ↦ hC ⟨z', hz', hz'0,
            by have h := hz'.murrayVonNeumannEquiv_mul hz₁Q; rwa [← mul_assoc, hz'le.mul_eq] at h,
            (show z' * (z₁ - projSupFamily (fun m ↦ z₁ * F m)) = z' * R by
              rw [hsup, mul_sub, hz'le.mul_eq, ← mul_assoc, hz'le.mul_eq,
                show R = 1 - projSupFamily F from eq_sub_of_add_eq' hsum, mul_sub, mul_one]) ▸ heq⟩
        exact Or.inr (Or.inl ⟨z₁, E, hz₁, h1c, hE, hEz₁, hUE, hEz, hcomp⟩)
      · rw [(sub_eq_zero.mp (not_not.mp h1c)).symm, one_mul, mul_one] at hcr
        exact Or.inr (Or.inr hcr)
  rcases hside hFlt hFltm hUL hFltS (hQeq.add hQgt hQeg) (by rw [mul_add, hQle, hQlg, add_zero])
    (by change Q_lt + ((1 - (Q_lt + Q_gt)) + Q_gt) = 1; abel) with ⟨z, hz, hz0, ha, hb⟩ | hwin | hR1
  · exact ⟨z, z * Q_lt, hz, hz0, cMulP hz hQlt, cMulLeL hz, Commute.mul_right (hz.2 U) hUQl, ha,
      (show z - z * Q_lt = z * (Q_eq + Q_gt) by
        change z - z * Q_lt = z * ((1 - (Q_lt + Q_gt)) + Q_gt)
        rw [mul_add, mul_sub, mul_one, mul_add]; abel).symm ▸ hb⟩
  · exact hwin
  rcases hside hFgt hFgtm hUG hFgtS (hQlt.add hQeq hQle)
    (by rw [mul_add, orthSymm hQlt hQgt hQlg, orthSymm hQeq hQgt hQeg, add_zero])
    (by change Q_gt + (Q_lt + (1 - (Q_lt + Q_gt))) = 1; abel) with ⟨z, hz, hz0, ha, hb⟩ | hwin | hR2
  · exact ⟨z, z * Q_gt, hz, hz0, cMulP hz hQgt, cMulLeL hz, Commute.mul_right (hz.2 U) hUQg, ha,
      (show z - z * Q_gt = z * (Q_lt + Q_eq) by
        change z - z * Q_gt = z * (Q_lt + (1 - (Q_lt + Q_gt)))
        rw [mul_add, mul_sub, mul_one, mul_add]; abel).symm ▸ hb⟩
  · exact hwin
  have := hM.nontrivial
  exact ⟨1, Q_gt, cOne, one_ne_zero, hQgt, pLeOne, hUQg,
    eqCentralOfNotRight hM cOne hQgt hQeq (orthSymm hQeq hQgt hQeg) (by rwa [add_comm] at hR1)
      (fun z' hz' hz'0 _ heq ↦ hC1 ⟨z', hz', hz'0, heq⟩),
    (show (1 : M) - Q_gt = Q_lt + Q_eq by
      change 1 - Q_gt = Q_lt + (1 - (Q_lt + Q_gt)); abel).symm ▸ hR2⟩

private lemma existsLocalHalvingCorner (hM : M.IsProperlyInfinite) {r U : M}
    (hr : IsCP r) (hr0 : r ≠ 0) (hU : U ∈ unitary M) :
    ∃ z E : M, IsCP z ∧ z ≠ 0 ∧ z ≤ₚ r ∧ IsP E ∧ E ≤ₚ z ∧ Commute U E ∧ E ~ₘ z ∧ z - E ~ₘ z := by
  have hM' : (cAlg hr.1).IsProperlyInfinite := cornerPropInf hr.1 hr0 fun c hc hc0 ↦
    hM.isInfiniteProjection_of_central (cMul hc hr) hc0
  obtain ⟨U', hU', -, hU'c⟩ := cornerCompressU hr.1 hU (hr.2 U)
  obtain ⟨z₀', E₀', hz₀', hz₀'0, hE₀', hE₀'z, hU'E₀', hE₀'e, hcomp'⟩ := existsLocalHalving hM' hU'
  have hcomp'' : cEmb hr.1 z₀' - cEmb hr.1 E₀' ~ₘ cEmb hr.1 z₀' := by
    have h := hcomp'.map (cEmb hr.1); rwa [cEmbSub hr.1] at h
  exact ⟨cEmb hr.1 z₀', cEmb hr.1 E₀', cEmbCent hr hz₀',
    fun h ↦ hz₀'0 (cornerEmbed_injective M r.2 (isStarProjection_coe hr.1)
      (h.trans (cEmb0 hr.1).symm)),
    cEmbLe hr.1 z₀', cEmbProj hr.1 hE₀', projLe_iff.mpr (by rw [← cEmbMul hr.1, hE₀'z.mul_eq]),
    hU'c E₀' hE₀' hU'E₀', hE₀'e.map (cEmb hr.1), hcomp''⟩

/-- Every unitary `U` in a properly infinite concrete von Neumann algebra `M` commutes with a
projection `E : M` satisfying `E ~ 1 - E ~ 1`. -/
theorem exists_reducing_halving_of_isProperlyInfinite (hM : M.IsProperlyInfinite)
    {U : M} (hU : U ∈ unitary M) :
    ∃ E : M, IsStarProjection E ∧ Commute U E ∧
      MurrayVonNeumannEquiv E (1 - E) ∧ MurrayVonNeumannEquiv E 1 := by
  let CanRed (z : M) : Prop := ∃ E : M, IsP E ∧ E ≤ₚ z ∧ Commute U E ∧ E ~ₘ z ∧ z - E ~ₘ z
  obtain ⟨Z, hZ, hZo, hz_tot, hZmax⟩ := existsMaxOrthCentral CanRed
  let z_tot : M := projSupFamily (fun z : Z ↦ (z : M))
  have hz1 : z_tot = 1 := by
    by_contra hne1
    obtain ⟨z₀, E₀, hz₀, hz₀0, hz₀le, hE₀, hE₀z, hUE₀, hE₀e, hcomp⟩ :=
      existsLocalHalvingCorner hM (c1Sub hz_tot) (fun h ↦ hne1 (sub_eq_zero.mp h).symm) hU
    exact hZmax z₀ hz₀ hz₀0 hz₀le ⟨E₀, hE₀, hE₀z, hUE₀, hE₀e, hcomp⟩
  choose Ez hEz hEz_le hUEz hEz_eq hcomp_eq using fun z : Z ↦ (hZ z.1 z.2).2.2
  have hZo' (z w : Z) (h : z ≠ w) : z.1 * w.1 = 0 := hZo z.2 w.2 (fun he ↦ h (Subtype.ext he))
  have hEz' (z : Z) := pSubP (hEz z) (hZ z.1 z.2).1.1 (hEz_le z)
  obtain ⟨_, hadd⟩ := supAddEq hEz hEz' fun z w ↦ by
    by_cases hzw : z = w
    · subst hzw; exact (hEz_le z).mul_sub (hEz z)
    · exact orthLe (hEz' w) (hZ w.1 w.2).1.1 (hEz_le z) (pSubS (hZ w.1 w.2).1.1 (hEz_le w))
        (hZo' z w hzw)
  have hE'_eq : projSupFamily (fun z : Z ↦ z.1 - Ez z) = 1 - projSupFamily Ez :=
    eq_sub_of_add_eq' (by rw [hadd]; simp only [add_sub_cancel]; exact hz1)
  have hE_eq : projSupFamily Ez ~ₘ 1 :=
    hz1 ▸ murrayVonNeumannEquiv_projSupFamily_of_equiv (Equiv.refl Z)
    hEz (fun z : Z ↦ (hZ z.1 z.2).1.1)
    (fun z w h ↦ orthLe (hEz w) (hZ w.1 w.2).1.1 (hEz_le z) (hEz_le w) (hZo' z w h)) hZo' hEz_eq
  have hE'_eq1 : 1 - projSupFamily Ez ~ₘ 1 := hE'_eq ▸ hz1 ▸
    murrayVonNeumannEquiv_projSupFamily_of_equiv (Equiv.refl Z) hEz' (fun z : Z ↦ (hZ z.1 z.2).1.1)
      (fun z w h ↦ orthLe (hEz' w) (hZ w.1 w.2).1.1 (pSubS (hZ z.1 z.2).1.1 (hEz_le z))
        (pSubS (hZ w.1 w.2).1.1 (hEz_le w)) (hZo' z w h)) hZo' hcomp_eq
  exact ⟨projSupFamily Ez, supP Ez, commSup hUEz (fun z ↦ commStar hU (hUEz z)),
    hE_eq.trans (supP Ez) (.one M) (pSubP (supP Ez) (.one M) pLeOne) hE'_eq1.symm, hE_eq⟩

/-- Every unitary `U` in a properly infinite concrete von Neumann algebra `M` commutes with a
countable pairwise orthogonal partition of unity `(f n)` satisfying `f n ~ 1` for every `n`. -/
theorem exists_countable_reducing_partition_of_isProperlyInfinite (hM : M.IsProperlyInfinite)
    {U : M} (hU : U ∈ unitary M) :
    ∃ f : ℕ → M,
      (∀ n, IsStarProjection (f n)) ∧
      (∀ i j, i ≠ j → f i * f j = 0) ∧
      projSupFamily f = 1 ∧
      (∀ n, Commute U (f n)) ∧
      (∀ n, MurrayVonNeumannEquiv (f n) 1) := by
  have hstep (p : M) (hp : IsP p) (hUp : Commute U p) (hp1 : p ~ₘ 1) :
      ∃ g : M, IsP g ∧ g ≤ₚ p ∧ Commute U g ∧ g ~ₘ 1 ∧ p - g ~ₘ 1 := by
    have := hM.nontrivial
    have hp0 : p ≠ 0 :=
      fun h ↦ one_ne_zero ((murrayVonNeumannEquiv_zero_left_iff (.one M)).mp (h ▸ hp1))
    have hMp : (cAlg hp).IsProperlyInfinite := cornerPropInf hp hp0 fun c hc hcp0 ↦
      isInfiniteProjection_iff.mpr ⟨cMulP hc hp, fun hfin ↦ (hM.isInfiniteProjection_of_central hc
          (fun h ↦ hcp0 (by rw [h, zero_mul]))).not_isFiniteProjection
          (finOfEq hfin hc.1 (by simpa only [mul_one] using hc.murrayVonNeumannEquiv_mul hp1))⟩
    obtain ⟨Up, hUpu, -, hUpc⟩ := cornerCompressU hp hU hUp
    obtain ⟨E, hE, hUpE, hE1E, hE1⟩ := exists_reducing_halving_of_isProperlyInfinite hMp hUpu
    have hg := cEmbProj hp hE; have hgp := cEmbLe hp E
    have hgpe : cEmb hp E ~ₘ p := by have h := hE1.map (cEmb hp); rwa [cEmb1 hp] at h
    have hcomp : p - cEmb hp E = cEmb hp (1 - E) := by rw [cEmbSub hp 1 E, cEmb1 hp]
    exact ⟨cEmb hp E, hg, hgp, hUpc E hE hUpE, hgpe.trans hg hp (.one M) hp1,
      ((hcomp.symm ▸ (hE1E.map (cEmb hp)).symm).trans (pSubP hg hp hgp) hg hp hgpe).trans
        (pSubP hg hp hgp) hp (.one M) hp1⟩
  let State := {p : M // IsP p ∧ Commute U p ∧ p ~ₘ 1}
  let rem : ℕ → State :=
    Nat.rec ⟨1, .one M, Commute.one_right U, murrayVonNeumannEquiv_refl (.one M)⟩
    fun _ s ↦ let h := hstep s.1 s.2.1 s.2.2.1 s.2.2.2
      ⟨s.1 - h.choose, pSubP h.choose_spec.1 s.2.1 h.choose_spec.2.1,
        s.2.2.1.sub_right h.choose_spec.2.2.1, h.choose_spec.2.2.2.2⟩
  let g (n : ℕ) := (hstep (rem n).1 (rem n).2.1 (rem n).2.2.1 (rem n).2.2.2).choose
  have hgs (n : ℕ) := (hstep (rem n).1 (rem n).2.1 (rem n).2.2.1 (rem n).2.2.2).choose_spec
  have hrema (m n) (hmn : m ≤ n) : (rem n).1 ≤ₚ (rem m).1 := by
    induction hmn with
    | refl => exact projLe_refl (rem m).2.1
    | step _ ih => exact (pSubS (rem _).2.1 (hgs _).2.1).trans ih
  have hgo (i j) (h : i ≠ j) : g i * g j = 0 := by
    have hlt (a b) (hab : a < b) : g a * g b = 0 := orthLe (hgs b).1 (rem (a + 1)).2.1
      (projLe_refl (hgs a).1) ((hgs b).2.1.trans (hrema (a + 1) b hab))
      ((hgs a).2.1.mul_sub (hgs a).1)
    exact (lt_or_gt_of_ne h).elim (hlt i j) fun h' ↦ orthSymm (hgs j).1 (hgs i).1 (hlt j i h')
  let r₀ := 1 - projSupFamily g; have hr₀ := pSubP (supP g) (.one M) pLeOne
  have hr₀o (n : ℕ) : r₀ * g n = 0 :=
    orthLe (hgs n).1 (supP g) (projLe_refl hr₀) (leSup g (fun k ↦ (hgs k).1) n)
      (pLeOne.sub_mul (supP g) (.one M))
  let f : ℕ → M := fun n ↦ match n with | 0 => g 0 + r₀ | k + 1 => g (k + 1)
  have hg0r₀ : g 0 * r₀ = 0 := orthSymm hr₀ (hgs 0).1 (hr₀o 0)
  have hf (n : ℕ) : IsP (f n) := by
    cases n with | zero => exact (hgs 0).1.add hr₀ hg0r₀ | succ k => exact (hgs (k + 1)).1
  have hfo (i j) (h : i ≠ j) : f i * f j = 0 := by
    have hlt (a b) (hab : a < b) : f a * f b = 0 := by
      rcases b with _ | l; · omega
      cases a with
      | zero =>
        change (g 0 + r₀) * g (l + 1) = 0
        rw [add_mul, hgo 0 (l + 1) (by omega), hr₀o (l + 1), add_zero]
      | succ k => exact hgo (k + 1) (l + 1) (by omega)
    exact (lt_or_gt_of_ne h).elim (hlt i j) fun h' ↦ orthSymm (hf j) (hf i) (hlt j i h')
  have hfs : projSupFamily f = 1 := pLeOne.antisymm (supP f) (.one M) <| by
    rw [show (1 : M) = projSupFamily g + r₀ by dsimp only [r₀]; abel]
    exact pAddLe (supLe (fun k ↦ (hgs k).1) (supP f) fun n ↦ by
      cases n with
      | zero => exact (pAddL (hgs 0).1 hg0r₀).trans (leSup f hf 0)
      | succ k => exact leSup f hf (k + 1)) ((pAddR (hgs 0).1 hr₀ hg0r₀).trans (leSup f hf 0))
  have hUf (n : ℕ) : Commute U (f n) := by
    cases n with
    | zero => exact (hgs 0).2.2.1.add_right ((Commute.one_right U).sub_right
        (commSup (fun k ↦ (hgs k).2.2.1) fun k ↦ commStar hU (hgs k).2.2.1))
    | succ k => exact (hgs (k + 1)).2.2.1
  have hfe (n : ℕ) : f n ~ₘ 1 := by
    cases n with
    | zero =>
      exact eqOfLeEq (hf 0) (hgs 0).1 (.one M) pLeOne (pAddL (hgs 0).1 hg0r₀) (hgs 0).2.2.2.1
    | succ k => exact (hgs (k + 1)).2.2.2.1
  exact ⟨f, hf, hfo, hfs, hUf, hfe⟩

end ReducingHalving

end

end PaperLib.VonNeumannAlgebra
