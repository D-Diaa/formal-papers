/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.KnotTheory.Kauffman.BMWMurakamiCellularTrace.KauffmanAlgebra
public import TauCeti.KnotTheory.BraidWord.Jones

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Polynomial.Laurent.Basic
import TauCeti.Algebra.TemperleyLieb.MarkovTrace
import TauCeti.GroupTheory.Perm.OrbitCount.Basic
import TauCeti.GroupTheory.SpecificGroups.Braid.Basic
import TauCeti.KnotTheory.BraidWord.FreeCancellation.Closure
import TauCeti.KnotTheory.Markov.Basic
import TauCeti.KnotTheory.Markov.Closure
import TauCeti.KnotTheory.Markov.Skein
import TauCeti.KnotTheory.PDCode.Oriented.Reidemeister.Equivalence

/-!
# Markov Traces on BMW Algebras, Two-Variable Kauffman Polynomials, and Jones Specialization

Develops `BMWMarkovTrace` / `BMWMarkovTraceUpTo` on `BMWAlgebra R r z δ n`, constructs the
writhe-normalized Dubrovnik (`dubrovnikTraceInv`, `dubrovnikOfTrace`) and two-variable Kauffman
(`kauffmanOfTrace`) link invariants with Markov invariance and four-term skein identities, and
proves specialization to the Temperley–Lieb trace (`tlBMWTrace`) and the Jones polynomial
(`dubrovnikTraceInv_tlBMWTrace`, `kauffmanOfTrace_tlBMWTrace`). All constructions and proofs hold
unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.KnotTheory.BMWTangleJonesRoots.BMWMarkovTrace`: Markov trace on the full tower of
  Birman–Murakami–Wenzl algebras `BMWAlgebra R r z δ n`.
* `PaperLib.KnotTheory.BMWTangleJonesRoots.BMWMarkovTraceUpTo`: truncated BMW Markov trace up to
  `N` strands.
* `PaperLib.KnotTheory.BMWTangleJonesRoots.dubrovnikTraceInv`,
  `PaperLib.KnotTheory.BMWTangleJonesRoots.dubrovnikOfTrace`: writhe-normalized Dubrovnik
  invariant of a Markov braid.
* `PaperLib.KnotTheory.BMWTangleJonesRoots.kauffmanOfTrace`: signed two-variable Kauffman
  `F`-polynomial link invariant.
* `PaperLib.KnotTheory.BMWTangleJonesRoots.tlBMWTrace`: Temperley–Lieb Markov trace on the BMW
  tower.

## Main results

* `PaperLib.KnotTheory.BMWTangleJonesRoots.dubrovnikTraceInv_eq_of_markovEquiv`,
  `PaperLib.KnotTheory.BMWTangleJonesRoots.kauffmanOfTrace_eq_of_markovEquiv`: Markov invariance of
  the Dubrovnik and Kauffman trace invariants.
* `PaperLib.KnotTheory.BMWTangleJonesRoots.kauffmanOfTrace_skein`: four-term Kauffman skein
  identity.
* `PaperLib.KnotTheory.BMWTangleJonesRoots.eq_tlBMWTrace_of_factors`: uniqueness of BMW Markov
  traces factoring through `toTemperleyLieb`.
* `PaperLib.KnotTheory.BMWTangleJonesRoots.dubrovnikTraceInv_tlBMWTrace`,
  `PaperLib.KnotTheory.BMWTangleJonesRoots.kauffmanOfTrace_tlBMWTrace`: recovery of the Jones
  trace and closure Jones polynomial.

## References

* J. S. Birman and H. Wenzl, *Braids, link polynomials and a new algebra*, Trans. Amer. Math. Soc.
  **313** (1989), no. 1, 249–273. doi:10.1090/s0002-9947-1989-0992598-x
* J. Murakami, *The Kauffman polynomial of links and representation theory*, Osaka J. Math. **24**
  (1987), no. 4, 745–758. doi:10.18910/4549
* L. H. Kauffman, *An invariant of regular isotopy*, Trans. Amer. Math. Soc. **318** (1990), no. 2,
  417–471. doi:10.1090/s0002-9947-1990-0958895-7
* W. B. R. Lickorish, *An Introduction to Knot Theory*, Graduate Texts in Mathematics **175**,
  Springer-Verlag, New York, 1997. ISBN 0-387-98254-X. doi:10.1007/978-1-4612-0691-0
-/

public section

namespace PaperLib.KnotTheory.BMWTangleJonesRoots

open TauCeti

section MarkovTraceDefs

open BMWAlgebra

/-- A Markov trace on the full tower of Birman–Murakami–Wenzl algebras `BMWAlgebra R r z δ n`. -/
structure BMWMarkovTrace (R : Type*) [CommRing R] (r : Rˣ) (z δ : R) where
  /-- Linear trace functional on `n` strands. -/
  tr : ∀ n : ℕ, BMWAlgebra R r z δ n →ₗ[R] R
  /-- Value on the one-strand identity (the unknot). -/
  unknotVal : R
  /-- On one strand, the trace agrees with `unknotVal • algEquivOfLeOne`. -/
  tr_one : ∀ x : BMWAlgebra R r z δ 1,
    tr 1 x = unknotVal * algEquivOfLeOne (r := r) (z := z) (δ := δ) le_rfl x
  /-- Cyclic traciality `tr (x * y) = tr (y * x)`. -/
  tr_mul_comm : ∀ (n : ℕ) (x y : BMWAlgebra R r z δ n), tr n (x * y) = tr n (y * x)
  /-- Adding a straight rightmost strand multiplies the trace by `δ`. -/
  tr_strandIncl : ∀ (m : ℕ) (x : BMWAlgebra R r z δ (m + 1)),
    tr (m + 2) (strandIncl x) = δ * tr (m + 1) x
  /-- Capping the added strand with a positive braid crossing multiplies the trace by `r`. -/
  tr_strandIncl_mul_g : ∀ (m : ℕ) (x : BMWAlgebra R r z δ (m + 1)),
    tr (m + 2) (strandIncl x * g (Fin.last m)) = (r : R) * tr (m + 1) x
  /-- Capping the added strand with a Temperley–Lieb cap-cup preserves the trace. -/
  tr_strandIncl_mul_e : ∀ (m : ℕ) (x : BMWAlgebra R r z δ (m + 1)),
    tr (m + 2) (strandIncl x * e (Fin.last m)) = tr (m + 1) x

/-- A truncated Markov trace on the BMW tower up to `N` strands. -/
structure BMWMarkovTraceUpTo (R : Type*) [CommRing R] (r : Rˣ) (z δ : R) (N : ℕ) where
  /-- Linear trace functional on `m ≤ N` strands. -/
  tr : ∀ m ≤ N, BMWAlgebra R r z δ m →ₗ[R] R
  /-- Value on the one-strand identity (the unknot). -/
  unknotVal : R
  /-- On one strand (when `1 ≤ N`), the trace agrees with `unknotVal • algEquivOfLeOne`. -/
  tr_one : ∀ (h1 : 1 ≤ N) (x : BMWAlgebra R r z δ 1),
    tr 1 h1 x = unknotVal * algEquivOfLeOne (r := r) (z := z) (δ := δ) le_rfl x
  /-- Cyclic traciality on `m ≤ N` strands. -/
  tr_mul_comm : ∀ (m : ℕ) (hm : m ≤ N) (x y : BMWAlgebra R r z δ m),
    tr m hm (x * y) = tr m hm (y * x)
  /-- Strand inclusion compatibility when `m + 2 ≤ N`. -/
  tr_strandIncl : ∀ (m : ℕ) (hm : m + 2 ≤ N) (x : BMWAlgebra R r z δ (m + 1)),
    tr (m + 2) hm (strandIncl x) = δ * tr (m + 1) (by omega) x
  /-- Positive stabilization compatibility when `m + 2 ≤ N`. -/
  tr_strandIncl_mul_g : ∀ (m : ℕ) (hm : m + 2 ≤ N) (x : BMWAlgebra R r z δ (m + 1)),
    tr (m + 2) hm (strandIncl x * g (Fin.last m)) = (r : R) * tr (m + 1) (by omega) x
  /-- Temperley–Lieb cap-cup compatibility when `m + 2 ≤ N`. -/
  tr_strandIncl_mul_e : ∀ (m : ℕ) (hm : m + 2 ≤ N) (x : BMWAlgebra R r z δ (m + 1)),
    tr (m + 2) hm (strandIncl x * e (Fin.last m)) = tr (m + 1) (by omega) x

variable {R : Type*} [CommRing R] {r : Rˣ} {z δ : R}

/-- Truncating a full BMW Markov trace to `N` strands yields a `BMWMarkovTraceUpTo`. -/
def BMWMarkovTrace.toUpTo (T : BMWMarkovTrace R r z δ) (N : ℕ) : BMWMarkovTraceUpTo R r z δ N :=
  ⟨fun m _ ↦ T.tr m, T.unknotVal, fun _ ↦ T.tr_one, fun m _ ↦ T.tr_mul_comm m,
    fun m _ ↦ T.tr_strandIncl m, fun m _ ↦ T.tr_strandIncl_mul_g m,
    fun m _ ↦ T.tr_strandIncl_mul_e m⟩

@[simp] theorem BMWMarkovTrace.toUpTo_tr (T : BMWMarkovTrace R r z δ) (N m : ℕ) (hm : m ≤ N)
    (x : BMWAlgebra R r z δ m) : (T.toUpTo N).tr m hm x = T.tr m x := by rw [toUpTo]

@[simp] theorem BMWMarkovTrace.toUpTo_unknotVal (T : BMWMarkovTrace R r z δ) (N : ℕ) :
    (T.toUpTo N).unknotVal = T.unknotVal := by rw [toUpTo]

/-- Restricting a truncated BMW Markov trace from `N` to `M ≤ N` strands. -/
def BMWMarkovTraceUpTo.mono {N M : ℕ} (T : BMWMarkovTraceUpTo R r z δ N) (hMN : M ≤ N) :
    BMWMarkovTraceUpTo R r z δ M :=
  ⟨fun m hm ↦ T.tr m (hm.trans hMN), T.unknotVal, fun h1 ↦ T.tr_one (h1.trans hMN),
    fun m hm ↦ T.tr_mul_comm m (hm.trans hMN), fun m hm ↦ T.tr_strandIncl m (hm.trans hMN),
    fun m hm ↦ T.tr_strandIncl_mul_g m (hm.trans hMN),
    fun m hm ↦ T.tr_strandIncl_mul_e m (hm.trans hMN)⟩

@[simp] theorem BMWMarkovTraceUpTo.mono_tr {N M : ℕ} (T : BMWMarkovTraceUpTo R r z δ N)
    (hMN : M ≤ N) (m : ℕ) (hm : m ≤ M) (x : BMWAlgebra R r z δ m) :
    (T.mono hMN).tr m hm x = T.tr m (hm.trans hMN) x := by rw [mono]

@[simp] theorem BMWMarkovTraceUpTo.mono_unknotVal {N M : ℕ} (T : BMWMarkovTraceUpTo R r z δ N)
    (hMN : M ≤ N) : (T.mono hMN).unknotVal = T.unknotVal := by rw [mono]

/-- Scaling a BMW Markov trace by a ring element `c : R`. -/
def BMWMarkovTrace.scale (c : R) (T : BMWMarkovTrace R r z δ) : BMWMarkovTrace R r z δ where
  tr n := c • T.tr n
  unknotVal := c * T.unknotVal
  tr_one x := by simp only [LinearMap.smul_apply, smul_eq_mul, T.tr_one, mul_assoc]
  tr_mul_comm n x y := by simp only [LinearMap.smul_apply, smul_eq_mul, T.tr_mul_comm]
  tr_strandIncl m x := by simp only [LinearMap.smul_apply, smul_eq_mul, T.tr_strandIncl]; ring
  tr_strandIncl_mul_g m x := by
    simp only [LinearMap.smul_apply, smul_eq_mul, T.tr_strandIncl_mul_g]; ring
  tr_strandIncl_mul_e m x := by simp only [LinearMap.smul_apply, smul_eq_mul, T.tr_strandIncl_mul_e]

@[simp] theorem BMWMarkovTrace.scale_tr (c : R) (T : BMWMarkovTrace R r z δ) (n : ℕ)
    (x : BMWAlgebra R r z δ n) : (T.scale c).tr n x = c * T.tr n x := by
  rw [scale]; simp only [LinearMap.smul_apply, smul_eq_mul]

@[simp] theorem BMWMarkovTrace.scale_unknotVal (c : R) (T : BMWMarkovTrace R r z δ) :
    (T.scale c).unknotVal = c * T.unknotVal := by rw [scale]

/-- Normalizing a BMW Markov trace whose `unknotVal` is a unit `u : Rˣ`. -/
def BMWMarkovTrace.normalize (T : BMWMarkovTrace R r z δ) (u : Rˣ) (_hu : (u : R) = T.unknotVal) :
    BMWMarkovTrace R r z δ := T.scale ((u⁻¹ : Rˣ) : R)

@[simp] theorem BMWMarkovTrace.normalize_tr (T : BMWMarkovTrace R r z δ) (u : Rˣ)
    (hu : (u : R) = T.unknotVal) (n : ℕ) (x : BMWAlgebra R r z δ n) :
    (T.normalize u hu).tr n x = ((u⁻¹ : Rˣ) : R) * T.tr n x := by rw [normalize, scale_tr]

@[simp] theorem BMWMarkovTrace.normalize_unknotVal (T : BMWMarkovTrace R r z δ) (u : Rˣ)
    (hu : (u : R) = T.unknotVal) : (T.normalize u hu).unknotVal = 1 := by
  rw [normalize, scale_unknotVal, ← hu, Units.inv_mul]

/-- Unconditional negative stabilization trace reduction for `BMWMarkovTraceUpTo`. -/
theorem BMWMarkovTraceUpTo.tr_strandIncl_mul_gInv {N : ℕ} (T : BMWMarkovTraceUpTo R r z δ N)
    {m : ℕ} (hm : m + 2 ≤ N) (x : BMWAlgebra R r z δ (m + 1)) :
    T.tr (m + 2) hm (strandIncl x * gInv (Fin.last m)) =
      ((r⁻¹ : Rˣ) : R) * T.tr (m + 1) (by omega) x := by
  have he : (e (Fin.last m) : BMWAlgebra R r z δ (m + 2)) =
      (((r⁻¹ : Rˣ) : R) * (((r⁻¹ : Rˣ) : R) + z * (δ - 1))) • e (Fin.last m) := by
    have hegi : (e (Fin.last m) : BMWAlgebra R r z δ (m + 2)) * gInv (Fin.last m) =
        (((r⁻¹ : Rˣ) : R) + z * (δ - 1)) • e (Fin.last m) := by
      rw [gInv_def, mul_sub, mul_smul_comm, mul_sub, mul_one, e_mul_g, e_mul_e, smul_sub,
        smul_smul, ← sub_smul, ← sub_smul]; congr 1; ring
    have h1 : (e (Fin.last m) : BMWAlgebra R r z δ (m + 2)) =
        ((r⁻¹ : Rˣ) : R) • (e (Fin.last m) * gInv (Fin.last m)) := by
      calc (e (Fin.last m) : BMWAlgebra R r z δ (m + 2))
          = (e (Fin.last m) * g (Fin.last m)) * gInv (Fin.last m) := by
            rw [mul_assoc, g_mul_gInv, mul_one]
        _ = ((r⁻¹ : Rˣ) : R) • (e (Fin.last m) * gInv (Fin.last m)) := by
            rw [e_mul_g, smul_mul_assoc]
    conv_lhs => rw [h1, hegi, smul_smul]
  have htr_e : T.tr (m + 2) hm (strandIncl x * e (Fin.last m)) =
      (((r⁻¹ : Rˣ) : R) * (((r⁻¹ : Rˣ) : R) + z * (δ - 1))) *
        T.tr (m + 2) hm (strandIncl x * e (Fin.last m)) := by
    conv_lhs => rw [he, mul_smul_comm, map_smul, smul_eq_mul]
  rw [T.tr_strandIncl_mul_e] at htr_e
  have hparam : (r : R) * T.tr (m + 1) (by omega) x =
      (((r⁻¹ : Rˣ) : R) + z * (δ - 1)) * T.tr (m + 1) (by omega) x := by
    simpa only [← mul_assoc, r.mul_inv, one_mul] using congrArg ((r : R) * ·) htr_e
  rw [gInv_def, mul_sub, mul_smul_comm, mul_sub, mul_one, map_sub, map_smul, map_sub,
    T.tr_strandIncl_mul_g, T.tr_strandIncl, T.tr_strandIncl_mul_e, smul_eq_mul]
  linear_combination hparam

/-- Unconditional negative stabilization trace reduction for `BMWMarkovTrace`. -/
@[simp] theorem BMWMarkovTrace.tr_strandIncl_mul_gInv (T : BMWMarkovTrace R r z δ) (m : ℕ)
    (x : BMWAlgebra R r z δ (m + 1)) :
    T.tr (m + 2) (strandIncl x * gInv (Fin.last m)) = ((r⁻¹ : Rˣ) : R) * T.tr (m + 1) x :=
  (T.toUpTo (m + 2)).tr_strandIncl_mul_gInv le_rfl x

theorem BMWMarkovTrace.tr_one_one (T : BMWMarkovTrace R r z δ) :
    T.tr 1 1 = T.unknotVal := by rw [T.tr_one, map_one, mul_one]

@[simp] theorem BMWMarkovTrace.tr_one_succ (T : BMWMarkovTrace R r z δ) (n : ℕ) :
    T.tr (n + 1) 1 = δ ^ n * T.unknotVal := by
  induction n with
  | zero => simpa using T.tr_one_one
  | succ n ih => rw [show (1 : BMWAlgebra R r z δ (n + 2)) = strandIncl
      (1 : BMWAlgebra R r z δ (n + 1)) from (map_one strandIncl).symm, T.tr_strandIncl, ih,
      pow_succ', mul_assoc]

theorem BMWMarkovTrace.tr_algebraMap_one (T : BMWMarkovTrace R r z δ) (a : R) :
    T.tr 1 (algebraMap R (BMWAlgebra R r z δ 1) a) = T.unknotVal * a := by
  rw [T.tr_one, AlgEquiv.commutes]; rfl

theorem BMWMarkovTrace.tr_strandIncl_mul_g_mul_strandIncl (T : BMWMarkovTrace R r z δ) (m : ℕ)
    (a b : BMWAlgebra R r z δ (m + 1)) : T.tr (m + 2)
      (strandIncl a * g (Fin.last m) * strandIncl b) = (r : R) * T.tr (m + 1) (a * b) := by
  rw [T.tr_mul_comm, ← mul_assoc, ← map_mul, T.tr_strandIncl_mul_g, T.tr_mul_comm]

theorem BMWMarkovTrace.tr_strandIncl_mul_e_mul_strandIncl (T : BMWMarkovTrace R r z δ) (m : ℕ)
    (a b : BMWAlgebra R r z δ (m + 1)) : T.tr (m + 2)
      (strandIncl a * e (Fin.last m) * strandIncl b) = T.tr (m + 1) (a * b) := by
  rw [T.tr_mul_comm, ← mul_assoc, ← map_mul, T.tr_strandIncl_mul_e, T.tr_mul_comm]

theorem BMWMarkovTrace.tr_strandIncl_mul_gInv_mul_strandIncl (T : BMWMarkovTrace R r z δ) (m : ℕ)
    (a b : BMWAlgebra R r z δ (m + 1)) : T.tr (m + 2)
      (strandIncl a * gInv (Fin.last m) * strandIncl b) = ((r⁻¹ : Rˣ) : R) * T.tr (m + 1) (a * b) :=
  by rw [T.tr_mul_comm, ← mul_assoc, ← map_mul, T.tr_strandIncl_mul_gInv, T.tr_mul_comm]

end MarkovTraceDefs

section ComponentAndJonesHelpers

open LaurentPolynomial

private theorem card_components_eq_orbitCount (β : MarkovBraid) : Nat.card β.Components =
    TauCeti.orbitCount (BraidGroup.permHom (β.predStrands + 1) β.braid) :=
  (TauCeti.orbitCount_def _).symm

theorem card_components_one (n : ℕ) :
    Nat.card (⟨n, 1⟩ : MarkovBraid).Components = n + 1 := by
  rw [card_components_eq_orbitCount, map_one, TauCeti.orbitCount_one,
    Nat.card_eq_fintype_card, Fintype.card_fin]

private theorem card_components_strandIncl {n : ℕ} (b : BraidGroup (n + 1)) :
    Nat.card (⟨n + 1, BraidGroup.strandIncl b⟩ : MarkovBraid).Components =
      Nat.card (⟨n, b⟩ : MarkovBraid).Components + 1 := by
  rw [card_components_eq_orbitCount, card_components_eq_orbitCount]
  exact (TauCeti.orbitCount_add_one_eq_of_semiconj (f := (Fin.castSucc : Fin (n + 1) → Fin (n + 2)))
    (p := Fin.last (n + 1)) (σ := BraidGroup.permHom (n + 1) b)
    (τ := BraidGroup.permHom (n + 2) (BraidGroup.strandIncl b)) (Fin.castSucc_injective _)
    (fun i ↦ (Fin.castSucc_lt_last i).ne) (fun _ hy ↦ Fin.eq_castSucc_of_ne_last hy)
    fun i ↦ (BraidGroup.permHom_strandIncl_castSucc b i).symm).symm

private theorem card_components_stabilize_aux {n : ℕ} (b : BraidGroup (n + 1))
    (g : BraidGroup (n + 2))
    (hg : BraidGroup.permHom (n + 2) g = Equiv.swap (Fin.last n).castSucc (Fin.last (n + 1))) :
    Nat.card (⟨n + 1, BraidGroup.strandIncl b * g⟩ : MarkovBraid).Components =
      Nat.card (⟨n, b⟩ : MarkovBraid).Components := by
  have h1 := TauCeti.orbitCount_mul_swap_add_one
    (τ := BraidGroup.permHom (n + 2) (BraidGroup.strandIncl b))
    (BraidGroup.permHom_strandIncl_last b) (Fin.castSucc_lt_last (Fin.last n)).ne
  have h2 := card_components_strandIncl b
  rw [card_components_eq_orbitCount, card_components_eq_orbitCount] at h2 ⊢
  change TauCeti.orbitCount (BraidGroup.permHom (n + 2) (BraidGroup.strandIncl b)) =
    TauCeti.orbitCount (BraidGroup.permHom (n + 1) b) + 1 at h2
  change TauCeti.orbitCount (BraidGroup.permHom (n + 2) (BraidGroup.strandIncl b * g)) =
    TauCeti.orbitCount (BraidGroup.permHom (n + 1) b)
  rw [map_mul, hg]; omega

theorem card_components_eq_of_markovEquiv {β γ : MarkovBraid} (h : MarkovEquiv β γ) :
    Nat.card β.Components = Nat.card γ.Components := by
  refine h.induction (motive := fun x y ↦ Nat.card x.Components = Nat.card y.Components)
    (fun hm ↦ ?_) (fun _ ↦ rfl) (fun _ ih ↦ ih.symm) (fun _ _ ih₁ ih₂ ↦ ih₁.trans ih₂)
  induction hm with
  | conj b c => rw [card_components_eq_orbitCount, card_components_eq_orbitCount, map_mul,
      map_mul, map_inv, TauCeti.orbitCount_conj]
  | stabilize b => exact card_components_stabilize_aux b _ (BraidGroup.permHom_sigma_last _)
  | stabilizeInv b =>
      exact card_components_stabilize_aux b _
        (by rw [map_inv, BraidGroup.permHom_sigma_last, Equiv.swap_inv])

theorem card_components_mul_sigma_mul_eq_mul_sigma_inv_mul {n : ℕ}
    (b c : BraidGroup (n + 1)) (i : Fin n) :
    Nat.card (⟨n, b * BraidGroup.sigma (n := n + 1) i * c⟩ : MarkovBraid).Components =
      Nat.card (⟨n, b * (BraidGroup.sigma (n := n + 1) i)⁻¹ * c⟩ : MarkovBraid).Components := by
  rw [card_components_eq_orbitCount, card_components_eq_orbitCount, map_mul, map_mul, map_mul,
    map_mul, map_inv, BraidGroup.permHom_sigma, BraidGroup.transposition_eq_swap, Equiv.swap_inv]

private theorem neg_one_pow_orbitCount_sub_one {R : Type*} [Ring R] {n : ℕ}
    (π : Equiv.Perm (Fin (n + 1))) :
    (-1 : R) ^ (TauCeti.orbitCount π - 1) = ((Equiv.Perm.sign π : ℤ) : R) * (-1 : R) ^ n := by
  have hpos : 1 ≤ TauCeti.orbitCount π := Equiv.Perm.orbitCount_pos π
  have hle : TauCeti.orbitCount π ≤ n + 1 := by
    simpa only [Nat.card_eq_fintype_card, Fintype.card_fin] using Equiv.Perm.orbitCount_le_card π
  have hsign : ((Equiv.Perm.sign π : ℤ) : R) = (-1 : R) ^ (n + 1 - TauCeti.orbitCount π) := by
    rw [Equiv.Perm.sign_eq_neg_one_pow_card_sub_orbitCount, Fintype.card_fin]
    simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, Int.cast_pow, Int.cast_neg,
      Int.cast_one]
  rw [hsign, ← pow_add, show (n + 1 - TauCeti.orbitCount π) + n =
      2 * (n + 1 - TauCeti.orbitCount π) + (TauCeti.orbitCount π - 1) by omega,
    pow_add, pow_mul, neg_one_sq, one_pow, one_mul]

theorem neg_one_pow_card_components_sigma_mul_sub_one {R : Type*} [Ring R] {n : ℕ}
    (b c : BraidGroup (n + 1)) (i : Fin n) :
    (-1 : R) ^ (Nat.card (⟨n, b * BraidGroup.sigma (n := n + 1) i * c⟩ :
        MarkovBraid).Components - 1) =
      -((-1 : R) ^ (Nat.card (⟨n, b * c⟩ : MarkovBraid).Components - 1)) := by
  rw [card_components_eq_orbitCount, card_components_eq_orbitCount,
    neg_one_pow_orbitCount_sub_one, neg_one_pow_orbitCount_sub_one]
  have hs : Equiv.Perm.sign (BraidGroup.permHom (n + 1)
        (b * BraidGroup.sigma (n := n + 1) i * c)) =
      -Equiv.Perm.sign (BraidGroup.permHom (n + 1) (b * c)) := by
    simp only [map_mul, BraidGroup.permHom_sigma, BraidGroup.transposition_eq_swap,
      Equiv.Perm.sign_swap (BraidGroup.strand_ne_strandSucc (n := n + 1) i)]
    exact Units.ext (by simp)
  rw [hs, Units.val_neg, Int.cast_neg, neg_mul]

theorem neg_one_pow_card_components_strandIncl_sub_one {R : Type*} [Ring R] {n : ℕ}
    (b : BraidGroup (n + 1)) :
    (-1 : R) ^ (Nat.card (⟨n + 1, BraidGroup.strandIncl b⟩ : MarkovBraid).Components - 1) =
      -((-1 : R) ^ (Nat.card (⟨n, b⟩ : MarkovBraid).Components - 1)) := by
  have hpos : 0 < Nat.card (⟨n, b⟩ : MarkovBraid).Components := by
    rw [card_components_eq_orbitCount]; exact Equiv.Perm.orbitCount_pos _
  rw [card_components_strandIncl, show Nat.card (⟨n, b⟩ : MarkovBraid).Components + 1 - 1 =
    (Nat.card (⟨n, b⟩ : MarkovBraid).Components - 1) + 1 by omega, pow_succ, mul_neg_one]

theorem card_components_twoStrand_parity {R : Type*} [Ring R] (m : ℤ) :
    (-1 : R) ^ (Nat.card (⟨1, BraidGroup.sigma 0 ^ m⟩ : MarkovBraid).Components - 1) =
      if Even m then -1 else 1 := by
  have hk : Nat.card (⟨1, BraidGroup.sigma 0 ^ m⟩ : MarkovBraid).Components =
      if Even m then 2 else 1 := by
    obtain ⟨k, rfl | rfl⟩ := Int.even_or_odd' m
    · have hp : BraidGroup.permHom 2 (BraidGroup.sigma 0 ^ (2 * k)) = 1 := by
        rw [map_zpow, zpow_mul, zpow_two, BraidGroup.permHom_sigma,
          BraidGroup.transposition_mul_self, one_zpow]
      simp only [show Even (2 * k) from ⟨k, by ring⟩, ↓reduceIte, card_components_eq_orbitCount,
        hp, TauCeti.orbitCount_one, Nat.card_eq_fintype_card, Fintype.card_fin]
    · have htr : BraidGroup.transposition (n := 2) (0 : Fin (2 - 1)) = Equiv.swap 0 1 := by
        rw [BraidGroup.transposition_eq_swap]; congr 1 <;> exact Fin.ext (by simp)
      have hp : BraidGroup.permHom 2 (BraidGroup.sigma 0 ^ (2 * k + 1)) = Equiv.swap 0 1 := by
        rw [map_zpow, zpow_add, zpow_mul, zpow_two, zpow_one, BraidGroup.permHom_sigma,
          BraidGroup.transposition_mul_self, one_zpow, one_mul, htr]
      have hsc : ∀ x y : Fin 2, (Equiv.swap (0 : Fin 2) 1).SameCycle x y := fun x y ↦ by
        fin_cases x <;> fin_cases y <;>
          first | exact Equiv.Perm.SameCycle.refl _ _ | exact ⟨1, by decide⟩
      simp only [Int.not_even_iff_odd.mpr ⟨k, rfl⟩, ↓reduceIte, card_components_eq_orbitCount, hp,
        TauCeti.orbitCount_eq_one_of_forall_sameCycle hsc]
  rw [hk]; split_ifs <;> norm_num

private noncomputable def braidJonesPoly (β : MarkovBraid) : ℤ[T;T⁻¹] :=
  β.liftWord fun w ↦ w.closure.jonesPolynomial

private theorem braidJonesPoly_mk {n : ℕ} (w : BraidWord (n + 1)) :
    braidJonesPoly ⟨n, w.toBraid⟩ = w.closure.jonesPolynomial := MarkovBraid.liftWord_mk _
  (fun h ↦ (BraidWord.reidemeisterEquiv_closure_of_toBraid_eq h).jonesPolynomial_eq) w

private theorem jonesDelta_mul_eval₂_braidJonesPoly {R : Type*} [CommRing R]
    (a : Rˣ) (β : MarkovBraid) : TemperleyLieb.jonesDelta a *
      LaurentPolynomial.eval₂ (Int.castRingHom R) (a⁻¹ ^ 2) (braidJonesPoly β) =
      β.jonesTrace a := by
  rcases β with ⟨n, b⟩; obtain ⟨w, rfl⟩ := BraidWord.toBraid_surjective b
  rw [braidJonesPoly_mk, ← BraidWord.jonesTrace_toBraid_eq_eval₂_jonesPolynomial]

private theorem eq_of_jonesDelta_genericUnit_mul_eq {p q : ℤ[T;T⁻¹]}
    (h : TemperleyLieb.jonesDelta (genericUnit ℤ) *
        eval₂ (Int.castRingHom ℤ[T;T⁻¹]) ((genericUnit ℤ)⁻¹ ^ 2) p =
      TemperleyLieb.jonesDelta (genericUnit ℤ) *
        eval₂ (Int.castRingHom ℤ[T;T⁻¹]) ((genericUnit ℤ)⁻¹ ^ 2) q) : p = q := by
  have hne : TemperleyLieb.jonesDelta (genericUnit ℤ) ≠ 0 := fun h0 ↦ by
    rw [TemperleyLieb.jonesDelta_def, genericUnit_val, genericUnit_inv, sq, sq,
      ← T_add, ← T_add] at h0
    have hc := congrArg (fun f : ℤ[T;T⁻¹] ↦ f.coeff 2) h0
    norm_num [AddMonoidAlgebra.coeff_neg, AddMonoidAlgebra.coeff_add] at hc
  have hgu : genericUnit ℤ = (isUnit_T (R := ℤ) 1).unit := Units.ext (by simp [genericUnit_val])
  have hcast : Int.castRingHom ℤ[T;T⁻¹] = C := Subsingleton.elim _ _
  have he := mul_left_cancel₀ hne h
  rw [hgu, hcast] at he; exact eval₂_C_inv_pow_injective two_ne_zero he

private theorem eval₂_genericUnit_inv_sq_T (k : ℤ) :
    eval₂ (Int.castRingHom ℤ[T;T⁻¹]) ((genericUnit ℤ)⁻¹ ^ 2) (T k) = T (-2 * k) := by
  have hk : ((genericUnit ℤ)⁻¹ ^ 2) ^ k = genericUnit ℤ ^ (-2 * k) := by
    rw [← zpow_natCast, ← zpow_mul, inv_zpow, ← zpow_neg]; congr 1; omega
  rw [eval₂_T, hk, genericUnit_zpow_val]

private theorem braidJonesPoly_skein {n : ℕ} (c : BraidGroup (n + 1)) (i : Fin n) :
    T (-2) * braidJonesPoly ⟨n, BraidGroup.sigma (n := n + 1) i * c⟩ -
        T 2 * braidJonesPoly ⟨n, (BraidGroup.sigma (n := n + 1) i)⁻¹ * c⟩ =
      (T 1 - T (-1)) * braidJonesPoly ⟨n, c⟩ := by
  apply eq_of_jonesDelta_genericUnit_mul_eq
  have hs := MarkovBraid.jonesTrace_skein (genericUnit ℤ) 1 c i
  simp only [one_mul, ← jonesDelta_mul_eval₂_braidJonesPoly, genericUnit_val,
    genericUnit_inv] at hs
  rw [show (T 1 : ℤ[T;T⁻¹]) ^ 4 = T 4 by
      rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, sq, ← T_add, ← T_add]; rfl,
    show (T (-1) : ℤ[T;T⁻¹]) ^ 4 = T (-4) by
      rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, sq, ← T_add, ← T_add]; rfl,
    show (T (-1) : ℤ[T;T⁻¹]) ^ 2 = T (-2) by rw [sq, ← T_add]; rfl,
    show (T 1 : ℤ[T;T⁻¹]) ^ 2 = T 2 by rw [sq, ← T_add]; rfl] at hs
  simp only [map_sub, map_mul, eval₂_genericUnit_inv_sq_T,
    show (-2 * -2 : ℤ) = 4 by norm_num, show (-2 * 2 : ℤ) = -4 by norm_num,
    show (-2 * 1 : ℤ) = -2 by norm_num, show (-2 * -1 : ℤ) = 2 by norm_num]
  linear_combination hs

private theorem braidJonesPoly_strandIncl {n : ℕ} (b : BraidGroup (n + 1)) :
    braidJonesPoly ⟨n + 1, BraidGroup.strandIncl b⟩ = -(T 1 + T (-1)) * braidJonesPoly ⟨n, b⟩ := by
  apply eq_of_jonesDelta_genericUnit_mul_eq
  have hloop : eval₂ (Int.castRingHom ℤ[T;T⁻¹]) ((genericUnit ℤ)⁻¹ ^ 2) (-(T 1 + T (-1))) =
      TemperleyLieb.jonesDelta (genericUnit ℤ) := by
    rw [map_neg, map_add, eval₂_genericUnit_inv_sq_T, eval₂_genericUnit_inv_sq_T,
      TemperleyLieb.jonesDelta_def, genericUnit_val, genericUnit_inv, sq, sq, ← T_add, ← T_add]
    norm_num [add_comm]
  rw [jonesDelta_mul_eval₂_braidJonesPoly, MarkovBraid.jonesTrace_strandIncl,
    ← jonesDelta_mul_eval₂_braidJonesPoly, map_mul, hloop, mul_left_comm]

private theorem eval₂_neg_closure_jonesPolynomial {R : Type*} [CommRing R] {n : ℕ}
    (w : BraidWord (n + 1)) (u : Rˣ) :
    eval₂ (Int.castRingHom R) (-u) w.closure.jonesPolynomial =
      (-1 : R) ^ (Nat.card (⟨n, w.toBraid⟩ : MarkovBraid).Components - 1) *
        eval₂ (Int.castRingHom R) u w.closure.jonesPolynomial := by
  have hresc : ∀ β : MarkovBraid, rescale ℤ (-1 : ℤˣ) (braidJonesPoly β) =
      (-1 : ℤ[T;T⁻¹]) ^ (Nat.card β.Components - 1) * braidJonesPoly β := fun β ↦ by
    let x : ℤ[T;T⁻¹]ˣ := (isUnit_T (-2)).unit
    have hx : (x : ℤ[T;T⁻¹]) = T (-2) := IsUnit.unit_spec _
    have hxinv : ((x⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T 2 :=
      Units.inv_eq_of_mul_eq_one_right (by rw [hx, ← T_add]; simp)
    have hmk : ∀ {γ₁ γ₂ : MarkovBraid}, MarkovEquiv γ₁ γ₂ →
        braidJonesPoly γ₁ = braidJonesPoly γ₂ := fun {γ₁ γ₂} h ↦ by
      obtain ⟨w₁, hw₁⟩ := BraidWord.toBraid_surjective γ₁.braid
      obtain ⟨w₂, hw₂⟩ := BraidWord.toBraid_surjective γ₂.braid
      have hl : ∀ {m : ℕ} {b : BraidGroup (m + 1)} {wm : BraidWord (m + 1)}, wm.toBraid = b →
          braidJonesPoly ⟨m, b⟩ = wm.closure.jonesPolynomial := fun hw ↦
        MarkovBraid.liftWord_eq_of_toBraid_eq _
          (fun h' ↦ (BraidWord.reidemeisterEquiv_closure_of_toBraid_eq h').jonesPolynomial_eq) hw
      rw [hl hw₁, hl hw₂]; exact (h.reidemeisterEquiv_closure hw₁ hw₂).jonesPolynomial_eq
    have hm2 : rescale ℤ (-1 : ℤˣ) (T (-2)) = T (-2) := by
      rw [rescale_T, show (-2 : ℤ) = -(2 : ℤ) by rfl, zpow_neg, zpow_two]; simp
    have h2 : rescale ℤ (-1 : ℤˣ) (T 2) = T 2 := by rw [rescale_T, zpow_two]; simp
    have h1 : rescale ℤ (-1 : ℤˣ) (T 1) = -T 1 := by rw [rescale_T, zpow_one]; simp
    have hm1 : rescale ℤ (-1 : ℤˣ) (T (-1)) = -T (-1) := by rw [rescale_T, zpow_neg_one]; simp
    refine congrFun (MarkovBraid.eq_of_skein (R := ℤ[T;T⁻¹]) (M := ℤ[T;T⁻¹]) x
      (-(T 1 - T (-1))) (T 1 + T (-1)) (F := fun γ ↦ rescale ℤ (-1 : ℤˣ) (braidJonesPoly γ))
      (G := fun γ ↦ (-1 : ℤ[T;T⁻¹]) ^ (Nat.card γ.Components - 1) * braidJonesPoly γ)
      (fun _ _ h ↦ by rw [hmk h]) (fun _ _ h ↦ by rw [card_components_eq_of_markovEquiv h, hmk h])
      (fun n c i ↦ ?_) (fun n c i ↦ ?_) (fun n b ↦ ?_) (fun n b ↦ ?_) ?_) β
    · have hs := congrArg (rescale ℤ (-1 : ℤˣ)) (braidJonesPoly_skein c i)
      simp only [map_sub, map_mul, hm2, h2, h1, hm1, smul_eq_mul] at hs ⊢
      rw [hx, hxinv]; linear_combination hs
    · have hc := card_components_mul_sigma_mul_eq_mul_sigma_inv_mul 1 c i
      have hpar := neg_one_pow_card_components_sigma_mul_sub_one (R := ℤ[T;T⁻¹]) 1 c i
      simp only [one_mul] at hc hpar; simp only [smul_eq_mul, hx, hxinv, ← hc]
      rw [mul_left_comm (T (-2)), mul_left_comm (T 2), ← mul_sub, braidJonesPoly_skein, hpar]; ring
    · rw [braidJonesPoly_strandIncl, map_mul, map_neg, map_add, h1, hm1, smul_eq_mul]; ring
    · rw [braidJonesPoly_strandIncl, neg_one_pow_card_components_strandIncl_sub_one,
        smul_eq_mul]; ring
    · have hb1 : braidJonesPoly ⟨0, 1⟩ = 1 := eq_of_jonesDelta_genericUnit_mul_eq <| by
        rw [jonesDelta_mul_eval₂_braidJonesPoly, MarkovBraid.jonesTrace_one_strand, map_one,
          mul_one]
      rw [hb1, card_components_one]; simp
  have halg : (laurentEval (R := ℤ) u).comp (rescale ℤ (-1 : ℤˣ)) = laurentEval (R := ℤ) (-u) :=
    laurentEval_unique (-u) _ (by simp)
  have hcast : algebraMap ℤ R = Int.castRingHom R := Subsingleton.elim _ _
  have heq : eval₂ (Int.castRingHom R) (-u) w.closure.jonesPolynomial =
      eval₂ (Int.castRingHom R) u (rescale ℤ (-1 : ℤˣ) w.closure.jonesPolynomial) := by
    have happ := AlgHom.congr_fun halg.symm w.closure.jonesPolynomial
    rwa [AlgHom.comp_apply, laurentEval_eq_eval₂, laurentEval_eq_eval₂, hcast] at happ
  rw [heq, ← braidJonesPoly_mk w, hresc, braidJonesPoly_mk, map_mul, map_pow, map_neg, map_one]

end ComponentAndJonesHelpers

section DubrovnikAndKauffman

open BMWAlgebra

variable {R : Type*} [CommRing R] {r : Rˣ} {z δ : R}

/-- Writhe-normalized Dubrovnik invariant of a Markov braid from a truncated BMW Markov trace. -/
def dubrovnikTraceInvUpTo {N : ℕ} (T : BMWMarkovTraceUpTo R r z δ N) (β : MarkovBraid)
    (hβ : β.predStrands + 1 ≤ N) : R :=
  ((r⁻¹ : Rˣ) ^ (Multiplicative.toAdd (ArtinGroup.exponentSum _ β.braid)) : Rˣ) •
    T.tr (β.predStrands + 1) hβ (braidHom (R := R) (r := r) (z := z) (δ := δ)
      (β.predStrands + 1) β.braid : BMWAlgebra R r z δ _)

/-- Writhe-normalized Dubrovnik invariant of a Markov braid from a BMW Markov trace. -/
def dubrovnikTraceInv (T : BMWMarkovTrace R r z δ) (β : MarkovBraid) : R :=
  ((r⁻¹ : Rˣ) ^ (Multiplicative.toAdd (ArtinGroup.exponentSum _ β.braid)) : Rˣ) •
    T.tr (β.predStrands + 1) (braidHom (R := R) (r := r) (z := z) (δ := δ)
      (β.predStrands + 1) β.braid : BMWAlgebra R r z δ _)

theorem dubrovnikTraceInv_def (T : BMWMarkovTrace R r z δ) (β : MarkovBraid) :
    dubrovnikTraceInv T β = ((r⁻¹ : Rˣ) ^ (Multiplicative.toAdd (ArtinGroup.exponentSum _ β.braid))
      : Rˣ) • T.tr (β.predStrands + 1) (braidHom (R := R) (r := r) (z := z) (δ := δ)
      (β.predStrands + 1) β.braid : BMWAlgebra R r z δ _) := by rw [dubrovnikTraceInv]

theorem dubrovnikTraceInvUpTo_def {N : ℕ} (T : BMWMarkovTraceUpTo R r z δ N) (β : MarkovBraid)
    (hβ : β.predStrands + 1 ≤ N) : dubrovnikTraceInvUpTo T β hβ =
      ((r⁻¹ : Rˣ) ^ (Multiplicative.toAdd (ArtinGroup.exponentSum _ β.braid)) : Rˣ) •
        T.tr (β.predStrands + 1) hβ (braidHom (R := R) (r := r) (z := z) (δ := δ)
          (β.predStrands + 1) β.braid : BMWAlgebra R r z δ _) := by rw [dubrovnikTraceInvUpTo]

@[simp] theorem dubrovnikTraceInv_toUpTo (T : BMWMarkovTrace R r z δ) (N : ℕ) (β : MarkovBraid)
    (hβ : β.predStrands + 1 ≤ N) : dubrovnikTraceInvUpTo (T.toUpTo N) β hβ =
      dubrovnikTraceInv T β := by rw [dubrovnikTraceInvUpTo_def, dubrovnikTraceInv_def, T.toUpTo_tr]

@[simp] theorem dubrovnikTraceInv_scale (c : R) (T : BMWMarkovTrace R r z δ) (β : MarkovBraid) :
    dubrovnikTraceInv (T.scale c) β = c * dubrovnikTraceInv T β := by
  simp only [dubrovnikTraceInv_def, BMWMarkovTrace.scale_tr, Units.smul_def, smul_eq_mul]; ring

@[simp] theorem dubrovnikTraceInv_normalize (T : BMWMarkovTrace R r z δ) (u : Rˣ)
    (hu : (u : R) = T.unknotVal) (β : MarkovBraid) : dubrovnikTraceInv (T.normalize u hu) β =
      ((u⁻¹ : Rˣ) : R) * dubrovnikTraceInv T β := dubrovnikTraceInv_scale _ T β

theorem dubrovnikTraceInv_conj (T : BMWMarkovTrace R r z δ) {n : ℕ} (b c : BraidGroup (n + 1)) :
    dubrovnikTraceInv T ⟨n, c * b * c⁻¹⟩ = dubrovnikTraceInv T ⟨n, b⟩ := by
  simp only [dubrovnikTraceInv_def, map_mul, map_inv, Units.val_mul, Units.smul_def, smul_eq_mul]
  rw [T.tr_mul_comm, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul,
    mul_comm (ArtinGroup.exponentSum _ c), mul_assoc, mul_inv_cancel, mul_one]

theorem dubrovnikTraceInv_stabilize (T : BMWMarkovTrace R r z δ) {n : ℕ}
    (b : BraidGroup (n + 1)) : dubrovnikTraceInv T ⟨n + 1, BraidGroup.strandIncl b *
      BraidGroup.sigma (Fin.last n)⟩ = dubrovnikTraceInv T ⟨n, b⟩ := by
  simp only [dubrovnikTraceInv_def, map_mul, BraidGroup.exponentSum_strandIncl,
    BraidGroup.exponentSum_sigma, toAdd_mul, toAdd_ofAdd, zpow_add, zpow_one, Units.smul_def,
    smul_eq_mul, Units.val_mul, braidHom_strandIncl, braidHom_sigma, gUnit_val,
    T.tr_strandIncl_mul_g]
  rw [mul_assoc _ _ (_ * _), ← mul_assoc ((r⁻¹ : Rˣ) : R), r.inv_mul, one_mul]

theorem dubrovnikTraceInv_stabilizeInv (T : BMWMarkovTrace R r z δ) {n : ℕ}
    (b : BraidGroup (n + 1)) : dubrovnikTraceInv T ⟨n + 1, BraidGroup.strandIncl b *
      (BraidGroup.sigma (Fin.last n))⁻¹⟩ = dubrovnikTraceInv T ⟨n, b⟩ := by
  simp only [dubrovnikTraceInv_def, map_mul, map_inv, BraidGroup.exponentSum_strandIncl,
    BraidGroup.exponentSum_sigma, toAdd_mul, toAdd_inv, toAdd_ofAdd, zpow_add, zpow_neg_one,
    inv_inv, Units.smul_def, smul_eq_mul, Units.val_mul, braidHom_strandIncl, braidHom_sigma,
    gUnit_inv_val, T.tr_strandIncl_mul_gInv]
  rw [mul_assoc _ _ (_ * _), ← mul_assoc (r : R), r.mul_inv, one_mul]

theorem dubrovnikTraceInv_eq_of_isMarkovMove (T : BMWMarkovTrace R r z δ) {β γ : MarkovBraid}
    (h : IsMarkovMove β γ) : dubrovnikTraceInv T β = dubrovnikTraceInv T γ := by
  induction h with
  | conj b c => exact dubrovnikTraceInv_conj T b c
  | stabilize b => exact dubrovnikTraceInv_stabilize T b
  | stabilizeInv b => exact dubrovnikTraceInv_stabilizeInv T b

/-- **Markov invariance** of `dubrovnikTraceInv`. -/
theorem dubrovnikTraceInv_eq_of_markovEquiv (T : BMWMarkovTrace R r z δ) {β γ : MarkovBraid}
    (h : MarkovEquiv β γ) : dubrovnikTraceInv T β = dubrovnikTraceInv T γ :=
  h.induction (fun hm ↦ dubrovnikTraceInv_eq_of_isMarkovMove T hm) (fun _ ↦ rfl)
    (fun _ ih ↦ ih.symm) (fun _ _ ih₁ ih₂ ↦ ih₁.trans ih₂)

@[simp] theorem dubrovnikTraceInv_one_strand (T : BMWMarkovTrace R r z δ) (b : BraidGroup 1) :
    dubrovnikTraceInv T ⟨0, b⟩ = T.unknotVal := by
  rw [BraidGroup.eq_one_of_le_one le_rfl b, dubrovnikTraceInv_def]; simp

@[simp] theorem dubrovnikTraceInv_strandIncl (T : BMWMarkovTrace R r z δ) {n : ℕ}
    (b : BraidGroup (n + 1)) : dubrovnikTraceInv T ⟨n + 1, BraidGroup.strandIncl b⟩ =
      δ * dubrovnikTraceInv T ⟨n, b⟩ := by
  simp only [dubrovnikTraceInv_def, BraidGroup.exponentSum_strandIncl, braidHom_strandIncl,
    T.tr_strandIncl, Units.smul_def, smul_eq_mul]; ring

@[simp] theorem dubrovnikTraceInv_one (T : BMWMarkovTrace R r z δ) (n : ℕ) :
    dubrovnikTraceInv T ⟨n, 1⟩ = δ ^ n * T.unknotVal := by
  simp only [dubrovnikTraceInv_def, map_one, Units.val_one, toAdd_one, zpow_zero, T.tr_one_succ,
    one_smul]

/-- Dubrovnik polynomial invariant obtained from a BMW Markov trace. -/
def dubrovnikOfTrace (T : BMWMarkovTrace R r z δ) (β : MarkovBraid) : R := dubrovnikTraceInv T β

theorem dubrovnikOfTrace_def (T : BMWMarkovTrace R r z δ) (β : MarkovBraid) :
    dubrovnikOfTrace T β = dubrovnikTraceInv T β := by rw [dubrovnikOfTrace]

theorem dubrovnikOfTrace_eq_of_markovEquiv (T : BMWMarkovTrace R r z δ) {β γ : MarkovBraid}
    (h : MarkovEquiv β γ) : dubrovnikOfTrace T β = dubrovnikOfTrace T γ :=
  dubrovnikTraceInv_eq_of_markovEquiv T h

@[simp] theorem dubrovnikOfTrace_strandIncl (T : BMWMarkovTrace R r z δ) {n : ℕ}
    (b : BraidGroup (n + 1)) : dubrovnikOfTrace T ⟨n + 1, BraidGroup.strandIncl b⟩ =
      δ * dubrovnikOfTrace T ⟨n, b⟩ := dubrovnikTraceInv_strandIncl T b

theorem dubrovnikOfTrace_one_strand (T : BMWMarkovTrace R r z δ) (h1 : T.unknotVal = 1)
    (b : BraidGroup 1) : dubrovnikOfTrace T ⟨0, b⟩ = 1 := by
  rw [dubrovnikOfTrace_def, dubrovnikTraceInv_one_strand, h1]

theorem dubrovnikOfTrace_one (T : BMWMarkovTrace R r z δ) (h1 : T.unknotVal = 1) (n : ℕ) :
    dubrovnikOfTrace T ⟨n, 1⟩ = δ ^ n := by
  rw [dubrovnikOfTrace_def, dubrovnikTraceInv_one, h1, mul_one]

/-- Two-variable Kauffman `F`-polynomial obtained from a BMW Markov trace by the sign twist
`(-1) ^ (Nat.card β.Components - 1) * dubrovnikOfTrace T β`. -/
noncomputable def kauffmanOfTrace (T : BMWMarkovTrace R r z δ) (β : MarkovBraid) : R :=
  (-1 : R) ^ (Nat.card β.Components - 1) * dubrovnikOfTrace T β

theorem kauffmanOfTrace_def (T : BMWMarkovTrace R r z δ) (β : MarkovBraid) :
    kauffmanOfTrace T β = (-1 : R) ^ (Nat.card β.Components - 1) * dubrovnikOfTrace T β := by
  rw [kauffmanOfTrace]

/-- **Markov invariance** of `kauffmanOfTrace`. -/
theorem kauffmanOfTrace_eq_of_markovEquiv (T : BMWMarkovTrace R r z δ) {β γ : MarkovBraid}
    (h : MarkovEquiv β γ) : kauffmanOfTrace T β = kauffmanOfTrace T γ := by
  rw [kauffmanOfTrace_def, kauffmanOfTrace_def, card_components_eq_of_markovEquiv h,
    dubrovnikOfTrace_eq_of_markovEquiv T h]

theorem kauffmanOfTrace_one_strand (T : BMWMarkovTrace R r z δ) (h1 : T.unknotVal = 1)
    (b : BraidGroup 1) : kauffmanOfTrace T ⟨0, b⟩ = 1 := by
  have hc : (-1 : R) ^ (Nat.card (⟨0, b⟩ : MarkovBraid).Components - 1) = 1 := by
    rw [BraidGroup.eq_one_of_le_one le_rfl b, card_components_one]; simp
  rw [kauffmanOfTrace_def, hc, one_mul, dubrovnikOfTrace_one_strand T h1]

@[simp] theorem kauffmanOfTrace_strandIncl (T : BMWMarkovTrace R r z δ) {n : ℕ}
    (b : BraidGroup (n + 1)) : kauffmanOfTrace T ⟨n + 1, BraidGroup.strandIncl b⟩ =
      (-δ) * kauffmanOfTrace T ⟨n, b⟩ := by
  rw [kauffmanOfTrace_def, kauffmanOfTrace_def,
    neg_one_pow_card_components_strandIncl_sub_one, dubrovnikOfTrace_strandIncl]; ring

theorem kauffmanOfTrace_one (T : BMWMarkovTrace R r z δ) (h1 : T.unknotVal = 1) (n : ℕ) :
    kauffmanOfTrace T ⟨n, 1⟩ = (-δ) ^ n := by
  have hc : Nat.card (⟨n, (1 : BraidGroup (n + 1))⟩ : MarkovBraid).Components - 1 = n := by
    rw [card_components_one, Nat.add_sub_cancel]
  rw [kauffmanOfTrace_def, hc, dubrovnikOfTrace_one T h1, ← mul_pow, neg_one_mul]

/-- The Kauffman reparameterization `r = I * a`, `z_D = -I * z_K`, `δ_D = 1 - (a + a⁻¹) * z_K⁻¹`
satisfies the BMW parameter constraint `z_D * (δ_D - 1) = r - r⁻¹`. -/
theorem kauffmanParam_rel {I : Rˣ} (hI : (I : R) ^ 2 = -1) (a zK : Rˣ) :
    (-(I : R) * (zK : R)) * ((1 - ((a : R) + ((a⁻¹ : Rˣ) : R)) * ((zK⁻¹ : Rˣ) : R)) - 1) =
      ((I * a : Rˣ) : R) - (((I * a : Rˣ)⁻¹ : Rˣ) : R) := by
  have hIinv : ((I⁻¹ : Rˣ) : R) = -(I : R) := by
    linear_combination ((I⁻¹ : Rˣ) : R) * hI - (I : R) * I.mul_inv
  simp only [mul_inv_rev, Units.val_mul, hIinv]
  linear_combination ((I : R) * ((a : R) + ((a⁻¹ : Rˣ) : R))) * zK.mul_inv

/-- Unknot normalization `= 1` under the `I : Rˣ` (`I ^ 2 = -1`) Kauffman reparameterization. -/
theorem kauffmanOfTrace_reparam_unknot (I a zK : Rˣ) (T : BMWMarkovTrace R (I * a)
    (-(I : R) * (zK : R)) (1 - ((a : R) + ((a⁻¹ : Rˣ) : R)) * ((zK⁻¹ : Rˣ) : R)))
    (h1 : T.unknotVal = 1) : kauffmanOfTrace T ⟨0, 1⟩ = 1 := kauffmanOfTrace_one_strand T h1 1

/-- Unlink scaling by `(a + a⁻¹) / z_K - 1` under the Kauffman reparameterization. -/
theorem kauffmanOfTrace_reparam_strandIncl (I a zK : Rˣ) (T : BMWMarkovTrace R (I * a)
    (-(I : R) * (zK : R)) (1 - ((a : R) + ((a⁻¹ : Rˣ) : R)) * ((zK⁻¹ : Rˣ) : R)))
    {n : ℕ} (b : BraidGroup (n + 1)) : kauffmanOfTrace T ⟨n + 1, BraidGroup.strandIncl b⟩ =
      (((a : R) + ((a⁻¹ : Rˣ) : R)) * ((zK⁻¹ : Rˣ) : R) - 1) * kauffmanOfTrace T ⟨n, b⟩ := by
  rw [kauffmanOfTrace_strandIncl]; ring

/-- Value on the `(n + 1)`-component unlink under the Kauffman reparameterization. -/
theorem kauffmanOfTrace_reparam_one (I a zK : Rˣ) (T : BMWMarkovTrace R (I * a)
    (-(I : R) * (zK : R)) (1 - ((a : R) + ((a⁻¹ : Rˣ) : R)) * ((zK⁻¹ : Rˣ) : R)))
    (h1 : T.unknotVal = 1) (n : ℕ) : kauffmanOfTrace T ⟨n, 1⟩ =
      (((a : R) + ((a⁻¹ : Rˣ) : R)) * ((zK⁻¹ : Rˣ) : R) - 1) ^ n := by
  rw [kauffmanOfTrace_one T h1]; ring

/-- Four-term Kauffman skein identity for `kauffmanOfTrace` under `r = I * a`, `z_D = -I * z_K`. -/
theorem kauffmanOfTrace_skein {I : Rˣ} (hI : (I : R) ^ 2 = -1) (a : Rˣ) (zK δD : R)
    (T : BMWMarkovTrace R (I * a) (-(I : R) * zK) δD) {n : ℕ} (b c : BraidGroup (n + 1))
    (i : Fin n) :
    (a : R) * kauffmanOfTrace T ⟨n, b * BraidGroup.sigma (n := n + 1) i * c⟩ +
        ((a⁻¹ : Rˣ) : R) *
          kauffmanOfTrace T ⟨n, b * (BraidGroup.sigma (n := n + 1) i)⁻¹ * c⟩ =
      zK * (kauffmanOfTrace T ⟨n, b * c⟩ -
        (-1 : R) ^ (Nat.card (⟨n, b * c⟩ : MarkovBraid).Components - 1) *
          (((I * a : Rˣ)⁻¹ ^
            Multiplicative.toAdd (ArtinGroup.exponentSum _ (b * c)) : Rˣ) : R) *
          T.tr (n + 1) ((braidHom (R := R) (r := I * a) (z := -(I : R) * zK) (δ := δD)
            (n + 1) b : BMWAlgebra R _ _ _ (n + 1)) * e (n := n + 1) i *
            (braidHom (R := R) (r := I * a) (z := -(I : R) * zK) (δ := δD)
              (n + 1) c : BMWAlgebra R _ _ _ (n + 1)))) := by
  let σ : BraidGroup (n + 1) := BraidGroup.sigma i
  let S : R := (-1 : R) ^ (Nat.card (⟨n, b * c⟩ : MarkovBraid).Components - 1)
  let p : ℤ := Multiplicative.toAdd (ArtinGroup.exponentSum _ b)
  let q : ℤ := Multiplicative.toAdd (ArtinGroup.exponentSum _ c)
  let U : R := (((I * a : Rˣ)⁻¹ ^ (p + q) : Rˣ) : R)
  let B : BMWAlgebra R (I * a) (-(I : R) * zK) δD (n + 1) :=
    ↑(braidHom (R := R) (r := I * a) (z := -(I : R) * zK) (δ := δD) (n + 1) b)
  let C : BMWAlgebra R (I * a) (-(I : R) * zK) δD (n + 1) :=
    ↑(braidHom (R := R) (r := I * a) (z := -(I : R) * zK) (δ := δD) (n + 1) c)
  have hIinv : ((I⁻¹ : Rˣ) : R) = -(I : R) := by
    linear_combination ((I⁻¹ : Rˣ) : R) * hI - (I : R) * I.mul_inv
  have hdiff : T.tr (n + 1) (B * g (n := n + 1) i * C) -
      T.tr (n + 1) (B * gInv (n := n + 1) i * C) =
      (-(I : R) * zK) * (T.tr (n + 1) (B * C) - T.tr (n + 1) (B * e (n := n + 1) i * C)) := by
    rw [← map_sub, ← sub_mul, ← mul_sub, g_sub_gInv (n := n + 1) i, mul_smul_comm, smul_mul_assoc,
      map_smul, mul_sub, mul_one, sub_mul, map_sub, smul_eq_mul]
  have hw_pos : ((I * a : Rˣ)⁻¹ ^ Multiplicative.toAdd (ArtinGroup.exponentSum _ (b * σ * c)) :
      Rˣ) = (I * a)⁻¹ * (I * a)⁻¹ ^ (p + q) := by
    simp only [σ, map_mul, BraidGroup.exponentSum_sigma, toAdd_mul, toAdd_ofAdd, p, q]
    rw [show p + 1 + q = 1 + (p + q) by ring, zpow_add, zpow_one]
  have hw_neg : ((I * a : Rˣ)⁻¹ ^ Multiplicative.toAdd (ArtinGroup.exponentSum _ (b * σ⁻¹ * c)) :
      Rˣ) = (I * a) * (I * a)⁻¹ ^ (p + q) := by
    simp only [σ, map_mul, map_inv, BraidGroup.exponentSum_sigma, toAdd_mul, toAdd_inv, toAdd_ofAdd,
      p, q]
    rw [show p + (-1 : ℤ) + q = (-1 : ℤ) + (p + q) by ring, zpow_add, zpow_neg_one, inv_inv]
  rw [kauffmanOfTrace_def, kauffmanOfTrace_def, kauffmanOfTrace_def, dubrovnikOfTrace_def,
    dubrovnikOfTrace_def, dubrovnikOfTrace_def, dubrovnikTraceInv_def, dubrovnikTraceInv_def,
    dubrovnikTraceInv_def, (card_components_mul_sigma_mul_eq_mul_sigma_inv_mul b c i).symm,
    neg_one_pow_card_components_sigma_mul_sub_one b c i, hw_pos, hw_neg,
    show Multiplicative.toAdd (ArtinGroup.exponentSum _ (b * c)) = p + q by
      simp [p, q, map_mul, toAdd_mul]]
  simp only [Units.smul_def, smul_eq_mul, Units.val_mul, map_mul, map_inv, braidHom_sigma,
    gUnit_val, gUnit_inv_val]
  have h1 : (a : R) * (((I * a : Rˣ)⁻¹ : Rˣ) : R) = -(I : R) := by
    simp only [mul_inv_rev, Units.val_mul, hIinv]; linear_combination -(I : R) * a.mul_inv
  have h2 : ((a⁻¹ : Rˣ) : R) * ((I : R) * (a : R)) = (I : R) := by
    linear_combination (I : R) * a.inv_mul
  change (a : R) * (-S * ((((I * a : Rˣ)⁻¹ : Rˣ) : R) * U *
        T.tr (n + 1) (B * g (n := n + 1) i * C))) +
      ((a⁻¹ : Rˣ) : R) * (-S * (((I : R) * (a : R)) * U *
        T.tr (n + 1) (B * gInv (n := n + 1) i * C))) =
    zK * (S * (U * T.tr (n + 1) (B * C)) - S * U * T.tr (n + 1) (B * e (n := n + 1) i * C))
  have hmid : (a : R) * (-S * ((((I * a : Rˣ)⁻¹ : Rˣ) : R) * U *
        T.tr (n + 1) (B * g (n := n + 1) i * C))) +
      ((a⁻¹ : Rˣ) : R) * (-S * (((I : R) * (a : R)) * U *
        T.tr (n + 1) (B * gInv (n := n + 1) i * C))) =
      S * U * (I : R) * (T.tr (n + 1) (B * g (n := n + 1) i * C) -
        T.tr (n + 1) (B * gInv (n := n + 1) i * C)) := by
    linear_combination -(S * U * T.tr (n + 1) (B * g (n := n + 1) i * C)) * h1 -
      (S * U * T.tr (n + 1) (B * gInv (n := n + 1) i * C)) * h2
  rw [hmid, hdiff]
  linear_combination -(S * U * zK * (T.tr (n + 1) (B * C) -
    T.tr (n + 1) (B * e (n := n + 1) i * C))) * hI

end DubrovnikAndKauffman

section TemperleyLiebTrace

open BMWAlgebra

variable {R : Type*} [CommRing R]

theorem tl_markov_strandIncl_crossing (A : Rˣ) (m : ℕ)
    (y : TemperleyLieb R (-((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2)) (m + 1)) :
    TemperleyLieb.markovTrace (A ^ 2) (by simp) (TemperleyLieb.strandIncl y *
      TemperleyLieb.crossing (n := m + 2) (-((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2))
        (A : R) ((A⁻¹ : Rˣ) : R) (Fin.last m)) =
      (-((A : R) ^ 3)) * TemperleyLieb.markovTrace (A ^ 2) (by simp) y := by
  simp only [TemperleyLieb.crossing_def, mul_add, mul_smul_comm, mul_one, map_add, map_smul,
    TemperleyLieb.markovTrace_strandIncl, TemperleyLieb.markovTrace_strandIncl_mul_e_last,
    smul_eq_mul]
  linear_combination -((A⁻¹ : Rˣ) : R) * A.mul_inv *
    TemperleyLieb.markovTrace (A ^ 2) (by simp) y

/-- Temperley–Lieb Markov trace on the BMW tower at `r = -A ^ 3`, `z = A - A⁻¹`,
`δ = -(A ^ 2 + A⁻²)`. -/
def tlBMWTrace (A : Rˣ) : BMWMarkovTrace R (-A ^ 3) ((A : R) - ((A⁻¹ : Rˣ) : R))
    (-((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2)) where
  tr n := (TemperleyLieb.markovTrace (A ^ 2) (by simp)).comp
    (toTemperleyLieb A n).toLinearMap
  unknotVal := -((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2)
  tr_one x := by
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
    conv_lhs => rw [eq_algebraMap_algEquivOfLeOne le_rfl x]
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, map_smul,
      TemperleyLieb.markovTrace_one, pow_one, smul_eq_mul, mul_comm]
  tr_mul_comm n x y := by
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul]
    exact TemperleyLieb.markovTrace_mul_comm _ _ _ _
  tr_strandIncl m x := by
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, toTemperleyLieb_strandIncl]
    exact TemperleyLieb.markovTrace_strandIncl _ _ _
  tr_strandIncl_mul_g m x := by
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul,
      toTemperleyLieb_strandIncl, toTemperleyLieb_g, Units.val_neg, Units.val_pow_eq_pow_val]
    exact tl_markov_strandIncl_crossing A m (toTemperleyLieb A (m + 1) x)
  tr_strandIncl_mul_e m x := by
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul,
      toTemperleyLieb_strandIncl, toTemperleyLieb_e]
    exact TemperleyLieb.markovTrace_strandIncl_mul_e_last _ _ _

@[simp] theorem tlBMWTrace_tr (A : Rˣ) (n : ℕ)
    (x : BMWAlgebra R (-A ^ 3) ((A : R) - ((A⁻¹ : Rˣ) : R))
      (-((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2)) n) : (tlBMWTrace A).tr n x =
      TemperleyLieb.markovTrace (A ^ 2) (by simp) (toTemperleyLieb A n x) := by
  rw [tlBMWTrace]; rfl

@[simp] theorem tlBMWTrace_unknotVal (A : Rˣ) :
    (tlBMWTrace A).unknotVal = TemperleyLieb.jonesDelta A := by
  rw [tlBMWTrace, TemperleyLieb.jonesDelta_def]

/-- Uniqueness of BMW Markov traces factoring through `toTemperleyLieb`, proved via
`TauCeti.TemperleyLieb.IsMarkovTrace.eq_markovTrace`. -/
theorem eq_tlBMWTrace_of_factors (A : Rˣ) (T : BMWMarkovTrace R (-A ^ 3)
    ((A : R) - ((A⁻¹ : Rˣ) : R)) (-((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2)))
    (τ : ∀ n : ℕ, TemperleyLieb R (-((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2)) n →ₗ[R] R)
    (hfac : ∀ n x, T.tr n x = τ n (toTemperleyLieb A n x))
    (h1 : T.unknotVal = -((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2)) (h0 : τ 0 1 = 1) :
    ∀ n x, T.tr n x = (tlBMWTrace A).tr n x := by
  have his : TemperleyLieb.IsMarkovTrace R (-((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2)) τ := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro n; induction n with
      | zero => simpa using h0
      | succ k hk =>
        rcases k with _ | k
        · rw [pow_one, ← map_one (toTemperleyLieb A 1), ← hfac 1 1, T.tr_one_one, h1]
        · have h1' : TemperleyLieb.strandIncl (R := R)
              (δ := -((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2)) (n := k)
              (1 : TemperleyLieb R _ (k + 1)) = 1 := map_one _
          rw [← h1', ← map_one (toTemperleyLieb A (k + 1)), ← toTemperleyLieb_strandIncl,
            ← hfac, T.tr_strandIncl, hfac, map_one, hk]; ring
    · intro n x y; obtain ⟨x', rfl⟩ := toTemperleyLieb_surjective A n x
      obtain ⟨y', rfl⟩ := toTemperleyLieb_surjective A n y
      rw [← map_mul (toTemperleyLieb A n), ← map_mul (toTemperleyLieb A n),
        ← hfac, ← hfac, T.tr_mul_comm]
    · intro m x; obtain ⟨x', rfl⟩ := toTemperleyLieb_surjective A (m + 1) x
      rw [← toTemperleyLieb_strandIncl, ← hfac, T.tr_strandIncl, hfac]
    · intro m x; obtain ⟨x', rfl⟩ := toTemperleyLieb_surjective A (m + 1) x
      rw [← toTemperleyLieb_strandIncl, ← toTemperleyLieb_e, ← map_mul, ← hfac,
        T.tr_strandIncl_mul_e, hfac]
  intro n x; rw [hfac, his.eq_markovTrace (q := A ^ 2) (hδ := by simp), tlBMWTrace_tr]

/-- **Recovery of the Jones trace invariant** `MarkovBraid.jonesTrace` from `tlBMWTrace` via
`TauCeti.MarkovBraid.eq_of_skein`. -/
theorem dubrovnikTraceInv_tlBMWTrace (A : Rˣ) (β : MarkovBraid) :
    dubrovnikTraceInv (tlBMWTrace A) β = β.jonesTrace A := by
  refine congrFun (MarkovBraid.eq_of_skein (R := R) (M := R) (A ^ 4)
    (((A⁻¹ : Rˣ) : R) ^ 2 - (A : R) ^ 2) (TemperleyLieb.jonesDelta A)
    (F := dubrovnikTraceInv (tlBMWTrace A)) (G := fun γ ↦ γ.jonesTrace A)
    (fun _ _ h ↦ dubrovnikTraceInv_eq_of_markovEquiv (tlBMWTrace A) h)
    (fun _ _ h ↦ h.jonesTrace_eq A) (fun n c i ↦ ?_)
    (fun n c i ↦ by simpa using MarkovBraid.jonesTrace_skein A 1 c i)
    (fun n b ↦ by simp [TemperleyLieb.jonesDelta_def])
    (fun n b ↦ by simp [MarkovBraid.jonesTrace_strandIncl])
    (by simp [tlBMWTrace_unknotVal])) β
  set τ := TemperleyLieb.markovTrace
    (δ := -((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2)) (n := n + 1) (A ^ 2) (by simp)
  set C := toTemperleyLieb A (n + 1) ↑(braidHom (R := R) (r := -A ^ 3)
    (z := (A : R) - ((A⁻¹ : Rˣ) : R)) (δ := -((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2)) (n + 1) c)
  set p : ℤ := Multiplicative.toAdd (ArtinGroup.exponentSum _ c)
  set U : R := (((-A ^ 3 : Rˣ)⁻¹ ^ p : Rˣ) : R)
  have hp1 : (((-A ^ 3 : Rˣ)⁻¹ ^ (1 + p) : Rˣ) : R) = (-((A⁻¹ : Rˣ) : R) ^ 3) * U := by
    rw [zpow_add, zpow_one, Units.val_mul]; exact congrArg (· * U) (by simp [inv_neg, ← inv_pow])
  have hm1 : (((-A ^ 3 : Rˣ)⁻¹ ^ (-1 + p) : Rˣ) : R) = (-((A : R) ^ 3)) * U := by
    rw [zpow_add, zpow_neg_one, inv_inv, Units.val_mul, Units.val_neg, Units.val_pow_eq_pow_val]
  have hA4inv : (((A ^ 4 : Rˣ)⁻¹ : Rˣ) : R) = ((A⁻¹ : Rˣ) : R) ^ 4 := by
    rw [← inv_pow, Units.val_pow_eq_pow_val]
  simp only [dubrovnikTraceInv_def, smul_eq_mul, Units.val_pow_eq_pow_val, hA4inv, map_mul,
    map_inv, Units.val_mul, BraidGroup.exponentSum_sigma, toAdd_mul, toAdd_inv, toAdd_ofAdd,
    Units.smul_def, tlBMWTrace_tr, braidHom_sigma, gUnit_val, gUnit_inv_val, toTemperleyLieb_g,
    toTemperleyLieb_gInv, TemperleyLieb.crossing_def, add_mul, smul_mul_assoc, one_mul, map_add,
    map_smul, hp1, hm1, p, U]
  linear_combination (τ C * U * (((A⁻¹ : Rˣ) : R) ^ 2 - (A : R) ^ 2) *
    ((A : R) ^ 2 * ((A⁻¹ : Rˣ) : R) ^ 2 + (A : R) * ((A⁻¹ : Rˣ) : R) + 1)) * A.mul_inv

/-- **Recovery of the closure Jones polynomial** from `tlBMWTrace` via
`TauCeti.BraidWord.jonesTrace_toBraid_eq_eval₂_jonesPolynomial`. -/
theorem dubrovnikTraceInv_tlBMWTrace_braidWord (A : Rˣ) {n : ℕ} (w : BraidWord (n + 1)) :
    dubrovnikTraceInv (tlBMWTrace A) ⟨n, w.toBraid⟩ = TemperleyLieb.jonesDelta A *
      LaurentPolynomial.eval₂ (Int.castRingHom R) (A⁻¹ ^ 2) w.closure.jonesPolynomial := by
  rw [dubrovnikTraceInv_tlBMWTrace, BraidWord.jonesTrace_toBraid_eq_eval₂_jonesPolynomial]

/-- Kauffman `F`-polynomial of `tlBMWTrace` in terms of `MarkovBraid.jonesTrace`. -/
theorem kauffmanOfTrace_tlBMWTrace (A : Rˣ) (β : MarkovBraid) : kauffmanOfTrace (tlBMWTrace A) β =
    (-1 : R) ^ (Nat.card β.Components - 1) * β.jonesTrace A := by
  rw [kauffmanOfTrace_def, dubrovnikOfTrace_def, dubrovnikTraceInv_tlBMWTrace]

/-- Kauffman `F`-polynomial of `tlBMWTrace` equals `δ(A) * V_w(-A⁻²)` on any braid word `w`. -/
theorem kauffmanOfTrace_tlBMWTrace_braidWord (A : Rˣ) {n : ℕ} (w : BraidWord (n + 1)) :
    kauffmanOfTrace (tlBMWTrace A) ⟨n, w.toBraid⟩ = TemperleyLieb.jonesDelta A *
      LaurentPolynomial.eval₂ (Int.castRingHom R) (-A⁻¹ ^ 2) w.closure.jonesPolynomial := by
  rw [kauffmanOfTrace_tlBMWTrace, BraidWord.jonesTrace_toBraid_eq_eval₂_jonesPolynomial,
    eval₂_neg_closure_jonesPolynomial]; ring

end TemperleyLiebTrace

end PaperLib.KnotTheory.BMWTangleJonesRoots
