/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.HopfAlgebra.Taft.Basic
public import TauCeti.Algebra.HopfAlgebra.FiniteDual.Basic

import PaperLib.Algebra.Bialgebra.SkewPairing
import TauCeti.Algebra.Coalgebra.Convolution

/-!
# Self-Duality of the Taft Hopf Algebras $T_n(q)$

Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), this module constructs
the canonical self-duality bialgebra homomorphism `PaperLib.HopfAlgebra.TaftHopf.dualBialgHom`
from `HopfAlgebra.TaftHopf R n q hq` to its finite convolution dual
`TauCeti.ConvolutionDual R (HopfAlgebra.TaftHopf R n q hq)` over any integral domain `R`
containing a primitive $n$-th root of unity $q$ (`[NeZero n]`), establishes its closed formula on
every canonical PBW basis element `basisElem i j`, and promotes it over any field `k` to a
self-duality bialgebra (and Hopf algebra) equivalence
`PaperLib.HopfAlgebra.TaftHopf.dualBialgEquiv` with explicit inverse
`PaperLib.HopfAlgebra.TaftHopf.dualInvLinearMap`.

Let `dualBasis i j` denote the dual basis functional `(g^i x^j)^*` in
`TauCeti.ConvolutionDual R (TaftHopf R n q hq)`. For any $i \in \mathbb{Z}/n\mathbb{Z}$ and
$j \in \mathrm{Fin}\, n$, `dualBialgEquiv` sends
\[
  g^i x^j \longmapsto \sum_{r \in \mathbb{Z}/n\mathbb{Z}}
    [j]_q!\, q^{-(i.\mathrm{val}(r.\mathrm{val} + j.\mathrm{val}) +
      j.\mathrm{val} \cdot r.\mathrm{val} + j.\mathrm{val}(j.\mathrm{val} - 1)/2)} (g^r x^j)^*,
\]
and its inverse `(dualBialgEquiv).symm` sends
\[
  (g^i x^j)^* \longmapsto n^{-1} ([j]_q!)^{-1}
    q^{i.\mathrm{val} \cdot j.\mathrm{val} + j.\mathrm{val}(j.\mathrm{val} - 1)/2}
    \sum_{r \in \mathbb{Z}/n\mathbb{Z}} q^{r.\mathrm{val}(i.\mathrm{val} + j.\mathrm{val})} g^r x^j.
\]
We also prove discrete Fourier orthogonality over $\mathbb{Z}/n\mathbb{Z}$, antipode preservation,
compatibility with the cyclic group subbialgebra inclusion `groupInclBialgHom` and projection
`groupProjBialgHom`, and concrete `[Nontrivial]` witnesses on $\mathbb{Q}$ (together with a
surjectivity-failure sharpness witness over $\mathbb{Z}$).

## Main definitions

- `PaperLib.HopfAlgebra.TaftHopf.dualBasis`: dual PBW basis `(g^i x^j)^*` of
  `TauCeti.ConvolutionDual R (TaftHopf R n q hq)`.
- `PaperLib.HopfAlgebra.TaftHopf.dualG`, `PaperLib.HopfAlgebra.TaftHopf.dualX`: distinguished
  group-like and skew-primitive dual generators in `TauCeti.ConvolutionDual R (TaftHopf R n q hq)`.
- `PaperLib.HopfAlgebra.TaftHopf.dualAlgHom`, `PaperLib.HopfAlgebra.TaftHopf.dualBialgHom`:
  canonical `R`-algebra and `R`-bialgebra homomorphisms from `TaftHopf R n q hq` into its
  convolution dual over an integral domain `R`.
- `PaperLib.HopfAlgebra.TaftHopf.dualInvLinearMap`,
  `PaperLib.HopfAlgebra.TaftHopf.dualBialgEquiv`: explicit inverse linear map and self-duality
  `k`-bialgebra equivalence over a field `k`.

## Main results

- `PaperLib.HopfAlgebra.TaftHopf.dualBasis_ofConv_apply`,
  `PaperLib.HopfAlgebra.TaftHopf.dualBasis_ofConv_basisElem`,
  `PaperLib.HopfAlgebra.TaftHopf.dualBasis_decomp`: evaluation and unique expansion along the dual
  PBW basis.
- `PaperLib.HopfAlgebra.TaftHopf.convMul_ofConv_basisElem`,
  `PaperLib.HopfAlgebra.TaftHopf.convOne_eq_dualBasis`,
  `PaperLib.HopfAlgebra.TaftHopf.dualBialgHom_basisElem`: convolution multiplication formula and
  closed basis formula for `dualBialgHom`.
- `PaperLib.HopfAlgebra.TaftHopf.fourier_sum_zpow`: discrete Fourier orthogonality over `ZMod n`.
- `PaperLib.HopfAlgebra.TaftHopf.dualBialgEquiv_basisElem`,
  `PaperLib.HopfAlgebra.TaftHopf.dualBialgEquiv_g`,
  `PaperLib.HopfAlgebra.TaftHopf.dualBialgEquiv_g_pow`,
  `PaperLib.HopfAlgebra.TaftHopf.dualBialgEquiv_x`,
  `PaperLib.HopfAlgebra.TaftHopf.dualBialgEquiv_symm_dualBasis`,
  `PaperLib.HopfAlgebra.TaftHopf.dualBialgEquiv_antipode`,
  `PaperLib.HopfAlgebra.TaftHopf.dualBialgEquiv_symm_antipode`: closed evaluation and antipode
  intertwining for `dualBialgEquiv`.
- `PaperLib.HopfAlgebra.TaftHopf.dualBasis_zero_ofConv_eq_groupProjBialgHom`,
  `PaperLib.HopfAlgebra.TaftHopf.dualBialgEquiv_basisElem_zero_ofConv`,
  `PaperLib.HopfAlgebra.TaftHopf.dualBialgEquiv_groupInclBialgHom_single`,
  `PaperLib.HopfAlgebra.TaftHopf.dualBialgEquiv_groupInclBialgHom_ofConv_apply`,
  `PaperLib.HopfAlgebra.TaftHopf.dualBialgEquiv_x_ofConv`: group-projection compatibility lemmas
  relating `dualBialgEquiv`, `groupInclBialgHom`, and `groupProjBialgHom`.
- `PaperLib.HopfAlgebra.TaftHopf.dualBialgEquiv_rat_two_g`,
  `PaperLib.HopfAlgebra.TaftHopf.dualBialgEquiv_rat_two_x`,
  `PaperLib.HopfAlgebra.TaftHopf.dualBialgEquiv_rat_two_symm_dualBasis_zero`,
  `PaperLib.HopfAlgebra.TaftHopf.dualBialgEquiv_rat_two_x_mul_g_ne`,
  `PaperLib.HopfAlgebra.TaftHopf.not_surjective_dualBialgHom_int_two`: concrete `[Nontrivial]`
  witnesses on `ℚ` and integrality sharpness over `ℤ`.

## References

- Earl J. Taft, "The Order of the Antipode of Finite-dimensional Hopf Algebra",
  *Proc. Natl. Acad. Sci. USA* **68** (1971), no. 11, 2631–2633, doi:10.1073/pnas.68.11.2631.
- Christian Kassel, *Quantum Groups*, Graduate Texts in Mathematics, vol. 155,
  Springer-Verlag, New York, 1995, doi:10.1007/978-1-4612-0783-2.
- David E. Radford, *Hopf Algebras*, Series on Knots and Everything, vol. 49,
  World Scientific, 2011, doi:10.1142/8055.

## Tags

Taft Hopf algebra, self-duality, convolution dual, discrete Fourier orthogonality
-/

public section

open Coalgebra Bialgebra TensorProduct

universe u

namespace PaperLib

open _root_.HopfAlgebra _root_.HopfAlgebra.TaftHopf

namespace HopfAlgebra.TaftHopf

/-! ### 1. Dual basis and convolution multiplication -/

section DualBasis

variable {R : Type u} [CommRing R] {n : ℕ} [NeZero n] {q : R} {hq : IsPrimitiveRoot q n}

/-- Dual PBW basis functional `(g^i x^j)^*` in `TauCeti.ConvolutionDual R (TaftHopf R n q hq)`
extracting the `(i, j)`-coordinate. -/
@[expose] noncomputable def dualBasis (i : ZMod n) (j : Fin n) :
    TauCeti.ConvolutionDual R (TaftHopf R n q hq) :=
  WithConv.toConv ((basis (hq := hq)).coord (i, j))

/-- Definitional formula for `PaperLib.HopfAlgebra.TaftHopf.dualBasis`. -/
theorem dualBasis_def (i : ZMod n) (j : Fin n) :
    (dualBasis (hq := hq) i j : TauCeti.ConvolutionDual R (TaftHopf R n q hq)) =
      WithConv.toConv ((basis (hq := hq)).coord (i, j)) := rfl

/-- Evaluating `(dualBasis i j).ofConv` at `u` returns the `(i, j)`-coordinate
`u.coeff (i, j)`. -/
@[simp, grind =]
theorem dualBasis_ofConv_apply (i : ZMod n) (j : Fin n) (u : TaftHopf R n q hq) :
    (dualBasis (hq := hq) i j).ofConv u = u.coeff (i, j) := by
  rw [dualBasis_def, WithConv.ofConv_toConv, Module.Basis.coord_apply, basis_repr_apply]

/-- Evaluating `(dualBasis i j).ofConv` on `basisElem i' j'` gives `1` when `i' = i` and `j' = j`,
and `0` otherwise. -/
@[grind =]
theorem dualBasis_ofConv_basisElem (i : ZMod n) (j : Fin n) (i' : ZMod n) (j' : Fin n) :
    (dualBasis (hq := hq) i j : TauCeti.ConvolutionDual R (TaftHopf R n q hq)).ofConv
        (basisElem i' j') =
      if i' = i ∧ j' = j then 1 else 0 := by
  simp only [dualBasis_ofConv_apply, basisElem_coeff, Prod.mk.injEq, eq_comm]

private lemma sum_smul_dualBasis_ofConv_basisElem (c : ZMod n → R) (j : Fin n)
    (a : ZMod n) (b : Fin n) :
    (∑ r : ZMod n, c r • dualBasis (hq := hq) r j).ofConv (basisElem a b) =
      if b = j then c a else 0 := by
  rw [WithConv.ofConv_sum, LinearMap.sum_apply]
  by_cases hbj : b = j
  · subst hbj
    rw [ite_eq_left rfl, Finset.sum_eq_single a]
    · simp
    · intro r _ hne
      rw [WithConv.ofConv_smul, LinearMap.smul_apply, dualBasis_ofConv_basisElem,
        ite_eq_right (fun h ↦ hne h.1.symm), smul_zero]
    · simp
  · rw [ite_eq_right hbj]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [WithConv.ofConv_smul, LinearMap.smul_apply, dualBasis_ofConv_basisElem,
      ite_eq_right (fun h ↦ hbj h.2), smul_zero]

/-- Every element of `TauCeti.ConvolutionDual R (TaftHopf R n q hq)` expands uniquely along
`dualBasis`. -/
theorem dualBasis_decomp (φ : TauCeti.ConvolutionDual R (TaftHopf R n q hq)) :
    ∑ p : ZMod n × Fin n, φ.ofConv (basisElem p.1 p.2) • dualBasis (hq := hq) p.1 p.2 = φ := by
  apply WithConv.ofConv_injective
  refine linearMap_ext fun i j ↦ ?_
  rw [WithConv.ofConv_sum, LinearMap.sum_apply, Finset.sum_eq_single (i, j)]
  · simp
  · intro p _ hne
    have hnot : ¬ (i = p.1 ∧ j = p.2) := fun ⟨h1, h2⟩ ↦ hne (Prod.ext h1.symm h2.symm)
    rw [WithConv.ofConv_smul, LinearMap.smul_apply, dualBasis_ofConv_basisElem,
      ite_eq_right (fun h ↦ hnot h), smul_zero]
  · simp

end DualBasis

section ConvolutionBialgHom

variable {R : Type u} [CommRing R] [IsDomain R] {n : ℕ} [NeZero n] {q : R}
  {hq : IsPrimitiveRoot q n}

omit [IsDomain R] in
private lemma q_pred_mul_q (hq : IsPrimitiveRoot q n) : (q ^ (n - 1) : R) * q = 1 := by
  rw [← pow_succ, Nat.sub_add_cancel (NeZero.pos n), hq.pow_eq_one]

omit [IsDomain R] in
private lemma q_mul_q_pred (hq : IsPrimitiveRoot q n) : q * (q ^ (n - 1) : R) = 1 := by
  rw [mul_comm, q_pred_mul_q hq]

omit [IsDomain R] [NeZero n] in
private lemma q_pred_pow_n (hq : IsPrimitiveRoot q n) : (q ^ (n - 1) : R) ^ n = 1 := by
  rw [← pow_mul, mul_comm, pow_mul, hq.pow_eq_one, one_pow]

omit [IsDomain R] [NeZero n] in
private lemma q_pred_pow_mod (hq : IsPrimitiveRoot q n) (a : ℕ) :
    (q ^ (n - 1) : R) ^ (a % n) = (q ^ (n - 1)) ^ a := by
  conv_rhs =>
    rw [← Nat.div_add_mod a n, pow_add, pow_mul, q_pred_pow_n hq, one_pow, one_mul]

omit [IsDomain R] in
private lemma q_pred_pow_zmod_add (hq : IsPrimitiveRoot q n) (a b : ZMod n) :
    (q ^ (n - 1) : R) ^ (a + b).val = (q ^ (n - 1)) ^ a.val * (q ^ (n - 1)) ^ b.val := by
  rw [ZMod.val_add, q_pred_pow_mod hq, pow_add]

omit [IsDomain R] in
private lemma q_pred_pow_zmod_natCast (hq : IsPrimitiveRoot q n) (a : ZMod n) (m : ℕ) :
    (q ^ (n - 1) : R) ^ (a + (m : ZMod n)).val = (q ^ (n - 1)) ^ a.val * (q ^ (n - 1)) ^ m := by
  rw [q_pred_pow_zmod_add hq, ZMod.val_natCast, q_pred_pow_mod hq]

omit [IsDomain R] in
private lemma q_pow_mul_q_pred_pow_add (hq : IsPrimitiveRoot q n) (a b : ℕ) :
    q ^ b * (q ^ (n - 1) : R) ^ (a + b) = (q ^ (n - 1)) ^ a := by
  calc
    q ^ b * (q ^ (n - 1) : R) ^ (a + b)
        = (q * q ^ (n - 1)) ^ b * (q ^ (n - 1)) ^ a := by rw [pow_add, mul_pow]; ring
    _ = (q ^ (n - 1)) ^ a := by rw [q_mul_q_pred hq, one_pow, one_mul]

private lemma tri_succ (m : ℕ) : m * (m - 1) / 2 + m = (m + 1) * m / 2 := by
  cases m with
  | zero => rfl
  | succ k =>
    have h1 : (k + 1) * k / 2 + (k + 1) = ((k + 1) * k + 2 * (k + 1)) / 2 := by omega
    have h2 : (k + 1) * k + 2 * (k + 1) = (k + 2) * (k + 1) := by ring
    simpa [Nat.add_sub_cancel] using h1.trans (congrArg (· / 2) h2)

/-- Evaluation of a convolution product in `TauCeti.ConvolutionDual R (TaftHopf R n q hq)` on a
canonical basis element `basisElem i j`. -/
theorem convMul_ofConv_basisElem (φ ψ : TauCeti.ConvolutionDual R (TaftHopf R n q hq))
    (i : ZMod n) (j : Fin n) :
    (φ * ψ).ofConv (basisElem i j) =
      ∑ l : Fin (j.val + 1),
        QAnalogue.qBinom q j.val l.val *
          (φ.ofConv (basisElem (i + (l.val : ZMod n)) ⟨j.val - l.val, by omega⟩) *
            ψ.ofConv (basisElem i ⟨l.val, by omega⟩)) := by
  rw [LinearMap.convMul_apply, comul_basisElem, map_sum, map_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [map_smul, map_smul, TensorProduct.map_tmul, LinearMap.mul'_apply, smul_eq_mul]

/-- The multiplicative identity `1` of `TauCeti.ConvolutionDual R (TaftHopf R n q hq)` equals
$\sum_{r \in \mathbb{Z}/n\mathbb{Z}} (g^r)^*$. -/
theorem convOne_eq_dualBasis :
    (1 : TauCeti.ConvolutionDual R (TaftHopf R n q hq)) =
      ∑ r : ZMod n, dualBasis (hq := hq) r ⟨0, NeZero.pos n⟩ := by
  apply WithConv.ofConv_injective
  refine linearMap_ext fun i j ↦ ?_
  rw [LinearMap.ofConv_one_eq_counit, counit_basisElem,
    show (∑ r : ZMod n, dualBasis (hq := hq) r ⟨0, NeZero.pos n⟩) =
      ∑ r : ZMod n, (1 : R) • dualBasis (hq := hq) r ⟨0, NeZero.pos n⟩ by simp,
    sum_smul_dualBasis_ofConv_basisElem]
  by_cases hj : j.val = 0
  · rw [ite_eq_left hj, ite_eq_left (Fin.ext hj)]
  · have hne : j ≠ ⟨0, NeZero.pos n⟩ := fun h ↦ hj (congrArg Fin.val h)
    rw [ite_eq_right hj, ite_eq_right hne]

/-- Distinguished group-like generator $\sum_{r \in \mathbb{Z}/n\mathbb{Z}} q^{-r} (g^r)^*$ in
`TauCeti.ConvolutionDual R (TaftHopf R n q hq)`. -/
@[expose] noncomputable def dualG : TauCeti.ConvolutionDual R (TaftHopf R n q hq) :=
  ∑ r : ZMod n, (q ^ (n - 1)) ^ r.val • dualBasis (hq := hq) r ⟨0, NeZero.pos n⟩

/-- Distinguished skew-primitive generator $\sum_{r \in \mathbb{Z}/n\mathbb{Z}} q^{-r} (g^r x)^*$
(equal to $0$ when $n = 1$) in `TauCeti.ConvolutionDual R (TaftHopf R n q hq)`. -/
@[expose] noncomputable def dualX : TauCeti.ConvolutionDual R (TaftHopf R n q hq) :=
  if h : 1 < n then
    ∑ r : ZMod n, (q ^ (n - 1)) ^ r.val • dualBasis (hq := hq) r ⟨1, h⟩
  else 0

/-- Definitional formula for `PaperLib.HopfAlgebra.TaftHopf.dualG`. -/
theorem dualG_def :
    (dualG (hq := hq) : TauCeti.ConvolutionDual R (TaftHopf R n q hq)) =
      ∑ r : ZMod n, (q ^ (n - 1)) ^ r.val • dualBasis (hq := hq) r ⟨0, NeZero.pos n⟩ := rfl

/-- Definitional formula for `PaperLib.HopfAlgebra.TaftHopf.dualX`. -/
theorem dualX_def :
    (dualX (hq := hq) : TauCeti.ConvolutionDual R (TaftHopf R n q hq)) =
      if h : 1 < n then
        ∑ r : ZMod n, (q ^ (n - 1)) ^ r.val • dualBasis (hq := hq) r ⟨1, h⟩
      else 0 := rfl

/-- Evaluation of `dualG.ofConv` on a canonical basis element `basisElem i j`. -/
@[simp, grind =]
theorem dualG_ofConv_basisElem (i : ZMod n) (j : Fin n) :
    (dualG (hq := hq) : TauCeti.ConvolutionDual R (TaftHopf R n q hq)).ofConv (basisElem i j) =
      if j.val = 0 then (q ^ (n - 1)) ^ i.val else 0 := by
  rw [dualG_def, sum_smul_dualBasis_ofConv_basisElem]
  by_cases hj : j.val = 0
  · rw [ite_eq_left hj, ite_eq_left (Fin.ext hj)]
  · have hne : j ≠ ⟨0, NeZero.pos n⟩ := fun h ↦ hj (congrArg Fin.val h)
    rw [ite_eq_right hj, ite_eq_right hne]

/-- Evaluation of `dualX.ofConv` on a canonical basis element `basisElem i j`. -/
@[simp, grind =]
theorem dualX_ofConv_basisElem (i : ZMod n) (j : Fin n) :
    (dualX (hq := hq) : TauCeti.ConvolutionDual R (TaftHopf R n q hq)).ofConv (basisElem i j) =
      if j.val = 1 then (q ^ (n - 1)) ^ i.val else 0 := by
  rw [dualX_def]
  by_cases h1n : 1 < n
  · rw [dite_eq_left h1n, sum_smul_dualBasis_ofConv_basisElem]
    by_cases hj : j.val = 1
    · rw [ite_eq_left hj, ite_eq_left (Fin.ext hj)]
    · have hne : j ≠ ⟨1, h1n⟩ := fun h ↦ hj (congrArg Fin.val h)
      rw [ite_eq_right hj, ite_eq_right hne]
  · have hn1 : n = 1 := by have := NeZero.pos n; omega
    have hj0 : j.val = 0 := by have := j.isLt; omega
    simp [h1n, hj0]

private lemma dualG_mul_ofConv_basisElem
    (φ : TauCeti.ConvolutionDual R (TaftHopf R n q hq)) (a : ZMod n) (b : Fin n) :
    (dualG (hq := hq) * φ).ofConv (basisElem a b) =
      (q ^ (n - 1)) ^ (a.val + b.val) * φ.ofConv (basisElem a b) := by
  rw [convMul_ofConv_basisElem, Finset.sum_eq_single ⟨b.val, Nat.lt_succ_self b.val⟩]
  · simp only [Nat.sub_self, QAnalogue.qBinom_self, one_mul, dualG_ofConv_basisElem, ↓reduceIte]
    rw [q_pred_pow_zmod_natCast hq, ← pow_add]
  · intro l _ hlb
    have hlne : l.val ≠ b.val := fun h ↦ hlb (Fin.ext h)
    have hsub : b.val - l.val ≠ 0 := by omega
    simp [dualG_ofConv_basisElem, hsub]
  · simp

private lemma dualG_pow_mul_ofConv_basisElem (m : ℕ)
    (φ : TauCeti.ConvolutionDual R (TaftHopf R n q hq)) (a : ZMod n) (b : Fin n) :
    ((dualG (hq := hq)) ^ m * φ).ofConv (basisElem a b) =
      (q ^ (n - 1)) ^ (m * (a.val + b.val)) * φ.ofConv (basisElem a b) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_assoc, dualG_mul_ofConv_basisElem, ih, ← mul_assoc, ← pow_add,
      add_one_mul, add_comm (a.val + b.val)]

private lemma dualG_pow_n :
    (dualG (hq := hq) : TauCeti.ConvolutionDual R (TaftHopf R n q hq)) ^ n = 1 := by
  apply WithConv.ofConv_injective
  refine linearMap_ext fun a b ↦ ?_
  rw [← mul_one ((dualG (hq := hq)) ^ n), dualG_pow_mul_ofConv_basisElem, pow_mul,
    q_pred_pow_n hq, one_pow, one_mul]

private lemma dualX_mul_ofConv_basisElem
    (φ : TauCeti.ConvolutionDual R (TaftHopf R n q hq)) (a : ZMod n) (b : Fin n) :
    (dualX (hq := hq) * φ).ofConv (basisElem a b) =
      if hb : 1 ≤ b.val then
        QAnalogue.qInt q b.val * (q ^ (n - 1)) ^ (a.val + (b.val - 1)) *
          φ.ofConv (basisElem a ⟨b.val - 1, by omega⟩)
      else 0 := by
  rw [convMul_ofConv_basisElem]
  by_cases hb : 1 ≤ b.val
  · rw [dite_eq_left hb, Finset.sum_eq_single ⟨b.val - 1, by omega⟩]
    · have hsub1 : b.val - (b.val - 1) = 1 := by omega
      have hqb : QAnalogue.qBinom q b.val (b.val - 1) = QAnalogue.qInt q b.val := by
        rw [← QAnalogue.qBinom_sub_self q (by omega : b.val - 1 ≤ b.val), hsub1,
          QAnalogue.qBinom_one_right]
      simp only [dualX_ofConv_basisElem, hsub1, ↓reduceIte, hqb, q_pred_pow_zmod_natCast hq,
        ← pow_add, mul_assoc]
    · intro l _ hne
      have hlne : l.val ≠ b.val - 1 := fun h ↦ hne (Fin.ext h)
      have hsub : b.val - l.val ≠ 1 := by omega
      simp [dualX_ofConv_basisElem, hsub]
    · simp
  · rw [dite_eq_right hb]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    have hsub : b.val - l.val ≠ 1 := by omega
    simp [dualX_ofConv_basisElem, hsub]

private lemma dualX_pow_ofConv_basisElem (m : ℕ) (a : ZMod n) (b : Fin n) :
    ((dualX (hq := hq) : TauCeti.ConvolutionDual R (TaftHopf R n q hq)) ^ m).ofConv
        (basisElem a b) =
      if b.val = m then
        QAnalogue.qFactorial q m * (q ^ (n - 1)) ^ (m * a.val + m * (m - 1) / 2)
      else 0 := by
  induction m generalizing b with
  | zero =>
    rw [pow_zero, LinearMap.ofConv_one_eq_counit, counit_basisElem]
    simp
  | succ m ih =>
    rw [pow_succ', dualX_mul_ofConv_basisElem]
    by_cases hb : 1 ≤ b.val
    · rw [dite_eq_left hb, ih]
      by_cases hbm : b.val = m + 1
      · have hsub : b.val - 1 = m := by omega
        rw [ite_eq_left hsub, ite_eq_left hbm, QAnalogue.qFactorial_succ,
          show a.val + (b.val - 1) = a.val + m by omega,
          show b.val = m + 1 from hbm, Nat.add_sub_cancel]
        have hpow : (q ^ (n - 1) : R) ^ (a.val + m) *
              (q ^ (n - 1)) ^ (m * a.val + m * (m - 1) / 2) =
            (q ^ (n - 1)) ^ ((m + 1) * a.val + (m + 1) * m / 2) := by
          rw [← pow_add, show (a.val + m) + (m * a.val + m * (m - 1) / 2) =
            (m + 1) * a.val + (m + 1) * m / 2 by rw [← tri_succ m]; ring]
        calc QAnalogue.qInt q (m + 1) * (q ^ (n - 1)) ^ (a.val + m) *
              (QAnalogue.qFactorial q m * (q ^ (n - 1)) ^ (m * a.val + m * (m - 1) / 2))
            = QAnalogue.qFactorial q m * QAnalogue.qInt q (m + 1) *
                ((q ^ (n - 1)) ^ (a.val + m) *
                  (q ^ (n - 1)) ^ (m * a.val + m * (m - 1) / 2)) := by ring
          _ = QAnalogue.qFactorial q m * QAnalogue.qInt q (m + 1) *
                (q ^ (n - 1)) ^ ((m + 1) * a.val + (m + 1) * m / 2) := by rw [hpow]
          _ = _ := by ring
      · have hsub : b.val - 1 ≠ m := by omega
        simp [hbm, hsub]
    · rw [dite_eq_right hb, ite_eq_right (by omega)]

private lemma dualX_pow_n :
    (dualX (hq := hq) : TauCeti.ConvolutionDual R (TaftHopf R n q hq)) ^ n = 0 := by
  apply WithConv.ofConv_injective
  refine linearMap_ext fun a b ↦ ?_
  rw [dualX_pow_ofConv_basisElem, WithConv.ofConv_zero, LinearMap.zero_apply]
  simp [b.isLt.ne]

private lemma dualX_mul_dualG :
    (dualX (hq := hq) : TauCeti.ConvolutionDual R (TaftHopf R n q hq)) * dualG =
      q • (dualG * dualX) := by
  apply WithConv.ofConv_injective
  refine linearMap_ext fun a b ↦ ?_
  rw [WithConv.ofConv_smul, LinearMap.smul_apply, smul_eq_mul, dualX_mul_ofConv_basisElem,
    dualG_mul_ofConv_basisElem]
  by_cases hb : 1 ≤ b.val
  · rw [dite_eq_left hb, dualG_ofConv_basisElem, dualX_ofConv_basisElem]
    by_cases hb1 : b.val = 1
    · simp only [hb1, Nat.sub_self, ↓reduceIte, QAnalogue.qInt_one_right, one_mul, ← pow_add,
        add_zero]
      rw [show a.val + 1 + a.val = 1 + (a.val + a.val) by ring]
      conv_rhs => rw [pow_add, pow_one, ← mul_assoc, q_mul_q_pred hq, one_mul]
    · have hsub : b.val - 1 ≠ 0 := by omega
      simp [hb1, hsub]
  · rw [dite_eq_right hb, dualX_ofConv_basisElem]
    have hb1 : b.val ≠ 1 := by omega
    simp [hb1]

/-- Underlying `R`-algebra homomorphism from `TaftHopf R n q hq` into
`TauCeti.ConvolutionDual R (TaftHopf R n q hq)` sending `g ↦ dualG` and `x ↦ dualX`. -/
@[expose] noncomputable def dualAlgHom :
    TaftHopf R n q hq →ₐ[R] TauCeti.ConvolutionDual R (TaftHopf R n q hq) :=
  liftAlgHom (dualG (hq := hq)) (dualX (hq := hq)) (by exact dualG_pow_n)
    (by exact dualX_pow_n) (by exact dualX_mul_dualG)

/-- Definitional characterization of `PaperLib.HopfAlgebra.TaftHopf.dualAlgHom` via
`liftAlgHom`. -/
theorem dualAlgHom_def :
    (dualAlgHom (hq := hq) :
        TaftHopf R n q hq →ₐ[R] TauCeti.ConvolutionDual R (TaftHopf R n q hq)) =
      liftAlgHom (dualG (hq := hq)) (dualX (hq := hq)) (by exact dualG_pow_n)
        (by exact dualX_pow_n) (by exact dualX_mul_dualG) := rfl

/-- `dualAlgHom` sends `g` to `dualG`. -/
@[simp, grind =]
theorem dualAlgHom_g :
    dualAlgHom (hq := hq) (g : TaftHopf R n q hq) = dualG (hq := hq) :=
  liftAlgHom_g _ _ _ _ _

/-- `dualAlgHom` sends `x` to `dualX`. -/
@[simp, grind =]
theorem dualAlgHom_x :
    dualAlgHom (hq := hq) (x : TaftHopf R n q hq) = dualX (hq := hq) :=
  liftAlgHom_x _ _ _ _ _

omit [IsDomain R] in
private lemma dualDistribEquiv_ext_basis
    {w₁ w₂ : TauCeti.ConvolutionDual R (TaftHopf R n q hq) ⊗[R]
      TauCeti.ConvolutionDual R (TaftHopf R n q hq)}
    (h : ∀ a₁ b₁ a₂ b₂,
      TauCeti.ConvolutionDual.dualDistribEquiv R (TaftHopf R n q hq) w₁
        (basisElem a₁ b₁ ⊗ₜ[R] basisElem a₂ b₂) =
      TauCeti.ConvolutionDual.dualDistribEquiv R (TaftHopf R n q hq) w₂
        (basisElem a₁ b₁ ⊗ₜ[R] basisElem a₂ b₂)) :
    w₁ = w₂ := by
  apply (TauCeti.ConvolutionDual.dualDistribEquiv R (TaftHopf R n q hq)).injective
  apply TensorProduct.ext'
  intro u v
  rw [← sum_coeff_smul_basisElem u, ← sum_coeff_smul_basisElem v]
  simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum, map_sum]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q' _ ↦ ?_
  rw [TensorProduct.smul_tmul_smul, map_smul, map_smul, h]

private lemma dualAlgHom_comul_g :
    (Algebra.TensorProduct.map (dualAlgHom (hq := hq)) (dualAlgHom (hq := hq)))
        (Bialgebra.comulAlgHom R (TaftHopf R n q hq) g) =
      Bialgebra.comulAlgHom R (TauCeti.ConvolutionDual R (TaftHopf R n q hq))
        (dualAlgHom (hq := hq) g) := by
  refine dualDistribEquiv_ext_basis fun a₁ b₁ a₂ b₂ ↦ ?_
  simp only [Bialgebra.comulAlgHom_apply, comul_g, Algebra.TensorProduct.map_tmul, dualAlgHom_g,
    TauCeti.ConvolutionDual.dualDistribEquiv_tmul_apply,
    TauCeti.ConvolutionDual.dualDistribEquiv_comul_apply, basisElem_mul_basisElem]
  split_ifs with hlt
  · rw [map_smul, smul_eq_mul, dualG_ofConv_basisElem, dualG_ofConv_basisElem,
      dualG_ofConv_basisElem]
    by_cases h0 : b₁.val + b₂.val = 0
    · have hb1 : b₁.val = 0 := by omega
      have hb2 : b₂.val = 0 := by omega
      simp [hb1, hb2, q_pred_pow_zmod_add hq]
    · have hne : ¬ (b₁.val = 0 ∧ b₂.val = 0) := by omega
      by_cases hb1 : b₁.val = 0
      · have hb2 : b₂.val ≠ 0 := fun h2 ↦ hne ⟨hb1, h2⟩
        simp [hb1, hb2]
      · simp [hb1]
  · rw [map_zero, dualG_ofConv_basisElem, dualG_ofConv_basisElem]
    have hne : ¬ (b₁.val = 0 ∧ b₂.val = 0) := by have := NeZero.pos n; omega
    by_cases hb1 : b₁.val = 0
    · have hb2 : b₂.val ≠ 0 := fun h2 ↦ hne ⟨hb1, h2⟩
      simp [hb1, hb2]
    · simp [hb1]

private lemma dualAlgHom_comul_x :
    (Algebra.TensorProduct.map (dualAlgHom (hq := hq)) (dualAlgHom (hq := hq)))
        (Bialgebra.comulAlgHom R (TaftHopf R n q hq) x) =
      Bialgebra.comulAlgHom R (TauCeti.ConvolutionDual R (TaftHopf R n q hq))
        (dualAlgHom (hq := hq) x) := by
  refine dualDistribEquiv_ext_basis fun a₁ b₁ a₂ b₂ ↦ ?_
  simp only [Bialgebra.comulAlgHom_apply, comul_x, map_add, Algebra.TensorProduct.map_tmul,
    dualAlgHom_g, dualAlgHom_x, map_one, LinearMap.add_apply,
    TauCeti.ConvolutionDual.dualDistribEquiv_tmul_apply,
    TauCeti.ConvolutionDual.dualDistribEquiv_comul_apply, LinearMap.ofConv_one_eq_counit,
    counit_basisElem, basisElem_mul_basisElem]
  by_cases hlt : b₁.val + b₂.val < n
  · rw [dite_eq_left hlt, map_smul, smul_eq_mul, dualX_ofConv_basisElem, dualG_ofConv_basisElem,
      dualX_ofConv_basisElem, dualX_ofConv_basisElem]
    by_cases hb10 : b₁.val = 0
    · by_cases hb21 : b₂.val = 1
      · simp [hb10, hb21, q_pred_pow_zmod_add hq]
      · simp [hb10, hb21]
    · by_cases hb11 : b₁.val = 1
      · by_cases hb20 : b₂.val = 0
        · simp [hb11, hb20, ZMod.val_add, q_pred_pow_mod hq, q_pow_mul_q_pred_pow_add hq]
        · simp [hb11, hb20]
      · have hne : b₁.val + b₂.val ≠ 1 := by omega
        simp [hb10, hb11, hne]
  · rw [dite_eq_right hlt, map_zero, dualG_ofConv_basisElem, dualX_ofConv_basisElem,
      dualX_ofConv_basisElem]
    have hb10 : ¬ (b₁.val = 0 ∧ b₂.val = 1) := by have := b₂.isLt; omega
    have hb11 : ¬ (b₁.val = 1 ∧ b₂.val = 0) := by have := b₁.isLt; omega
    by_cases h1 : b₁.val = 0
    · have h2 : b₂.val ≠ 1 := fun h2' ↦ hb10 ⟨h1, h2'⟩
      simp [h1, h2]
    · by_cases h1' : b₁.val = 1
      · have h2 : b₂.val ≠ 0 := fun h2' ↦ hb11 ⟨h1', h2'⟩
        simp [h1', h2]
      · simp [h1, h1']

/-- Canonical `R`-bialgebra homomorphism from `HopfAlgebra.TaftHopf R n q hq` to its finite
convolution dual `TauCeti.ConvolutionDual R (TaftHopf R n q hq)`, valid over any integral domain
`R` containing a primitive $n$-th root of unity $q$. -/
@[expose] noncomputable def dualBialgHom :
    TaftHopf R n q hq →ₐc[R] TauCeti.ConvolutionDual R (TaftHopf R n q hq) :=
  BialgHom.ofAlgHom (dualAlgHom (hq := hq))
    (by
      refine algHom_ext ?_ ?_
      · simp only [AlgHom.comp_apply, Bialgebra.counitAlgHom_apply,
          TauCeti.ConvolutionDual.counit_apply, dualAlgHom_g, one_eq_basisElem,
          dualG_ofConv_basisElem, counit_g]
        simp
      · simp only [AlgHom.comp_apply, Bialgebra.counitAlgHom_apply,
          TauCeti.ConvolutionDual.counit_apply, dualAlgHom_x, one_eq_basisElem,
          dualX_ofConv_basisElem, counit_x]
        simp)
    (by
      refine algHom_ext ?_ ?_
      · simpa [AlgHom.comp_apply] using dualAlgHom_comul_g (hq := hq)
      · simpa [AlgHom.comp_apply] using dualAlgHom_comul_x (hq := hq))

/-- Definitional underlying `R`-algebra homomorphism of
`PaperLib.HopfAlgebra.TaftHopf.dualBialgHom`. -/
theorem dualBialgHom_def :
    ((dualBialgHom (hq := hq) :
        TaftHopf R n q hq →ₐc[R] TauCeti.ConvolutionDual R (TaftHopf R n q hq)) :
        TaftHopf R n q hq →ₐ[R] TauCeti.ConvolutionDual R (TaftHopf R n q hq)) =
      dualAlgHom (hq := hq) := rfl

/-- `dualBialgHom` sends `g` to `dualG`. -/
@[simp, grind =]
theorem dualBialgHom_g :
    dualBialgHom (hq := hq) (g : TaftHopf R n q hq) = dualG (hq := hq) := dualAlgHom_g

/-- `dualBialgHom` sends `x` to `dualX`. -/
@[simp, grind =]
theorem dualBialgHom_x :
    dualBialgHom (hq := hq) (x : TaftHopf R n q hq) = dualX (hq := hq) := dualAlgHom_x

/-- Explicit closed formula for `dualBialgHom` on every canonical basis element `basisElem i j`
over an integral domain `R`. -/
theorem dualBialgHom_basisElem (i : ZMod n) (j : Fin n) :
    dualBialgHom (hq := hq) (basisElem i j) =
      ∑ r : ZMod n,
        (QAnalogue.qFactorial q j.val *
          (q ^ (n - 1)) ^ (i.val * (r.val + j.val) + j.val * r.val +
            j.val * (j.val - 1) / 2)) •
          dualBasis (hq := hq) r j := by
  apply WithConv.ofConv_injective
  refine linearMap_ext fun a b ↦ ?_
  rw [sum_smul_dualBasis_ofConv_basisElem, ← g_pow_mul_x_pow i j, map_mul, map_pow, map_pow,
    dualBialgHom_g, dualBialgHom_x, dualG_pow_mul_ofConv_basisElem, dualX_pow_ofConv_basisElem]
  by_cases hbj : b = j
  · subst hbj
    simp only [↓reduceIte]
    rw [mul_left_comm, ← pow_add,
      show i.val * (a.val + b.val) + (b.val * a.val + b.val * (b.val - 1) / 2) =
        i.val * (a.val + b.val) + b.val * a.val + b.val * (b.val - 1) / 2 by ring]
  · have hne : b.val ≠ j.val := fun h ↦ hbj (Fin.ext h)
    rw [ite_eq_right hne, ite_eq_right hbj, mul_zero]

end ConvolutionBialgHom

/-! ### 2. Discrete Fourier orthogonality and self-duality equivalence over a field -/

section SelfDuality

variable {k : Type u} [Field k] {n : ℕ} [NeZero n] {q : k} {hq : IsPrimitiveRoot q n}

private lemma q_pred_pow_eq_zpow (hq : IsPrimitiveRoot q n) (m : ℕ) :
    (q ^ (n - 1) : k) ^ m = q ^ (-(m : ℤ)) := by
  have hinv : (q ^ (n - 1) : k) = q⁻¹ := eq_inv_of_mul_eq_one_left (q_pred_mul_q hq)
  rw [hinv, inv_pow, zpow_neg, zpow_natCast]

/-- Discrete Fourier orthogonality over `ZMod n` for a primitive $n$-th root of unity $q \in k$:
$\sum_{r \in \mathbb{Z}/n\mathbb{Z}} q^{r.\mathrm{val} \cdot m}$ equals $(n : k)$ when
$m \equiv 0 \pmod n$ and $0$ otherwise. -/
theorem fourier_sum_zpow (hq : IsPrimitiveRoot q n) (m : ℤ) :
    ∑ r : ZMod n, q ^ ((r.val : ℤ) * m) = if (m : ZMod n) = 0 then (n : k) else 0 := by
  have hbij :
      ∑ r : ZMod n, q ^ ((r.val : ℤ) * m) = ∑ r ∈ Finset.range n, (q ^ m) ^ r := by
    refine Finset.sum_bij (fun r _ ↦ r.val)
      (fun r _ ↦ Finset.mem_range.mpr (ZMod.val_lt r))
      (fun r₁ _ r₂ _ h ↦ ZMod.val_injective n h)
      (fun r hr ↦ ⟨(r : ZMod n), Finset.mem_univ _, by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hr)]⟩)
      (fun r _ ↦ by rw [mul_comm, zpow_mul, zpow_natCast])
  rw [hbij]
  by_cases hm : (m : ZMod n) = 0
  · rw [ite_eq_left hm]
    have hdvd : (n : ℤ) ∣ m := (ZMod.intCast_zmod_eq_zero_iff_dvd m n).mp hm
    simp [(hq.zpow_eq_one_iff_dvd m).mpr hdvd]
  · rw [ite_eq_right hm]
    have hndvd : ¬ (n : ℤ) ∣ m := fun hd ↦ hm ((ZMod.intCast_zmod_eq_zero_iff_dvd m n).mpr hd)
    have hqm : q ^ m ≠ 1 := fun h ↦ hndvd ((hq.zpow_eq_one_iff_dvd m).mp h)
    apply mul_right_cancel₀ (sub_ne_zero.mpr hqm)
    rw [zero_mul, geom_sum_mul, ← zpow_natCast (q ^ m), ← zpow_mul, mul_comm m n, zpow_mul,
      hq.zpow_eq_one, one_zpow, sub_self]

private lemma fourier_sum_zpow_sub (hq : IsPrimitiveRoot q n) (i s : ZMod n) :
    ∑ r : ZMod n, q ^ ((r.val : ℤ) * ((s.val : ℤ) - i.val)) = if s = i then (n : k) else 0 := by
  rw [fourier_sum_zpow hq]
  have heq : (((s.val : ℤ) - i.val : ℤ) : ZMod n) = 0 ↔ s = i := by
    rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val, sub_eq_zero]
  simp only [heq]

/-- Explicit `k`-linear inverse of `dualBialgHom` over a field `k`, sending `(g^i x^j)^*` to
$n^{-1} ([j]_q!)^{-1} q^{i.\mathrm{val} \cdot j.\mathrm{val} + j.\mathrm{val}(j.\mathrm{val}-1)/2}
\sum_{r \in \mathbb{Z}/n\mathbb{Z}} q^{r.\mathrm{val}(i.\mathrm{val} + j.\mathrm{val})} g^r x^j$. -/
@[expose] noncomputable def dualInvLinearMap :
    TauCeti.ConvolutionDual k (TaftHopf k n q hq) →ₗ[k] TaftHopf k n q hq where
  toFun φ :=
    ∑ p : ZMod n × Fin n,
      φ.ofConv (basisElem p.1 p.2) •
        (((n : k)⁻¹ * (QAnalogue.qFactorial q p.2.val)⁻¹ *
          q ^ (p.1.val * p.2.val + p.2.val * (p.2.val - 1) / 2)) •
          ∑ r : ZMod n, q ^ (r.val * (p.1.val + p.2.val)) • basisElem (hq := hq) r p.2)
  map_add' φ ψ := by
    simp only [WithConv.ofConv_add, LinearMap.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c φ := by
    simp only [WithConv.ofConv_smul, LinearMap.smul_apply, smul_eq_mul, mul_smul,
      RingHom.id_apply, Finset.smul_sum]

/-- Definitional formula for `PaperLib.HopfAlgebra.TaftHopf.dualInvLinearMap`. -/
theorem dualInvLinearMap_def (φ : TauCeti.ConvolutionDual k (TaftHopf k n q hq)) :
    dualInvLinearMap (hq := hq) φ =
      ∑ p : ZMod n × Fin n,
        φ.ofConv (basisElem p.1 p.2) •
          (((n : k)⁻¹ * (QAnalogue.qFactorial q p.2.val)⁻¹ *
            q ^ (p.1.val * p.2.val + p.2.val * (p.2.val - 1) / 2)) •
            ∑ r : ZMod n, q ^ (r.val * (p.1.val + p.2.val)) • basisElem (hq := hq) r p.2) :=
  rfl

/-- Evaluation of `dualInvLinearMap` on a dual basis element `dualBasis i j`. -/
@[simp, grind =]
theorem dualInvLinearMap_dualBasis (i : ZMod n) (j : Fin n) :
    dualInvLinearMap (hq := hq) (dualBasis i j) =
      ((n : k)⁻¹ * (QAnalogue.qFactorial q j.val)⁻¹ *
        q ^ (i.val * j.val + j.val * (j.val - 1) / 2)) •
        ∑ r : ZMod n, q ^ (r.val * (i.val + j.val)) • basisElem (hq := hq) r j := by
  rw [dualInvLinearMap_def, Finset.sum_eq_single (i, j)]
  · simp
  · intro p _ hne
    have h0 : (dualBasis (hq := hq) i j : TauCeti.ConvolutionDual k (TaftHopf k n q hq)).ofConv
        (basisElem p.1 p.2) = 0 := by
      rw [dualBasis_ofConv_basisElem]
      have : ¬ (p.1 = i ∧ p.2 = j) := fun ⟨h1, h2⟩ ↦ hne (Prod.ext h1 h2)
      simp [this]
    rw [h0, zero_smul]
  · simp

private lemma zpow_taft_dual_exp_left (hq : IsPrimitiveRoot q n) (i r s j : ℕ) :
    q ^ (-((i * (r + j) + j * r + j * (j - 1) / 2 : ℕ) : ℤ)) *
        q ^ (r * j + j * (j - 1) / 2) * q ^ (s * (r + j)) =
      q ^ (((s : ℤ) - i) * j) * q ^ ((r : ℤ) * ((s : ℤ) - i)) := by
  have hq0 : q ≠ 0 := hq.ne_zero (NeZero.ne n)
  rw [← zpow_natCast q (r * j + j * (j - 1) / 2), ← zpow_natCast q (s * (r + j)),
    ← zpow_add₀ hq0, ← zpow_add₀ hq0, ← zpow_add₀ hq0]
  congr 1; push_cast; ring

private lemma zpow_taft_dual_exp_right (hq : IsPrimitiveRoot q n) (i r s j : ℕ) :
    q ^ (i * j + j * (j - 1) / 2) * q ^ (s * (i + j)) *
        q ^ (-((s * (r + j) + j * r + j * (j - 1) / 2 : ℕ) : ℤ)) =
      q ^ (((i : ℤ) - r) * j) * q ^ ((s : ℤ) * ((i : ℤ) - r)) := by
  have hq0 : q ≠ 0 := hq.ne_zero (NeZero.ne n)
  rw [← zpow_natCast q (i * j + j * (j - 1) / 2), ← zpow_natCast q (s * (i + j)),
    ← zpow_add₀ hq0, ← zpow_add₀ hq0, ← zpow_add₀ hq0]
  congr 1; push_cast; ring

private lemma sum_fourier_basis_cancel {M : Type*} [AddCommGroup M] [Module k M]
    (hq : IsPrimitiveRoot q n) (i : ZMod n) (j : ℕ) (f : ZMod n → M) :
    ∑ a : ZMod n, (∑ b : ZMod n,
      (n : k)⁻¹ * q ^ (((a.val : ℤ) - i.val) * j) *
        q ^ ((b.val : ℤ) * ((a.val : ℤ) - i.val))) • f a = f i := by
  have hn0 : (n : k) ≠ 0 := (hq.neZero' (n := n)).ne
  rw [Finset.sum_eq_single i]
  · simp [hn0]
  · intro a _ hai
    rw [← Finset.mul_sum, fourier_sum_zpow_sub hq, ite_eq_right hai, mul_zero, zero_smul]
  · simp

private lemma sum_fourier_basis_cancel_symm {M : Type*} [AddCommGroup M] [Module k M]
    (hq : IsPrimitiveRoot q n) (i : ZMod n) (j : ℕ) (f : ZMod n → M) :
    ∑ a : ZMod n, (∑ b : ZMod n,
      (n : k)⁻¹ * q ^ (((i.val : ℤ) - a.val) * j) *
        q ^ ((b.val : ℤ) * ((i.val : ℤ) - a.val))) • f a = f i := by
  have hn0 : (n : k) ≠ 0 := (hq.neZero' (n := n)).ne
  rw [Finset.sum_eq_single i]
  · simp [hn0]
  · intro a _ hai
    rw [← Finset.mul_sum, fourier_sum_zpow_sub hq, ite_eq_right hai.symm, mul_zero, zero_smul]
  · simp

private lemma dualInvLinearMap_dualBialgHom_basisElem (i : ZMod n) (j : Fin n) :
    dualInvLinearMap (hq := hq) (dualBialgHom (hq := hq) (basisElem i j)) = basisElem i j := by
  have hfac0 : QAnalogue.qFactorial q j.val ≠ 0 :=
    qFactorial_ne_zero_of_isPrimitiveRoot hq j.isLt
  rw [dualBialgHom_basisElem, map_sum]
  simp_rw [map_smul, dualInvLinearMap_dualBasis, q_pred_pow_eq_zpow hq, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  have hterm : ∀ s r : ZMod n,
      QAnalogue.qFactorial q j.val *
        q ^ (-((i.val * (r.val + j.val) + j.val * r.val +
          j.val * (j.val - 1) / 2 : ℕ) : ℤ)) *
        ((n : k)⁻¹ * (QAnalogue.qFactorial q j.val)⁻¹ *
          q ^ (r.val * j.val + j.val * (j.val - 1) / 2) *
          q ^ (s.val * (r.val + j.val))) =
        (n : k)⁻¹ * q ^ (((s.val : ℤ) - i.val) * j.val) *
          q ^ ((r.val : ℤ) * ((s.val : ℤ) - i.val)) := fun s r ↦ by
    calc
      _ = (QAnalogue.qFactorial q j.val * (QAnalogue.qFactorial q j.val)⁻¹) * (n : k)⁻¹ *
            (q ^ (-((i.val * (r.val + j.val) + j.val * r.val +
                j.val * (j.val - 1) / 2 : ℕ) : ℤ)) *
              q ^ (r.val * j.val + j.val * (j.val - 1) / 2) *
              q ^ (s.val * (r.val + j.val))) := by ring
      _ = _ := by rw [mul_inv_cancel₀ hfac0, one_mul, zpow_taft_dual_exp_left hq]; ring
  simp_rw [hterm, ← Finset.sum_smul]
  exact sum_fourier_basis_cancel hq i j.val (fun s ↦ basisElem (hq := hq) s j)

private lemma dualBialgHom_dualInvLinearMap_dualBasis (i : ZMod n) (j : Fin n) :
    dualBialgHom (hq := hq) (dualInvLinearMap (hq := hq) (dualBasis i j)) = dualBasis i j := by
  have hfac0 : QAnalogue.qFactorial q j.val ≠ 0 :=
    qFactorial_ne_zero_of_isPrimitiveRoot hq j.isLt
  rw [dualInvLinearMap_dualBasis, map_smul, map_sum]
  simp_rw [map_smul, dualBialgHom_basisElem, q_pred_pow_eq_zpow hq, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  have hterm : ∀ r s : ZMod n,
      (n : k)⁻¹ * (QAnalogue.qFactorial q j.val)⁻¹ *
        q ^ (i.val * j.val + j.val * (j.val - 1) / 2) *
        (q ^ (s.val * (i.val + j.val)) *
          (QAnalogue.qFactorial q j.val *
            q ^ (-((s.val * (r.val + j.val) + j.val * r.val +
              j.val * (j.val - 1) / 2 : ℕ) : ℤ)))) =
        (n : k)⁻¹ * q ^ (((i.val : ℤ) - r.val) * j.val) *
          q ^ ((s.val : ℤ) * ((i.val : ℤ) - r.val)) := fun r s ↦ by
    calc
      _ = ((QAnalogue.qFactorial q j.val)⁻¹ * QAnalogue.qFactorial q j.val) * (n : k)⁻¹ *
            (q ^ (i.val * j.val + j.val * (j.val - 1) / 2) *
              q ^ (s.val * (i.val + j.val)) *
              q ^ (-((s.val * (r.val + j.val) + j.val * r.val +
                j.val * (j.val - 1) / 2 : ℕ) : ℤ))) := by ring
      _ = _ := by rw [inv_mul_cancel₀ hfac0, one_mul, zpow_taft_dual_exp_right hq]; ring
  simp_rw [hterm, ← Finset.sum_smul]
  exact sum_fourier_basis_cancel_symm hq i j.val (fun r ↦ dualBasis (hq := hq) r j)

private lemma dualInvLinearMap_left_inv (u : TaftHopf k n q hq) :
    dualInvLinearMap (hq := hq) (dualBialgHom (hq := hq) u) = u := by
  rw [← sum_coeff_smul_basisElem u]
  simp only [map_sum, map_smul, dualInvLinearMap_dualBialgHom_basisElem]

private lemma dualInvLinearMap_right_inv
    (φ : TauCeti.ConvolutionDual k (TaftHopf k n q hq)) :
    dualBialgHom (hq := hq) (dualInvLinearMap (hq := hq) φ) = φ := by
  rw [← dualBasis_decomp φ]
  simp only [map_sum, map_smul, dualBialgHom_dualInvLinearMap_dualBasis]

/-- Canonical self-duality `k`-bialgebra (and Hopf algebra) equivalence
`TaftHopf k n q hq ≃ₐc[k] TauCeti.ConvolutionDual k (TaftHopf k n q hq)` over any field `k`
containing a primitive $n$-th root of unity $q$. -/
@[expose] noncomputable def dualBialgEquiv :
    TaftHopf k n q hq ≃ₐc[k] TauCeti.ConvolutionDual k (TaftHopf k n q hq) :=
  let eAlg : TaftHopf k n q hq ≃ₐ[k] TauCeti.ConvolutionDual k (TaftHopf k n q hq) :=
    { toFun := dualBialgHom (hq := hq)
      invFun := dualInvLinearMap (hq := hq)
      left_inv := fun u ↦ by exact dualInvLinearMap_left_inv u
      right_inv := fun φ ↦ by exact dualInvLinearMap_right_inv φ
      map_mul' := map_mul (dualBialgHom (hq := hq))
      map_add' := map_add (dualBialgHom (hq := hq))
      commutes' := (dualBialgHom (hq := hq)).toAlgHom.commutes }
  BialgEquiv.ofAlgEquiv eAlg
    (BialgHom.counitAlgHom_comp (dualBialgHom (hq := hq)))
    (BialgHom.map_comp_comulAlgHom (dualBialgHom (hq := hq)))

/-- Definitional forward evaluation of `PaperLib.HopfAlgebra.TaftHopf.dualBialgEquiv`. -/
theorem dualBialgEquiv_def (u : TaftHopf k n q hq) :
    dualBialgEquiv (hq := hq) u = dualBialgHom (hq := hq) u := rfl

/-- Definitional inverse evaluation of `(PaperLib.HopfAlgebra.TaftHopf.dualBialgEquiv).symm`. -/
theorem dualBialgEquiv_symm_def (φ : TauCeti.ConvolutionDual k (TaftHopf k n q hq)) :
    (dualBialgEquiv (hq := hq)).symm φ = dualInvLinearMap (hq := hq) φ := rfl

/-- Explicit closed formula for `dualBialgEquiv` on every canonical PBW basis element
`basisElem i j`. -/
@[simp, grind =]
theorem dualBialgEquiv_basisElem (i : ZMod n) (j : Fin n) :
    dualBialgEquiv (hq := hq) (basisElem i j) =
      ∑ r : ZMod n,
        (QAnalogue.qFactorial q j.val *
          q ^ (-((i.val : ℤ) * (r.val + j.val) + (j.val : ℤ) * r.val +
            (j.val * (j.val - 1) / 2 : ℕ)))) •
          dualBasis (hq := hq) r j := by
  rw [dualBialgEquiv_def, dualBialgHom_basisElem]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [q_pred_pow_eq_zpow hq]
  push_cast
  rfl

/-- Explicit evaluation of `dualBialgEquiv` on the group-like generator `g`. -/
@[simp, grind =]
theorem dualBialgEquiv_g :
    dualBialgEquiv (hq := hq) (g : TaftHopf k n q hq) =
      ∑ r : ZMod n, q ^ (-(r.val : ℤ)) • dualBasis (hq := hq) r ⟨0, NeZero.pos n⟩ := by
  rw [dualBialgEquiv_def, dualBialgHom_g, dualG_def]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [q_pred_pow_eq_zpow hq]

/-- Explicit evaluation of `dualBialgEquiv` on powers `g ^ m`. -/
@[grind =]
theorem dualBialgEquiv_g_pow (m : ℕ) :
    dualBialgEquiv (hq := hq) ((g : TaftHopf k n q hq) ^ m) =
      ∑ r : ZMod n, q ^ (-((m : ℤ) * r.val)) • dualBasis (hq := hq) r ⟨0, NeZero.pos n⟩ := by
  have hq0 : q ≠ 0 := hq.ne_zero (NeZero.ne n)
  rw [g_pow, dualBialgEquiv_basisElem]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [QAnalogue.qFactorial_zero, one_mul, Nat.cast_zero, add_zero, zero_mul,
    Nat.zero_sub, mul_zero, Nat.zero_div]
  have hdvd : (n : ℤ) ∣ -(((m : ZMod n).val : ℤ) * r.val) - -((m : ℤ) * r.val) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; simp
  obtain ⟨c, hc⟩ := hdvd
  rw [show -(((m : ZMod n).val : ℤ) * r.val) = -((m : ℤ) * r.val) + (n : ℤ) * c by linarith,
    zpow_add₀ hq0, zpow_mul, hq.zpow_eq_one, one_zpow, mul_one]

/-- Explicit evaluation of `dualBialgEquiv` on the skew-primitive generator `x` when `1 < n`. -/
@[grind =]
theorem dualBialgEquiv_x (hn : 1 < n) :
    dualBialgEquiv (hq := hq) (x : TaftHopf k n q hq) =
      ∑ r : ZMod n, q ^ (-(r.val : ℤ)) • dualBasis (hq := hq) r ⟨1, hn⟩ := by
  rw [x_eq_basisElem hn, dualBialgEquiv_basisElem]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp

/-- Explicit formula for `(dualBialgEquiv).symm` on every dual basis element `dualBasis i j`. -/
@[simp, grind =]
theorem dualBialgEquiv_symm_dualBasis (i : ZMod n) (j : Fin n) :
    (dualBialgEquiv (hq := hq)).symm (dualBasis i j) =
      ((n : k)⁻¹ * (QAnalogue.qFactorial q j.val)⁻¹ *
        q ^ (i.val * j.val + j.val * (j.val - 1) / 2)) •
        ∑ r : ZMod n, q ^ (r.val * (i.val + j.val)) • basisElem (hq := hq) r j :=
  dualInvLinearMap_dualBasis i j

/-- `dualBialgEquiv` intertwines the Hopf algebra antipodes on `TaftHopf k n q hq` and
`TauCeti.ConvolutionDual k (TaftHopf k n q hq)`. -/
@[grind =]
theorem dualBialgEquiv_antipode (u : TaftHopf k n q hq) :
    dualBialgEquiv (hq := hq) (HopfAlgebra.antipode k u) =
      HopfAlgebra.antipode k (dualBialgEquiv (hq := hq) u) :=
  BialgEquiv.map_antipode (dualBialgEquiv (hq := hq)) u

/-- `(dualBialgEquiv).symm` intertwines the Hopf algebra antipodes. -/
@[grind =]
theorem dualBialgEquiv_symm_antipode (φ : TauCeti.ConvolutionDual k (TaftHopf k n q hq)) :
    (dualBialgEquiv (hq := hq)).symm (HopfAlgebra.antipode k φ) =
      HopfAlgebra.antipode k ((dualBialgEquiv (hq := hq)).symm φ) :=
  BialgEquiv.map_antipode (dualBialgEquiv (hq := hq)).symm φ

end SelfDuality

/-! ### 3. Group-projection compatibility -/

section GroupProjectionCompatibility

variable {k : Type u} [Field k] {n : ℕ} [NeZero n] {q : k} {hq : IsPrimitiveRoot q n}

/-- For every `r : ZMod n` and `u : TaftHopf k n q hq`, evaluating `(dualBasis r 0).ofConv` on `u`
recovers the `(Multiplicative.ofAdd r)`-coordinate of `groupProjBialgHom u`. -/
@[grind =]
theorem dualBasis_zero_ofConv_eq_groupProjBialgHom (r : ZMod n) (u : TaftHopf k n q hq) :
    (dualBasis (hq := hq) r ⟨0, NeZero.pos n⟩).ofConv u =
      (groupProjBialgHom (hq := hq) u).coeff (Multiplicative.ofAdd r) := by
  rw [← sum_coeff_smul_basisElem u]
  simp only [map_sum, map_smul, MonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum, Finset.sum_apply,
    MonoidAlgebra.coeff_smul_apply, smul_eq_mul, dualBasis_ofConv_basisElem,
    groupProjBialgHom_basisElem]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases hj : p.2.val = 0
  · have hp0 : p.2 = ⟨0, NeZero.pos n⟩ := Fin.ext hj
    rw [hp0, ite_eq_left rfl, MonoidAlgebra.coeff_single]
    by_cases hpr : p.1 = r
    · simp [hpr]
    · have hne : Multiplicative.ofAdd p.1 ≠ Multiplicative.ofAdd r := fun h ↦
        hpr (Multiplicative.ofAdd.injective h)
      simp [hpr, hne]
  · rw [ite_eq_right (fun h ↦ hj (congrArg Fin.val h.2)), ite_eq_right hj, mul_zero,
      MonoidAlgebra.coeff_zero, Finsupp.zero_apply, mul_zero]

/-- Linear-functional form of `dualBialgEquiv` on the cyclic-group basis element
`basisElem i ⟨0, NeZero.pos n⟩`. -/
theorem dualBialgEquiv_basisElem_zero_ofConv (i : ZMod n) :
    (dualBialgEquiv (hq := hq) (basisElem i ⟨0, NeZero.pos n⟩)).ofConv =
      ∑ r : ZMod n,
        q ^ (-(i.val : ℤ) * r.val) • (dualBasis (hq := hq) r ⟨0, NeZero.pos n⟩).ofConv := by
  rw [dualBialgEquiv_basisElem, WithConv.ofConv_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp [neg_mul]

/-- Evaluating `(dualBialgEquiv (basisElem i 0)).ofConv` on `u` equals the Fourier-weighted sum of
the coordinates of `groupProjBialgHom u`. -/
theorem dualBialgEquiv_basisElem_zero_ofConv_apply (i : ZMod n) (u : TaftHopf k n q hq) :
    (dualBialgEquiv (hq := hq) (basisElem i ⟨0, NeZero.pos n⟩)).ofConv u =
      ∑ r : ZMod n,
        q ^ (-(i.val : ℤ) * r.val) *
          (groupProjBialgHom (hq := hq) u).coeff (Multiplicative.ofAdd r) := by
  rw [dualBialgEquiv_basisElem_zero_ofConv, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [LinearMap.smul_apply, smul_eq_mul, dualBasis_zero_ofConv_eq_groupProjBialgHom]

/-- `dualBialgEquiv` evaluated on the cyclic-group generator
`groupInclBialgHom (MonoidAlgebra.single (Multiplicative.ofAdd i) c)`. -/
theorem dualBialgEquiv_groupInclBialgHom_single (i : ZMod n) (c : k) :
    dualBialgEquiv (hq := hq)
        (groupInclBialgHom (hq := hq) (MonoidAlgebra.single (Multiplicative.ofAdd i) c)) =
      c • ∑ r : ZMod n, q ^ (-(i.val : ℤ) * r.val) •
        dualBasis (hq := hq) r ⟨0, NeZero.pos n⟩ := by
  rw [groupInclBialgHom_single, map_smul, dualBialgEquiv_basisElem]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp [neg_mul]

/-- Compatibility of `dualBialgEquiv` with `groupInclBialgHom` and `groupProjBialgHom` for any
element `v` of the cyclic group algebra `MonoidAlgebra k (Multiplicative (ZMod n))`. -/
theorem dualBialgEquiv_groupInclBialgHom_ofConv_apply
    (v : MonoidAlgebra k (Multiplicative (ZMod n))) (u : TaftHopf k n q hq) :
    (dualBialgEquiv (hq := hq) (groupInclBialgHom (hq := hq) v)).ofConv u =
      ∑ i : ZMod n, v.coeff (Multiplicative.ofAdd i) *
        ∑ r : ZMod n, q ^ (-(i.val : ℤ) * r.val) *
          (groupProjBialgHom (hq := hq) u).coeff (Multiplicative.ofAdd r) := by
  have hv : v = ∑ i : ZMod n,
      v.coeff (Multiplicative.ofAdd i) • MonoidAlgebra.single (Multiplicative.ofAdd i) (1 : k) := by
    ext m
    rw [MonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum, Finset.sum_apply,
      Finset.sum_eq_single (Multiplicative.toAdd m)]
    · simp
    · intro i _ him
      have hne : Multiplicative.ofAdd i ≠ m := fun h ↦ him (by rw [← h]; rfl)
      simp [MonoidAlgebra.coeff_single, hne]
    · simp
  conv_lhs => rw [hv]
  simp only [map_sum, map_smul, groupInclBialgHom_single, one_smul]
  rw [WithConv.ofConv_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [WithConv.ofConv_smul, LinearMap.smul_apply, smul_eq_mul,
    dualBialgEquiv_basisElem_zero_ofConv_apply]

/-- Linear-functional form of `dualBialgEquiv` on the skew-primitive generator `x` when `1 < n`. -/
theorem dualBialgEquiv_x_ofConv (hn : 1 < n) :
    (dualBialgEquiv (hq := hq) (x : TaftHopf k n q hq)).ofConv =
      ∑ r : ZMod n, q ^ (-(r.val : ℤ)) • (dualBasis (hq := hq) r ⟨1, hn⟩).ofConv := by
  rw [dualBialgEquiv_x hn, WithConv.ofConv_sum]
  rfl

end GroupProjectionCompatibility

/-! ### 4. Concrete `[Nontrivial]` witnesses on `ℚ` and integrality sharpness over `ℤ` -/

section Witnesses

/-- Concrete witness on `ℚ`: `dualBialgEquiv` sends the group-like generator `g` of $T_2(-1)$
to `(1)^* - g^*`. -/
theorem dualBialgEquiv_rat_two_g
    (hq : IsPrimitiveRoot (-1 : ℚ) 2 := IsPrimitiveRoot.neg_one 0 (by decide)) :
    dualBialgEquiv (hq := hq) (g : TaftHopf ℚ 2 (-1) hq) =
      dualBasis (hq := hq) 0 ⟨0, by decide⟩ - dualBasis (hq := hq) 1 ⟨0, by decide⟩ := by
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [dualBialgEquiv_g, huniv, Finset.sum_pair (by decide)]
  norm_num [ZMod.val_zero, ZMod.val_one]
  rw [sub_eq_add_neg]

/-- Concrete witness on `ℚ`: `dualBialgEquiv` sends the skew-primitive generator `x` of $T_2(-1)$
to `x^* - (gx)^*`. -/
theorem dualBialgEquiv_rat_two_x
    (hq : IsPrimitiveRoot (-1 : ℚ) 2 := IsPrimitiveRoot.neg_one 0 (by decide)) :
    dualBialgEquiv (hq := hq) (x : TaftHopf ℚ 2 (-1) hq) =
      dualBasis (hq := hq) 0 ⟨1, by decide⟩ - dualBasis (hq := hq) 1 ⟨1, by decide⟩ := by
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [dualBialgEquiv_x (by decide), huniv, Finset.sum_pair (by decide)]
  norm_num [ZMod.val_zero, ZMod.val_one]
  rw [sub_eq_add_neg]

/-- Concrete inverse witness on `ℚ`: `(dualBialgEquiv).symm` sends `1^*` in $T_2(-1)^*$ to
$\frac{1}{2}(1 + g)$. -/
theorem dualBialgEquiv_rat_two_symm_dualBasis_zero
    (hq : IsPrimitiveRoot (-1 : ℚ) 2 := IsPrimitiveRoot.neg_one 0 (by decide)) :
    (dualBialgEquiv (hq := hq)).symm (dualBasis (hq := hq) 0 ⟨0, by decide⟩) =
      (1 / 2 : ℚ) • ((1 : TaftHopf ℚ 2 (-1) hq) + g) := by
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [dualBialgEquiv_symm_dualBasis, huniv, Finset.sum_pair (by decide)]
  norm_num [ZMod.val_zero, ZMod.val_one, one_eq_basisElem, g_def]
  rfl

/-- Concrete non-commutativity witness on `ℚ`: `dualBialgEquiv (x * g) ≠ dualBialgEquiv (g * x)`
in $T_2(-1)^*$. -/
theorem dualBialgEquiv_rat_two_x_mul_g_ne
    (hq : IsPrimitiveRoot (-1 : ℚ) 2 := IsPrimitiveRoot.neg_one 0 (by decide)) :
    dualBialgEquiv (hq := hq) ((x : TaftHopf ℚ 2 (-1) hq) * g) ≠
      dualBialgEquiv (hq := hq) (g * x) :=
  fun h ↦ x_mul_g_ne_g_mul_x_rat_two hq ((dualBialgEquiv (hq := hq)).injective h)

/-- Integrality sharpness witness over `ℤ`: `dualBialgHom` is not surjective for $T_2(-1)$ over
`ℤ`, since `dualBasis 0 0` does not lie in its range. -/
theorem not_surjective_dualBialgHom_int_two
    (hq : IsPrimitiveRoot (-1 : ℤ) 2 := IsPrimitiveRoot.neg_one 0 (by decide)) :
    ¬ Function.Surjective (dualBialgHom (hq := hq)) := by
  intro hsurj
  obtain ⟨u, hu⟩ := hsurj (dualBasis (hq := hq) 0 ⟨0, by decide⟩)
  have h1 := congrArg (fun φ : TauCeti.ConvolutionDual ℤ (TaftHopf ℤ 2 (-1) hq) ↦
    φ.ofConv (basisElem 0 ⟨0, by decide⟩)) hu
  have hg := congrArg (fun φ : TauCeti.ConvolutionDual ℤ (TaftHopf ℤ 2 (-1) hq) ↦
    φ.ofConv (basisElem 1 ⟨0, by decide⟩)) hu
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  have heval : ∀ r : ZMod 2,
      (dualBialgHom (hq := hq) u).ofConv (basisElem r ⟨0, by decide⟩) =
        u.coeff (0, ⟨0, by decide⟩) + (-1 : ℤ) ^ r.val * u.coeff (1, ⟨0, by decide⟩) := fun r ↦ by
    conv_lhs => rw [← sum_coeff_smul_basisElem u]
    rw [map_sum, WithConv.ofConv_sum, LinearMap.sum_apply]
    have hterm : ∀ p : ZMod 2 × Fin 2,
        (dualBialgHom (hq := hq) (u.coeff p • basisElem p.1 p.2)).ofConv
            (basisElem r ⟨0, by decide⟩) =
          if p.2 = ⟨0, by decide⟩ then
            u.coeff p * (-1 : ℤ) ^ (p.1.val * r.val)
          else 0 := fun p ↦ by
      rw [map_smul, WithConv.ofConv_smul, LinearMap.smul_apply, smul_eq_mul,
        dualBialgHom_basisElem, sum_smul_dualBasis_ofConv_basisElem]
      by_cases hp2 : p.2 = ⟨0, by decide⟩
      · rw [ite_eq_left hp2, ite_eq_left hp2.symm, hp2]; simp
      · rw [ite_eq_right hp2, ite_eq_right (Ne.symm hp2), mul_zero]
    simp_rw [hterm, Fintype.sum_prod_type]
    have hsum2 : ∀ i : ZMod 2,
        (∑ j : Fin 2,
          if j = ⟨0, by decide⟩ then u.coeff (i, j) * (-1 : ℤ) ^ (i.val * r.val) else 0) =
          u.coeff (i, ⟨0, by decide⟩) * (-1 : ℤ) ^ (i.val * r.val) := fun i ↦ by
      rw [Fin.sum_univ_two]; simp
    simp_rw [hsum2]
    rw [huniv, Finset.sum_pair h01]
    simp [ZMod.val_zero, ZMod.val_one, mul_comm]
  rw [heval 0, dualBasis_ofConv_basisElem] at h1
  rw [heval 1, dualBasis_ofConv_basisElem] at hg
  simp only [ZMod.val_zero, pow_zero, one_mul, ↓reduceIte, and_self] at h1
  simp only [ZMod.val_one, pow_one, one_ne_zero, false_and, ↓reduceIte] at hg
  omega

end Witnesses

end HopfAlgebra.TaftHopf

end PaperLib
