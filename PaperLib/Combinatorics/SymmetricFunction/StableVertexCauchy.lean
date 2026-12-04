/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SymmetricFunction.SixVertexCauchy
public import PaperLib.Combinatorics.SymmetricFunction.SixVertexStable
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Bornology.Basic

/-!
# Cauchy Summation Identity for Stable Six-Vertex Symmetric Functions

This module proves the Cauchy summation identity for the stable stochastic six-vertex rational
symmetric functions `Combinatorics.sixVertexH` over `ℂ`:

`∑_{S ∈ s(1)} (-1)^{|S|} q^{MN - |S|^2} c_S(q) H_S(x_1, …, x_N; z) H_S(y_1, …, y_M; q⁻¹ z⁻¹) =
  ∏_{i=1}^N ∏_{j=1}^M (1 - q x_i y_j) / (1 - x_i y_j)`.

All declarations depend only on standard Lean axioms.

## Main declarations

* `Combinatorics.sixVertex_stable_cauchy_hasSum`: unconditional `HasSum` form of the stable
  six-vertex Cauchy identity.
* `Combinatorics.sixVertex_stable_cauchy`: `tsum` form of the stable six-vertex Cauchy identity.
* `Combinatorics.sixVertex_stable_cauchy_witness`: concrete non-degenerate `N = 1, M = 1` witness.
-/

public section

open scoped BigOperators Topology

namespace Combinatorics

open VertexModel

/-! ### 1. Prefix-tail string equivalence and cobounded limits -/

section Helpers

private def tailIter {n : ℕ} : ℕ → BoundedString n → BoundedString n
  | 0, S => S
  | K + 1, S => BoundedString.tail (tailIter K S)

private theorem tailIter_apply {n : ℕ} (K : ℕ) (S : BoundedString n) (i : ℕ) :
    tailIter K S i = S (K + i) := by
  induction K generalizing i with
  | zero => simp [tailIter]
  | succ K ih =>
    rw [tailIter, BoundedString.tail_apply, ih (i + 1)]
    congr 1; omega

private def prependEquiv (n K : ℕ) :
    (Fin K → Fin (n + 1)) × BoundedString n ≃ BoundedString n where
  toFun p := BoundedString.prepend p.1 p.2
  invFun S := (fun i ↦ ⟨S i.1, Nat.lt_succ_of_le (S.apply_le i.1)⟩, tailIter K S)
  left_inv p := by
    ext i
    · simp
    · rw [tailIter_apply, BoundedString.prepend_apply,
        dite_eq_right_iff.mpr (fun h ↦ by omega), Nat.add_sub_cancel_left]
  right_inv S := by
    ext i
    rw [BoundedString.prepend_apply]
    split_ifs with h
    · rfl
    · rw [tailIter_apply]
      congr 1; omega

private def fin2RevEquiv (M : ℕ) : (Fin M → Fin 2) ≃ (Fin M → Fin 2) where
  toFun c r := 1 - c r.rev
  invFun c r := 1 - c r.rev
  left_inv c := funext fun r ↦ by
    simp only [Fin.rev_rev]
    have h : ∀ x : Fin 2, 1 - (1 - x) = x := by decide
    exact h (c r)
  right_inv c := funext fun r ↦ by
    simp only [Fin.rev_rev]
    have h : ∀ x : Fin 2, 1 - (1 - x) = x := by decide
    exact h (c r)

private theorem tendsto_finset_sum_complex {ι α : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℂ} {a : ι → ℂ} (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (𝓝 (a i))) :
    Filter.Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private theorem tendsto_sixVertex_rowWeight_right {q x₀ : ℂ} (hq : q ≠ 0) :
    ∀ (M : ℕ) (a b : Fin 2) (j i : Fin M → Fin 2),
      Filter.Tendsto (fun u : Fin M → ℂ ↦ (sixVertexWeights q).rowWeight M a b x₀ u j i)
        (Filter.pi fun _ ↦ Bornology.cobounded ℂ)
        (𝓝 ((sixVertexInftyWeights q).rowWeight M a b 0 (fun _ ↦ 0) j i))
  | 0, _, _, _, _ => by simp only [VertexWeights.rowWeight_zero]; exact tendsto_const_nhds
  | M + 1, a, b, j, i => by
    simp_rw [VertexWeights.rowWeight_succ]
    refine tendsto_finset_sum_complex Finset.univ fun c _ ↦ Filter.Tendsto.mul ?_ ?_
    · simpa only [Function.comp_def, sixVertexInftyWeights_def] using
        (tendsto_sixVertexWeights_cobounded_right (q := q) (x := x₀) hq (j 0) a (i 0) c).comp
          (Filter.tendsto_eval_pi (fun _ : Fin (M + 1) ↦ Bornology.cobounded ℂ) 0)
    · have hs : Filter.Tendsto (fun u : Fin (M + 1) → ℂ ↦ u ∘ Fin.succ)
          (Filter.pi fun _ ↦ Bornology.cobounded ℂ) (Filter.pi fun _ ↦ Bornology.cobounded ℂ) :=
        Filter.tendsto_pi.mpr fun k ↦
          Filter.tendsto_eval_pi (fun _ : Fin (M + 1) ↦ Bornology.cobounded ℂ) k.succ
      exact (tendsto_sixVertex_rowWeight_right hq M c b (j ∘ Fin.succ)
        (i ∘ Fin.succ)).comp hs

private theorem tendsto_sixVertex_multiRowFinOpVec_right {q : ℂ} (hq : q ≠ 0) (M : ℕ) :
    ∀ {N : ℕ} (a b : Fin N → Fin 2) (x : Fin N → ℂ) (bot top : Fin M → Fin 2),
      Filter.Tendsto (fun u : Fin M → ℂ ↦ multiRowFinOpVec (sixVertexWeights q) M a b x u bot top)
        (Filter.pi fun _ ↦ Bornology.cobounded ℂ)
        (𝓝 (multiRowFinOpVec (sixVertexInftyWeights q) M a b (fun _ ↦ 0) (fun _ ↦ 0) bot top))
  | 0, _, _, _, _, _ => by simp only [multiRowFinOpVec_zero]; exact tendsto_const_nhds
  | _ + 1, a, b, x, bot, top => by
    simp_rw [multiRowFinOpVec_succ, Matrix.mul_apply, VertexWeights.rowOp_apply]
    refine tendsto_finset_sum_complex Finset.univ fun v _ ↦ Filter.Tendsto.mul
      (tendsto_sixVertex_rowWeight_right hq M (a 0) (b 0) bot v)
      (tendsto_sixVertex_multiRowFinOpVec_right hq M
        (a ∘ Fin.succ) (b ∘ Fin.succ) (x ∘ Fin.succ) v top)

private theorem tendsto_sixVertexDotWeights_cobounded_right {q x : ℂ} (hq : q ≠ 0)
    (i j k l : Fin 2) :
    Filter.Tendsto (fun y : ℂ ↦ (sixVertexDotWeights q).weight x y i j k l)
      (Bornology.cobounded ℂ)
      (𝓝 (((sixVertexInftyWeights q).scale fun _ _ ↦ q).weight 0 0 i j k l)) := by
  have hinv : Filter.Tendsto (fun y : ℂ ↦ y⁻¹) (Bornology.cobounded ℂ) (𝓝 0) :=
    Filter.tendsto_inv₀_cobounded
  have hne0 : ∀ᶠ y : ℂ in Bornology.cobounded ℂ, y ≠ 0 :=
    ((Filter.tendsto_inv₀_cobounded' (α := ℂ)).eventually self_mem_nhdsWithin).mono
      fun y hy ↦ inv_inv y ▸ inv_ne_zero hy
  have hne1 : ∀ᶠ y : ℂ in Bornology.cobounded ℂ, x - y ≠ 0 :=
    Filter.Eventually.mono (Bornology.isBounded_singleton (x := x))
      fun y hy h ↦ hy (sub_eq_zero.mp h).symm
  have hne2 : ∀ᶠ y : ℂ in Bornology.cobounded ℂ, x - q * y ≠ 0 :=
    Filter.Eventually.mono (Bornology.isBounded_singleton (x := q⁻¹ * x))
      fun y hy h ↦ hy (by rw [← inv_mul_cancel_left₀ hq y, (sub_eq_zero.mp h).symm]; rfl)
  have hfac : Filter.Tendsto (fun y : ℂ ↦ (x - q * y) / (x - y))
      (Bornology.cobounded ℂ) (𝓝 q) := by
    have hnum : Filter.Tendsto (fun y : ℂ ↦ x * y⁻¹ - q) (Bornology.cobounded ℂ) (𝓝 (-q)) := by
      simpa using ((tendsto_const_nhds (x := x)).mul hinv).sub (tendsto_const_nhds (x := q))
    have hden : Filter.Tendsto (fun y : ℂ ↦ x * y⁻¹ - 1) (Bornology.cobounded ℂ) (𝓝 (-1)) := by
      simpa using ((tendsto_const_nhds (x := x)).mul hinv).sub (tendsto_const_nhds (x := 1))
    have hdiv := hnum.div hden (by norm_num : (-1 : ℂ) ≠ 0)
    rw [neg_div_neg_eq, div_one] at hdiv
    refine hdiv.congr' (hne0.mono fun y hy ↦ ?_)
    dsimp only [Pi.div_apply]; field_simp
  have hw := tendsto_sixVertexWeights_cobounded_right (q := q) (x := x) hq i j k l
  have hw_eq : (sixVertexInftyWeights q).weight x 0 i j k l =
      (sixVertexInftyWeights q).weight 0 0 i j k l := by
    simp only [sixVertexInftyWeights_def]
  have hw' : Filter.Tendsto (fun y : ℂ ↦ (sixVertexWeights q).weight x y i j k l)
      (Bornology.cobounded ℂ) (𝓝 ((sixVertexInftyWeights q).weight 0 0 i j k l)) :=
    hw_eq ▸ hw
  have hmul := hfac.mul hw'
  rw [VertexWeights.scale_weight]
  refine hmul.congr' ?_
  filter_upwards [hne1, hne2] with y hy1 hy2
  exact (sixVertexDotWeights_weight_eq_mul hy1 hy2 i j k l).symm

private theorem tendsto_sixVertexDot_rowWeight_right {q x₀ : ℂ} (hq : q ≠ 0) :
    ∀ (M : ℕ) (a b : Fin 2) (j i : Fin M → Fin 2),
      Filter.Tendsto (fun u : Fin M → ℂ ↦ (sixVertexDotWeights q).rowWeight M a b x₀ u j i)
        (Filter.pi fun _ ↦ Bornology.cobounded ℂ)
        (𝓝 (((sixVertexInftyWeights q).scale fun _ _ ↦ q).rowWeight M a b 0 (fun _ ↦ 0) j i))
  | 0, _, _, _, _ => by simp only [VertexWeights.rowWeight_zero]; exact tendsto_const_nhds
  | M + 1, a, b, j, i => by
    simp_rw [VertexWeights.rowWeight_succ]
    refine tendsto_finset_sum_complex Finset.univ fun c _ ↦ Filter.Tendsto.mul ?_ ?_
    · exact (tendsto_sixVertexDotWeights_cobounded_right (q := q) (x := x₀) hq
          (j 0) a (i 0) c).comp
        (Filter.tendsto_eval_pi (fun _ : Fin (M + 1) ↦ Bornology.cobounded ℂ) 0)
    · have hs : Filter.Tendsto (fun u : Fin (M + 1) → ℂ ↦ u ∘ Fin.succ)
          (Filter.pi fun _ ↦ Bornology.cobounded ℂ) (Filter.pi fun _ ↦ Bornology.cobounded ℂ) :=
        Filter.tendsto_pi.mpr fun k ↦
          Filter.tendsto_eval_pi (fun _ : Fin (M + 1) ↦ Bornology.cobounded ℂ) k.succ
      exact (tendsto_sixVertexDot_rowWeight_right hq M c b (j ∘ Fin.succ)
        (i ∘ Fin.succ)).comp hs

private theorem tendsto_sixVertexDot_multiRowFinOpVec_right {q : ℂ} (hq : q ≠ 0) (L : ℕ) :
    ∀ {M : ℕ} (a b : Fin M → Fin 2) (y : Fin M → ℂ) (bot top : Fin L → Fin 2),
      Filter.Tendsto
        (fun u : Fin L → ℂ ↦ multiRowFinOpVec (sixVertexDotWeights q) L a b y u bot top)
        (Filter.pi fun _ ↦ Bornology.cobounded ℂ)
        (𝓝 (multiRowFinOpVec ((sixVertexInftyWeights q).scale fun _ _ ↦ q) L a b
          (fun _ ↦ 0) (fun _ ↦ 0) bot top))
  | 0, _, _, _, _, _ => by simp only [multiRowFinOpVec_zero]; exact tendsto_const_nhds
  | _ + 1, a, b, y, bot, top => by
    simp_rw [multiRowFinOpVec_succ, Matrix.mul_apply, VertexWeights.rowOp_apply]
    refine tendsto_finset_sum_complex Finset.univ fun v _ ↦ Filter.Tendsto.mul
      (tendsto_sixVertexDot_rowWeight_right hq L (a 0) (b 0) bot v)
      (tendsto_sixVertexDot_multiRowFinOpVec_right hq L
        (a ∘ Fin.succ) (b ∘ Fin.succ) (y ∘ Fin.succ) v top)

private noncomputable def mixedLeftBlock (q : ℂ) {N M : ℕ}
    (I : Fin N → Fin 2) (J : Fin M → Fin 2) (x : Fin N → ℂ) (y : Fin M → ℂ)
    (u : Fin N → ℂ) : ℂ :=
  ∑ v : Fin N → Fin 2,
    multiRowFinOpVec (sixVertexWeights q) N (fun _ ↦ 1) I x u (fun _ ↦ 0) v *
      multiRowFinOpVec (sixVertexDotWeights q) N (fun _ ↦ 1)
        (fun s : Fin M ↦ 1 - J s.rev) (fun s ↦ (y s.rev)⁻¹) u v (fun _ ↦ 1)

private theorem tendsto_mixedLeftBlock {q : ℂ} (hq : q ≠ 0) {N M : ℕ}
    (I : Fin N → Fin 2) (J : Fin M → Fin 2) (x : Fin N → ℂ) (y : Fin M → ℂ)
    (hW : ∑ r : Fin N, (I r : ℕ) = ∑ s : Fin M, (J s : ℕ)) :
    Filter.Tendsto (mixedLeftBlock q I J x y) (Filter.pi fun _ ↦ Bornology.cobounded ℂ)
      (𝓝 (q ^ (M * N) *
        (q ^ (boundedInv 1 I + boundedInv 1 J +
          (∑ r : Fin N, (I r : ℕ)) * (∑ s : Fin M, (J s : ℕ))))⁻¹ *
        sixVertexInftyDWPF q N)) := by
  have hlim : Filter.Tendsto (mixedLeftBlock q I J x y)
      (Filter.pi fun _ ↦ Bornology.cobounded ℂ)
      (𝓝 ((multiRowFinOpVec (sixVertexInftyWeights q) N (fun _ : Fin N ↦ 1) I
          (fun _ ↦ 0) (fun _ ↦ 0) *
        multiRowFinOpVec ((sixVertexInftyWeights q).scale fun _ _ ↦ q) N
          (fun _ : Fin M ↦ 1) (fun s : Fin M ↦ 1 - J s.rev) (fun _ ↦ 0) (fun _ ↦ 0))
        (fun _ ↦ 0) (fun _ ↦ 1))) := by
    rw [Matrix.mul_apply]
    refine tendsto_finset_sum_complex Finset.univ fun v _ ↦ Filter.Tendsto.mul
      (tendsto_sixVertex_multiRowFinOpVec_right hq N (fun _ ↦ 1) I x (fun _ ↦ 0) v)
      (tendsto_sixVertexDot_multiRowFinOpVec_right hq N (fun _ ↦ 1)
        (fun s : Fin M ↦ 1 - J s.rev) (fun s ↦ (y s.rev)⁻¹) v (fun _ ↦ 1))
  rwa [sixVertexInfty_leftBlock_dot_eval hq I J hW] at hlim

end Helpers

/-! ### 2. Column-block splitting for prepended alphabets -/

section Splitting

private theorem sixVertexF_prepend_split {N : ℕ} (q : ℂ) (x : Fin N → ℂ) (z : ℕ → ℂ)
    (u : Fin N → ℂ) (v : Fin N → Fin 2) (S : BoundedString 1) :
    sixVertexF q x (prependSeq u z) (BoundedString.prepend v S) =
      ∑ I : Fin N → Fin 2,
        multiRowFinOpVec (sixVertexWeights q) N (fun _ ↦ 1) I x u (fun _ ↦ 0) v *
          sixVertexFI q I x z S := by
  let L := S.supportBound
  rw [sixVertexF_eq_finite q x (prependSeq u z) (BoundedString.supportBound_prepend_le v S),
    ← multiRowFinOpVec_const_right, multiRowFinOpVec_col_add]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  congr 1
  · have hz : (fun k : Fin (N + L) ↦ prependSeq u z k) ∘ Fin.castAdd L = u :=
      funext fun k ↦ by simp [k.2]
    have h0 : (0 : BoundedString 1).toFin (N + L) ∘ Fin.castAdd L = fun _ ↦ 0 :=
      funext fun _ ↦ Fin.ext (by simp)
    have h1 : (BoundedString.prepend v S).toFin (N + L) ∘ Fin.castAdd L = v :=
      funext fun k ↦ Fin.ext (by simp [k.2])
    rw [hz, h0, h1]
  · rw [sixVertexFI_eq_finite q I x z (le_refl L), ← multiRowFinOpVec_const_right]
    have hz : (fun k : Fin (N + L) ↦ prependSeq u z k) ∘ Fin.natAdd N = fun k : Fin L ↦ z k :=
      funext fun k ↦ by simp
    have h0 : (0 : BoundedString 1).toFin (N + L) ∘ Fin.natAdd N =
        (0 : BoundedString 1).toFin L :=
      funext fun _ ↦ Fin.ext (by simp)
    have h1 : (BoundedString.prepend v S).toFin (N + L) ∘ Fin.natAdd N = S.toFin L :=
      funext fun k ↦ Fin.ext (by
        simp only [Function.comp_apply, BoundedString.toFin_apply_val,
          BoundedString.prepend_apply, Fin.val_natAdd,
          not_lt.mpr (Nat.le_add_right N k.1), ↓reduceDIte, Nat.add_sub_cancel_left])
    rw [hz, h0, h1]

private theorem sixVertexGDot_prepend_split {N M : ℕ} (q : ℂ) (y : Fin M → ℂ) (z : ℕ → ℂ)
    (u : Fin N → ℂ) (v : Fin N → Fin 2) (S : BoundedString 1) :
    sixVertexGDot q N (fun s ↦ (y s)⁻¹) (prependSeq u z) (BoundedString.prepend v S) =
      ∑ J : Fin M → Fin 2,
        multiRowFinOpVec (sixVertexDotWeights q) N (fun _ ↦ 1)
          (fun s : Fin M ↦ 1 - J s.rev) (fun s ↦ (y s.rev)⁻¹) u v (fun _ ↦ 1) *
          sixVertexFDotI q J (fun s ↦ (y s)⁻¹) z S := by
  let L := S.supportBound
  have hle : max (BoundedString.prepend v S).supportBound N ≤ N + L :=
    max_le (BoundedString.supportBound_prepend_le v S) (Nat.le_add_right N L)
  rw [sixVertexGDot_eq_finite q N (fun s ↦ (y s)⁻¹) (prependSeq u z) hle,
    ← multiRowFinOpVec_const_right, multiRowFinOpVec_col_add]
  refine Fintype.sum_equiv (fin2RevEquiv M) _ _ fun J ↦ ?_
  have hinvJ : (fun s : Fin M ↦ 1 - (fin2RevEquiv M J) s.rev) = J :=
    (fin2RevEquiv M).left_inv J
  congr 1
  · have hz : (fun k : Fin (N + L) ↦ prependSeq u z k) ∘ Fin.castAdd L = u :=
      funext fun k ↦ by simp [k.2]
    have hbot : (BoundedString.prepend v S).toFin (N + L) ∘ Fin.castAdd L = v :=
      funext fun k ↦ Fin.ext (by simp [k.2])
    have htop : (BoundedString.constPrefix 1 N 1 (le_refl 1)).toFin (N + L) ∘ Fin.castAdd L =
        fun _ ↦ 1 :=
      funext fun k ↦ Fin.ext (by simp [k.2])
    rw [hinvJ, hz, hbot, htop]; rfl
  · have hrev : ((fun s : Fin M ↦ 1 - (fin2RevEquiv M J) s) ∘ Fin.rev) = J := hinvJ
    rw [sixVertexFDotI_eq_finite q (fin2RevEquiv M J) (fun s ↦ (y s)⁻¹) z (le_refl L), hrev,
      ← multiRowFinOpVec_const_right]
    have hz : (fun k : Fin (N + L) ↦ prependSeq u z k) ∘ Fin.natAdd N = fun k : Fin L ↦ z k :=
      funext fun k ↦ by simp
    have hbot : (BoundedString.prepend v S).toFin (N + L) ∘ Fin.natAdd N = S.toFin L :=
      funext fun k ↦ Fin.ext (by
        simp only [Function.comp_apply, BoundedString.toFin_apply_val,
          BoundedString.prepend_apply, Fin.val_natAdd,
          not_lt.mpr (Nat.le_add_right N k.1), ↓reduceDIte, Nat.add_sub_cancel_left])
    have htop : (BoundedString.constPrefix 1 N 1 (le_refl 1)).toFin (N + L) ∘ Fin.natAdd N =
        (0 : BoundedString 1).toFin L :=
      funext fun k ↦ Fin.ext (by
        simp only [Function.comp_apply, BoundedString.toFin_apply_val,
          BoundedString.constPrefix_apply, Fin.val_natAdd,
          not_lt.mpr (Nat.le_add_right N k.1), ↓reduceIte, BoundedString.zero_apply])
    rw [hz, hbot, htop]

end Splitting

/-! ### 3. Main stable six-vertex Cauchy summation identity -/

section StableCauchy

private theorem inv_sub_eq_div' {a b : ℂ} (hb : b ≠ 0) : b⁻¹ - a = (1 - a * b) / b := by
  field_simp [hb]

private theorem stable_cauchy_term_simplify {N M : ℕ} {q : ℂ} (hq : q ≠ 0)
    (x : Fin N → ℂ) (y : Fin M → ℂ) (hy : ∀ s : Fin M, y s ≠ 0)
    (z : ℕ → ℂ) (hz : ∀ k : ℕ, z k ≠ 0)
    (hyz : ∀ (s : Fin M) (k : ℕ), 1 - y s * z k ≠ 0) (S : BoundedString 1) :
    (∑ p ∈ (Finset.univ : Finset ((Fin N → Fin 2) × (Fin M → Fin 2))).filter
        (fun p ↦ ∑ r : Fin N, (p.1 r : ℕ) = ∑ s : Fin M, (p.2 s : ℕ)),
      q ^ (M * N) *
        (q ^ (boundedInv 1 p.1 + boundedInv 1 p.2 +
          (∑ r : Fin N, (p.1 r : ℕ)) * (∑ s : Fin M, (p.2 s : ℕ))))⁻¹ *
        (sixVertexFI q p.1 x z S * sixVertexFDotI q p.2 (fun s ↦ (y s)⁻¹) z S)) =
      (-1 : ℂ) ^ S.weight * q ^ ((M * N : ℤ) - (S.weight : ℤ) ^ 2) * sixVertexCS q S *
        sixVertexH q x z S * sixVertexH q y (fun k ↦ q⁻¹ * (z k)⁻¹) S := by
  have hyz' : ∀ (s : Fin M) (k : ℕ), (y s)⁻¹ - z k ≠ 0 := fun s k ↦ by
    rw [inv_sub_eq_div' (hy s), mul_comm (z k) (y s)]
    exact div_ne_zero (hyz s k) (hy s)
  let term : (Fin N → Fin 2) × (Fin M → Fin 2) → ℂ := fun p ↦
    q ^ (M * N) *
      (q ^ (boundedInv 1 p.1 + boundedInv 1 p.2 +
        (∑ r : Fin N, (p.1 r : ℕ)) * (∑ s : Fin M, (p.2 s : ℕ))))⁻¹ *
      (sixVertexFI q p.1 x z S * sixVertexFDotI q p.2 (fun s ↦ (y s)⁻¹) z S)
  change (∑ p ∈ (Finset.univ : Finset ((Fin N → Fin 2) × (Fin M → Fin 2))).filter
      (fun p ↦ ∑ r : Fin N, (p.1 r : ℕ) = ∑ s : Fin M, (p.2 s : ℕ)), term p) = _
  rw [Finset.sum_filter]
  have hunfilt :
      (∑ p : (Fin N → Fin 2) × (Fin M → Fin 2),
        if ∑ r : Fin N, (p.1 r : ℕ) = ∑ s : Fin M, (p.2 s : ℕ) then term p else 0) =
      ∑ p : (Fin N → Fin 2) × (Fin M → Fin 2), term p := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    split_ifs with hbal
    · rfl
    · by_cases hI : ∑ r : Fin N, (p.1 r : ℕ) = S.weight
      · have hJ : S.weight ≠ ∑ s : Fin M, (p.2 s : ℕ) := fun h ↦ hbal (hI.trans h)
        simp [term, sixVertexFDotI_eq_zero_of_weight_ne q p.2 (fun s ↦ (y s)⁻¹) z hJ]
      · simp [term, sixVertexFI_eq_zero_of_weight_ne q p.1 x z hI]
  rw [hunfilt]
  by_cases hSN : N < S.weight
  · rw [sixVertexH_eq_zero_of_lt q x z hSN, mul_zero, zero_mul]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    have hle : ∑ r : Fin N, (p.1 r : ℕ) ≤ N :=
      (Finset.sum_le_sum fun r _ ↦ Nat.le_of_lt_succ (p.1 r).isLt).trans (by simp)
    have hne : ∑ r : Fin N, (p.1 r : ℕ) ≠ S.weight := by omega
    simp [term, sixVertexFI_eq_zero_of_weight_ne q p.1 x z hne]
  · by_cases hSM : M < S.weight
    · rw [sixVertexH_eq_zero_of_lt q y (fun k ↦ q⁻¹ * (z k)⁻¹) hSM, mul_zero]
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      have hle : ∑ s : Fin M, (p.2 s : ℕ) ≤ M :=
        (Finset.sum_le_sum fun s _ ↦ Nat.le_of_lt_succ (p.2 s).isLt).trans (by simp)
      have hne : S.weight ≠ ∑ s : Fin M, (p.2 s : ℕ) := by omega
      simp [term, sixVertexFDotI_eq_zero_of_weight_ne q p.2 (fun s ↦ (y s)⁻¹) z hne]
    · have hSN' : S.weight ≤ N := Nat.le_of_not_gt hSN
      have hSM' : S.weight ≤ M := Nat.le_of_not_gt hSM
      have hsq : S.weight ^ 2 ≤ M * N := by
        calc S.weight ^ 2 = S.weight * S.weight := sq S.weight
          _ ≤ M * N := Nat.mul_le_mul hSM' hSN'
      have hzpow : q ^ ((M * N : ℤ) - (S.weight : ℤ) ^ 2) = q ^ (M * N - S.weight ^ 2) := by
        rw [← Nat.cast_mul, ← Nat.cast_pow, ← Int.ofNat_sub hsq, zpow_natCast]
      rw [hzpow]
      have hrewrite : ∀ p : (Fin N → Fin 2) × (Fin M → Fin 2),
          term p =
            ((-1 : ℂ) ^ S.weight * q ^ (M * N - S.weight ^ 2) * sixVertexCS q S) *
              ((q ^ boundedInv 1 p.1)⁻¹ * sixVertexFI q p.1 x z S) *
              ((q ^ boundedInv 1 p.2)⁻¹ *
                sixVertexFI q p.2 y (fun k ↦ q⁻¹ * (z k)⁻¹) S) := fun p ↦ by
        by_cases hI : ∑ r : Fin N, (p.1 r : ℕ) = S.weight
        · by_cases hJ : ∑ s : Fin M, (p.2 s : ℕ) = S.weight
          · dsimp only [term]
            rw [sixVertexFDotI_flip_sym hq p.2 y hy z hz hyz' S, hI, hJ]
            have hpow : q ^ (M * N) *
                (q ^ (boundedInv 1 p.1 + boundedInv 1 p.2 + S.weight * S.weight))⁻¹ =
                q ^ (M * N - S.weight ^ 2) * (q ^ boundedInv 1 p.1)⁻¹ *
                  (q ^ boundedInv 1 p.2)⁻¹ := by
              have hq1 : q ^ (boundedInv 1 p.1) ≠ 0 := pow_ne_zero _ hq
              have hq2 : q ^ (boundedInv 1 p.2) ≠ 0 := pow_ne_zero _ hq
              have hq3 : q ^ (S.weight ^ 2) ≠ 0 := pow_ne_zero _ hq
              rw [pow_add, pow_add, ← sq S.weight, mul_inv, mul_inv]
              have hsub : q ^ (M * N) = q ^ (M * N - S.weight ^ 2) * q ^ (S.weight ^ 2) := by
                rw [← pow_add, Nat.sub_add_cancel hsq]
              rw [hsub]
              field_simp [hq1, hq2, hq3]
            calc q ^ (M * N) *
                  (q ^ (boundedInv 1 p.1 + boundedInv 1 p.2 + S.weight * S.weight))⁻¹ *
                  (sixVertexFI q p.1 x z S *
                    ((-1 : ℂ) ^ S.weight * sixVertexCS q S *
                      sixVertexFI q p.2 y (fun k ↦ q⁻¹ * (z k)⁻¹) S))
                = (-1 : ℂ) ^ S.weight * sixVertexCS q S *
                    (q ^ (M * N) *
                      (q ^ (boundedInv 1 p.1 + boundedInv 1 p.2 + S.weight * S.weight))⁻¹) *
                    sixVertexFI q p.1 x z S *
                    sixVertexFI q p.2 y (fun k ↦ q⁻¹ * (z k)⁻¹) S := by ring
              _ = _ := by rw [hpow]; ring
          · simp [term, sixVertexFDotI_eq_zero_of_weight_ne q p.2 (fun s ↦ (y s)⁻¹) z
              (Ne.symm hJ), sixVertexFI_eq_zero_of_weight_ne q p.2 y
              (fun k ↦ q⁻¹ * (z k)⁻¹) hJ]
        · simp [term, sixVertexFI_eq_zero_of_weight_ne q p.1 x z hI]
      simp_rw [hrewrite]
      rw [Fintype.sum_prod_type]
      simp_rw [sixVertexH_eq_sum_univ]
      rw [Finset.mul_sum, Finset.sum_comm]
      refine Finset.sum_congr rfl fun J _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_mul]

private theorem sixVertex_stable_cauchy_hasSum_pos {N M : ℕ} (hN : 0 < N)
    {q : ℂ} (hq : q ≠ 0) (hq1 : ∀ i ∈ Finset.range N, q ^ (i + 1) ≠ 1)
    (x : Fin N → ℂ) (y : Fin M → ℂ) (z : ℕ → ℂ)
    (hz : ∀ k : ℕ, z k ≠ 0)
    (hx : ∀ (r : Fin N) (k : ℕ), x r - q * z k ≠ 0)
    (hy : ∀ s : Fin M, y s ≠ 0)
    (hyz : ∀ (s : Fin M) (k : ℕ), 1 - y s * z k ≠ 0)
    (hqyz : ∀ (s : Fin M) (k : ℕ), 1 - q * y s * z k ≠ 0)
    (hxy : ∀ (r : Fin N) (s : Fin M), 1 - x r * y s ≠ 0)
    (hqxy : ∀ (r : Fin N) (s : Fin M), 1 - q * x r * y s ≠ 0)
    (hbound : ∃ ε : ℝ, ε < 1 ∧
      ∀ (r : Fin N) (s : Fin M) (k : ℕ), ‖sixVertexCauchyConvAt q (x r) (y s) (z k)‖ < ε) :
    HasSum
      (fun S : BoundedString 1 ↦
        (-1 : ℂ) ^ S.weight * q ^ ((M * N : ℤ) - (S.weight : ℤ) ^ 2) * sixVertexCS q S *
          sixVertexH q x z S * sixVertexH q y (fun k ↦ q⁻¹ * (z k)⁻¹) S)
      (∏ r : Fin N, ∏ s : Fin M, (1 - q * x r * y s) / (1 - x r * y s)) := by
  obtain ⟨ε, hε1, hε⟩ := hbound
  let Pprod : ℂ := ∏ r : Fin N, ∏ s : Fin M, (1 - q * x r * y s) / (1 - x r * y s)
  let balPairs : Finset ((Fin N → Fin 2) × (Fin M → Fin 2)) :=
    (Finset.univ : Finset ((Fin N → Fin 2) × (Fin M → Fin 2))).filter
      (fun p ↦ ∑ r : Fin N, (p.1 r : ℕ) = ∑ s : Fin M, (p.2 s : ℕ))
  let Ssum : (Fin N → Fin 2) × (Fin M → Fin 2) → ℂ := fun p ↦
    ∑' S : BoundedString 1,
      sixVertexFI q p.1 x z S * sixVertexFDotI q p.2 (fun s ↦ (y s)⁻¹) z S
  have hS_summ : ∀ p : (Fin N → Fin 2) × (Fin M → Fin 2),
      Summable fun S : BoundedString 1 ↦
        sixVertexFI q p.1 x z S * sixVertexFDotI q p.2 (fun s ↦ (y s)⁻¹) z S := fun p ↦
    sixVertexFI_FDotI_summable q p.1 p.2 x y z hx hy hyz hxy ⟨ε, hε1, hε⟩
  have hident_ev : ∀ᶠ u : Fin N → ℂ in Filter.pi fun _ ↦ Bornology.cobounded ℂ,
      (∑ p ∈ balPairs, mixedLeftBlock q p.1 p.2 x y u * Ssum p) =
        sixVertexF q x (prependSeq u z) (BoundedString.constPrefix 1 N 1 (le_refl 1)) * Pprod := by
    have hev_hx : ∀ᶠ u : Fin N → ℂ in Filter.pi fun _ ↦ Bornology.cobounded ℂ,
        ∀ (r : Fin N) (j : Fin N), x r - q * u j ≠ 0 := by
      rw [Filter.eventually_all]; intro r; rw [Filter.eventually_all]; intro j
      refine ((Filter.tendsto_eval_pi (fun _ ↦ Bornology.cobounded ℂ) j).eventually
        (Bornology.isBounded_singleton (x := q⁻¹ * x r))).mono fun u hu h0 ↦ ?_
      change u j ∉ ({q⁻¹ * x r} : Set ℂ) at hu
      exact hu (by rw [← inv_mul_cancel_left₀ hq (u j), (sub_eq_zero.mp h0).symm]; rfl)
    have hev_hyz : ∀ᶠ u : Fin N → ℂ in Filter.pi fun _ ↦ Bornology.cobounded ℂ,
        ∀ (s : Fin M) (j : Fin N), 1 - y s * u j ≠ 0 := by
      rw [Filter.eventually_all]; intro s; rw [Filter.eventually_all]; intro j
      refine ((Filter.tendsto_eval_pi (fun _ ↦ Bornology.cobounded ℂ) j).eventually
        (Bornology.isBounded_singleton (x := (y s)⁻¹))).mono fun u hu h0 ↦ ?_
      change u j ∉ ({(y s)⁻¹} : Set ℂ) at hu
      exact hu (by rw [← inv_mul_cancel_left₀ (hy s) (u j), (sub_eq_zero.mp h0).symm, mul_one]; rfl)
    have hev_hqyz : ∀ᶠ u : Fin N → ℂ in Filter.pi fun _ ↦ Bornology.cobounded ℂ,
        ∀ (s : Fin M) (j : Fin N), 1 - q * y s * u j ≠ 0 := by
      rw [Filter.eventually_all]; intro s; rw [Filter.eventually_all]; intro j
      have hqys : q * y s ≠ 0 := mul_ne_zero hq (hy s)
      refine ((Filter.tendsto_eval_pi (fun _ ↦ Bornology.cobounded ℂ) j).eventually
        (Bornology.isBounded_singleton (x := (q * y s)⁻¹))).mono fun u hu h0 ↦ ?_
      change u j ∉ ({(q * y s)⁻¹} : Set ℂ) at hu
      exact hu (by rw [← inv_mul_cancel_left₀ hqys (u j), (sub_eq_zero.mp h0).symm, mul_one]; rfl)
    filter_upwards [hev_hx, hev_hyz, hev_hqyz] with u hux huyz huqyz
    have hx_u : ∀ (r : Fin N) (k : ℕ), x r - q * prependSeq u z k ≠ 0 := fun r k ↦ by
      rw [prependSeq_def]; dsimp only
      split_ifs with hk
      · exact hux r ⟨k, hk⟩
      · exact hx r (k - N)
    have hyz_u : ∀ (s : Fin M) (k : ℕ), 1 - y s * prependSeq u z k ≠ 0 := fun s k ↦ by
      rw [prependSeq_def]; dsimp only
      split_ifs with hk
      · exact huyz s ⟨k, hk⟩
      · exact hyz s (k - N)
    have hqyz_u : ∀ (s : Fin M) (k : ℕ), 1 - q * y s * prependSeq u z k ≠ 0 := fun s k ↦ by
      rw [prependSeq_def]; dsimp only
      split_ifs with hk
      · exact huqyz s ⟨k, hk⟩
      · exact hqyz s (k - N)
    have htail_u : ∃ K₀ : ℕ, ∃ ε' : ℝ, ε' < 1 ∧
        ∀ (r : Fin N) (s : Fin M) (k : ℕ), K₀ ≤ k →
          ‖sixVertexCauchyConvAt q (x r) (y s) (prependSeq u z k)‖ < ε' :=
      ⟨N, ε, hε1, fun r s k hk ↦ by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
        rw [prependSeq_add]
        exact hε r s m⟩
    have hcauchy := sixVertex_cauchy_dot_hasSum_of_tail q x y (prependSeq u z)
      hx_u hy hyz_u hqyz_u hxy hqxy htail_u
    let B : BoundedString 1 → ℂ := fun S' ↦
      sixVertexF q x (prependSeq u z) S' *
        sixVertexGDot q N (fun s ↦ (y s)⁻¹) (prependSeq u z) S'
    let P : (Fin N → Fin 2) × BoundedString 1 → ℂ := fun p ↦ B (BoundedString.prepend p.1 p.2)
    have hP : HasSum P
        (sixVertexF q x (prependSeq u z) (BoundedString.constPrefix 1 N 1 (le_refl 1)) *
          Pprod) :=
      (prependEquiv 1 N).hasSum_iff.mpr hcauchy
    let G : BoundedString 1 → ℂ := fun S ↦ ∑ v : Fin N → Fin 2, P (v, S)
    have hG_hasSum : HasSum G
        (sixVertexF q x (prependSeq u z) (BoundedString.constPrefix 1 N 1 (le_refl 1)) *
          Pprod) :=
      ((Equiv.sigmaEquivProd (BoundedString 1) (Fin N → Fin 2)).trans
        (Equiv.prodComm (BoundedString 1) (Fin N → Fin 2))).hasSum_iff.mpr hP |>.sigma
          fun S ↦ hasSum_fintype fun v ↦ P (v, S)
    have hG_tsum : (∑' S : BoundedString 1, G S) =
        sixVertexF q x (prependSeq u z) (BoundedString.constPrefix 1 N 1 (le_refl 1)) * Pprod :=
      hG_hasSum.tsum_eq
    have hG_eq : ∀ S : BoundedString 1,
        G S = ∑ p ∈ balPairs, mixedLeftBlock q p.1 p.2 x y u *
          (sixVertexFI q p.1 x z S * sixVertexFDotI q p.2 (fun s ↦ (y s)⁻¹) z S) := fun S ↦ by
      dsimp only [G, P, B]
      simp_rw [sixVertexF_prepend_split, sixVertexGDot_prepend_split]
      calc (∑ v : Fin N → Fin 2,
            (∑ I : Fin N → Fin 2,
              multiRowFinOpVec (sixVertexWeights q) N (fun _ ↦ 1) I x u (fun _ ↦ 0) v *
                sixVertexFI q I x z S) *
            (∑ J : Fin M → Fin 2,
              multiRowFinOpVec (sixVertexDotWeights q) N (fun _ ↦ 1)
                (fun s : Fin M ↦ 1 - J s.rev) (fun s ↦ (y s.rev)⁻¹) u v (fun _ ↦ 1) *
                sixVertexFDotI q J (fun s ↦ (y s)⁻¹) z S))
          = ∑ I : Fin N → Fin 2, ∑ J : Fin M → Fin 2,
              mixedLeftBlock q I J x y u *
                (sixVertexFI q I x z S * sixVertexFDotI q J (fun s ↦ (y s)⁻¹) z S) := by
              simp_rw [Finset.sum_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun I _ ↦ ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun J _ ↦ ?_
              rw [mixedLeftBlock, Finset.sum_mul]
              refine Finset.sum_congr rfl fun v _ ↦ by ring
        _ = ∑ p : (Fin N → Fin 2) × (Fin M → Fin 2),
              if ∑ r : Fin N, (p.1 r : ℕ) = ∑ s : Fin M, (p.2 s : ℕ) then
                mixedLeftBlock q p.1 p.2 x y u *
                  (sixVertexFI q p.1 x z S * sixVertexFDotI q p.2 (fun s ↦ (y s)⁻¹) z S)
              else 0 := by
              rw [Fintype.sum_prod_type]
              refine Finset.sum_congr rfl fun I _ ↦ Finset.sum_congr rfl fun J _ ↦ ?_
              split_ifs with hbal
              · rfl
              · by_cases hI : ∑ r : Fin N, (I r : ℕ) = S.weight
                · have hJ : S.weight ≠ ∑ s : Fin M, (J s : ℕ) := fun h ↦ hbal (hI.trans h)
                  simp [sixVertexFDotI_eq_zero_of_weight_ne q J (fun s ↦ (y s)⁻¹) z hJ]
                · simp [sixVertexFI_eq_zero_of_weight_ne q I x z hI]
        _ = _ := by rw [← Finset.sum_filter]
    have hsum_bal : HasSum G (∑ p ∈ balPairs, mixedLeftBlock q p.1 p.2 x y u * Ssum p) := by
      refine (hasSum_sum fun p _ ↦ (hS_summ p).hasSum.mul_left
        (mixedLeftBlock q p.1 p.2 x y u)).congr_fun fun S ↦ ?_
      exact hG_eq S
    rw [← hsum_bal.tsum_eq, hG_tsum]
  have hlim_lhs : Filter.Tendsto
      (fun u : Fin N → ℂ ↦ ∑ p ∈ balPairs, mixedLeftBlock q p.1 p.2 x y u * Ssum p)
      (Filter.pi fun _ ↦ Bornology.cobounded ℂ)
      (𝓝 (sixVertexInftyDWPF q N * ∑ p ∈ balPairs,
        q ^ (M * N) *
          (q ^ (boundedInv 1 p.1 + boundedInv 1 p.2 +
            (∑ r : Fin N, (p.1 r : ℕ)) * (∑ s : Fin M, (p.2 s : ℕ))))⁻¹ *
          Ssum p)) := by
    have h1 := tendsto_finset_sum_complex balPairs fun p hp ↦
      (tendsto_mixedLeftBlock hq p.1 p.2 x y (Finset.mem_filter.mp hp).2).mul_const (Ssum p)
    have hsum_eq :
        (∑ p ∈ balPairs,
          q ^ (M * N) *
            (q ^ (boundedInv 1 p.1 + boundedInv 1 p.2 +
              (∑ r : Fin N, (p.1 r : ℕ)) * (∑ s : Fin M, (p.2 s : ℕ))))⁻¹ *
            sixVertexInftyDWPF q N * Ssum p) =
        sixVertexInftyDWPF q N * ∑ p ∈ balPairs,
          q ^ (M * N) *
            (q ^ (boundedInv 1 p.1 + boundedInv 1 p.2 +
              (∑ r : Fin N, (p.1 r : ℕ)) * (∑ s : Fin M, (p.2 s : ℕ))))⁻¹ *
            Ssum p := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ by ring
    rwa [hsum_eq] at h1
  have hlim_rhs : Filter.Tendsto
      (fun u : Fin N → ℂ ↦
        sixVertexF q x (prependSeq u z) (BoundedString.constPrefix 1 N 1 (le_refl 1)) * Pprod)
      (Filter.pi fun _ ↦ Bornology.cobounded ℂ)
      (𝓝 (sixVertexInftyDWPF q N * Pprod)) := by
    have heq : ∀ u : Fin N → ℂ,
        sixVertexF q x (prependSeq u z) (BoundedString.constPrefix 1 N 1 (le_refl 1)) =
          sixVertexF q x (fun k ↦ if h : k < N then u ⟨k, h⟩ else 0)
            (BoundedString.constPrefix 1 N 1 (le_refl 1)) := fun u ↦ by
      rw [sixVertexF_eq_finite q x _ (BoundedString.supportBound_constPrefix_le 1 N 1 (le_refl 1)),
        sixVertexF_eq_finite q x _ (BoundedString.supportBound_constPrefix_le 1 N 1 (le_refl 1))]
      congr 1; funext k; simp [k.2]
    simp_rw [heq]
    have hd := sixVertex_dwpf_tendsto_infty hq x
    rw [← sixVertexInftyDWPF_eq_prod hq N] at hd
    exact hd.mul_const Pprod
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hlim_eq : sixVertexInftyDWPF q N * ∑ p ∈ balPairs,
      q ^ (M * N) *
        (q ^ (boundedInv 1 p.1 + boundedInv 1 p.2 +
          (∑ r : Fin N, (p.1 r : ℕ)) * (∑ s : Fin M, (p.2 s : ℕ))))⁻¹ *
        Ssum p =
      sixVertexInftyDWPF q N * Pprod :=
    tendsto_nhds_unique (hlim_lhs.congr' hident_ev) hlim_rhs
  have hZne : sixVertexInftyDWPF q N ≠ 0 := by
    rw [sixVertexInftyDWPF_eq_prod hq N]
    exact Finset.prod_ne_zero_iff.mpr fun i hi ↦
      sub_ne_zero.mpr (Ne.symm (inv_ne_one.mpr (hq1 i hi)))
  have hbal_eq : (∑ p ∈ balPairs,
      q ^ (M * N) *
        (q ^ (boundedInv 1 p.1 + boundedInv 1 p.2 +
          (∑ r : Fin N, (p.1 r : ℕ)) * (∑ s : Fin M, (p.2 s : ℕ))))⁻¹ *
        Ssum p) = Pprod :=
    mul_left_cancel₀ hZne hlim_eq
  have hhasSum_bal : HasSum
      (fun S : BoundedString 1 ↦
        ∑ p ∈ balPairs,
          q ^ (M * N) *
            (q ^ (boundedInv 1 p.1 + boundedInv 1 p.2 +
              (∑ r : Fin N, (p.1 r : ℕ)) * (∑ s : Fin M, (p.2 s : ℕ))))⁻¹ *
            (sixVertexFI q p.1 x z S * sixVertexFDotI q p.2 (fun s ↦ (y s)⁻¹) z S))
      Pprod := by
    rw [← hbal_eq]
    exact hasSum_sum fun p _ ↦ (hS_summ p).hasSum.mul_left _
  exact hhasSum_bal.congr_fun fun S ↦
    (stable_cauchy_term_simplify hq x y hy z hz hyz S).symm

/-- Unconditional `HasSum` form of the Cauchy summation identity for the stable six-vertex
symmetric functions `sixVertexH`. -/
theorem sixVertex_stable_cauchy_hasSum {N M : ℕ} {q : ℂ} (hq : q ≠ 0)
    (hq1 : ∀ i ∈ Finset.range N, q ^ (i + 1) ≠ 1)
    (x : Fin N → ℂ) (y : Fin M → ℂ) (z : ℕ → ℂ)
    (hz : ∀ k : ℕ, z k ≠ 0)
    (hx : ∀ (r : Fin N) (k : ℕ), x r - q * z k ≠ 0)
    (hy : ∀ s : Fin M, y s ≠ 0)
    (hyz : ∀ (s : Fin M) (k : ℕ), 1 - y s * z k ≠ 0)
    (hqyz : ∀ (s : Fin M) (k : ℕ), 1 - q * y s * z k ≠ 0)
    (hxy : ∀ (r : Fin N) (s : Fin M), 1 - x r * y s ≠ 0)
    (hqxy : ∀ (r : Fin N) (s : Fin M), 1 - q * x r * y s ≠ 0)
    (hbound : ∃ ε : ℝ, ε < 1 ∧
      ∀ (r : Fin N) (s : Fin M) (k : ℕ), ‖sixVertexCauchyConvAt q (x r) (y s) (z k)‖ < ε) :
    HasSum
      (fun S : BoundedString 1 ↦
        (-1 : ℂ) ^ S.weight * q ^ ((M * N : ℤ) - (S.weight : ℤ) ^ 2) * sixVertexCS q S *
          sixVertexH q x z S * sixVertexH q y (fun k ↦ q⁻¹ * (z k)⁻¹) S)
      (∏ r : Fin N, ∏ s : Fin M, (1 - q * x r * y s) / (1 - x r * y s)) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [Finset.univ_eq_empty, Finset.prod_empty]
    convert hasSum_single (0 : BoundedString 1) fun S hS ↦ ?_
    · simp [BoundedString.weight_zero, sixVertexCS_zero, sixVertexH_zero]
    · have hpos : 0 < S.weight := Nat.pos_of_ne_zero (mt BoundedString.weight_eq_zero_iff.mp hS)
      rw [sixVertexH_eq_zero_of_lt q x z hpos, mul_zero, zero_mul]
  · rcases Nat.eq_zero_or_pos M with rfl | _
    · simp only [Finset.univ_eq_empty, Finset.prod_empty, Finset.prod_const_one]
      convert hasSum_single (0 : BoundedString 1) fun S hS ↦ ?_
      · simp [BoundedString.weight_zero, sixVertexCS_zero, sixVertexH_zero]
      · have hpos : 0 < S.weight := Nat.pos_of_ne_zero (mt BoundedString.weight_eq_zero_iff.mp hS)
        rw [sixVertexH_eq_zero_of_lt q y (fun k ↦ q⁻¹ * (z k)⁻¹) hpos, mul_zero]
    · exact sixVertex_stable_cauchy_hasSum_pos hN hq hq1 x y z hz hx hy hyz hqyz hxy hqxy
        hbound

/-- `tsum` form of the Cauchy summation identity for the stable six-vertex symmetric functions
`sixVertexH`. -/
theorem sixVertex_stable_cauchy {N M : ℕ} {q : ℂ} (hq : q ≠ 0)
    (hq1 : ∀ i ∈ Finset.range N, q ^ (i + 1) ≠ 1)
    (x : Fin N → ℂ) (y : Fin M → ℂ) (z : ℕ → ℂ)
    (hz : ∀ k : ℕ, z k ≠ 0)
    (hx : ∀ (r : Fin N) (k : ℕ), x r - q * z k ≠ 0)
    (hy : ∀ s : Fin M, y s ≠ 0)
    (hyz : ∀ (s : Fin M) (k : ℕ), 1 - y s * z k ≠ 0)
    (hqyz : ∀ (s : Fin M) (k : ℕ), 1 - q * y s * z k ≠ 0)
    (hxy : ∀ (r : Fin N) (s : Fin M), 1 - x r * y s ≠ 0)
    (hqxy : ∀ (r : Fin N) (s : Fin M), 1 - q * x r * y s ≠ 0)
    (hbound : ∃ ε : ℝ, ε < 1 ∧
      ∀ (r : Fin N) (s : Fin M) (k : ℕ), ‖sixVertexCauchyConvAt q (x r) (y s) (z k)‖ < ε) :
    (∑' S : BoundedString 1,
        (-1 : ℂ) ^ S.weight * q ^ ((M * N : ℤ) - (S.weight : ℤ) ^ 2) * sixVertexCS q S *
          sixVertexH q x z S * sixVertexH q y (fun k ↦ q⁻¹ * (z k)⁻¹) S) =
      ∏ r : Fin N, ∏ s : Fin M, (1 - q * x r * y s) / (1 - x r * y s) :=
  (sixVertex_stable_cauchy_hasSum hq hq1 x y z hz hx hy hyz hqyz hxy hqxy hbound).tsum_eq

end StableCauchy

/-! ### 4. Concrete non-degenerate complex witness -/

section Witness

/-- Non-degenerate `N = 1, M = 1` complex witness instantiating all hypotheses of
`sixVertex_stable_cauchy` with explicit nonzero sum `3 / 2`. -/
theorem sixVertex_stable_cauchy_witness :
    let q : ℂ := 1 / 2
    let x : Fin 1 → ℂ := ![3 / 2]
    let y : Fin 1 → ℂ := ![1 / 3]
    let z : ℕ → ℂ := fun _ ↦ 1
    (∑' S : BoundedString 1,
        (-1 : ℂ) ^ S.weight * q ^ ((1 * 1 : ℤ) - (S.weight : ℤ) ^ 2) * sixVertexCS q S *
          sixVertexH q x z S * sixVertexH q y (fun k ↦ q⁻¹ * (z k)⁻¹) S) = 3 / 2 := by
  dsimp only
  have hc := sixVertex_stable_cauchy (N := 1) (M := 1) (q := (1 / 2 : ℂ)) (by norm_num)
    (fun i hi ↦ by
      rw [Finset.mem_range, Nat.lt_one_iff] at hi
      subst hi; norm_num)
    ![3 / 2] ![1 / 3] (fun _ ↦ 1) (fun _ ↦ by norm_num) (fun _ _ ↦ by norm_num)
    (fun _ ↦ by norm_num) (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num)
    (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num) ⟨3 / 4, by norm_num, fun r s _ ↦ ?_⟩
  · rw [Nat.cast_one] at hc
    rw [hc]
    norm_num
  · fin_cases r; fin_cases s; dsimp only
    rw [sixVertexCauchyConvAt_def]
    have hx0 : (![3 / 2] : Fin 1 → ℂ) ⟨0, Nat.zero_lt_one⟩ = 3 / 2 := rfl
    have hy0 : (![1 / 3] : Fin 1 → ℂ) ⟨0, Nat.zero_lt_one⟩ = 1 / 3 := rfl
    rw [hx0, hy0, show ((1 - (1 / 2 : ℂ) * (1 / 3 : ℂ) * 1) / (1 - (1 / 3 : ℂ) * 1)) *
        (((3 / 2 : ℂ) - 1) / ((3 / 2 : ℂ) - (1 / 2 : ℂ) * 1)) = ((5 / 8 : ℝ) : ℂ) from by norm_num,
      Complex.norm_real]
    norm_num

end Witness

end Combinatorics
