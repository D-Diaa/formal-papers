/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.KTheory.GarlandSiegel.CartanCurvatureBound
public import PaperLib.Algebra.KTheory.GarlandSiegel.CartanSpaceBasis
public import PaperLib.Algebra.KTheory.GarlandSiegel.SmoothLieAction
public import PaperLib.Algebra.KTheory.GarlandSiegel.SmoothLieMollifier

import Mathlib.Analysis.Matrix.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Relative $(\mathfrak{g}, K)$-Cochain Complex and Kuga's Lemma for `SL(N, 𝕜)`

Develops under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`) the $L^2$ relative
$(\mathfrak{g}, K)$-cochain complex for unitary strongly continuous Hilbert representations of
`SL(N, 𝕜)` (`𝕜 = ℝ` or `ℂ`):

1. **Relative $(\mathfrak{g}, K)$-Cochains (`CartanCochain`)**:
   Hilbert space of $K$-equivariant alternating maps $\Lambda^q \mathfrak{p} \to W$ scaled by
   $1/q!$, completeness, and infinitesimal $K$-equivariance (`hasLieDeriv_skew_of_cochain`).
2. **Exterior Derivative, Formal Adjoint, and `d² = 0`**:
   `cartanDeriv` ($d$), `cartanCoderiv` ($d^*$), exact formal adjointness
   `inner_cartanDeriv_eq_cartanCoderiv`, smoothness preservation on the Gårding space, and
   `cartanDeriv_cartanDeriv` ($d^2 = 0$ via infinitesimal $K$-equivariance and the matrix Jacobi
   identity).
3. **Kuga's Lemma**:
   exact pointwise Hodge Laplacian identities `kuga_laplacian_zero`, `kuga_laplacian_succ`
   ($(d^* d + d d^*)\omega = C\omega$), and quadratic energy identity `kuga_energy_eq`.
-/

public noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open PaperLib.Algebra.KTheory.GarlandSiegel.CartanCurvatureBound
open PaperLib.Algebra.KTheory.GarlandSiegel.CartanSpaceBasis
open PaperLib.Algebra.KTheory.GarlandSiegel.SmoothLieAction
open PaperLib.Algebra.KTheory.GarlandSiegel.SmoothLieMollifier
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace Matrix Matrix.Norms.Operator
open scoped PaperLib.Algebra.KTheory.GarlandSiegel.CartanSpaceBasis.SymLie
open scoped PaperLib.Algebra.KTheory.GarlandSiegel.CartanSpaceBasis.SkewLie
open scoped PaperLib.Algebra.KTheory.GarlandSiegel.SmoothLieMollifier

namespace PaperLib.Algebra.KTheory.BorelRegulator.CartanHodgeComplex

/-! ### 1. Cyclic Permutations, Relative Cochains, and Infinitesimal `K`-Equivariance -/

section CartanCochains

private lemma tendsto_sum_finset {α ι E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] {l : Filter α} {s : Finset ι} {f : ι → α → E} {g : ι → E}
    (h : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert i t hit ih =>
      simp only [Finset.sum_insert hit]
      exact (h i (Finset.mem_insert_self i t)).add (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

private lemma hasDerivAt_finset_prod {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℝ → ℝ) (f' : ι → ℝ) {x : ℝ} (h : ∀ i ∈ s, HasDerivAt (f i) (f' i) x) :
    HasDerivAt (fun t ↦ ∏ i ∈ s, f i t)
      (∑ i ∈ s, (∏ j ∈ s.erase i, f j x) * f' i) x := by
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const x (1 : ℝ)
  | insert a t hat ih =>
      have ha := h a (Finset.mem_insert_self a t)
      have ht := ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)
      have hmul := ha.mul ht
      have heq : (fun t' ↦ ∏ i ∈ insert a t, f i t') =
          fun t' ↦ f a t' * ∏ i ∈ t, f i t' := funext fun t' ↦ Finset.prod_insert hat
      rw [heq, Finset.sum_insert hat, Finset.erase_insert hat]
      refine hmul.congr_deriv ?_
      rw [Finset.mul_sum, mul_comm (f' a)]; congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hia : a ≠ i := fun e ↦ hat (e ▸ hi)
      rw [Finset.erase_insert_of_ne hia, Finset.prod_insert (by simp [hat]), mul_assoc]

private lemma val_succAbove_eq {n : ℕ} (p : Fin (n + 1)) (i : Fin n) :
    (p.succAbove i).val = if i.val < p.val then i.val else i.val + 1 := by
  by_cases h : i.val < p.val
  · rw [Fin.succAbove_of_castSucc_lt p i (Fin.lt_def.mpr h), ite_eq_left h]; rfl
  · rw [Fin.succAbove_of_le_castSucc p i (Fin.le_def.mpr (by change p.val ≤ i.val; omega)),
      ite_eq_right h]; rfl

/-- Cyclic downward shift permutation on `[a, b] ⊆ Fin n`: maps `a ↦ b`, `k ↦ k - 1` on `(a, b]`,
and fixes all other indices. -/
private def cycleDown {n : ℕ} (a b : Fin n) (hab : a ≤ b) : Equiv.Perm (Fin n) where
  toFun k :=
    if k = a then b else if a < k then if k ≤ b then ⟨k.val - 1, by omega⟩ else k else k
  invFun k :=
    if k = b then a else if a ≤ k then if k < b then ⟨min (k.val + 1) b.val, by omega⟩ else k else k
  left_inv k := by
    have hab' := Fin.le_def.mp hab; apply Fin.ext; dsimp only
    split_ifs <;> simp only [Fin.ext_iff, Fin.lt_def, Fin.le_def] at * <;> simp at * <;> omega
  right_inv k := by
    have hab' := Fin.le_def.mp hab; apply Fin.ext; dsimp only
    split_ifs <;> simp only [Fin.ext_iff, Fin.lt_def, Fin.le_def] at * <;> simp at * <;> omega

private lemma sign_cycleDown {n : ℕ} (a b : Fin n) (hab : a ≤ b) :
    (Equiv.Perm.sign (cycleDown a b hab) : ℝ) = (-1 : ℝ) ^ (b.val - a.val) := by
  induction d : b.val - a.val generalizing b with
  | zero =>
      obtain rfl : a = b := Fin.ext (by omega)
      have h1 : cycleDown a a hab = 1 := by
        ext k; simp only [cycleDown, Equiv.coe_fn_mk, Equiv.Perm.coe_one, id_eq]
        split_ifs <;> simp only [Fin.ext_iff, Fin.lt_def, Fin.le_def] at * <;> simp at * <;> omega
      rw [h1, map_one, Units.val_one, Int.cast_one, pow_zero]
  | succ m ih =>
      let b' : Fin n := ⟨b.val - 1, by omega⟩
      have hb' : b'.val = b.val - 1 := rfl
      have hab' : a ≤ b' := Fin.le_def.mpr (by rw [hb']; omega)
      have hbb' : b' ≠ b := fun h ↦ by have := congrArg Fin.val h; rw [hb'] at this; omega
      have hfact : cycleDown a b hab = Equiv.swap b' b * cycleDown a b' hab' := by
        have hab0 := Fin.le_def.mp hab
        ext k; simp only [Equiv.Perm.mul_apply, cycleDown, Equiv.coe_fn_mk, Equiv.swap_apply_def]
        split_ifs <;> simp only [Fin.ext_iff, Fin.lt_def, Fin.le_def, hb'] at * <;>
          simp at * <;> omega
      rw [hfact, map_mul, Equiv.Perm.sign_swap hbb', Units.val_mul, Int.cast_mul,
        Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
        ih b' hab' (by rw [hb']; omega), pow_succ]; ring

private lemma succAbove_comp_cycleDown_of_eq {n : ℕ} {α : Type*} (v : Fin (n + 1) → α)
    {i j : Fin (n + 1)} (hij : i < j) (hv : v i = v j) :
    v ∘ j.succAbove =
      (v ∘ i.succAbove) ∘ cycleDown ⟨i.val, by omega⟩ ⟨j.val - 1, by omega⟩
        (Fin.le_def.mpr (by dsimp; omega)) := by
  have hij' := Fin.lt_def.mp hij
  funext k; simp only [Function.comp_apply, cycleDown, Equiv.coe_fn_mk]
  by_cases hki : k = ⟨i.val, by omega⟩
  · rw [ite_eq_left hki]
    have h1 : j.succAbove k = i :=
      Fin.ext (by rw [val_succAbove_eq, hki]; dsimp; split_ifs; omega)
    have h2 : i.succAbove ⟨j.val - 1, by omega⟩ = j :=
      Fin.ext (by rw [val_succAbove_eq]; dsimp; split_ifs <;> omega)
    rw [h1, h2, hv]
  · rw [ite_eq_right hki]; refine congrArg v (Fin.ext ?_)
    split_ifs <;>
      simp only [val_succAbove_eq, Fin.ext_iff, Fin.lt_def, Fin.le_def] at * <;>
      split_ifs <;> omega

private lemma cons_succAbove_eq_update_cycleDown {n : ℕ} {α : Type*} (v : Fin (n + 1) → α)
    (j : Fin (n + 1)) (x : α) :
    Fin.cons x (v ∘ j.succAbove) =
      Function.update v j x ∘ cycleDown 0 j (Fin.zero_le j) := by
  funext k; simp only [Function.comp_apply, cycleDown, Equiv.coe_fn_mk]
  rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨r, rfl⟩
  · simp
  · rw [ite_eq_right (Fin.succ_ne_zero r), Fin.cons_succ]
    have hne : (if (0 : Fin (n + 1)) < r.succ then
        if r.succ ≤ j then (⟨r.succ.val - 1, by omega⟩ : Fin (n + 1)) else r.succ
        else r.succ) ≠ j := by
      intro h; split_ifs at h <;>
        simp only [Fin.ext_iff, Fin.lt_def, Fin.le_def, Fin.val_succ, Fin.val_zero] at * <;> omega
    rw [Function.update_of_ne hne]; refine congrArg v (Fin.ext ?_)
    split_ifs <;>
      simp only [val_succAbove_eq, Fin.lt_def, Fin.le_def, Fin.val_succ, Fin.val_zero] at * <;>
      split_ifs <;> omega

/-- Insertion of `x` at index `0` into `v ∘ j.succAbove` equals `(-1)^j` times updating slot `j`
with `x` on any alternating map. -/
theorem alt_cons_succAbove {M N' : Type*} [AddCommGroup M] [Module ℝ M]
    [AddCommGroup N'] [Module ℝ N'] {n : ℕ}
    (α : AlternatingMap ℝ M N' (Fin (n + 1))) (v : Fin (n + 1) → M) (j : Fin (n + 1)) (x : M) :
    α (Fin.cons x (v ∘ j.succAbove)) =
      ((-1 : ℝ) ^ j.val) • α (Function.update v j x) := by
  rw [cons_succAbove_eq_update_cycleDown, AlternatingMap.map_perm, Units.smul_def,
    ← Int.cast_smul_eq_zsmul ℝ, sign_cycleDown, Fin.val_zero, Nat.sub_zero]

/-- Rewriting `Fin.cons z v` as a `Function.update` at coordinate `0`. -/
theorem cons_eq_update_zero {α : Type*} [Zero α] {n : ℕ} (v : Fin n → α) (z : α) :
    (Fin.cons z v : Fin (n + 1) → α) = Function.update (Fin.cons 0 v : Fin (n + 1) → α) 0 z := by
  funext r; rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨s, rfl⟩ <;> simp

/-- Rewriting `Fin.cons a (Function.update v i z)` as an update at `i.succ`. -/
theorem cons_update_eq_update_succ {α : Type*} {n : ℕ} (a : α) (v : Fin n → α)
    (i : Fin n) (z : α) :
    (Fin.cons a (Function.update v i z) : Fin (n + 1) → α) =
      Function.update (Fin.cons a v : Fin (n + 1) → α) i.succ z := by
  funext r; rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨s, rfl⟩
  · simp [Function.update_of_ne (Fin.succ_ne_zero i).symm]
  · by_cases hsi : s = i
    · subst hsi; simp
    · simp [hsi, (Fin.succ_injective _).ne hsi]

private lemma cycleDown_symm_succAbove {q : ℕ} (i : Fin (q + 1)) (r : Fin q) :
    (cycleDown 0 i (Fin.zero_le i)).symm (i.succAbove r) = r.succ := by
  rw [Equiv.symm_apply_eq]
  have hc' := congrFun (cons_succAbove_eq_update_cycleDown
    (id : Fin (q + 1) → Fin (q + 1)) i i) r.succ
  have hup : Function.update (id : Fin (q + 1) → Fin (q + 1)) i i = id :=
    Function.update_eq_self i id
  rw [hup] at hc'
  simpa only [Function.comp_apply, id_eq, Fin.cons_succ] using hc'

/-- Canonical splitting equivalence `(Fin (q + 1) → ι) ≃ ι × (Fin q → ι)` isolating slot `i`. -/
def splitFinEquiv {ι : Type*} {q : ℕ} (i : Fin (q + 1)) :
    (Fin (q + 1) → ι) ≃ ι × (Fin q → ι) where
  toFun J := (J i, J ∘ i.succAbove)
  invFun p := Function.update (Fin.cons p.1 p.2 ∘ (cycleDown 0 i (Fin.zero_le i)).symm) i p.1
  left_inv J := by
    funext k; dsimp only
    by_cases hki : k = i
    · subst hki; simp
    · rw [Function.update_of_ne hki]
      obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hki
      rw [Function.comp_apply, cycleDown_symm_succAbove, Fin.cons_succ]; rfl
  right_inv := fun ⟨a, K⟩ ↦ Prod.ext (by simp) (funext fun r ↦ by
    simp only [Function.comp_apply, Function.update_of_ne (Fin.succAbove_ne i r),
      cycleDown_symm_succAbove, Fin.cons_succ])

theorem splitFinEquiv_symm_apply {ι : Type*} {q : ℕ} (i : Fin (q + 1)) (a : ι) (K : Fin q → ι) :
    (splitFinEquiv i).symm (a, K) i = a ∧ (splitFinEquiv i).symm (a, K) ∘ i.succAbove = K := by
  have h := (splitFinEquiv i).apply_symm_apply (a, K)
  exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

/-- A relative $(\mathfrak{g}, K)$-cochain of degree `q` with values in a unitary representation
`(ρ, W)` of `SL(N, 𝕜)` (`\label{def:br-chc-cochain}`). -/
@[ext]
structure CartanCochain {𝕜 : Type} [RCLike 𝕜] {N : ℕ} (q : ℕ)
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W) where
  /-- Underlying `ℝ`-alternating map `Λ^q 𝔭 → W`. -/
  toAlt : AlternatingMap ℝ (SymLie 𝕜 N) W (Fin q)
  /-- `K`-equivariance under unitary conjugation `conjSym`. -/
  equivariant : ∀ (k : Matrix.SpecialLinearGroup (Fin N) 𝕜) (hk : k.1ᴴ * k.1 = 1)
    (v : Fin q → SymLie 𝕜 N),
    toAlt (fun i ↦ conjSym k hk (v i)) = ρ k (toAlt v)

variable {𝕜 : Type} [RCLike 𝕜] {N q : ℕ}
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
variable {ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W}

/-- Expansion of an alternating map `α : AlternatingMap ℝ (SymLie 𝕜 N) W (Fin q)` in the
orthonormal basis `symBasis 𝕜 N`. -/
theorem alt_expand_basis (α : AlternatingMap ℝ (SymLie 𝕜 N) W (Fin q))
    (v : Fin q → SymLie 𝕜 N) :
    α v = ∑ J : Fin q → Fin (Module.finrank ℝ (SymLie 𝕜 N)),
      (∏ i : Fin q, inner ℝ (symBasis 𝕜 N (J i)) (v i)) • α (symBasis 𝕜 N ∘ J) := by
  let b := symBasis 𝕜 N
  have hv : v = fun i ↦ ∑ a ∈ Finset.univ, inner ℝ (b a) (v i) • b a :=
    funext fun i ↦ (b.sum_repr' (v i)).symm
  change α.toMultilinearMap v = _
  conv_lhs => rw [hv]
  rw [α.toMultilinearMap.map_sum_finset,
    show Fintype.piFinset (fun _ : Fin q ↦ (Finset.univ : Finset _)) = Finset.univ by ext; simp]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  simpa [Function.comp_def] using α.map_smul_univ (fun i ↦ inner ℝ (b (J i)) (v i)) (b ∘ J)

namespace CartanCochain

/-- Zero Cartan `q`-cochain (`\label{def:br-chc-cochain}`). -/
scoped instance : Zero (CartanCochain q ρ) := ⟨⟨0, fun _ _ _ ↦ by simp⟩⟩
/-- Addition of Cartan `q`-cochains (`\label{def:br-chc-cochain}`). -/
scoped instance : Add (CartanCochain q ρ) := ⟨fun α β ↦ ⟨α.toAlt + β.toAlt, fun k hk v ↦ by
  change α.toAlt _ + β.toAlt _ = ρ k (α.toAlt v + β.toAlt v)
  rw [α.equivariant k hk v, β.equivariant k hk v, map_add]⟩⟩
/-- Negation of a Cartan `q`-cochain (`\label{def:br-chc-cochain}`). -/
scoped instance : Neg (CartanCochain q ρ) := ⟨fun α ↦ ⟨-α.toAlt, fun k hk v ↦ by
  change -α.toAlt _ = ρ k (-α.toAlt v); rw [α.equivariant k hk v, map_neg]⟩⟩
/-- Subtraction of Cartan `q`-cochains (`\label{def:br-chc-cochain}`). -/
scoped instance : Sub (CartanCochain q ρ) := ⟨fun α β ↦ ⟨α.toAlt - β.toAlt, fun k hk v ↦ by
  change α.toAlt _ - β.toAlt _ = ρ k (α.toAlt v - β.toAlt v)
  rw [α.equivariant k hk v, β.equivariant k hk v, map_sub]⟩⟩
/-- Real scalar multiplication on Cartan `q`-cochains (`\label{def:br-chc-cochain}`). -/
scoped instance : SMul ℝ (CartanCochain q ρ) := ⟨fun c α ↦ ⟨c • α.toAlt, fun k hk v ↦ by
  change c • α.toAlt _ = ρ k (c • α.toAlt v); rw [α.equivariant k hk v, map_smul]⟩⟩

@[scoped simp] theorem toAlt_zero : (0 : CartanCochain q ρ).toAlt = 0 := rfl
@[scoped simp] theorem toAlt_add (α β : CartanCochain q ρ) :
    (α + β).toAlt = α.toAlt + β.toAlt := rfl
@[scoped simp] theorem toAlt_neg (α : CartanCochain q ρ) : (-α).toAlt = -α.toAlt := rfl
@[scoped simp] theorem toAlt_sub (α β : CartanCochain q ρ) :
    (α - β).toAlt = α.toAlt - β.toAlt := rfl
@[scoped simp] theorem toAlt_smul (c : ℝ) (α : CartanCochain q ρ) :
    (c • α).toAlt = c • α.toAlt := rfl
/-- Additive commutative group structure on `CartanCochain q ρ` (`\label{def:br-chc-cochain}`). -/
scoped instance : AddCommGroup (CartanCochain q ρ) :=
  { add_assoc := fun a b c ↦ CartanCochain.ext (add_assoc a.toAlt b.toAlt c.toAlt)
    zero_add := fun a ↦ CartanCochain.ext (zero_add a.toAlt)
    add_zero := fun a ↦ CartanCochain.ext (add_zero a.toAlt)
    nsmul := nsmulRec, zsmul := zsmulRec
    neg_add_cancel := fun a ↦ CartanCochain.ext (neg_add_cancel a.toAlt)
    add_comm := fun a b ↦ CartanCochain.ext (add_comm a.toAlt b.toAlt)
    sub_eq_add_neg := fun a b ↦ CartanCochain.ext (sub_eq_add_neg a.toAlt b.toAlt) }
/-- Real vector space structure on `CartanCochain q ρ` (`\label{def:br-chc-cochain}`). -/
scoped instance : Module ℝ (CartanCochain q ρ) :=
  { one_smul := fun a ↦ CartanCochain.ext (one_smul ℝ a.toAlt)
    mul_smul := fun r s a ↦ CartanCochain.ext (mul_smul r s a.toAlt)
    smul_zero := fun r ↦ CartanCochain.ext (smul_zero r)
    smul_add := fun r a b ↦ CartanCochain.ext (smul_add r a.toAlt b.toAlt)
    add_smul := fun r s a ↦ CartanCochain.ext (add_smul r s a.toAlt)
    zero_smul := fun a ↦ CartanCochain.ext (zero_smul ℝ a.toAlt) }
/-- Real inner-product core on `CartanCochain q ρ` scaled by `1 / q!`
(`\label{def:br-chc-cochain}`). -/
scoped instance innerCore : InnerProductSpace.Core ℝ (CartanCochain q ρ) where
  inner α β := ((q.factorial : ℝ)⁻¹) *
    ∑ J : Fin q → Fin (Module.finrank ℝ (SymLie 𝕜 N)),
      inner ℝ (α.toAlt (symBasis 𝕜 N ∘ J)) (β.toAlt (symBasis 𝕜 N ∘ J))
  conj_inner_symm α β := by
    simp only [conj_trivial]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ real_inner_comm _ _
  re_inner_nonneg α := mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ real_inner_self_nonneg)
  definite α hα := by
    change ((q.factorial : ℝ)⁻¹) * ∑ J, inner ℝ (α.toAlt (symBasis 𝕜 N ∘ J))
      (α.toAlt (symBasis 𝕜 N ∘ J)) = 0 at hα
    have hsum : ∑ J : Fin q → Fin (Module.finrank ℝ (SymLie 𝕜 N)),
        inner ℝ (α.toAlt (symBasis 𝕜 N ∘ J)) (α.toAlt (symBasis 𝕜 N ∘ J)) = 0 :=
      (mul_eq_zero.mp hα).resolve_left
        (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q)))
    have hzero : ∀ J, α.toAlt (symBasis 𝕜 N ∘ J) = 0 := fun J ↦
      inner_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
        fun _ _ ↦ real_inner_self_nonneg).mp hsum J (Finset.mem_univ J))
    ext v; change α.toAlt v = 0; rw [alt_expand_basis]
    exact Finset.sum_eq_zero fun J _ ↦ by rw [hzero J, smul_zero]
  add_left α β γ := by
    simp only [toAlt_add, add_apply, inner_add_left, Finset.sum_add_distrib, mul_add]
  smul_left α β r := by
    simp only [conj_trivial, toAlt_smul, smul_apply, real_inner_smul_left, ← Finset.mul_sum]; ring

/-- Normed group structure on `CartanCochain q ρ` (`\label{def:br-chc-cochain}`). -/
scoped instance : NormedAddCommGroup (CartanCochain q ρ) :=
  (innerCore (q := q) (ρ := ρ)).toNormedAddCommGroup
/-- Real inner-product space structure on `CartanCochain q ρ` (`\label{def:br-chc-cochain}`). -/
scoped instance : InnerProductSpace ℝ (CartanCochain q ρ) :=
  InnerProductSpace.ofCore (innerCore (q := q) (ρ := ρ)).toCore

theorem inner_def (α β : CartanCochain q ρ) :
    inner ℝ α β = ((q.factorial : ℝ)⁻¹) *
      ∑ J : Fin q → Fin (Module.finrank ℝ (SymLie 𝕜 N)),
        inner ℝ (α.toAlt (symBasis 𝕜 N ∘ J)) (β.toAlt (symBasis 𝕜 N ∘ J)) := rfl

theorem norm_sq_eq (α : CartanCochain q ρ) :
    ‖α‖ ^ 2 = ((q.factorial : ℝ)⁻¹) *
      ∑ J : Fin q → Fin (Module.finrank ℝ (SymLie 𝕜 N)),
        ‖α.toAlt (symBasis 𝕜 N ∘ J)‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_def]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ real_inner_self_eq_norm_sq _

theorem basis_norm_le (α : CartanCochain q ρ)
    (J : Fin q → Fin (Module.finrank ℝ (SymLie 𝕜 N))) :
    ‖α.toAlt (symBasis 𝕜 N ∘ J)‖ ≤ Real.sqrt (q.factorial : ℝ) * ‖α‖ := by
  have hfac : (0 : ℝ) < (q.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos q)
  have hsq : ‖α.toAlt (symBasis 𝕜 N ∘ J)‖ ^ 2 ≤ (Real.sqrt (q.factorial : ℝ) * ‖α‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hfac.le, norm_sq_eq, ← mul_assoc,
      mul_inv_cancel₀ hfac.ne', one_mul]
    exact Finset.single_le_sum
      (f := fun K : Fin q → Fin (Module.finrank ℝ (SymLie 𝕜 N)) ↦
        ‖α.toAlt (symBasis 𝕜 N ∘ K)‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ J)
  nlinarith [norm_nonneg (α.toAlt (symBasis 𝕜 N ∘ J)),
    mul_nonneg (Real.sqrt_nonneg (q.factorial : ℝ)) (norm_nonneg α)]

/-- Completeness of `CartanCochain q ρ` inherited from `W`. -/
scoped instance instCompleteSpaceCartanCochain [CompleteSpace W] :
    CompleteSpace (CartanCochain q ρ) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hJ_cau : ∀ J : Fin q → Fin (Module.finrank ℝ (SymLie 𝕜 N)),
      CauchySeq fun n ↦ (u n).toAlt (symBasis 𝕜 N ∘ J) := fun J ↦ by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    have hfac : (0 : ℝ) < Real.sqrt (q.factorial : ℝ) :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos q))
    obtain ⟨M, hM⟩ := hu (ε / Real.sqrt (q.factorial : ℝ)) (div_pos hε hfac)
    refine ⟨M, fun m hm n hn ↦ ?_⟩
    rw [dist_eq_norm]
    have hd : ‖u m - u n‖ < ε / Real.sqrt (q.factorial : ℝ) := by
      simpa [dist_eq_norm] using hM m hm n hn
    calc ‖(u m).toAlt (symBasis 𝕜 N ∘ J) - (u n).toAlt (symBasis 𝕜 N ∘ J)‖
        ≤ Real.sqrt (q.factorial : ℝ) * ‖u m - u n‖ := basis_norm_le (u m - u n) J
      _ < Real.sqrt (q.factorial : ℝ) * (ε / Real.sqrt (q.factorial : ℝ)) :=
          mul_lt_mul_of_pos_left hd hfac
      _ = ε := mul_div_cancel₀ ε hfac.ne'
  choose w hw using fun J ↦ cauchySeq_tendsto_of_complete (hJ_cau J)
  let F : (Fin q → SymLie 𝕜 N) → W := fun v ↦
    ∑ J : Fin q → Fin (Module.finrank ℝ (SymLie 𝕜 N)),
      (∏ i : Fin q, inner ℝ (symBasis 𝕜 N (J i)) (v i)) • w J
  have hF_lim : ∀ v : Fin q → SymLie 𝕜 N, Tendsto (fun n ↦ (u n).toAlt v) atTop (𝓝 (F v)) := by
    intro v
    have heq : (fun n ↦ (u n).toAlt v) = fun n ↦
        ∑ J : Fin q → Fin (Module.finrank ℝ (SymLie 𝕜 N)),
          (∏ i : Fin q, inner ℝ (symBasis 𝕜 N (J i)) (v i)) •
            (u n).toAlt (symBasis 𝕜 N ∘ J) := funext fun n ↦ alt_expand_basis (u n).toAlt v
    rw [heq]; exact tendsto_sum_finset fun J _ ↦ (hw J).const_smul _
  let altLim : AlternatingMap ℝ (SymLie 𝕜 N) W (Fin q) :=
    { toFun := F
      map_update_add' := @fun inst v i x y ↦ by
        obtain rfl : inst = instDecidableEqFin q := Subsingleton.elim _ _
        have h1 := hF_lim (Function.update v i (x + y))
        rw [show (fun n ↦ (u n).toAlt (Function.update v i (x + y))) =
            fun n ↦ (u n).toAlt (Function.update v i x) + (u n).toAlt (Function.update v i y) from
          funext fun n ↦ (u n).toAlt.map_update_add v i x y] at h1
        exact tendsto_nhds_unique h1 ((hF_lim _).add (hF_lim _))
      map_update_smul' := @fun inst v i c x ↦ by
        obtain rfl : inst = instDecidableEqFin q := Subsingleton.elim _ _
        have h1 := hF_lim (Function.update v i (c • x))
        rw [show (fun n ↦ (u n).toAlt (Function.update v i (c • x))) =
            fun n ↦ c • (u n).toAlt (Function.update v i x) from
          funext fun n ↦ (u n).toAlt.map_update_smul v i c x] at h1
        exact tendsto_nhds_unique h1 ((hF_lim _).const_smul c)
      map_eq_zero_of_eq' := fun v i j hv hij ↦ by
        have h1 := hF_lim v
        rw [show (fun n ↦ (u n).toAlt v) = fun _ ↦ (0 : W) from
          funext fun n ↦ (u n).toAlt.map_eq_zero_of_eq v hv hij] at h1
        exact tendsto_nhds_unique h1 tendsto_const_nhds }
  let α : CartanCochain q ρ :=
    ⟨altLim, fun k hk v ↦ by
      have h1 := hF_lim (fun i ↦ conjSym k hk (v i))
      rw [show (fun n ↦ (u n).toAlt (fun i ↦ conjSym k hk (v i))) =
          fun n ↦ ρ k ((u n).toAlt v) from funext fun n ↦ (u n).equivariant k hk v] at h1
      exact tendsto_nhds_unique h1 (((ρ k).continuous.tendsto (F v)).comp (hF_lim v))⟩
  refine ⟨α, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Tendsto (fun n ↦ ‖u n - α‖ ^ 2) atTop (𝓝 0) := by
    have hrew : (fun n ↦ ‖u n - α‖ ^ 2) = fun n ↦
        ((q.factorial : ℝ)⁻¹) * ∑ J : Fin q → Fin (Module.finrank ℝ (SymLie 𝕜 N)),
          ‖(u n).toAlt (symBasis 𝕜 N ∘ J) - w J‖ ^ 2 := funext fun n ↦ by
      rw [norm_sq_eq]; congr 1
      refine Finset.sum_congr rfl fun J _ ↦ ?_
      rw [toAlt_sub, sub_apply]
      change ‖(u n).toAlt (symBasis 𝕜 N ∘ J) - F (symBasis 𝕜 N ∘ J)‖ ^ 2 = _
      rw [tendsto_nhds_unique (hF_lim (symBasis 𝕜 N ∘ J)) (hw J)]
    rw [hrew]
    have hzero : ((q.factorial : ℝ)⁻¹) *
        ∑ _J : Fin q → Fin (Module.finrank ℝ (SymLie 𝕜 N)), (0 : ℝ) ^ 2 = 0 := by simp
    rw [← hzero]
    exact (tendsto_sum_finset fun J _ ↦
      (tendsto_iff_norm_sub_tendsto_zero.mp (hw J)).pow 2).const_mul _
  simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using
    (Real.continuous_sqrt.tendsto 0).comp hsq

end CartanCochain

open scoped CartanCochain

private theorem hasDerivAt_re_trace_conjSym_exp (A : SkewLie 𝕜 N) (X Y : SymLie 𝕜 N) :
    HasDerivAt (fun t : ℝ ↦ RCLike.re (Y.val *
      (conjSym (slExp (t • A).val (t • A).tr) (unitary_slExp (t • A)) X).val).trace)
      (inner ℝ Y (bracketKP A X)) 0 := by
  let Llin : Matrix (Fin N) (Fin N) 𝕜 →ₗ[ℝ] ℝ :=
    { toFun := fun M ↦ RCLike.re (Y.val * M).trace
      map_add' := fun M₁ M₂ ↦ by rw [Matrix.mul_add, Matrix.trace_add, map_add]
      map_smul' := fun r M ↦ by
        simp only [Matrix.mul_smul, Matrix.trace_smul, RCLike.real_smul_eq_coe_mul,
          RCLike.re_ofReal_mul, RingHom.id_apply, smul_eq_mul] }
  let L : Matrix (Fin N) (Fin N) 𝕜 →L[ℝ] ℝ :=
    Llin.mkContinuous ((N : ℝ) * ‖Y.val‖) fun M ↦ by
      rw [Real.norm_eq_abs]
      calc |RCLike.re (Y.val * M).trace|
          ≤ ‖(Y.val * M).trace‖ := RCLike.abs_re_le_norm _
        _ ≤ ∑ i : Fin N, ‖(Y.val * M) i i‖ := norm_sum_le _ _
        _ ≤ ∑ _i : Fin N, ‖Y.val * M‖ :=
            Finset.sum_le_sum fun i _ ↦ Matrix.norm_apply_le_linfty_opNorm (Y.val * M) i i
        _ = (N : ℝ) * ‖Y.val * M‖ := by simp
        _ ≤ (N : ℝ) * (‖Y.val‖ * ‖M‖) :=
            mul_le_mul_of_nonneg_left (norm_mul_le Y.val M) (Nat.cast_nonneg N)
        _ = ((N : ℝ) * ‖Y.val‖) * ‖M‖ := by ring
  have hcurve : (fun t : ℝ ↦ RCLike.re (Y.val *
      (conjSym (slExp (t • A).val (t • A).tr) (unitary_slExp (t • A)) X).val).trace) =
      fun t ↦ L (NormedSpace.exp (t • A.val) * X.val * NormedSpace.exp (t • (-A.val))) := by
    funext t
    change RCLike.re (Y.val * _).trace = RCLike.re (Y.val * _).trace
    rw [conjSym_val, slExp_val, SkewLie.val_smul, ← RCLike.real_smul_eq_coe_smul (K := 𝕜),
      ← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, star_trivial, A.skew, smul_neg]
  rw [hcurve]
  have h1 := hasDerivAt_exp_smul_const A.val (0 : ℝ)
  have h2 := hasDerivAt_exp_smul_const (-A.val) (0 : ℝ)
  have hprod := (h1.mul_const X.val).mul h2
  refine (L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hprod).congr_deriv ?_
  simp only [zero_smul, NormedSpace.exp_zero, Matrix.one_mul, Matrix.mul_one, Matrix.mul_neg]
  change RCLike.re (Y.val * (A.val * X.val + -(X.val * A.val))).trace =
    RCLike.re (Y.val * (bracketKP A X).val).trace
  rw [bracketKP_val, sub_eq_add_neg]

/-- Every `CartanCochain` automatically satisfies infinitesimal `K`-equivariance along every
`A ∈ SkewLie 𝕜 N` (`\label{lem:br-chc-kinf}`). -/
theorem hasLieDeriv_skew_of_cochain (α : CartanCochain q ρ) (A : SkewLie 𝕜 N)
    (v : Fin q → SymLie 𝕜 N) :
    HasLieDeriv ρ A.val A.tr (α.toAlt v)
      (∑ j : Fin q, α.toAlt (Function.update v j (bracketKP A (v j)))) := by
  let b := symBasis 𝕜 N
  change HasDerivAt (fun t : ℝ ↦
    ρ (slExp (t • A.val) (by rw [Matrix.trace_smul, A.tr, smul_zero])) (α.toAlt v)) _ 0
  have hsl : ∀ t : ℝ, slExp (t • A.val) (by rw [Matrix.trace_smul, A.tr, smul_zero]) =
      slExp (t • A).val (t • A).tr := fun t ↦ by
    ext i j; simp only [slExp_val, SkewLie.val_smul, ← RCLike.real_smul_eq_coe_smul (K := 𝕜)]
  have heq : (fun t : ℝ ↦
      ρ (slExp (t • A.val) (by rw [Matrix.trace_smul, A.tr, smul_zero])) (α.toAlt v)) =
      fun t ↦ ∑ J : Fin q → Fin (Module.finrank ℝ (SymLie 𝕜 N)),
        (∏ i : Fin q, RCLike.re ((b (J i)).val *
          (conjSym (slExp (t • A).val (t • A).tr) (unitary_slExp (t • A)) (v i)).val).trace) •
          α.toAlt (b ∘ J) := funext fun t ↦ by
    rw [hsl t, ← α.equivariant (slExp (t • A).val (t • A).tr) (unitary_slExp (t • A)) v,
      alt_expand_basis]
    rfl
  rw [heq]
  have hprod : ∀ J : Fin q → Fin (Module.finrank ℝ (SymLie 𝕜 N)),
      HasDerivAt (fun t : ℝ ↦ ∏ i : Fin q, RCLike.re ((b (J i)).val *
        (conjSym (slExp (t • A).val (t • A).tr) (unitary_slExp (t • A)) (v i)).val).trace)
        (∑ j : Fin q, (∏ i ∈ Finset.univ.erase j, inner ℝ (b (J i)) (v i)) *
          inner ℝ (b (J j)) (bracketKP A (v j))) 0 := fun J ↦ by
    have hp := hasDerivAt_finset_prod Finset.univ
      (fun (i : Fin q) (t : ℝ) ↦ RCLike.re ((b (J i)).val *
        (conjSym (slExp (t • A).val (t • A).tr) (unitary_slExp (t • A)) (v i)).val).trace)
      (fun i ↦ inner ℝ (b (J i)) (bracketKP A (v i)))
      (fun i _ ↦ hasDerivAt_re_trace_conjSym_exp A (v i) (b (J i)))
    refine hp.congr_deriv (Finset.sum_congr rfl fun j _ ↦ ?_)
    congr 1; refine Finset.prod_congr rfl fun i _ ↦ ?_
    have h0 : (conjSym (slExp ((0 : ℝ) • A).val ((0 : ℝ) • A).tr)
        (unitary_slExp ((0 : ℝ) • A)) (v i)).val = (v i).val := by
      rw [conjSym_val, slExp_val, zero_smul, SkewLie.val_zero, NormedSpace.exp_zero,
        Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    rw [h0]; rfl
  refine (HasDerivAt.fun_sum (u := Finset.univ)
    (fun J _ ↦ (hprod J).smul_const (α.toAlt (b ∘ J)))).congr_deriv ?_
  symm
  calc ∑ j : Fin q, α.toAlt (Function.update v j (bracketKP A (v j)))
      = ∑ j : Fin q, ∑ J : Fin q → Fin (Module.finrank ℝ (SymLie 𝕜 N)),
          (∏ i : Fin q, inner ℝ (b (J i)) (Function.update v j (bracketKP A (v j)) i)) •
            α.toAlt (b ∘ J) := Finset.sum_congr rfl fun j _ ↦ alt_expand_basis α.toAlt _
    _ = ∑ J : Fin q → Fin (Module.finrank ℝ (SymLie 𝕜 N)), ∑ j : Fin q,
          (∏ i : Fin q, inner ℝ (b (J i)) (Function.update v j (bracketKP A (v j)) i)) •
            α.toAlt (b ∘ J) := Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun J _ ↦ ?_
        rw [← Finset.sum_smul]; congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), Function.update_self, mul_comm]
        congr 1
        exact Finset.prod_congr rfl fun i hi ↦ by
          rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]

/-! ### 2. Differentiable & Smooth Cochains, `cartanDeriv`, `cartanCoderiv`, and `d² = 0` -/

/-- A cochain `α` is `C^1` (`IsDiffCochain`) if every value `α.toAlt v` is a `C^1` vector for `ρ`
(`\label{def:br-chc-cochain}`). -/
@[expose]
def IsDiffCochain (ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W)
    (α : CartanCochain q ρ) : Prop :=
  ∀ v : Fin q → SymLie 𝕜 N, IsDiffVec ρ (α.toAlt v)

/-- A cochain `α` is Gårding smooth (`IsSmoothCochain`) if every value lies in `gardingSub μ ρ`
(`\label{def:br-chc-cochain}`). -/
@[expose]
def IsSmoothCochain [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜))
    (ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W)
    (α : CartanCochain q ρ) : Prop :=
  ∀ v : Fin q → SymLie 𝕜 N, α.toAlt v ∈ gardingSub μ ρ

private lemma isDiffVec_sum {ι : Type*} (s : Finset ι) (F : ι → W)
    (hF : ∀ i ∈ s, IsDiffVec ρ (F i)) : IsDiffVec ρ (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isDiffVec_zero ρ
  | insert i t hit ih =>
      rw [Finset.sum_insert hit]
      exact isDiffVec_add (hF i (Finset.mem_insert_self i t))
        (ih fun j hj ↦ hF j (Finset.mem_insert_of_mem hj))
theorem isDiffCochain_iff_basis (α : CartanCochain q ρ) :
    IsDiffCochain ρ α ↔ ∀ J : Fin q → Fin (Module.finrank ℝ (SymLie 𝕜 N)),
      IsDiffVec ρ (α.toAlt (symBasis 𝕜 N ∘ J)) :=
  ⟨fun h J ↦ h _, fun h v ↦ by
    rw [alt_expand_basis]; exact isDiffVec_sum Finset.univ _ fun J _ ↦ isDiffVec_smul _ (h J)⟩
theorem isSmoothCochain_iff_basis [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) (α : CartanCochain q ρ) :
    IsSmoothCochain μ ρ α ↔ ∀ J : Fin q → Fin (Module.finrank ℝ (SymLie 𝕜 N)),
      α.toAlt (symBasis 𝕜 N ∘ J) ∈ gardingSub μ ρ :=
  ⟨fun h J ↦ h _, fun h v ↦ by
    rw [alt_expand_basis]; exact Submodule.sum_mem _ fun J _ ↦ Submodule.smul_mem _ _ (h J)⟩
theorem isSmoothCochain_isDiff [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) [μ.IsHaarMeasure]
    [CompleteSpace W] (hunit : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous)
    {α : CartanCochain q ρ} (hα : IsSmoothCochain μ ρ α) :
    IsDiffCochain ρ α := fun v ↦ garding_isDiffVec μ hunit hsc (hα v)
theorem lieDeriv_congr {X Y : Matrix (Fin N) (Fin N) 𝕜} (hXY : X = Y)
    {hX : X.trace = 0} {hY : Y.trace = 0} (v : W) :
    lieDeriv ρ X hX v = lieDeriv ρ Y hY v := by subst hXY; rfl
theorem lieDeriv_vec_add {Y : Matrix (Fin N) (Fin N) 𝕜} {hY : Y.trace = 0}
    {v₁ v₂ : W} (h₁ : IsDiffVec ρ v₁) (h₂ : IsDiffVec ρ v₂) :
    lieDeriv ρ Y hY (v₁ + v₂) = lieDeriv ρ Y hY v₁ + lieDeriv ρ Y hY v₂ :=
  (hasLieDeriv_add (isDiffVec_hasDeriv h₁ Y hY) (isDiffVec_hasDeriv h₂ Y hY)).eq_lieDeriv
theorem lieDeriv_vec_smul {Y : Matrix (Fin N) (Fin N) 𝕜} {hY : Y.trace = 0}
    (c : ℝ) {v : W} (hv : IsDiffVec ρ v) :
    lieDeriv ρ Y hY (c • v) = c • lieDeriv ρ Y hY v :=
  (hasLieDeriv_smul c (isDiffVec_hasDeriv hv Y hY)).eq_lieDeriv
theorem lieDeriv_vec_zero {Y : Matrix (Fin N) (Fin N) 𝕜} {hY : Y.trace = 0} :
    lieDeriv ρ Y hY (0 : W) = 0 := (hasLieDeriv_zero ρ Y hY).eq_lieDeriv
theorem lieDeriv_vec_neg {Y : Matrix (Fin N) (Fin N) 𝕜} {hY : Y.trace = 0}
    {v : W} (hv : IsDiffVec ρ v) : lieDeriv ρ Y hY (-v) = -lieDeriv ρ Y hY v := by
  rw [← neg_one_smul ℝ v, lieDeriv_vec_smul (-1) hv, neg_one_smul]

theorem lieDeriv_vec_sum {ι : Type*} (s : Finset ι) {Y : Matrix (Fin N) (Fin N) 𝕜}
    {hY : Y.trace = 0} (F : ι → W) (hF : ∀ i ∈ s, IsDiffVec ρ (F i)) :
    lieDeriv ρ Y hY (∑ i ∈ s, F i) = ∑ i ∈ s, lieDeriv ρ Y hY (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [lieDeriv_vec_zero]
  | insert i t hit ih =>
      rw [Finset.sum_insert hit, Finset.sum_insert hit,
        lieDeriv_vec_add (hF i (Finset.mem_insert_self i t))
          (isDiffVec_sum t F fun j hj ↦ hF j (Finset.mem_insert_of_mem hj)),
        ih fun j hj ↦ hF j (Finset.mem_insert_of_mem hj)]

theorem lieDeriv_mat_sum {ι : Type*} (s : Finset ι) {v : W} (hv : IsDiffVec ρ v)
    (Y : ι → Matrix (Fin N) (Fin N) 𝕜) (hY : ∀ i, (Y i).trace = 0) :
    lieDeriv ρ (∑ i ∈ s, Y i)
      (by rw [Matrix.trace_sum]; exact Finset.sum_eq_zero fun i _ ↦ hY i) v =
      ∑ i ∈ s, lieDeriv ρ (Y i) (hY i) v := by
  obtain ⟨L, hL⟩ := hv
  rw [(hL _ _).eq_lieDeriv, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (hL (Y i) (hY i)).eq_lieDeriv.symm

private lemma unitary_inv_eq_conjTranspose (k : Matrix.SpecialLinearGroup (Fin N) 𝕜)
    (hk : k.1ᴴ * k.1 = 1) : k⁻¹.1 = k.1ᴴ := by
  calc k⁻¹.1 = 1 * k⁻¹.1 := (Matrix.one_mul _).symm
    _ = (k.1ᴴ * k.1) * k⁻¹.1 := by rw [hk]
    _ = k.1ᴴ * (k.1 * k⁻¹.1) := Matrix.mul_assoc _ _ _
    _ = k.1ᴴ := by
          rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
            Matrix.SpecialLinearGroup.coe_one, Matrix.mul_one]

theorem lieDeriv_conjSym (k : Matrix.SpecialLinearGroup (Fin N) 𝕜) (hk : k.1ᴴ * k.1 = 1)
    (X : SymLie 𝕜 N) {v : W} (hv : IsDiffVec ρ v) :
    lieDeriv ρ (conjSym k hk X).val (conjSym k hk X).tr (ρ k v) =
      ρ k (lieDeriv ρ X.val X.tr v) := by
  rw [(hasLieDeriv_conj k (conjSym k hk X).val (conjSym k hk X).tr
    (isDiffVec_hasDeriv hv _ (trace_conj_zero k (conjSym k hk X).tr))).eq_lieDeriv]
  congr 1
  have hmat : k⁻¹.1 * (conjSym k hk X).val * k.1 = X.val := by
    rw [unitary_inv_eq_conjTranspose k hk, conjSym_val]
    calc k.1ᴴ * (k.1 * X.val * k.1ᴴ) * k.1
        = (k.1ᴴ * k.1) * X.val * (k.1ᴴ * k.1) := by simp only [Matrix.mul_assoc]
      _ = X.val := by rw [hk, Matrix.one_mul, Matrix.mul_one]
  exact lieDeriv_congr hmat v

private lemma update_comp_succAbove_self {α : Type*} {q : ℕ} (v : Fin (q + 1) → α)
    (i : Fin (q + 1)) (z : α) : Function.update v i z ∘ i.succAbove = v ∘ i.succAbove :=
  funext fun j ↦ by simp only [Function.comp_apply, Function.update_of_ne (Fin.succAbove_ne i j)]

private lemma update_comp_succAbove_ne {α : Type*} {q : ℕ} (v : Fin (q + 1) → α)
    {i k : Fin (q + 1)} {j : Fin q} (hj : i.succAbove j = k) (z : α) :
    Function.update v k z ∘ i.succAbove = Function.update (v ∘ i.succAbove) j z := funext fun r ↦ by
  simp only [Function.comp_apply]
  by_cases hrj : r = j
  · subst hrj; rw [hj, Function.update_self, Function.update_self]
  · rw [Function.update_of_ne hrj, Function.update_of_ne fun h ↦
      hrj (Fin.succAbove_right_injective (h.trans hj.symm))]; rfl

/-- Exterior derivative `cartanDeriv ρ α hα : CartanCochain (q + 1) ρ` for a `C^1` cochain `α`
(`\label{def:br-chc-deriv}`). -/
def cartanDeriv (ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W)
    (α : CartanCochain q ρ) (hα : IsDiffCochain ρ α) : CartanCochain (q + 1) ρ where
  toAlt :=
    { toFun := fun v ↦
        ∑ i : Fin (q + 1), ((-1 : ℝ) ^ i.val) •
          lieDeriv ρ (v i).val (v i).tr (α.toAlt (v ∘ i.succAbove))
      map_update_add' := @fun inst v k x y ↦ by
        obtain rfl : inst = instDecidableEqFin (q + 1) := Subsingleton.elim _ _
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hik : i = k
        · subst hik
          simp only [Function.update_self, update_comp_succAbove_self]
          rw [(lieDeriv_congr (hX := (x + y).tr) (SymLie.val_add x y) _).trans
            (lieDeriv_mat_add (hα _) x.tr y.tr), smul_add]
        · obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq (Ne.symm hik)
          rw [Function.update_of_ne hik, Function.update_of_ne hik, Function.update_of_ne hik,
            update_comp_succAbove_ne v hj, update_comp_succAbove_ne v hj,
            update_comp_succAbove_ne v hj, AlternatingMap.map_update_add,
            lieDeriv_vec_add (hα _) (hα _), smul_add]
      map_update_smul' := @fun inst v k c x ↦ by
        obtain rfl : inst = instDecidableEqFin (q + 1) := Subsingleton.elim _ _
        simp only [RingHom.id_apply]; rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hik : i = k
        · subst hik
          simp only [Function.update_self, update_comp_succAbove_self]
          rw [(lieDeriv_congr (hX := (c • x).tr) (show (c • x).val = c • x.val by
            rw [SymLie.val_smul, ← RCLike.real_smul_eq_coe_smul (K := 𝕜)]) _).trans
            (lieDeriv_mat_smul (hα _) c x.tr), smul_comm]
        · obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq (Ne.symm hik)
          rw [Function.update_of_ne hik, Function.update_of_ne hik,
            update_comp_succAbove_ne v hj, update_comp_succAbove_ne v hj,
            AlternatingMap.map_update_smul, lieDeriv_vec_smul c (hα _), smul_comm]
      map_eq_zero_of_eq' := fun v i j hv hij ↦ by
        wlog hlt : i < j generalizing i j
        · exact this j i hv.symm hij.symm (lt_of_le_of_ne (le_of_not_gt hlt) hij.symm)
        have hsplit : ∑ k : Fin (q + 1), ((-1 : ℝ) ^ k.val) •
              lieDeriv ρ (v k).val (v k).tr (α.toAlt (v ∘ k.succAbove)) =
            ((-1 : ℝ) ^ i.val) • lieDeriv ρ (v i).val (v i).tr (α.toAlt (v ∘ i.succAbove)) +
            ((-1 : ℝ) ^ j.val) • lieDeriv ρ (v j).val (v j).tr (α.toAlt (v ∘ j.succAbove)) +
            ∑ k ∈ (Finset.univ.erase i).erase j, ((-1 : ℝ) ^ k.val) •
              lieDeriv ρ (v k).val (v k).tr (α.toAlt (v ∘ k.succAbove)) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
          abel
        rw [hsplit]
        have hrest : ∑ k ∈ (Finset.univ.erase i).erase j, ((-1 : ℝ) ^ k.val) •
            lieDeriv ρ (v k).val (v k).tr (α.toAlt (v ∘ k.succAbove)) = 0 := by
          refine Finset.sum_eq_zero fun k hk ↦ ?_
          have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
          have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          obtain ⟨i', hi'⟩ := Fin.exists_succAbove_eq hki.symm
          obtain ⟨j', hj'⟩ := Fin.exists_succAbove_eq hkj.symm
          have hne' : i' ≠ j' := fun h ↦ hij (hi'.symm.trans (by rw [h]; exact hj'))
          rw [α.toAlt.map_eq_zero_of_eq (v ∘ k.succAbove)
            (by simp only [Function.comp_apply, hi', hj', hv]) hne', lieDeriv_vec_zero, smul_zero]
        rw [hrest, add_zero, succAbove_comp_cycleDown_of_eq v hlt hv, AlternatingMap.map_perm,
          Units.smul_def, ← Int.cast_smul_eq_zsmul ℝ, lieDeriv_vec_smul _ (hα _), smul_smul, ← hv,
          sign_cycleDown]
        have hs : ((-1 : ℝ) ^ j.val) * ((-1 : ℝ) ^ (j.val - 1 - i.val)) = -((-1 : ℝ) ^ i.val) := by
          rw [← pow_add,
            show j.val + (j.val - 1 - i.val) = i.val + 1 + 2 * (j.val - 1 - i.val) by omega,
            pow_add, pow_mul, show (-1 : ℝ) ^ 2 = 1 by norm_num, one_pow, mul_one, pow_succ]
          ring
        rw [hs, neg_smul, add_neg_cancel] }
  equivariant k hk v := by
    change ∑ i : Fin (q + 1), ((-1 : ℝ) ^ i.val) •
        lieDeriv ρ (conjSym k hk (v i)).val (conjSym k hk (v i)).tr
          (α.toAlt (fun r ↦ conjSym k hk ((v ∘ i.succAbove) r))) =
      ρ k (∑ i : Fin (q + 1), ((-1 : ℝ) ^ i.val) •
        lieDeriv ρ (v i).val (v i).tr (α.toAlt (v ∘ i.succAbove)))
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, α.equivariant k hk (v ∘ i.succAbove), lieDeriv_conjSym k hk (v i) (hα _)]

@[simp]
theorem cartanDeriv_apply (α : CartanCochain q ρ) (hα : IsDiffCochain ρ α)
    (v : Fin (q + 1) → SymLie 𝕜 N) :
    (cartanDeriv ρ α hα).toAlt v =
      ∑ i : Fin (q + 1), ((-1 : ℝ) ^ i.val) •
        lieDeriv ρ (v i).val (v i).tr (α.toAlt (v ∘ i.succAbove)) := by
  unfold cartanDeriv; rfl

private lemma conjSym_inner (k : Matrix.SpecialLinearGroup (Fin N) 𝕜) (hk : k.1ᴴ * k.1 = 1)
    (X Y : SymLie 𝕜 N) :
    inner ℝ (conjSym k hk X) (conjSym k hk Y) = inner ℝ X Y := by
  simp only [SymLie.inner_def, conjSym_val]
  have h1 : (k.1 * X.val * k.1ᴴ) * (k.1 * Y.val * k.1ᴴ) = k.1 * (X.val * Y.val) * k.1ᴴ := by
    calc (k.1 * X.val * k.1ᴴ) * (k.1 * Y.val * k.1ᴴ)
        = k.1 * X.val * (k.1ᴴ * k.1) * Y.val * k.1ᴴ := by simp only [Matrix.mul_assoc]
      _ = k.1 * (X.val * Y.val) * k.1ᴴ := by rw [hk, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [h1, Matrix.trace_mul_comm (k.1 * (X.val * Y.val)) k.1ᴴ, ← Matrix.mul_assoc, hk,
    Matrix.one_mul]

private lemma sum_bilin_conjSym (k : Matrix.SpecialLinearGroup (Fin N) 𝕜) (hk : k.1ᴴ * k.1 = 1)
    (Φ : SymLie 𝕜 N →ₗ[ℝ] SymLie 𝕜 N →ₗ[ℝ] W) :
    ∑ a : Fin (Module.finrank ℝ (SymLie 𝕜 N)),
      Φ (conjSym k hk (symBasis 𝕜 N a)) (conjSym k hk (symBasis 𝕜 N a)) =
    ∑ a : Fin (Module.finrank ℝ (SymLie 𝕜 N)), Φ (symBasis 𝕜 N a) (symBasis 𝕜 N a) := by
  let b := symBasis 𝕜 N
  have hk_mul : k.1 * k.1ᴴ = 1 := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp hk
  have hk_inv : k⁻¹.1ᴴ * k⁻¹.1 = 1 := by
    rw [unitary_inv_eq_conjTranspose k hk, Matrix.conjTranspose_conjTranspose]; exact hk_mul
  have hexp : ∀ a, conjSym k hk (b a) = ∑ c, inner ℝ (b c) (conjSym k hk (b a)) • b c :=
    fun a ↦ (b.sum_repr' (conjSym k hk (b a))).symm
  have hinner_adj : ∀ c a, inner ℝ (b c) (conjSym k hk (b a)) =
      inner ℝ (conjSym k⁻¹ hk_inv (b c)) (b a) := fun c a ↦ by
    rw [← conjSym_inner k hk (conjSym k⁻¹ hk_inv (b c)) (b a)]
    congr 1; ext i j
    rw [conjSym_val, conjSym_val, unitary_inv_eq_conjTranspose k hk,
      Matrix.conjTranspose_conjTranspose]
    have hmul : k.1 * (k.1ᴴ * (b c).val * k.1) * k.1ᴴ = (b c).val := by
      calc k.1 * (k.1ᴴ * (b c).val * k.1) * k.1ᴴ
          = (k.1 * k.1ᴴ) * (b c).val * (k.1 * k.1ᴴ) := by simp only [Matrix.mul_assoc]
        _ = (b c).val := by rw [hk_mul, Matrix.one_mul, Matrix.mul_one]
    exact (congrFun (congrFun hmul i) j).symm
  calc ∑ a, Φ (conjSym k hk (b a)) (conjSym k hk (b a))
      = ∑ a, ∑ c, ∑ d, (inner ℝ (b c) (conjSym k hk (b a)) *
          inner ℝ (b d) (conjSym k hk (b a))) • Φ (b c) (b d) := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        conv_lhs => arg 1; arg 2; rw [hexp a]
        rw [map_sum, LinearMap.sum_apply]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [map_smul, LinearMap.smul_apply]
        conv_lhs => arg 2; arg 2; rw [hexp a]
        rw [map_sum, Finset.smul_sum]
        exact Finset.sum_congr rfl fun d _ ↦ by rw [map_smul, smul_smul]
    _ = ∑ c, ∑ d, (∑ a, inner ℝ (conjSym k⁻¹ hk_inv (b c)) (b a) *
          inner ℝ (b a) (conjSym k⁻¹ hk_inv (b d))) • Φ (b c) (b d) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        rw [Finset.sum_smul]
        exact Finset.sum_congr rfl fun a _ ↦ by
          rw [hinner_adj c a, hinner_adj d a, real_inner_comm (conjSym k⁻¹ hk_inv (b d))]
    _ = ∑ c, ∑ d, (if c = d then (1 : ℝ) else 0) • Φ (b c) (b d) := by
        refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
        rw [b.sum_inner_mul_inner, conjSym_inner k⁻¹ hk_inv,
          orthonormal_iff_ite.mp b.orthonormal c d]
    _ = ∑ c, Φ (b c) (b c) := by
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [Finset.sum_eq_single c]
        · simp
        · intro d _ hdc; simp [Ne.symm hdc]
        · intro h; exact absurd (Finset.mem_univ c) h

/-- Formal adjoint codifferential `cartanCoderiv ρ β hβ : CartanCochain q ρ` for a `C^1` cochain
`β : CartanCochain (q + 1) ρ` (`\label{def:br-chc-deriv}`). -/
def cartanCoderiv (ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W)
    (β : CartanCochain (q + 1) ρ) (hβ : IsDiffCochain ρ β) : CartanCochain q ρ where
  toAlt :=
    { toFun := fun v ↦
        -∑ a : Fin (Module.finrank ℝ (SymLie 𝕜 N)),
          lieDeriv ρ (symBasis 𝕜 N a).val (symBasis 𝕜 N a).tr
            (β.toAlt (Fin.cons (symBasis 𝕜 N a) v))
      map_update_add' := @fun inst v i x y ↦ by
        obtain rfl : inst = instDecidableEqFin q := Subsingleton.elim _ _
        rw [← neg_add, ← Finset.sum_add_distrib]; congr 1
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [cons_update_eq_update_succ, cons_update_eq_update_succ, cons_update_eq_update_succ,
          AlternatingMap.map_update_add, lieDeriv_vec_add (hβ _) (hβ _)]
      map_update_smul' := @fun inst v i c x ↦ by
        obtain rfl : inst = instDecidableEqFin q := Subsingleton.elim _ _
        simp only [RingHom.id_apply]; rw [smul_neg, Finset.smul_sum]; congr 1
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [cons_update_eq_update_succ, cons_update_eq_update_succ,
          AlternatingMap.map_update_smul, lieDeriv_vec_smul c (hβ _)]
      map_eq_zero_of_eq' := fun v i j hv hij ↦ by
        rw [neg_eq_zero]; refine Finset.sum_eq_zero fun a _ ↦ ?_
        rw [β.toAlt.map_eq_zero_of_eq _ (i := i.succ) (j := j.succ) (by simpa using hv)
          ((Fin.succ_injective _).ne hij), lieDeriv_vec_zero] }
  equivariant k hk v := by
    change -(∑ a, lieDeriv ρ (symBasis 𝕜 N a).val (symBasis 𝕜 N a).tr
        (β.toAlt (Fin.cons (symBasis 𝕜 N a) (fun i ↦ conjSym k hk (v i))))) =
      ρ k (-(∑ a, lieDeriv ρ (symBasis 𝕜 N a).val (symBasis 𝕜 N a).tr
        (β.toAlt (Fin.cons (symBasis 𝕜 N a) v))))
    rw [map_neg, map_sum]; congr 1
    let Φ : SymLie 𝕜 N →ₗ[ℝ] SymLie 𝕜 N →ₗ[ℝ] W :=
      { toFun := fun X ↦
          { toFun := fun Y ↦ lieDeriv ρ X.val X.tr
              (β.toAlt (Fin.cons Y (fun i ↦ conjSym k hk (v i))))
            map_add' := fun Y₁ Y₂ ↦ by
              rw [cons_eq_update_zero _ (Y₁ + Y₂), cons_eq_update_zero _ Y₁,
                cons_eq_update_zero _ Y₂, AlternatingMap.map_update_add,
                lieDeriv_vec_add (hβ _) (hβ _)]
            map_smul' := fun c Y ↦ by
              simp only [RingHom.id_apply]
              rw [cons_eq_update_zero _ (c • Y), cons_eq_update_zero _ Y,
                AlternatingMap.map_update_smul, lieDeriv_vec_smul c (hβ _)] }
        map_add' := fun X₁ X₂ ↦ LinearMap.ext fun Y ↦
          (lieDeriv_congr (hX := (X₁ + X₂).tr) (SymLie.val_add X₁ X₂) _).trans
            (lieDeriv_mat_add (hβ _) X₁.tr X₂.tr)
        map_smul' := fun c X ↦ LinearMap.ext fun Y ↦
          (lieDeriv_congr (hX := (c • X).tr) (show (c • X).val = c • X.val by
            rw [SymLie.val_smul, ← RCLike.real_smul_eq_coe_smul (K := 𝕜)]) _).trans
            (lieDeriv_mat_smul (hβ _) c X.tr) }
    change ∑ a, Φ (symBasis 𝕜 N a) (symBasis 𝕜 N a) = _
    rw [← sum_bilin_conjSym k hk Φ]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    change lieDeriv ρ (conjSym k hk (symBasis 𝕜 N a)).val (conjSym k hk (symBasis 𝕜 N a)).tr
        (β.toAlt (Fin.cons (conjSym k hk (symBasis 𝕜 N a)) (fun i ↦ conjSym k hk (v i)))) = _
    have hcons : (Fin.cons (conjSym k hk (symBasis 𝕜 N a)) (fun i ↦ conjSym k hk (v i)) :
        Fin (q + 1) → SymLie 𝕜 N) =
        fun r ↦ conjSym k hk ((Fin.cons (symBasis 𝕜 N a) v : Fin (q + 1) → SymLie 𝕜 N) r) := by
      funext r; rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨s, rfl⟩ <;> simp
    rw [hcons, β.equivariant k hk, lieDeriv_conjSym k hk (symBasis 𝕜 N a) (hβ _)]

@[simp]
theorem cartanCoderiv_apply (β : CartanCochain (q + 1) ρ) (hβ : IsDiffCochain ρ β)
    (v : Fin q → SymLie 𝕜 N) :
    (cartanCoderiv ρ β hβ).toAlt v =
      -∑ a : Fin (Module.finrank ℝ (SymLie 𝕜 N)),
        lieDeriv ρ (symBasis 𝕜 N a).val (symBasis 𝕜 N a).tr
          (β.toAlt (Fin.cons (symBasis 𝕜 N a) v)) := by
  unfold cartanCoderiv; rfl

/-- Adjointness `⟪cartanDeriv ρ α hα, β⟫ = ⟪α, cartanCoderiv ρ β hβ⟫`
(`\label{prop:br-chc-adj}`). -/
theorem inner_cartanDeriv_eq_cartanCoderiv (hunit : ρ.IsUnitary)
    (α : CartanCochain q ρ) (hα : IsDiffCochain ρ α)
    (β : CartanCochain (q + 1) ρ) (hβ : IsDiffCochain ρ β) :
    inner ℝ (cartanDeriv ρ α hα) β = inner ℝ α (cartanCoderiv ρ β hβ) := by
  let b := symBasis 𝕜 N
  rw [CartanCochain.inner_def, CartanCochain.inner_def]
  have hterm : ∀ i : Fin (q + 1),
      ∑ J : Fin (q + 1) → Fin (Module.finrank ℝ (SymLie 𝕜 N)),
        ((-1 : ℝ) ^ i.val) * inner ℝ
          (lieDeriv ρ (b (J i)).val (b (J i)).tr (α.toAlt (b ∘ J ∘ i.succAbove)))
          (β.toAlt (b ∘ J)) =
      ∑ K : Fin q → Fin (Module.finrank ℝ (SymLie 𝕜 N)),
        inner ℝ (α.toAlt (b ∘ K))
          (-∑ a : Fin (Module.finrank ℝ (SymLie 𝕜 N)),
            lieDeriv ρ (b a).val (b a).tr (β.toAlt (Fin.cons (b a) (b ∘ K)))) := fun i ↦ by
    let e := splitFinEquiv (ι := Fin (Module.finrank ℝ (SymLie 𝕜 N))) i
    rw [← e.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun K _ ↦ ?_
    rw [inner_neg_right, inner_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    obtain ⟨hJe1, hJe2⟩ := splitFinEquiv_symm_apply i a K
    have hcons : β.toAlt (Fin.cons (b a) (b ∘ K)) =
        ((-1 : ℝ) ^ i.val) • β.toAlt (b ∘ e.symm (a, K)) := by
      have h1 := alt_cons_succAbove β.toAlt (b ∘ e.symm (a, K)) i (b a)
      have h2 : (b ∘ e.symm (a, K)) ∘ i.succAbove = b ∘ K := by rw [Function.comp_assoc, hJe2]
      have h3 : Function.update (b ∘ e.symm (a, K)) i (b a) = b ∘ e.symm (a, K) := funext fun r ↦ by
        by_cases hr : r = i
        · subst hr; simp [Function.comp_apply, e, hJe1]
        · simp [Function.update_of_ne hr]
      rw [h2, h3] at h1; exact h1
    have hskew := hasLieDeriv_skew hunit
      (isDiffVec_hasDeriv (hα (b ∘ K)) (b a).val (b a).tr)
      (isDiffVec_hasDeriv (hβ (Fin.cons (b a) (b ∘ K))) (b a).val (b a).tr)
    have hld : lieDeriv ρ (b (e.symm (a, K) i)).val (b (e.symm (a, K) i)).tr
        (α.toAlt (b ∘ e.symm (a, K) ∘ i.succAbove)) =
        lieDeriv ρ (b a).val (b a).tr (α.toAlt (b ∘ K)) := by
      rw [show b ∘ e.symm (a, K) ∘ i.succAbove = b ∘ K by rw [hJe2]]
      exact lieDeriv_congr (congrArg (fun idx ↦ (b idx).val) hJe1) _
    rw [hld, ← real_inner_smul_right, ← hcons]; linarith
  have hsum : ∑ J : Fin (q + 1) → Fin (Module.finrank ℝ (SymLie 𝕜 N)),
        inner ℝ ((cartanDeriv ρ α hα).toAlt (b ∘ J)) (β.toAlt (b ∘ J)) =
      ∑ i : Fin (q + 1), ∑ J : Fin (q + 1) → Fin (Module.finrank ℝ (SymLie 𝕜 N)),
        ((-1 : ℝ) ^ i.val) * inner ℝ
          (lieDeriv ρ (b (J i)).val (b (J i)).tr (α.toAlt (b ∘ J ∘ i.succAbove)))
          (β.toAlt (b ∘ J)) := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun J _ ↦ ?_
    rw [cartanDeriv_apply, sum_inner]
    exact Finset.sum_congr rfl fun i _ ↦ real_inner_smul_left _ _ _
  rw [hsum]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    cartanCoderiv_apply]
  rw [← mul_assoc]; congr 1
  rw [Nat.factorial_succ, Nat.cast_mul, mul_inv, mul_comm ((q + 1 : ℕ) : ℝ)⁻¹, mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero q)), mul_one]

/-- Smoothness preservation for `cartanDeriv` on `gardingSub` (`\label{prop:br-chc-kuga}`). -/
theorem isSmoothCochain_cartanDeriv
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) [μ.IsHaarMeasure]
    [CompleteSpace W] (hunit : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous)
    {α : CartanCochain q ρ} (hα : IsSmoothCochain μ ρ α) :
    IsSmoothCochain μ ρ (cartanDeriv ρ α (isSmoothCochain_isDiff μ hunit hsc hα)) := fun v ↦ by
  rw [cartanDeriv_apply]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
    (garding_lieDeriv μ hunit hsc (v i).val (v i).tr (hα _))

/-- Smoothness preservation for `cartanCoderiv` on `gardingSub` (`\label{prop:br-chc-kuga}`). -/
theorem isSmoothCochain_cartanCoderiv
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) [μ.IsHaarMeasure]
    [CompleteSpace W] (hunit : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous)
    {β : CartanCochain (q + 1) ρ} (hβ : IsSmoothCochain μ ρ β) :
    IsSmoothCochain μ ρ (cartanCoderiv ρ β (isSmoothCochain_isDiff μ hunit hsc hβ)) := fun v ↦ by
  rw [cartanCoderiv_apply]
  exact Submodule.neg_mem _ (Submodule.sum_mem _ fun a _ ↦
    garding_lieDeriv μ hunit hsc (symBasis 𝕜 N a).val (symBasis 𝕜 N a).tr (hβ _))

private lemma matrix_jacobi (A B C : Matrix (Fin N) (Fin N) 𝕜) :
    ((B * A - A * B) * C - C * (B * A - A * B)) -
    ((C * A - A * C) * B - B * (C * A - A * C)) +
    ((C * B - B * C) * A - A * (C * B - B * C)) = 0 := by
  noncomm_ring

private lemma succAbove_comp_succAbove_of_lt {n : ℕ} {a b : Fin (n + 2)} (hab : a < b) :
    a.succAbove ∘ (⟨b.val - 1, by omega⟩ : Fin (n + 1)).succAbove =
      b.succAbove ∘ (⟨a.val, by omega⟩ : Fin (n + 1)).succAbove := by
  funext k; apply Fin.ext
  have hab' := Fin.lt_def.mp hab
  simp only [Function.comp_apply, val_succAbove_eq]; split_ifs <;> omega

/-- Exact cochain condition `d(d α) = 0` on Gårding smooth relative cochains
(`\label{prop:br-chc-dsq}`). -/
theorem cartanDeriv_cartanDeriv
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) [μ.IsHaarMeasure]
    [CompleteSpace W] (hunit : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous)
    (α : CartanCochain q ρ) (hα : IsSmoothCochain μ ρ α) :
    cartanDeriv ρ (cartanDeriv ρ α (isSmoothCochain_isDiff μ hunit hsc hα))
      (isSmoothCochain_isDiff μ hunit hsc (isSmoothCochain_cartanDeriv μ hunit hsc hα)) = 0 := by
  ext v; rw [CartanCochain.toAlt_zero, zero_apply, cartanDeriv_apply]
  simp_rw [cartanDeriv_apply, Function.comp_apply]
  have hpush : ∀ i : Fin (q + 2),
      lieDeriv ρ (v i).val (v i).tr
        (∑ j : Fin (q + 1), ((-1 : ℝ) ^ j.val) •
          lieDeriv ρ (v (i.succAbove j)).val (v (i.succAbove j)).tr
            (α.toAlt ((v ∘ i.succAbove) ∘ j.succAbove))) =
      ∑ j : Fin (q + 1), ((-1 : ℝ) ^ j.val) •
        lieDeriv ρ (v i).val (v i).tr
          (lieDeriv ρ (v (i.succAbove j)).val (v (i.succAbove j)).tr
            (α.toAlt ((v ∘ i.succAbove) ∘ j.succAbove))) := fun i ↦ by
    rw [lieDeriv_vec_sum Finset.univ _ fun j _ ↦
      isDiffVec_smul _ (garding_isDiffVec μ hunit hsc (garding_lieDeriv μ hunit hsc _ _ (hα _)))]
    exact Finset.sum_congr rfl fun j _ ↦
      lieDeriv_vec_smul _ (garding_isDiffVec μ hunit hsc (garding_lieDeriv μ hunit hsc _ _ (hα _)))
  simp_rw [hpush, Finset.smul_sum, smul_smul]
  let Pairs : Finset (Fin (q + 2) × Fin (q + 2)) := Finset.univ.filter fun p ↦ p.1 < p.2
  let drop2 (p : {p // p ∈ Pairs}) : Fin q → SymLie 𝕜 N :=
    v ∘ p.1.2.succAbove ∘
      (⟨p.1.1.val, by have := (Finset.mem_filter.mp p.2).2; omega⟩ : Fin (q + 1)).succAbove
  have hsplit : ∑ i : Fin (q + 2), ∑ j : Fin (q + 1),
        (((-1 : ℝ) ^ i.val) * ((-1 : ℝ) ^ j.val)) •
          lieDeriv ρ (v i).val (v i).tr
            (lieDeriv ρ (v (i.succAbove j)).val (v (i.succAbove j)).tr
              (α.toAlt ((v ∘ i.succAbove) ∘ j.succAbove))) =
      ∑ p ∈ Pairs.attach, ((-1 : ℝ) ^ (p.1.1.val + p.1.2.val)) •
        (lieDeriv ρ (v p.1.2).val (v p.1.2).tr
            (lieDeriv ρ (v p.1.1).val (v p.1.1).tr (α.toAlt (drop2 p))) -
          lieDeriv ρ (v p.1.1).val (v p.1.1).tr
            (lieDeriv ρ (v p.1.2).val (v p.1.2).tr (α.toAlt (drop2 p)))) := by
    rw [← Fintype.sum_prod_type',
      ← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin (q + 2) × Fin (q + 1)))
        (fun x ↦ x.2.val < x.1.val)]
    have hgt : ∑ x ∈ Finset.univ.filter (fun x : Fin (q + 2) × Fin (q + 1) ↦ x.2.val < x.1.val),
          (((-1 : ℝ) ^ x.1.val) * ((-1 : ℝ) ^ x.2.val)) •
            lieDeriv ρ (v x.1).val (v x.1).tr
              (lieDeriv ρ (v (x.1.succAbove x.2)).val (v (x.1.succAbove x.2)).tr
                (α.toAlt ((v ∘ x.1.succAbove) ∘ x.2.succAbove))) =
        ∑ p ∈ Pairs.attach, ((-1 : ℝ) ^ (p.1.1.val + p.1.2.val)) •
          lieDeriv ρ (v p.1.2).val (v p.1.2).tr
            (lieDeriv ρ (v p.1.1).val (v p.1.1).tr (α.toAlt (drop2 p))) := by
      refine Finset.sum_bij (fun x hx ↦ ⟨(x.2.castSucc, x.1),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩⟩)
        (fun _ _ ↦ Finset.mem_attach _ _)
        (fun _ _ _ _ h ↦ Prod.ext (congrArg (fun z ↦ z.1.2) h)
          (Fin.castSucc_injective _ (congrArg (fun z ↦ z.1.1) h)))
        (fun p _ ↦ ⟨(p.1.2, ⟨p.1.1.val, by have := (Finset.mem_filter.mp p.2).2; omega⟩),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp p.2).2⟩,
          Subtype.ext (Prod.ext (Fin.ext rfl) rfl)⟩)
        (fun x hx ↦ by
          rw [Fin.succAbove_of_castSucc_lt x.1 x.2 (Finset.mem_filter.mp hx).2,
            ← pow_add, add_comm x.1.val x.2.val]; rfl)
    have hle : ∑ x ∈ Finset.univ.filter (fun x : Fin (q + 2) × Fin (q + 1) ↦ ¬x.2.val < x.1.val),
          (((-1 : ℝ) ^ x.1.val) * ((-1 : ℝ) ^ x.2.val)) •
            lieDeriv ρ (v x.1).val (v x.1).tr
              (lieDeriv ρ (v (x.1.succAbove x.2)).val (v (x.1.succAbove x.2)).tr
                (α.toAlt ((v ∘ x.1.succAbove) ∘ x.2.succAbove))) =
        ∑ p ∈ Pairs.attach, -(((-1 : ℝ) ^ (p.1.1.val + p.1.2.val)) •
          lieDeriv ρ (v p.1.1).val (v p.1.1).tr
            (lieDeriv ρ (v p.1.2).val (v p.1.2).tr (α.toAlt (drop2 p)))) := by
      refine Finset.sum_bij (fun x hx ↦ ⟨(x.1, x.2.succ),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have := (Finset.mem_filter.mp hx).2; exact Fin.lt_def.mpr (by dsimp; omega)⟩⟩)
        (fun _ _ ↦ Finset.mem_attach _ _)
        (fun _ _ _ _ h ↦ Prod.ext (congrArg (fun z ↦ z.1.1) h)
          (Fin.succ_injective _ (congrArg (fun z ↦ z.1.2) h)))
        (fun p _ ↦ ⟨(p.1.1, ⟨p.1.2.val - 1, by have := (Finset.mem_filter.mp p.2).2; omega⟩),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have := (Finset.mem_filter.mp p.2).2; dsimp; omega⟩,
          Subtype.ext (Prod.ext rfl (Fin.ext (by
            have := (Finset.mem_filter.mp p.2).2; dsimp; omega)))⟩)
        (fun x hx ↦ by
          have hnx := (Finset.mem_filter.mp hx).2
          have hcomp := succAbove_comp_succAbove_of_lt (a := x.1) (b := x.2.succ)
            (Fin.lt_def.mpr (by dsimp; omega))
          rw [show (⟨x.2.succ.val - 1, by omega⟩ : Fin (q + 1)) = x.2 from Fin.ext (by simp)]
            at hcomp
          have hdrop : (v ∘ x.1.succAbove) ∘ x.2.succAbove =
              drop2 ⟨(x.1, x.2.succ), Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, Fin.lt_def.mpr (by dsimp; omega)⟩⟩ := by
            dsimp only [drop2]; rw [Function.comp_assoc, hcomp]
          rw [Fin.succAbove_of_le_castSucc x.1 x.2 (Fin.le_def.mpr (by dsimp; omega)),
            hdrop, ← pow_add, ← neg_smul]
          congr 1; simp only [Fin.val_succ, ← add_assoc, pow_succ]; ring)
    rw [hgt, hle, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [smul_sub, sub_eq_add_neg]
  rw [hsplit]
  have hsum2 : ∑ p ∈ Pairs.attach, ((-1 : ℝ) ^ (p.1.1.val + p.1.2.val)) •
        (lieDeriv ρ (v p.1.2).val (v p.1.2).tr
            (lieDeriv ρ (v p.1.1).val (v p.1.1).tr (α.toAlt (drop2 p))) -
          lieDeriv ρ (v p.1.1).val (v p.1.1).tr
            (lieDeriv ρ (v p.1.2).val (v p.1.2).tr (α.toAlt (drop2 p)))) =
      ∑ p ∈ Pairs.attach, ∑ k : Fin q, ((-1 : ℝ) ^ (p.1.1.val + p.1.2.val)) •
        α.toAlt (Function.update (drop2 p) k
          (bracketKP (bracketPP (v p.1.2) (v p.1.1)) (drop2 p k))) := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [garding_bracket μ hunit hsc (v p.1.2).val (v p.1.1).val (v p.1.2).tr (v p.1.1).tr (hα _),
      lieDeriv_congr (hY := (bracketPP (v p.1.2) (v p.1.1)).tr)
        (bracketPP_val (v p.1.2) (v p.1.1)).symm _,
      (hasLieDeriv_skew_of_cochain α (bracketPP (v p.1.2) (v p.1.1)) _).eq_lieDeriv,
      Finset.smul_sum]
  rw [hsum2]
  rcases q with _ | q'
  · simp
  · let Triples : Finset (Fin (q' + 3) × Fin (q' + 3) × Fin (q' + 3)) :=
      Finset.univ.filter fun t ↦ t.1 < t.2.1 ∧ t.2.1 < t.2.2
    let drop3 (t : {t // t ∈ Triples}) : Fin q' → SymLie 𝕜 N :=
      v ∘ t.1.2.2.succAbove ∘
        (⟨t.1.2.1.val, by have := (Finset.mem_filter.mp t.2).2; omega⟩ : Fin (q' + 2)).succAbove ∘
        (⟨t.1.1.val, by have := (Finset.mem_filter.mp t.2).2; omega⟩ : Fin (q' + 1)).succAbove
    let term (p : {p // p ∈ Pairs}) (k : Fin (q' + 1)) : W :=
      ((-1 : ℝ) ^ (p.1.1.val + p.1.2.val + k.val)) •
        α.toAlt (Fin.cons (bracketKP (bracketPP (v p.1.2) (v p.1.1)) (drop2 p k))
          (drop2 p ∘ k.succAbove))
    have hsplit3 : ∀ p ∈ Pairs.attach,
        ∑ k : Fin (q' + 1), ((-1 : ℝ) ^ (p.1.1.val + p.1.2.val)) •
          α.toAlt (Function.update (drop2 p) k
            (bracketKP (bracketPP (v p.1.2) (v p.1.1)) (drop2 p k))) =
        (∑ k ∈ Finset.univ.filter (fun k : Fin (q' + 1) ↦ k.val < p.1.1.val), term p k) +
        (∑ k ∈ Finset.univ.filter
            (fun k : Fin (q' + 1) ↦ p.1.1.val ≤ k.val ∧ k.val + 1 < p.1.2.val), term p k) +
        (∑ k ∈ Finset.univ.filter (fun k : Fin (q' + 1) ↦ p.1.2.val ≤ k.val + 1), term p k) := by
      intro p _
      have hrew : ∀ k : Fin (q' + 1),
          ((-1 : ℝ) ^ (p.1.1.val + p.1.2.val)) •
            α.toAlt (Function.update (drop2 p) k
              (bracketKP (bracketPP (v p.1.2) (v p.1.1)) (drop2 p k))) = term p k := fun k ↦ by
        dsimp only [term]
        rw [alt_cons_succAbove, smul_smul, pow_add (-1 : ℝ) (p.1.1.val + p.1.2.val) k.val,
          mul_assoc, ← mul_pow, show (-1 : ℝ) * (-1) = 1 by norm_num, one_pow, mul_one]
      simp_rw [hrew]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun k : Fin (q' + 1) ↦ k.val < p.1.1.val),
        ← Finset.sum_filter_add_sum_filter_not
            (Finset.univ.filter (fun k : Fin (q' + 1) ↦ ¬k.val < p.1.1.val))
            (fun k : Fin (q' + 1) ↦ k.val + 1 < p.1.2.val)]
      rw [← add_assoc]
      have hp := (Finset.mem_filter.mp p.2).2
      refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl
        (Finset.sum_congr (by ext k; simp) fun _ _ ↦ rfl))
        (Finset.sum_congr (by ext k; simp; omega) fun _ _ ↦ rfl)
    rw [Finset.sum_congr rfl hsplit3, Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hT1 : ∑ p ∈ Pairs.attach,
          ∑ k ∈ Finset.univ.filter (fun k : Fin (q' + 1) ↦ k.val < p.1.1.val), term p k =
        ∑ t ∈ Triples.attach, ((-1 : ℝ) ^ (t.1.1.val + t.1.2.1.val + t.1.2.2.val)) •
          α.toAlt (Fin.cons (bracketKP (bracketPP (v t.1.2.2) (v t.1.2.1)) (v t.1.1))
            (drop3 t)) := by
      rw [Finset.sum_sigma']
      refine Finset.sum_bij (fun x hx ↦ ⟨(⟨x.2.val, by omega⟩, x.1.1.1, x.1.1.2), by
        have hx2 := (Finset.mem_filter.mp (Finset.mem_sigma.mp hx).2).2
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Fin.lt_def.mpr hx2, (Finset.mem_filter.mp x.1.2).2⟩⟩)
        (fun _ _ ↦ Finset.mem_attach _ _)
        (fun _ _ _ _ h ↦ Sigma.ext
          (Subtype.ext (Prod.ext (congrArg (fun z ↦ z.1.2.1) h) (congrArg (fun z ↦ z.1.2.2) h)))
          (heq_of_eq (Fin.ext (congrArg (fun z ↦ z.1.1.val) h))))
        (fun t _ ↦ by
          have ht := (Finset.mem_filter.mp t.2).2
          exact ⟨⟨⟨(t.1.2.1, t.1.2.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht.2⟩⟩,
              ⟨t.1.1.val, by omega⟩⟩,
            Finset.mem_sigma.mpr ⟨Finset.mem_attach _ _,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht.1⟩⟩,
            Subtype.ext (Prod.ext (Fin.ext rfl) (Prod.ext rfl rfl))⟩)
        (fun x hx ↦ by
          have hx2 := (Finset.mem_filter.mp (Finset.mem_sigma.mp hx).2).2
          have hp := (Finset.mem_filter.mp x.1.2).2
          have hval : drop2 x.1 x.2 = v ⟨x.2.val, by omega⟩ := by
            dsimp only [drop2, Function.comp_apply]; refine congrArg v (Fin.ext ?_)
            simp only [val_succAbove_eq]; split_ifs <;> omega
          have hd : drop2 x.1 ∘ x.2.succAbove = drop3 ⟨(⟨x.2.val, by omega⟩, x.1.1.1, x.1.1.2),
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr hx2, hp⟩⟩ := rfl
          dsimp only [term]; rw [hval, hd, show x.1.1.1.val + x.1.1.2.val + x.2.val =
            x.2.val + x.1.1.1.val + x.1.1.2.val by omega])
    have hT2 : ∑ p ∈ Pairs.attach,
          ∑ k ∈ Finset.univ.filter
            (fun k : Fin (q' + 1) ↦ p.1.1.val ≤ k.val ∧ k.val + 1 < p.1.2.val), term p k =
        ∑ t ∈ Triples.attach, ((-1 : ℝ) ^ (t.1.1.val + t.1.2.1.val + t.1.2.2.val)) •
          α.toAlt (Fin.cons (-bracketKP (bracketPP (v t.1.2.2) (v t.1.1)) (v t.1.2.1))
            (drop3 t)) := by
      rw [Finset.sum_sigma']
      refine Finset.sum_bij (fun x hx ↦ ⟨(x.1.1.1, ⟨x.2.val + 1, by omega⟩, x.1.1.2), by
        have hx2 := (Finset.mem_filter.mp (Finset.mem_sigma.mp hx).2).2
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Fin.lt_def.mpr (by dsimp; omega), Fin.lt_def.mpr hx2.2⟩⟩)
        (fun _ _ ↦ Finset.mem_attach _ _)
        (fun _ _ _ _ h ↦ Sigma.ext
          (Subtype.ext (Prod.ext (congrArg (fun z ↦ z.1.1) h) (congrArg (fun z ↦ z.1.2.2) h)))
          (heq_of_eq (Fin.ext (by have := congrArg (fun z ↦ z.1.2.1.val) h; dsimp at this; omega))))
        (fun t _ ↦ by
          have ht := (Finset.mem_filter.mp t.2).2
          exact ⟨⟨⟨(t.1.1, t.1.2.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_trans ht.1 ht.2⟩⟩,
              ⟨t.1.2.1.val - 1, by omega⟩⟩,
            Finset.mem_sigma.mpr ⟨Finset.mem_attach _ _,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩⟩,
            Subtype.ext (Prod.ext rfl (Prod.ext (Fin.ext (by dsimp; omega)) rfl))⟩)
        (fun x hx ↦ by
          have hx2 := (Finset.mem_filter.mp (Finset.mem_sigma.mp hx).2).2
          have hval : drop2 x.1 x.2 = v ⟨x.2.val + 1, by omega⟩ := by
            dsimp only [drop2, Function.comp_apply]; refine congrArg v (Fin.ext ?_)
            simp only [val_succAbove_eq]; split_ifs <;> omega
          have hd : drop2 x.1 ∘ x.2.succAbove = drop3 ⟨(x.1.1.1, ⟨x.2.val + 1, by omega⟩, x.1.1.2),
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr (by dsimp; omega),
                Fin.lt_def.mpr hx2.2⟩⟩ := funext fun r ↦ by
            dsimp only [drop2, drop3, Function.comp_apply]
            have hp := (Finset.mem_filter.mp x.1.2).2
            have hsw := congrFun (succAbove_comp_succAbove_of_lt (n := q')
              (a := (⟨x.1.1.1.val, by omega⟩ : Fin (q' + 2)))
              (b := (⟨x.2.val + 1, by omega⟩ : Fin (q' + 2))) (Fin.lt_def.mpr (by dsimp; omega))) r
            exact congrArg (fun z ↦ v (x.1.1.2.succAbove z)) hsw
          have hneg : ∀ (z : SymLie 𝕜 N) (u : Fin q' → SymLie 𝕜 N),
              α.toAlt (Fin.cons (-z) u) = -α.toAlt (Fin.cons z u) := fun z u ↦ by
            rw [cons_eq_update_zero u (-z), cons_eq_update_zero u z, AlternatingMap.map_update_neg]
          dsimp only [term]; rw [hval, hd, hneg, smul_neg, ← neg_smul]; congr 1
          rw [show x.1.1.1.val + (x.2.val + 1) + x.1.1.2.val =
            (x.1.1.1.val + x.1.1.2.val + x.2.val) + 1 by omega, pow_succ]; ring)
    have hT3 : ∑ p ∈ Pairs.attach,
          ∑ k ∈ Finset.univ.filter (fun k : Fin (q' + 1) ↦ p.1.2.val ≤ k.val + 1), term p k =
        ∑ t ∈ Triples.attach, ((-1 : ℝ) ^ (t.1.1.val + t.1.2.1.val + t.1.2.2.val)) •
          α.toAlt (Fin.cons (bracketKP (bracketPP (v t.1.2.1) (v t.1.1)) (v t.1.2.2))
            (drop3 t)) := by
      rw [Finset.sum_sigma']
      refine Finset.sum_bij (fun x hx ↦ ⟨(x.1.1.1, x.1.1.2, ⟨x.2.val + 2, by omega⟩), by
        have hx2 := (Finset.mem_filter.mp (Finset.mem_sigma.mp hx).2).2
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (Finset.mem_filter.mp x.1.2).2, Fin.lt_def.mpr (by dsimp; omega)⟩⟩)
        (fun _ _ ↦ Finset.mem_attach _ _)
        (fun _ _ _ _ h ↦ Sigma.ext
          (Subtype.ext (Prod.ext (congrArg (fun z ↦ z.1.1) h) (congrArg (fun z ↦ z.1.2.1) h)))
          (heq_of_eq (Fin.ext (by have := congrArg (fun z ↦ z.1.2.2.val) h; dsimp at this; omega))))
        (fun t _ ↦ by
          have ht := (Finset.mem_filter.mp t.2).2
          exact ⟨⟨⟨(t.1.1, t.1.2.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht.1⟩⟩,
              ⟨t.1.2.2.val - 2, by omega⟩⟩,
            Finset.mem_sigma.mpr ⟨Finset.mem_attach _ _,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩⟩,
            Subtype.ext (Prod.ext rfl (Prod.ext rfl (Fin.ext (by dsimp; omega))))⟩)
        (fun x hx ↦ by
          have hx2 := (Finset.mem_filter.mp (Finset.mem_sigma.mp hx).2).2
          have hp := (Finset.mem_filter.mp x.1.2).2
          have hval : drop2 x.1 x.2 = v ⟨x.2.val + 2, by omega⟩ := by
            dsimp only [drop2, Function.comp_apply]; refine congrArg v (Fin.ext ?_)
            simp only [val_succAbove_eq]; split_ifs <;> omega
          have hd : drop2 x.1 ∘ x.2.succAbove = drop3 ⟨(x.1.1.1, x.1.1.2, ⟨x.2.val + 2, by omega⟩),
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp, Fin.lt_def.mpr (by dsimp; omega)⟩⟩ :=
            funext fun r ↦ by
              dsimp only [drop2, drop3, Function.comp_apply]
              have hsw1 := congrFun (succAbove_comp_succAbove_of_lt (n := q')
                (a := (⟨x.1.1.1.val, by omega⟩ : Fin (q' + 2)))
                (b := (⟨x.2.val + 1, by omega⟩ : Fin (q' + 2)))
                (Fin.lt_def.mpr (by have := Fin.lt_def.mp hp; dsimp; omega))) r
              have hsw2 := congrFun (succAbove_comp_succAbove_of_lt (n := q' + 1)
                (a := x.1.1.2) (b := (⟨x.2.val + 2, by omega⟩ : Fin (q' + 3)))
                (Fin.lt_def.mpr (by dsimp; omega)))
                ((⟨x.1.1.1.val, by omega⟩ : Fin (q' + 1)).succAbove r)
              dsimp only [Function.comp_apply] at hsw1 hsw2
              exact congrArg v ((congrArg x.1.1.2.succAbove hsw1).trans hsw2)
          dsimp only [term]; rw [hval, hd]; congr 1
          rw [show x.1.1.1.val + x.1.1.2.val + (x.2.val + 2) =
            (x.1.1.1.val + x.1.1.2.val + x.2.val) + 2 by omega,
            pow_add _ _ 2, show (-1 : ℝ) ^ 2 = 1 by norm_num, mul_one])
    rw [hT1, hT2, hT3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    rw [← smul_add, ← smul_add]
    let f : SymLie 𝕜 N → W := fun z ↦ α.toAlt (Fin.cons z (drop3 t))
    have hf_add : ∀ x y, f x + f y = f (x + y) := fun x y ↦ by
      dsimp only [f]
      rw [cons_eq_update_zero _ x, cons_eq_update_zero _ y, cons_eq_update_zero _ (x + y),
        AlternatingMap.map_update_add]
    have hf_zero : f 0 = 0 := α.toAlt.map_coord_zero 0 (by simp)
    have hjac : bracketKP (bracketPP (v t.1.2.2) (v t.1.2.1)) (v t.1.1) +
        -bracketKP (bracketPP (v t.1.2.2) (v t.1.1)) (v t.1.2.1) +
        bracketKP (bracketPP (v t.1.2.1) (v t.1.1)) (v t.1.2.2) = 0 := by
      ext i j
      simp only [SymLie.val_add, SymLie.val_neg, SymLie.val_zero, bracketKP_val, bracketPP_val,
        Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.zero_apply]
      have h := congrFun (congrFun
        (matrix_jacobi (v t.1.1).val (v t.1.2.1).val (v t.1.2.2).val) i) j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply] at h
      rw [← h]; ring
    change ((-1 : ℝ) ^ _) • (f _ + f _ + f _) = 0
    rw [hf_add, hf_add, hjac, hf_zero, smul_zero]

/-! ### 3. Kuga's Lemma and Quadratic Energy Identity -/

/-- Exact **Kuga's Lemma in Degree `0`**: `(d* d ω) = casimirOp ρ ∘ ω`
(`\label{thm:br-chc-kuga}`). -/
theorem kuga_laplacian_zero
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) [μ.IsHaarMeasure]
    [CompleteSpace W] (hunit : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous)
    (ω : CartanCochain 0 ρ) (hω : IsSmoothCochain μ ρ ω) (v : Fin 0 → SymLie 𝕜 N) :
    (cartanCoderiv ρ (cartanDeriv ρ ω (isSmoothCochain_isDiff μ hunit hsc hω))
      (isSmoothCochain_isDiff μ hunit hsc (isSmoothCochain_cartanDeriv μ hunit hsc hω))).toAlt v =
    casimirOp ρ (ω.toAlt v) := by
  let b := symBasis 𝕜 N; let aK := skewBasis 𝕜 N
  rw [cartanCoderiv_apply]; simp_rw [cartanDeriv_apply]
  have h1 : ∀ a, (∑ i : Fin 1, ((-1 : ℝ) ^ i.val) •
        lieDeriv ρ ((Fin.cons (symBasis 𝕜 N a) v : Fin 1 → SymLie 𝕜 N) i).val
          ((Fin.cons (symBasis 𝕜 N a) v : Fin 1 → SymLie 𝕜 N) i).tr
          (ω.toAlt ((Fin.cons (symBasis 𝕜 N a) v : Fin 1 → SymLie 𝕜 N) ∘ i.succAbove))) =
      lieDeriv ρ (symBasis 𝕜 N a).val (symBasis 𝕜 N a).tr (ω.toAlt v) := fun a ↦ by
    rw [Fin.sum_univ_one]
    have h0 : (Fin.cons (symBasis 𝕜 N a) v : Fin 1 → SymLie 𝕜 N) ∘ (0 : Fin 1).succAbove = v :=
      funext fun x ↦ Fin.elim0 x
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.cons_zero, h0]
  have hK0 : ∑ r : Fin (Module.finrank ℝ (SkewLie 𝕜 N)),
      lieDeriv ρ (aK r).val (aK r).tr (lieDeriv ρ (aK r).val (aK r).tr (ω.toAlt v)) = 0 := by
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    have hk := (hasLieDeriv_skew_of_cochain ω (aK r) v).eq_lieDeriv
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at hk; rw [hk, lieDeriv_vec_zero]
  simp_rw [h1]
  change _ = -(∑ a, lieDeriv ρ (b a).val (b a).tr (lieDeriv ρ (b a).val (b a).tr (ω.toAlt v))) + _
  rw [hK0, add_zero]

/-- Exact **Kuga's Lemma in Positive Degree `p + 1`**: `(d* d + d d*) ω = casimirOp ρ ∘ ω`
(`\label{thm:br-chc-kuga}`). -/
theorem kuga_laplacian_succ {p : ℕ}
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) [μ.IsHaarMeasure]
    [CompleteSpace W] (hunit : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous)
    (ω : CartanCochain (p + 1) ρ) (hω : IsSmoothCochain μ ρ ω) (v : Fin (p + 1) → SymLie 𝕜 N) :
    (cartanCoderiv ρ (cartanDeriv ρ ω (isSmoothCochain_isDiff μ hunit hsc hω))
        (isSmoothCochain_isDiff μ hunit hsc (isSmoothCochain_cartanDeriv μ hunit hsc hω))).toAlt v +
      (cartanDeriv ρ (cartanCoderiv ρ ω (isSmoothCochain_isDiff μ hunit hsc hω))
        (isSmoothCochain_isDiff μ hunit hsc
          (isSmoothCochain_cartanCoderiv μ hunit hsc hω))).toAlt v =
    casimirOp ρ (ω.toAlt v) := by
  let b := symBasis 𝕜 N; let aK := skewBasis 𝕜 N
  have hω_d := isSmoothCochain_isDiff μ hunit hsc hω
  have hdd_eval : (cartanCoderiv ρ (cartanDeriv ρ ω hω_d)
        (isSmoothCochain_isDiff μ hunit hsc (isSmoothCochain_cartanDeriv μ hunit hsc hω))).toAlt v =
      -(∑ a : Fin (Module.finrank ℝ (SymLie 𝕜 N)),
          lieDeriv ρ (b a).val (b a).tr (lieDeriv ρ (b a).val (b a).tr (ω.toAlt v))) +
      ∑ j : Fin (p + 1), ∑ a : Fin (Module.finrank ℝ (SymLie 𝕜 N)), ((-1 : ℝ) ^ j.val) •
        lieDeriv ρ (b a).val (b a).tr
          (lieDeriv ρ (v j).val (v j).tr (ω.toAlt (Fin.cons (b a) (v ∘ j.succAbove)))) := by
    rw [cartanCoderiv_apply]; simp_rw [cartanDeriv_apply]
    have hsplit : ∀ a,
        lieDeriv ρ (symBasis 𝕜 N a).val (symBasis 𝕜 N a).tr
          (∑ i : Fin (p + 2), ((-1 : ℝ) ^ i.val) •
            lieDeriv ρ ((Fin.cons (symBasis 𝕜 N a) v : Fin (p + 2) → SymLie 𝕜 N) i).val
              ((Fin.cons (symBasis 𝕜 N a) v : Fin (p + 2) → SymLie 𝕜 N) i).tr
              (ω.toAlt ((Fin.cons (symBasis 𝕜 N a) v : Fin (p + 2) → SymLie 𝕜 N) ∘ i.succAbove))) =
        lieDeriv ρ (symBasis 𝕜 N a).val (symBasis 𝕜 N a).tr
            (lieDeriv ρ (symBasis 𝕜 N a).val (symBasis 𝕜 N a).tr (ω.toAlt v)) -
          ∑ j : Fin (p + 1), ((-1 : ℝ) ^ j.val) •
            lieDeriv ρ (symBasis 𝕜 N a).val (symBasis 𝕜 N a).tr
              (lieDeriv ρ (v j).val (v j).tr
                (ω.toAlt (Fin.cons (symBasis 𝕜 N a) (v ∘ j.succAbove)))) := fun a ↦ by
      rw [Fin.sum_univ_succ]
      have h0 : (Fin.cons (symBasis 𝕜 N a) v : Fin (p + 2) → SymLie 𝕜 N) ∘
          (0 : Fin (p + 2)).succAbove = v := funext fun r ↦ by simp [Fin.succAbove_zero]
      simp only [Fin.val_zero, pow_zero, one_smul, Fin.cons_zero, h0, Fin.val_succ, Fin.cons_succ]
      rw [lieDeriv_vec_add
          (garding_isDiffVec μ hunit hsc (garding_lieDeriv μ hunit hsc _ _ (hω _)))
          (garding_isDiffVec μ hunit hsc (Submodule.sum_mem _ fun j _ ↦
            Submodule.smul_mem _ _ (garding_lieDeriv μ hunit hsc _ _ (hω _)))),
        lieDeriv_vec_sum Finset.univ _ fun j _ ↦ isDiffVec_smul _
          (garding_isDiffVec μ hunit hsc (garding_lieDeriv μ hunit hsc _ _ (hω _))),
        sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hcomp : (Fin.cons (symBasis 𝕜 N a) v : Fin (p + 2) → SymLie 𝕜 N) ∘
          j.succ.succAbove = Fin.cons (symBasis 𝕜 N a) (v ∘ j.succAbove) := by
        funext r; rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨s, rfl⟩
        · simp
        · simp only [Function.comp_apply, Fin.cons_succ]
          have h1 : j.succ.succAbove s.succ = (j.succAbove s).succ := Fin.ext (by
            simp only [val_succAbove_eq, Fin.val_succ]; split_ifs <;> omega)
          rw [h1, Fin.cons_succ]
      rw [lieDeriv_vec_smul _
          (garding_isDiffVec μ hunit hsc (garding_lieDeriv μ hunit hsc _ _ (hω _))),
        pow_succ, mul_neg, mul_one, neg_smul, hcomp]
    simp_rw [hsplit]
    rw [Finset.sum_sub_distrib, neg_sub, sub_eq_add_neg, add_comm]
    congr 1; exact Finset.sum_comm
  have hdstar_eval : (cartanDeriv ρ (cartanCoderiv ρ ω hω_d)
        (isSmoothCochain_isDiff μ hunit hsc
          (isSmoothCochain_cartanCoderiv μ hunit hsc hω))).toAlt v =
      -∑ j : Fin (p + 1), ∑ a : Fin (Module.finrank ℝ (SymLie 𝕜 N)), ((-1 : ℝ) ^ j.val) •
        lieDeriv ρ (v j).val (v j).tr
          (lieDeriv ρ (b a).val (b a).tr (ω.toAlt (Fin.cons (b a) (v ∘ j.succAbove)))) := by
    rw [cartanDeriv_apply]; simp_rw [cartanCoderiv_apply]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [lieDeriv_vec_neg (garding_isDiffVec μ hunit hsc (Submodule.sum_mem _ fun a _ ↦
          garding_lieDeriv μ hunit hsc _ _ (hω _))),
      lieDeriv_vec_sum Finset.univ _ fun a _ ↦
        garding_isDiffVec μ hunit hsc (garding_lieDeriv μ hunit hsc _ _ (hω _)),
      smul_neg, Finset.smul_sum]
  rw [hdd_eval, hdstar_eval, add_assoc, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
  change -(∑ a, lieDeriv ρ (b a).val (b a).tr (lieDeriv ρ (b a).val (b a).tr (ω.toAlt v))) + _ =
    -(∑ a, lieDeriv ρ (b a).val (b a).tr (lieDeriv ρ (b a).val (b a).tr (ω.toAlt v))) + _
  congr 1
  have hcomm : ∑ j : Fin (p + 1),
        ((∑ a, ((-1 : ℝ) ^ j.val) • lieDeriv ρ (b a).val (b a).tr
            (lieDeriv ρ (v j).val (v j).tr (ω.toAlt (Fin.cons (b a) (v ∘ j.succAbove))))) -
         (∑ a, ((-1 : ℝ) ^ j.val) • lieDeriv ρ (v j).val (v j).tr
            (lieDeriv ρ (b a).val (b a).tr (ω.toAlt (Fin.cons (b a) (v ∘ j.succAbove)))))) =
      ∑ j : Fin (p + 1), ∑ a,
        lieDeriv ρ (bracketPP (b a) (v j)).val (bracketPP (b a) (v j)).tr
          (ω.toAlt (Function.update v j (b a))) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← smul_sub, garding_bracket μ hunit hsc (b a).val (v j).val (b a).tr (v j).tr (hω _),
      lieDeriv_congr (bracketPP_val (b a) (v j)).symm _,
      alt_cons_succAbove ω.toAlt v j (b a), lieDeriv_vec_smul _ (hω_d _), smul_smul,
      show ((-1 : ℝ) ^ j.val) * ((-1 : ℝ) ^ j.val) = 1 by
        rw [← mul_pow, show (-1 : ℝ) * (-1) = 1 by norm_num, one_pow], one_smul]
  rw [hcomm]
  have hbr_exp : ∀ (j : Fin (p + 1)) (a : Fin (Module.finrank ℝ (SymLie 𝕜 N))),
      lieDeriv ρ (bracketPP (b a) (v j)).val (bracketPP (b a) (v j)).tr
        (ω.toAlt (Function.update v j (b a))) =
      ∑ r : Fin (Module.finrank ℝ (SkewLie 𝕜 N)),
        inner ℝ (bracketKP (aK r) (v j)) (b a) •
          lieDeriv ρ (aK r).val (aK r).tr (ω.toAlt (Function.update v j (b a))) := fun j a ↦ by
    have hde : (bracketPP (b a) (v j)).val =
        ∑ r : Fin (Module.finrank ℝ (SkewLie 𝕜 N)),
          inner ℝ (bracketKP (aK r) (v j)) (b a) • (aK r).val := by
      have hrep := congrArg SkewLie.val (aK.sum_repr' (bracketPP (b a) (v j))).symm
      have hsum_val : ∀ s : Finset (Fin (Module.finrank ℝ (SkewLie 𝕜 N))),
          (∑ r ∈ s, inner ℝ (aK r) (bracketPP (b a) (v j)) • aK r).val =
          ∑ r ∈ s, inner ℝ (aK r) (bracketPP (b a) (v j)) • (aK r).val := by
        intro s; induction s using Finset.induction_on with
        | empty => simp
        | insert r s hrs ih =>
            rw [Finset.sum_insert hrs, Finset.sum_insert hrs, SkewLie.val_add, ih,
              SkewLie.val_smul, ← RCLike.real_smul_eq_coe_smul (K := 𝕜)]
      rw [hrep, hsum_val]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [show inner ℝ (aK r) (bracketPP (b a) (v j)) = inner ℝ (bracketKP (aK r) (v j)) (b a) by
        rw [inner_bracketKP (aK r) (v j) (b a),
          show bracketPP (v j) (b a) = -bracketPP (b a) (v j) by ext i l; simp [bracketPP_val],
          inner_neg_right, neg_neg]]
    have htr : ∀ r : Fin (Module.finrank ℝ (SkewLie 𝕜 N)),
        (inner ℝ (bracketKP (aK r) (v j)) (b a) • (aK r).val).trace = 0 := fun r ↦ by
      rw [Matrix.trace_smul, (aK r).tr, smul_zero]
    rw [lieDeriv_congr hde (hY := by
          rw [Matrix.trace_sum]; exact Finset.sum_eq_zero fun r _ ↦ htr r),
      lieDeriv_mat_sum Finset.univ (hω_d (Function.update v j (b a))) _ htr]
    exact Finset.sum_congr rfl fun r _ ↦ lieDeriv_mat_smul (hω_d _) _ (aK r).tr
  simp_rw [hbr_exp]
  have hcomm3 : ∑ j : Fin (p + 1), ∑ a, ∑ r,
        inner ℝ (bracketKP (aK r) (v j)) (b a) •
          lieDeriv ρ (aK r).val (aK r).tr (ω.toAlt (Function.update v j (b a))) =
      ∑ r, ∑ j : Fin (p + 1), ∑ a,
        inner ℝ (bracketKP (aK r) (v j)) (b a) •
          lieDeriv ρ (aK r).val (aK r).tr (ω.toAlt (Function.update v j (b a))) := by
    simp_rw [Finset.sum_comm (s := Finset.univ (α := Fin (Module.finrank ℝ (SymLie 𝕜 N))))]
    exact Finset.sum_comm
  rw [hcomm3]; refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [(hasLieDeriv_skew_of_cochain ω (aK r) v).eq_lieDeriv,
    lieDeriv_vec_sum Finset.univ _ fun j _ ↦ hω_d _]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hrep : ∑ a, inner ℝ (bracketKP (aK r) (v j)) (b a) • b a = bracketKP (aK r) (v j) := by
    conv_rhs => rw [← b.sum_repr' (bracketKP (aK r) (v j))]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [real_inner_comm]
  conv_rhs => rw [← hrep]
  rw [AlternatingMap.map_update_sum, lieDeriv_vec_sum Finset.univ _ fun a _ ↦ hω_d _]
  exact Finset.sum_congr rfl fun a _ ↦ by
    rw [AlternatingMap.map_update_smul, lieDeriv_vec_smul _ (hω_d _)]

/-- Codifferential squared norm `‖d* ω‖²` (`0` in degree `0`) (`\label{cor:br-chc-energy}`). -/
@[expose]
def cartanCoderivNormSq : ∀ {q : ℕ} (ω : CartanCochain q ρ), IsDiffCochain ρ ω → ℝ
  | 0, _, _ => 0
  | _ + 1, ω, hω => ‖cartanCoderiv ρ ω hω‖ ^ 2

@[simp] theorem cartanCoderivNormSq_zero (ω : CartanCochain 0 ρ) (hω : IsDiffCochain ρ ω) :
    cartanCoderivNormSq ω hω = 0 := rfl
@[simp] theorem cartanCoderivNormSq_succ {p : ℕ} (ω : CartanCochain (p + 1) ρ)
    (hω : IsDiffCochain ρ ω) : cartanCoderivNormSq ω hω = ‖cartanCoderiv ρ ω hω‖ ^ 2 := rfl

/-- Quadratic energy identity of Kuga's lemma:
`‖d ω‖² + ‖d* ω‖² = (q!)⁻¹ * ∑_J ⟪casimirOp ρ (ω_J), ω_J⟫` (`\label{cor:br-chc-energy}`). -/
theorem kuga_energy_eq
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) [μ.IsHaarMeasure]
    [CompleteSpace W] (hunit : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous)
    (ω : CartanCochain q ρ) (hω : IsSmoothCochain μ ρ ω) :
    ‖cartanDeriv ρ ω (isSmoothCochain_isDiff μ hunit hsc hω)‖ ^ 2 +
      cartanCoderivNormSq ω (isSmoothCochain_isDiff μ hunit hsc hω) =
    ((q.factorial : ℝ)⁻¹) *
      ∑ J : Fin q → Fin (Module.finrank ℝ (SymLie 𝕜 N)),
        inner ℝ (casimirOp ρ (ω.toAlt (symBasis 𝕜 N ∘ J))) (ω.toAlt (symBasis 𝕜 N ∘ J)) := by
  have hω_d := isSmoothCochain_isDiff μ hunit hsc hω
  have hd_d := isSmoothCochain_isDiff μ hunit hsc (isSmoothCochain_cartanDeriv μ hunit hsc hω)
  have h1 : ‖cartanDeriv ρ ω hω_d‖ ^ 2 =
      inner ℝ (cartanCoderiv ρ (cartanDeriv ρ ω hω_d) hd_d) ω := by
    rw [← real_inner_self_eq_norm_sq, inner_cartanDeriv_eq_cartanCoderiv hunit ω hω_d
      (cartanDeriv ρ ω hω_d) hd_d, real_inner_comm]
  cases q with
  | zero =>
      rw [h1, cartanCoderivNormSq_zero, add_zero, CartanCochain.inner_def]; congr 1
      exact Finset.sum_congr rfl fun J _ ↦ by rw [kuga_laplacian_zero μ hunit hsc ω hω]
  | succ p =>
      have hds_d :=
        isSmoothCochain_isDiff μ hunit hsc (isSmoothCochain_cartanCoderiv μ hunit hsc hω)
      have h2 : cartanCoderivNormSq ω hω_d =
          inner ℝ (cartanDeriv ρ (cartanCoderiv ρ ω hω_d) hds_d) ω := by
        rw [cartanCoderivNormSq_succ, ← real_inner_self_eq_norm_sq,
          ← inner_cartanDeriv_eq_cartanCoderiv hunit (cartanCoderiv ρ ω hω_d) hds_d ω hω_d]
      rw [h1, h2, ← inner_add_left, CartanCochain.inner_def]; congr 1
      exact Finset.sum_congr rfl fun J _ ↦ by
        rw [CartanCochain.toAlt_add, add_apply, kuga_laplacian_succ μ hunit hsc ω hω]
end CartanCochains
end PaperLib.Algebra.KTheory.BorelRegulator.CartanHodgeComplex
end
