/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Manifold.InfiniteDimManifolds.BastianiFrechetCalculus

import Mathlib.LinearAlgebra.Alternating.Curry
import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin

/-!
# Fréchet Exterior Derivative, Pullback, and Cartan's Magic Formula

Exterior derivative, pullback, vector field Lie bracket, Lie derivative, Cartan's magic formula,
and commutation relations for smooth Fréchet-valued differential forms on open subsets of real
topological vector spaces and Fréchet spaces, proved under standard Lean axioms.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ContDiff BastianiDiff

namespace BastianiDiff

/-! ### Alternating-map and directional-derivative helpers -/

section PrivateHelpers

private theorem zsmul_neg_one_pow_eq_smul {F : Type*} [AddCommGroup F] [Module ℝ F]
    (n : ℕ) (z : F) : ((-1 : ℤ) ^ n) • z = ((-1 : ℝ) ^ n) • z := by
  rw [← Int.cast_smul_eq_zsmul ℝ]; push_cast; rfl

private theorem cons_update_succ {E : Type*} {k : ℕ} (a : E) (v : Fin k → E) (i : Fin k) (c : E) :
    Fin.cons a (Function.update v i c) =
      Function.update (Fin.cons a v : Fin (k + 1) → E) i.succ c := by
  ext m
  refine Fin.cases (by simp [Function.update_of_ne (Fin.succ_ne_zero i).symm]) (fun r ↦ ?_) m
  by_cases hr : r = i <;> simp [hr, Function.update_of_ne, Fin.succ_inj]

private def swapPair {k : ℕ} (p : Fin (k + 2) × Fin (k + 1)) : Fin (k + 2) × Fin (k + 1) :=
  if h : (p.1 : ℕ) ≤ (p.2 : ℕ) then (p.2.succ, ⟨p.1, Nat.lt_of_le_of_lt h p.2.isLt⟩)
  else (p.2.castSucc, ⟨p.1 - 1, by omega⟩)

private theorem swapPair_fst {k : ℕ} (p : Fin (k + 2) × Fin (k + 1)) :
    (swapPair p).1 = p.1.succAbove p.2 := by
  unfold swapPair; split_ifs with h
  · rw [Fin.succAbove_of_le_castSucc]; exact Fin.le_iff_val_le_val.mpr h
  · rw [Fin.succAbove_of_castSucc_lt]; exact Fin.lt_def.mpr (Nat.lt_of_not_ge h)

private theorem swapPair_involutive {k : ℕ} : Function.Involutive (@swapPair k) := by
  intro ⟨i, j⟩; unfold swapPair; dsimp only; split_ifs with h1 h2 h3
  · simp only [Fin.val_succ] at h2; omega
  · ext <;> simp
  · ext
    · simp only [Fin.val_succ]; omega
    · simp
  · simp only [Fin.val_castSucc] at h3; omega

private theorem swapPair_sign {k : ℕ} (p : Fin (k + 2) × Fin (k + 1)) :
    (-1 : ℝ) ^ ((swapPair p).1.val + (swapPair p).2.val) = -((-1 : ℝ) ^ (p.1.val + p.2.val)) := by
  unfold swapPair; split_ifs with h
  · simp only [Fin.val_succ]
    rw [show p.2.val + 1 + p.1.val = p.1.val + p.2.val + 1 by omega, pow_succ, mul_neg_one]
  · simp only [Fin.val_castSucc]
    rw [show p.1.val + p.2.val = (p.2.val + (p.1.val - 1)) + 1 by omega, pow_succ, mul_neg_one,
      neg_neg]

private theorem swapPair_removeNth {E : Type*} {k : ℕ} (v : Fin (k + 2) → E)
    (p : Fin (k + 2) × Fin (k + 1)) :
    (swapPair p).2.removeNth ((swapPair p).1.removeNth v) = p.2.removeNth (p.1.removeNth v) := by
  ext m; simp only [Fin.removeNth]; refine congrArg v (Fin.ext ?_)
  unfold swapPair; split_ifs with h <;>
    (simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc];
     split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ] at * <;> omega)

private theorem swapPair_eval {E : Type*} {k : ℕ} (v : Fin (k + 2) → E)
    (p : Fin (k + 2) × Fin (k + 1)) :
    ((swapPair p).1.removeNth v) (swapPair p).2 = v p.1 ∧
      v (swapPair p).1 = (p.1.removeNth v) p.2 :=
  ⟨by change v ((swapPair p).1.succAbove (swapPair p).2) = v p.1
      rw [← swapPair_fst (swapPair p), swapPair_involutive p],
   by rw [swapPair_fst]; rfl⟩

private theorem alternating_double_sum_eq_zero {F : Type*} [AddCommGroup F] [Module ℝ F]
    {k : ℕ} (Φ : Fin (k + 2) → Fin (k + 1) → F)
    (hΦ : ∀ p : Fin (k + 2) × Fin (k + 1), Φ (swapPair p).1 (swapPair p).2 = Φ p.1 p.2) :
    ∑ i : Fin (k + 2), ∑ j : Fin (k + 1), (-1 : ℝ) ^ ((i : ℕ) + (j : ℕ)) • Φ i j = 0 := by
  let g : Fin (k + 2) × Fin (k + 1) → F :=
    fun p ↦ (-1 : ℝ) ^ ((p.1 : ℕ) + (p.2 : ℕ)) • Φ p.1 p.2
  let S : F := ∑ p : Fin (k + 2) × Fin (k + 1), g p
  rw [(Fintype.sum_prod_type g).symm]
  have hneg : S = -S := by
    calc S = ∑ p, g (swapPair p) := (Equiv.sum_comp (swapPair_involutive.toPerm swapPair) g).symm
      _ = ∑ p, -g p :=
          Finset.sum_congr rfl fun p _ ↦ by dsimp only [g]; rw [swapPair_sign, hΦ p, neg_smul]
      _ = -S := by rw [Finset.sum_neg_distrib]
  have h2 : (2 : ℝ) • S = 0 := by
    rw [two_smul]; conv_lhs => rhs; rw [hneg]
    exact add_neg_cancel S
  have hne : (2 : ℝ) ≠ 0 := by norm_num
  simpa [hne] using smul_eq_zero.mp h2

private theorem contDiffOn_sum {E F ι : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [ContinuousSMul ℝ F] {n : ℕ∞} {s : Set E} {f : ι → E → F}
    (t : Finset ι) (hf : ∀ i ∈ t, ContDiffOn n (f i) s) :
    ContDiffOn n (fun x ↦ ∑ i ∈ t, f i x) s := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    have h0 : (fun _ : E ↦ (0 : F)) = fun x ↦ ∑ i ∈ (∅ : Finset ι), f i x := by funext x; simp
    rw [← h0]; exact ContDiffOn.const (0 : F)
  | insert a t ha ih =>
    have hrew : (fun x ↦ ∑ i ∈ insert a t, f i x) = fun x ↦ f a x + ∑ i ∈ t, f i x :=
      funext fun x ↦ Finset.sum_insert ha
    rw [hrew]
    exact (hf a (Finset.mem_insert_self a t)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem hasDirectionalDerivAt_sum {E F ι : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] {x : E} {f : ι → E → F} {df : ι → E →L[ℝ] F}
    (t : Finset ι) (hf : ∀ i ∈ t, HasDirectionalDerivAt (f i) (df i) x) :
    HasDirectionalDerivAt (fun y ↦ ∑ i ∈ t, f i y) (∑ i ∈ t, df i) x := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using HasDirectionalDerivAt.const (0 : F) x
  | insert a t ha ih =>
    have hrew : (fun y ↦ ∑ i ∈ insert a t, f i y) = fun y ↦ f a y + ∑ i ∈ t, f i y :=
      funext fun y ↦ Finset.sum_insert ha
    rw [hrew, Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private def removeNthCLM (E : Type*) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {k : ℕ} (i : Fin (k + 1)) : (Fin (k + 1) → E) →L[ℝ] (Fin k → E) where
  toFun v := i.removeNth v; map_add' _ _ := rfl; map_smul' _ _ := rfl
  cont := continuous_pi fun j ↦ continuous_apply (i.succAbove j)

end PrivateHelpers

section AlternatingAndFormDerivAPI

/-- Insertion identity for an alternating `(k + 1)`-multilinear map: inserting `u` at position `0`
after removing index `i` recovers `Function.update v i u` up to sign `(-1 : ℝ) ^ (i : ℕ)`. -/
theorem alternatingMap_cons_removeNth {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] :
    ∀ {k : ℕ}, (φ : E [⋀^Fin (k + 1)]→ₗ[ℝ] F) → (v : Fin (k + 1) → E) →
      (i : Fin (k + 1)) → (u : E) →
      (-1 : ℝ) ^ (i : ℕ) • φ (Fin.cons u (i.removeNth v)) = φ (Function.update v i u)
  | 0, φ, v, i, u => by
    fin_cases i; simp only [Fin.zero_eta, pow_zero, one_smul]; congr 1; ext j; fin_cases j; simp
  | k + 1, φ, v, i, u => by
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp only [Fin.val_zero, pow_zero, one_smul]
      congr 1; ext m; refine Fin.cases (by simp) (fun r ↦ by simp [Fin.tail]) m
    · have hswap : Fin.cons u (j.succ.removeNth v) =
          (Fin.cons (v 0) (Fin.cons u (j.removeNth (Fin.tail v)))) ∘
            Equiv.swap (0 : Fin (k + 2)) 1 := by
        ext m; refine Fin.cases (by simp) (Fin.cases (by simp [Fin.removeNth]) fun r ↦ ?_) m
        have h0 : r.succ.succ ≠ (0 : Fin (k + 2)) := Fin.succ_ne_zero _
        have h1 : r.succ.succ ≠ (1 : Fin (k + 2)) := Fin.succ_inj.ne.mpr (Fin.succ_ne_zero r)
        simp only [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne h0 h1, Fin.cons_succ,
          Fin.removeNth, Fin.succAbove, Fin.tail, Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
        split_ifs <;> first | rfl | omega
      rw [hswap, φ.map_swap _ Fin.zero_ne_one, smul_neg, Fin.val_succ, pow_succ, mul_neg_one,
        neg_smul, neg_neg]
      let φ' : E [⋀^Fin (k + 1)]→ₗ[ℝ] F :=
        { toMultilinearMap := φ.curryLeft (v 0)
          map_eq_zero_of_eq' := fun w a b hab hne ↦
            φ.map_eq_zero_of_eq (Fin.cons (v 0) w) (i := a.succ) (j := b.succ)
              (by simpa using hab) (Fin.succ_inj.ne.mpr hne) }
      have ih := alternatingMap_cons_removeNth φ' (Fin.tail v) j u
      change (-1 : ℝ) ^ (j : ℕ) • φ' (Fin.cons u (j.removeNth (Fin.tail v))) = _
      rw [ih]; change φ (Fin.cons (v 0) (Function.update (Fin.tail v) j u)) = _
      congr 1; rw [cons_update_succ]; congr 1
      ext m; refine Fin.cases (by simp) (fun r ↦ by simp [Fin.tail]) m

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
  [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [T2Space F]

/-- Evaluation of a smooth `k`-form `α` at a fixed tangent tuple `w : Fin k → E` is
directionally differentiable at every `x ∈ U`, with derivative given by the first partial
Bastiani derivative. -/
theorem FrechetForm.eval_hasDirectionalDerivAt {U : Set E} {k : ℕ}
    (α : FrechetForm E F U k) {x : E} (hx : x ∈ U) (w : Fin k → E) :
    HasDirectionalDerivAt (fun y : E ↦ α y w)
      ((bastianiDeriv (fun p : E × (Fin k → E) ↦ α p.1 p.2) (x, w)).comp
        (ContinuousLinearMap.inl ℝ E (Fin k → E))) x := by
  have hd := (α.contDiffOn.of_le le_top).hasDirectionalDerivAt_bastianiDeriv
    (x := (x, w)) ⟨hx, trivial⟩
  rw [hasDirectionalDerivAt_iff_tendsto] at hd ⊢
  intro u; simpa [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply] using hd (u, 0)

/-- The directional derivative of `y ↦ α y w` at `x ∈ U` in direction `u` agrees with the total
Bastiani derivative of `(y, v) ↦ α y v` at `(x, w)` evaluated on `(u, 0)`. -/
theorem FrechetForm.baseDeriv_eq {U : Set E} {k : ℕ} (α : FrechetForm E F U k)
    {x : E} (hx : x ∈ U) (w : Fin k → E) (u : E) :
    bastianiDeriv (fun y : E ↦ α y w) x u =
      bastianiDeriv (fun p : E × (Fin k → E) ↦ α p.1 p.2) (x, w) (u, 0) := by
  rw [(α.eval_hasDirectionalDerivAt hx w).bastianiDeriv]; rfl

private theorem form_total_bastianiDeriv {U : Set E} {k : ℕ} (α : FrechetForm E F U k)
    {x : E} (hx : x ∈ U) (w η : Fin k → E) (u : E) :
    bastianiDeriv (fun p : E × (Fin k → E) ↦ α p.1 p.2) (x, w) (u, η) =
      bastianiDeriv (fun y : E ↦ α y w) x u + ∑ j : Fin k, α x (Function.update w j (η j)) := by
  have hd := (α.contDiffOn.of_le le_top).hasDirectionalDerivAt_bastianiDeriv
    (x := (x, w)) ⟨hx, trivial⟩
  have hsplit : (u, η) = (u, 0) +
      ∑ j : Fin k, ((0 : E), Pi.single (M := fun _ : Fin k ↦ E) j (η j)) := by
    refine Prod.ext (by simp [Prod.fst_sum]) ?_
    simp only [Prod.snd_add, Prod.snd_sum, zero_add]
    funext i; simp [Finset.sum_apply, Pi.single_apply]
  rw [hsplit, map_add, map_sum, ← α.baseDeriv_eq hx w u]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hdir := hasDirectionalDerivAt_iff_tendsto.mp hd
    (0, Pi.single (M := fun _ : Fin k ↦ E) j (η j))
  have hconst : Tendsto (fun t : ℝ ↦ t⁻¹ •
      (α (x + t • 0) (w + t • Pi.single (M := fun _ : Fin k ↦ E) j (η j)) - α x w))
      (𝓝[≠] 0) (𝓝 (α x (Function.update w j (η j)))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
    have hupd : w + t • Pi.single (M := fun _ : Fin k ↦ E) j (η j) =
        Function.update w j (w j + t • η j) := by
      ext i; by_cases hi : i = j
      · subst hi; simp
      · simp [Pi.single_eq_of_ne hi, Function.update_of_ne hi]
    rw [smul_zero, add_zero, hupd, (α x).map_update_add, (α x).map_update_smul,
      Function.update_eq_self, add_sub_cancel_left, inv_smul_smul₀ ht]
  exact tendsto_nhds_unique hdir hconst

/-- Chain rule for evaluating a smooth `k`-form `α` along a directionally differentiable
basepoint map `h` and tuple-valued map `g`. -/
theorem FrechetForm.comp_hasDirectionalDerivAt [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    {E₀ : Type*} [AddCommGroup E₀] [Module ℝ E₀] [TopologicalSpace E₀]
    [PolynormableSpace ℝ F] {U : Set E} (hU : IsOpen U) {k : ℕ} (α : FrechetForm E F U k)
    {h : E₀ → E} {dh : E₀ →L[ℝ] E} {g : E₀ → Fin k → E} {dg : E₀ →L[ℝ] Fin k → E}
    {x₀ : E₀} (hhx : h x₀ ∈ U)
    (hh : HasDirectionalDerivAt h dh x₀) (hg : HasDirectionalDerivAt g dg x₀) :
    HasDirectionalDerivAt (fun y : E₀ ↦ α (h y) (g y))
      ((bastianiDeriv (fun p : E × (Fin k → E) ↦ α p.1 p.2) (h x₀, g x₀)).comp
        (dh.prod dg)) x₀ := by
  have hα_c1 : ContDiffOn 1 (fun p : E × (Fin k → E) ↦ α p.1 p.2) (U ×ˢ Set.univ) :=
    α.contDiffOn.of_le le_top
  exact HasDirectionalDerivAt.comp (f := fun y : E₀ ↦ (h y, g y))
    (g := fun p : E × (Fin k → E) ↦ α p.1 p.2) ((hU.prod isOpen_univ).mem_nhds ⟨hhx, trivial⟩)
    (hh.prodMk hg) (fun _ hp ↦ hα_c1.hasDirectionalDerivAt_bastianiDeriv hp)
    (contDiffOnNat_zero.mp (hα_c1.contDiffOnNat_bastianiDeriv (m := 0) (hU.prod isOpen_univ)))

/-- Explicit product-rule formula for the Bastiani derivative of `y ↦ α (h y) (g y)` along a
directionally differentiable basepoint map `h` and tuple-valued map `g`. -/
theorem FrechetForm.comp_bastianiDeriv [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    {E₀ : Type*} [AddCommGroup E₀] [Module ℝ E₀] [TopologicalSpace E₀]
    [PolynormableSpace ℝ F] {U : Set E} (hU : IsOpen U) {k : ℕ} (α : FrechetForm E F U k)
    {h : E₀ → E} {dh : E₀ →L[ℝ] E} {g : E₀ → Fin k → E} {dg : E₀ →L[ℝ] Fin k → E}
    {x₀ : E₀} (hhx : h x₀ ∈ U)
    (hh : HasDirectionalDerivAt h dh x₀) (hg : HasDirectionalDerivAt g dg x₀) (u : E₀) :
    bastianiDeriv (fun y : E₀ ↦ α (h y) (g y)) x₀ u =
      bastianiDeriv (fun y : E ↦ α y (g x₀)) (h x₀) (dh u) +
        ∑ j : Fin k, α (h x₀) (Function.update (g x₀) j (dg u j)) := by
  rw [(α.comp_hasDirectionalDerivAt hU hhx hh hg).bastianiDeriv]
  simpa [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply] using
    form_total_bastianiDeriv α hhx (g x₀) (dg u) (dh u)

private theorem form_cons_vecField_bastianiDeriv [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [T2Space E] [PolynormableSpace ℝ F] {U : Set E} (hU : IsOpen U) {Z : E → E}
    (hZ : ContDiffOn ⊤ Z U) {k : ℕ} (α : FrechetForm E F U (k + 1)) {x : E} (hx : x ∈ U)
    (w : Fin k → E) (u : E) :
    bastianiDeriv (fun y : E ↦ α y (Fin.cons (Z y) w)) x u =
      bastianiDeriv (fun y : E ↦ α y (Fin.cons (Z x) w)) x u +
        α x (Fin.cons (bastianiDeriv Z x u) w) := by
  have hZ1 := (hZ.of_le le_top).hasDirectionalDerivAt_bastianiDeriv hx
  let dg : E →L[ℝ] Fin (k + 1) → E :=
    ContinuousLinearMap.pi fun m ↦ Fin.cases (bastianiDeriv Z x) (fun _ ↦ 0) m
  have hdg : HasDirectionalDerivAt (fun y : E ↦ Fin.cons (Z y) w) dg x := by
    rw [hasDirectionalDerivAt_iff_tendsto]; intro v; rw [tendsto_pi_nhds]; intro m
    refine Fin.cases ?_ (fun r ↦ ?_) m
    · simpa [dg] using hasDirectionalDerivAt_iff_tendsto.mp hZ1 v
    · simp [dg]
  have hcomp := α.comp_bastianiDeriv (h := id) hU hx (HasDirectionalDerivAt.id x) hdg u
  change bastianiDeriv (fun y : E ↦ α (id y) (Fin.cons (Z y) w)) x u = _
  rw [hcomp, Fin.sum_univ_succ]; dsimp only [id_eq, ContinuousLinearMap.id_apply]
  have htail : ∑ r : Fin k,
      α x (Function.update (Fin.cons (Z x) w : Fin (k + 1) → E) r.succ (dg u r.succ)) = 0 :=
    Finset.sum_eq_zero fun r _ ↦ (α x).map_update_zero _ _
  rw [htail, add_zero]; congr 1; congr 1
  ext m; refine Fin.cases (by simp [dg]) (fun r ↦ by simp) m

private noncomputable def evalAtBaseDerivLinear {U : Set E} {k : ℕ}
    (α : FrechetForm E F U k) {x : E} (hx : x ∈ U) : E →ₗ[ℝ] (E [⋀^Fin k]→ₗ[ℝ] F) where
  toFun u :=
    { toFun := fun w ↦ bastianiDeriv (fun y : E ↦ α y w) x u
      map_update_add' := fun w i a b ↦ by
        have h1 := α.eval_hasDirectionalDerivAt hx (Function.update w i a)
        have h2 := α.eval_hasDirectionalDerivAt hx (Function.update w i b)
        have hsum : (fun y : E ↦ α y (Function.update w i (a + b))) =
            fun y ↦ α y (Function.update w i a) + α y (Function.update w i b) :=
          funext fun y ↦ (α y).map_update_add w i a b
        rw [hsum, (h1.add h2).bastianiDeriv, add_apply, h1.bastianiDeriv, h2.bastianiDeriv]
      map_update_smul' := fun w i r a ↦ by
        have h1 := α.eval_hasDirectionalDerivAt hx (Function.update w i a)
        have hsm : (fun y : E ↦ α y (Function.update w i (r • a))) =
            fun y ↦ r • α y (Function.update w i a) :=
          funext fun y ↦ (α y).map_update_smul w i r a
        rw [hsm, (h1.const_smul r).bastianiDeriv, smul_apply, h1.bastianiDeriv]; rfl
      map_eq_zero_of_eq' := fun w i j hij hne ↦ by
        have h0 : (fun y : E ↦ α y w) = fun _ : E ↦ (0 : F) :=
          funext fun y ↦ (α y).map_eq_zero_of_eq w hij hne
        rw [h0, (HasDirectionalDerivAt.const (0 : F) x).bastianiDeriv]; rfl }
  map_add' u₁ u₂ := by ext w; exact (bastianiDeriv (fun y : E ↦ α y w) x).map_add u₁ u₂
  map_smul' r u := by ext w; exact (bastianiDeriv (fun y : E ↦ α y w) x).map_smul r u

end AlternatingAndFormDerivAPI

/-! ### Fréchet exterior derivative and pullback -/

section ExteriorDerivative

section ExtDerivDefAndAPI

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
  [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [T2Space F]
  {U : Set E} (hU : IsOpen U)

/-- **Fréchet exterior derivative** $d\alpha$ of a smooth `k`-form `α : FrechetForm E F U k`
on an open set `U`, defined for `x ∈ U` by the Cartan alternating directional-derivative formula
and `0` outside `U`. -/
noncomputable def frechetExtDeriv {k : ℕ} (α : FrechetForm E F U k) :
    FrechetForm E F U (k + 1) where
  toFun x := by
    classical
    exact if hx : x ∈ U then AlternatingMap.alternatizeUncurryFin (evalAtBaseDerivLinear α hx)
      else 0
  contDiffOn := by
    have hD := α.contDiffOn.contDiffOn_top_bastianiDeriv (hU.prod isOpen_univ)
    have hsum : ContDiffOn ⊤
        (fun p : E × (Fin (k + 1) → E) ↦ ∑ i : Fin (k + 1), (-1 : ℝ) ^ (i : ℕ) •
          bastianiDeriv (fun q : E × (Fin k → E) ↦ α q.1 q.2)
            (p.1, i.removeNth p.2) (p.2 i, 0)) (U ×ˢ Set.univ) :=
      contDiffOn_sum Finset.univ fun i _ ↦ by
        let A : (E × (Fin (k + 1) → E)) →L[ℝ] (E × (Fin k → E)) × (E × (Fin k → E)) :=
          ((ContinuousLinearMap.fst ℝ E (Fin (k + 1) → E)).prod
              ((removeNthCLM E i).comp (ContinuousLinearMap.snd ℝ E (Fin (k + 1) → E)))).prod
            (((ContinuousLinearMap.proj (R := ℝ) i).comp
                (ContinuousLinearMap.snd ℝ E (Fin (k + 1) → E))).prod 0)
        exact (hD.comp_clm A fun (p : E × (Fin (k + 1) → E)) (hp : p ∈ U ×ˢ Set.univ) ↦
          ⟨⟨hp.1, trivial⟩, trivial⟩).const_smul ((-1 : ℝ) ^ (i : ℕ))
    refine hsum.congr (hU.prod isOpen_univ) fun ⟨x, v⟩ hx ↦ ?_
    classical
    change (if h : x ∈ U then AlternatingMap.alternatizeUncurryFin (evalAtBaseDerivLinear α h)
      else 0) v = _
    split_ifs with h
    · rw [AlternatingMap.alternatizeUncurryFin_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [zsmul_neg_one_pow_eq_smul]; congr 1; exact α.baseDeriv_eq h (i.removeNth v) (v i)
    · exact absurd hx.1 h

/-- Definitional pointwise characterization of `frechetExtDeriv` on `E`. -/
theorem frechetExtDeriv_def {k : ℕ} (α : FrechetForm E F U k) (x : E) (v : Fin (k + 1) → E) :
    frechetExtDeriv hU α x v = by
      classical
      exact if x ∈ U then ∑ i : Fin (k + 1), (-1 : ℝ) ^ (i : ℕ) •
        bastianiDeriv (fun y : E ↦ α y (i.removeNth v)) x (v i) else 0 := by
  classical
  change (if h : x ∈ U then AlternatingMap.alternatizeUncurryFin (evalAtBaseDerivLinear α h)
    else 0) v = _
  split_ifs with h
  · rw [AlternatingMap.alternatizeUncurryFin_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [zsmul_neg_one_pow_eq_smul]; rfl
  · rfl

/-- Evaluation of `frechetExtDeriv hU α` at `x ∈ U` on a tuple `v : Fin (k + 1) → E`. -/
@[simp, grind =]
theorem frechetExtDeriv_apply {k : ℕ} (α : FrechetForm E F U k) {x : E} (hx : x ∈ U)
    (v : Fin (k + 1) → E) :
    frechetExtDeriv hU α x v =
      ∑ i : Fin (k + 1), (-1 : ℝ) ^ (i : ℕ) •
        bastianiDeriv (fun y : E ↦ α y (i.removeNth v)) x (v i) := by
  classical
  rw [frechetExtDeriv_def hU α x v, ite_eq_left_iff.mpr (fun h ↦ absurd hx h)]

/-- `frechetExtDeriv hU α` vanishes outside `U`. -/
@[simp, grind =]
theorem frechetExtDeriv_apply_of_notMem {k : ℕ} (α : FrechetForm E F U k) {x : E}
    (hx : x ∉ U) : frechetExtDeriv hU α x = 0 := by
  classical
  ext v; rw [frechetExtDeriv_def hU α x v, ite_eq_right_iff.mpr (fun h ↦ absurd h hx)]; rfl

/-- Exterior derivative of the zero form vanishes. -/
@[simp, grind =]
theorem frechetExtDeriv_zero (k : ℕ) : frechetExtDeriv hU (0 : FrechetForm E F U k) = 0 := by
  ext x v; by_cases hx : x ∈ U
  · rw [frechetExtDeriv_apply hU _ hx, FrechetForm.zero_apply, zero_apply]
    exact Finset.sum_eq_zero fun i _ ↦ by
      have h0 : (fun _ : E ↦ (0 : F)) = fun y ↦ (0 : FrechetForm E F U k) y (i.removeNth v) := rfl
      rw [← h0, (HasDirectionalDerivAt.const (0 : F) x).bastianiDeriv]; simp
  · simp [frechetExtDeriv_apply_of_notMem hU _ hx]

/-- Additivity of `frechetExtDeriv`. -/
@[simp, grind =]
theorem frechetExtDeriv_add {k : ℕ} (α₁ α₂ : FrechetForm E F U k) :
    frechetExtDeriv hU (α₁ + α₂) = frechetExtDeriv hU α₁ + frechetExtDeriv hU α₂ := by
  ext x v; by_cases hx : x ∈ U
  · simp only [FrechetForm.add_apply, add_apply, frechetExtDeriv_apply hU _ hx]
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h1 := α₁.eval_hasDirectionalDerivAt hx (i.removeNth v)
    have h2 := α₂.eval_hasDirectionalDerivAt hx (i.removeNth v)
    rw [(h1.add h2).bastianiDeriv, add_apply, h1.bastianiDeriv, h2.bastianiDeriv, smul_add]
  · simp [frechetExtDeriv_apply_of_notMem hU _ hx]

/-- Negation compatibility of `frechetExtDeriv`. -/
@[simp, grind =]
theorem frechetExtDeriv_neg {k : ℕ} (α : FrechetForm E F U k) :
    frechetExtDeriv hU (-α) = -frechetExtDeriv hU α := by
  ext x v; by_cases hx : x ∈ U
  · simp only [FrechetForm.neg_apply, neg_apply, frechetExtDeriv_apply hU _ hx]
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h1 := α.eval_hasDirectionalDerivAt hx (i.removeNth v)
    rw [h1.neg.bastianiDeriv, neg_apply, h1.bastianiDeriv, smul_neg]
  · simp [frechetExtDeriv_apply_of_notMem hU _ hx]

/-- Subtraction compatibility of `frechetExtDeriv`. -/
@[simp, grind =]
theorem frechetExtDeriv_sub {k : ℕ} (α₁ α₂ : FrechetForm E F U k) :
    frechetExtDeriv hU (α₁ - α₂) = frechetExtDeriv hU α₁ - frechetExtDeriv hU α₂ := by
  rw [sub_eq_add_neg, frechetExtDeriv_add, frechetExtDeriv_neg, ← sub_eq_add_neg]

/-- Scalar homogeneity of `frechetExtDeriv`. -/
@[simp, grind =]
theorem frechetExtDeriv_smul (r : ℝ) {k : ℕ} (α : FrechetForm E F U k) :
    frechetExtDeriv hU (r • α) = r • frechetExtDeriv hU α := by
  ext x v; by_cases hx : x ∈ U
  · simp only [FrechetForm.smul_apply, smul_apply, frechetExtDeriv_apply hU _ hx, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h1 := α.eval_hasDirectionalDerivAt hx (i.removeNth v)
    rw [(h1.const_smul r).bastianiDeriv, smul_apply, h1.bastianiDeriv, smul_comm]
  · simp [frechetExtDeriv_apply_of_notMem hU _ hx]

end ExtDerivDefAndAPI

/-- **Nilpotency of the Fréchet exterior derivative** ($d \circ d = 0$). -/
theorem frechetExtDeriv_frechetExtDeriv {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [AddCommGroup F] [Module ℝ F] [UniformSpace F] [hF : IsFrechetSpace ℝ F]
    {U : Set E} (hU : IsOpen U) {k : ℕ} (α : FrechetForm E F U k) :
    frechetExtDeriv hU (frechetExtDeriv hU α) = 0 := by
  have := hF.polynormableSpace; have := PolynormableSpace.continuousSMul ℝ F
  ext x v; by_cases hx : x ∈ U
  · rw [frechetExtDeriv_apply hU _ hx, FrechetForm.zero_apply, zero_apply]
    have hterm : ∀ i : Fin (k + 2),
        bastianiDeriv (fun y : E ↦ frechetExtDeriv hU α y (i.removeNth v)) x (v i) =
          ∑ j : Fin (k + 1), (-1 : ℝ) ^ (j : ℕ) • bastianiDeriv (fun p : E × E ↦
            bastianiDeriv (fun y : E ↦ α y (j.removeNth (i.removeNth v))) p.1 p.2)
            (x, (i.removeNth v) j) (v i, 0) := fun i ↦ by
      have hev : (fun y : E ↦ frechetExtDeriv hU α y (i.removeNth v)) =ᶠ[𝓝 x]
          fun y ↦ ∑ j : Fin (k + 1), (-1 : ℝ) ^ (j : ℕ) •
            bastianiDeriv (fun z : E ↦ α z (j.removeNth (i.removeNth v))) y
              ((i.removeNth v) j) := by
        filter_upwards [hU.mem_nhds hx] with y hy; exact frechetExtDeriv_apply hU α hy _
      have hsum_d := hasDirectionalDerivAt_sum (x := x)
        (t := (Finset.univ : Finset (Fin (k + 1))))
        (f := fun (j : Fin (k + 1)) (y : E) ↦ (-1 : ℝ) ^ (j : ℕ) •
          bastianiDeriv (fun z : E ↦ α z (j.removeNth (i.removeNth v))) y ((i.removeNth v) j))
        (df := fun (j : Fin (k + 1)) ↦ (-1 : ℝ) ^ (j : ℕ) •
          (bastianiDeriv (fun p : E × E ↦
            bastianiDeriv (fun z : E ↦ α z (j.removeNth (i.removeNth v))) p.1 p.2)
            (x, (i.removeNth v) j)).comp (ContinuousLinearMap.inl ℝ E E)) fun j _ ↦ by
        set w := j.removeNth (i.removeNth v)
        have hαw : ContDiffOn ⊤ (fun z : E ↦ α z w) U :=
          α.contDiffOn.comp ((ContDiff.id.contDiffOn).prodMk (ContDiffOn.const w))
            hU (hU.prod isOpen_univ) fun z hz ↦ ⟨hz, trivial⟩
        have hD2 := ((hαw.contDiffOn_top_bastianiDeriv hU).of_le
          (m := 1) le_top).hasDirectionalDerivAt_bastianiDeriv (x := (x, (i.removeNth v) j))
          ⟨hx, trivial⟩
        refine HasDirectionalDerivAt.const_smul ((-1 : ℝ) ^ (j : ℕ)) ?_
        rw [hasDirectionalDerivAt_iff_tendsto] at hD2 ⊢; intro u; simpa using hD2 (u, 0)
      rw [(hsum_d.congr_of_eventuallyEq hev).bastianiDeriv, FunLike.coe_sum, Finset.sum_apply]; rfl
    have hrew : ∑ i : Fin (k + 2), (-1 : ℝ) ^ (i : ℕ) •
        bastianiDeriv (fun y : E ↦ frechetExtDeriv hU α y (i.removeNth v)) x (v i) =
      ∑ i : Fin (k + 2), ∑ j : Fin (k + 1), (-1 : ℝ) ^ ((i : ℕ) + (j : ℕ)) •
        bastianiDeriv (fun p : E × E ↦
          bastianiDeriv (fun z : E ↦ α z (j.removeNth (i.removeNth v))) p.1 p.2)
          (x, (i.removeNth v) j) (v i, 0) :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [hterm i, Finset.smul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul, ← pow_add]
    rw [hrew]; refine alternating_double_sum_eq_zero _ fun p ↦ ?_
    obtain ⟨hv1, hv2⟩ := swapPair_eval v p; rw [swapPair_removeNth v p, hv1, hv2]
    set w := p.2.removeNth (p.1.removeNth v)
    have hαw : ContDiffOn 2 (fun z : E ↦ α z w) U :=
      (α.contDiffOn.comp ((ContDiff.id.contDiffOn).prodMk (ContDiffOn.const w))
        hU (hU.prod isOpen_univ) fun z hz ↦ ⟨hz, trivial⟩).of_le le_top
    exact bastiani_schwarz_symmetry_contDiffOn hU hαw hx (v p.1) ((p.1.removeNth v) p.2)
  · simp [frechetExtDeriv_apply_of_notMem hU _ hx]

end ExteriorDerivative

section Pullback

section PullbackDefAndAPI

variable {E E' F : Type*}
  [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
  [AddCommGroup E'] [Module ℝ E'] [TopologicalSpace E'] [IsTopologicalAddGroup E']
  [ContinuousSMul ℝ E'] [T2Space E']
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
  [IsTopologicalAddGroup F] [PolynormableSpace ℝ F] [ContinuousSMul ℝ F]
  {U : Set E} {V : Set E'} (hU : IsOpen U) (hV : IsOpen V)
  {f : E → E'} (hf : ContDiffOn ⊤ f U) (hMaps : MapsTo f U V)

/-- **Pullback** $f^*\beta$ of a smooth `k`-form `β : FrechetForm E' F V k` along a smooth map
`f : E → E'` mapping an open set `U` into `V`. -/
@[expose]
noncomputable def FrechetForm.pullback {k : ℕ} (β : FrechetForm E' F V k) :
    FrechetForm E F U k where
  toFun x := (β (f x)).compLinearMap (bastianiDeriv f x).toLinearMap
  contDiffOn := by
    have hfst : ContDiffOn ⊤ (fun p : E × (Fin k → E) ↦ f p.1) (U ×ˢ Set.univ) :=
      hf.comp_clm (ContinuousLinearMap.fst ℝ E (Fin k → E)) fun p hp ↦ hp.1
    have hDf := hf.contDiffOn_top_bastianiDeriv hU
    have hsnd : ContDiffOn ⊤ (fun p : E × (Fin k → E) ↦ fun i : Fin k ↦ bastianiDeriv f p.1 (p.2 i))
        (U ×ˢ Set.univ) := by
      rw [contDiffOn_pi]; intro i
      let A : (E × (Fin k → E)) →L[ℝ] E × E :=
        (ContinuousLinearMap.fst ℝ E (Fin k → E)).prod
          ((ContinuousLinearMap.proj (R := ℝ) i).comp (ContinuousLinearMap.snd ℝ E (Fin k → E)))
      exact hDf.comp_clm A fun (p : E × (Fin k → E)) (hp : p ∈ U ×ˢ Set.univ) ↦ ⟨hp.1, trivial⟩
    exact β.contDiffOn.comp (hfst.prodMk hsnd) (hU.prod isOpen_univ) (hV.prod isOpen_univ)
      fun p hp ↦ ⟨hMaps hp.1, trivial⟩

omit [IsTopologicalAddGroup F] in
/-- Definitional characterization of `FrechetForm.pullback` at a point `x : E`. -/
theorem FrechetForm.pullback_def {k : ℕ} (β : FrechetForm E' F V k) (x : E) :
    β.pullback hU hV hf hMaps x = (β (f x)).compLinearMap (bastianiDeriv f x).toLinearMap := rfl

omit [IsTopologicalAddGroup F] in
/-- Evaluation of `FrechetForm.pullback` on a tuple `v : Fin k → E`. -/
@[simp, grind =]
theorem FrechetForm.pullback_apply {k : ℕ} (β : FrechetForm E' F V k) (x : E) (v : Fin k → E) :
    β.pullback hU hV hf hMaps x v = β (f x) (fun i ↦ bastianiDeriv f x (v i)) := rfl

/-- Pullback of the zero form vanishes. -/
@[simp, grind =]
theorem FrechetForm.pullback_zero (k : ℕ) :
    (0 : FrechetForm E' F V k).pullback hU hV hf hMaps = 0 := by ext x v; rfl

/-- Additivity of pullback. -/
@[simp, grind =]
theorem FrechetForm.pullback_add {k : ℕ} (β₁ β₂ : FrechetForm E' F V k) :
    (β₁ + β₂).pullback hU hV hf hMaps =
      β₁.pullback hU hV hf hMaps + β₂.pullback hU hV hf hMaps := by ext x v; rfl

/-- Negation compatibility of pullback. -/
@[simp, grind =]
theorem FrechetForm.pullback_neg {k : ℕ} (β : FrechetForm E' F V k) :
    (-β).pullback hU hV hf hMaps = -β.pullback hU hV hf hMaps := by ext x v; rfl

/-- Subtraction compatibility of pullback. -/
@[simp, grind =]
theorem FrechetForm.pullback_sub {k : ℕ} (β₁ β₂ : FrechetForm E' F V k) :
    (β₁ - β₂).pullback hU hV hf hMaps =
      β₁.pullback hU hV hf hMaps - β₂.pullback hU hV hf hMaps := by ext x v; rfl

/-- Scalar homogeneity of pullback. -/
@[simp, grind =]
theorem FrechetForm.pullback_smul (r : ℝ) {k : ℕ} (β : FrechetForm E' F V k) :
    (r • β).pullback hU hV hf hMaps = r • β.pullback hU hV hf hMaps := by ext x v; rfl

end PullbackDefAndAPI

/-- Pullback along the identity map is the identity. -/
@[simp]
theorem FrechetForm.pullback_id {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [T2Space E] [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    [PolynormableSpace ℝ F] [ContinuousSMul ℝ F]
    {U : Set E} (hU : IsOpen U) {k : ℕ} (α : FrechetForm E F U k) :
    α.pullback hU hU (ContDiff.id.contDiffOn) (mapsTo_id U) = α := by
  ext x v; rw [FrechetForm.pullback_apply, (HasDirectionalDerivAt.id x).bastianiDeriv]; rfl

/-- Functoriality of pullback under composition on `U`. -/
theorem FrechetForm.pullback_comp {E E' E'' F : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [AddCommGroup E'] [Module ℝ E'] [TopologicalSpace E']
    [IsTopologicalAddGroup E'] [ContinuousSMul ℝ E'] [T2Space E']
    [AddCommGroup E''] [Module ℝ E''] [TopologicalSpace E''] [IsTopologicalAddGroup E'']
    [PolynormableSpace ℝ E''] [ContinuousSMul ℝ E''] [T2Space E'']
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    [PolynormableSpace ℝ F] [ContinuousSMul ℝ F]
    {U : Set E} {V : Set E'} {W : Set E''} (hU : IsOpen U) (hV : IsOpen V) (hW : IsOpen W)
    {f : E → E'} {g : E' → E''} (hf : ContDiffOn ⊤ f U) (hg : ContDiffOn ⊤ g V)
    (hMapsf : MapsTo f U V) (hMapsg : MapsTo g V W)
    {k : ℕ} (γ : FrechetForm E'' F W k) {x : E} (hx : x ∈ U) :
    (γ.pullback hV hW hg hMapsg).pullback hU hV hf hMapsf x =
      γ.pullback hU hW (hg.comp hf hU hV hMapsf) (hMapsg.comp hMapsf) x := by
  ext v; simp only [FrechetForm.pullback_apply]; congr 1; ext i
  have hf1 := (hf.of_le le_top).hasDirectionalDerivAt_bastianiDeriv hx
  have hg1 := hg.of_le (m := 1) le_top
  have hcomp := hf1.comp (hV.mem_nhds (hMapsf hx))
    (fun y hy ↦ hg1.hasDirectionalDerivAt_bastianiDeriv hy)
    (contDiffOnNat_zero.mp (hg1.contDiffOnNat_bastianiDeriv (m := 0) hV))
  rw [hcomp.bastianiDeriv]; rfl

/-- **Naturality of the Fréchet exterior derivative under pullback** ($d(f^*\beta) = f^*(d\beta)$)
at every point `x ∈ U`. -/
theorem frechetExtDeriv_pullback {E E' F : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [AddCommGroup E'] [Module ℝ E'] [UniformSpace E']
    [hE' : IsFrechetSpace ℝ E'] [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    [IsTopologicalAddGroup F] [PolynormableSpace ℝ F] [ContinuousSMul ℝ F] [T2Space F]
    {U : Set E} {V : Set E'} (hU : IsOpen U) (hV : IsOpen V)
    {f : E → E'} (hf : ContDiffOn ⊤ f U) (hMaps : MapsTo f U V)
    {k : ℕ} (β : FrechetForm E' F V k) {x : E} (hx : x ∈ U) :
    frechetExtDeriv hU (β.pullback hU hV hf hMaps) x =
      (frechetExtDeriv hV β).pullback hU hV hf hMaps x := by
  have := hE'.polynormableSpace; have := PolynormableSpace.continuousSMul ℝ E'
  ext v
  rw [frechetExtDeriv_apply hU _ hx, FrechetForm.pullback_apply,
    frechetExtDeriv_apply hV β (hMaps hx)]
  have hterm : ∀ i : Fin (k + 1),
      bastianiDeriv (fun y : E ↦ β (f y) (fun j : Fin k ↦ bastianiDeriv f y (i.removeNth v j)))
        x (v i) =
      bastianiDeriv (fun y : E' ↦ β y (fun j : Fin k ↦ bastianiDeriv f x (i.removeNth v j)))
        (f x) (bastianiDeriv f x (v i)) +
      ∑ j : Fin k, β (f x) (Function.update (fun m ↦ bastianiDeriv f x (i.removeNth v m)) j
        (bastianiDeriv (fun p : E × E ↦ bastianiDeriv f p.1 p.2) (x, i.removeNth v j)
          (v i, 0))) := fun i ↦ by
    have hf1 := (hf.of_le le_top).hasDirectionalDerivAt_bastianiDeriv hx
    have hDf1 : ContDiffOn 1 (fun p : E × E ↦ bastianiDeriv f p.1 p.2) (U ×ˢ Set.univ) :=
      (hf.contDiffOn_top_bastianiDeriv hU).of_le le_top
    let dg : E →L[ℝ] Fin k → E' := ContinuousLinearMap.pi fun j ↦
      (bastianiDeriv (fun p : E × E ↦ bastianiDeriv f p.1 p.2)
        (x, i.removeNth v j)).comp (ContinuousLinearMap.inl ℝ E E)
    have hdg : HasDirectionalDerivAt
        (fun y : E ↦ fun j : Fin k ↦ bastianiDeriv f y (i.removeNth v j)) dg x := by
      rw [hasDirectionalDerivAt_iff_tendsto]; intro u; rw [tendsto_pi_nhds]; intro j
      simpa [dg] using hasDirectionalDerivAt_iff_tendsto.mp
        (hDf1.hasDirectionalDerivAt_bastianiDeriv (x := (x, i.removeNth v j)) ⟨hx, trivial⟩) (u, 0)
    exact β.comp_bastianiDeriv hV (hMaps hx) hf1 hdg (v i)
  have hrem_eq : ∀ i : Fin (k + 1),
      (fun j : Fin k ↦ bastianiDeriv f x (i.removeNth v j)) =
        i.removeNth (fun m ↦ bastianiDeriv f x (v m)) := fun _ ↦ rfl
  simp_rw [FrechetForm.pullback_apply, hterm, smul_add, Finset.sum_add_distrib, hrem_eq]
  suffices hzero : ∑ i : Fin (k + 1), (-1 : ℝ) ^ (i : ℕ) •
      ∑ j : Fin k, β (f x) (Function.update (i.removeNth (fun m ↦ bastianiDeriv f x (v m))) j
        (bastianiDeriv (fun p : E × E ↦ bastianiDeriv f p.1 p.2) (x, i.removeNth v j)
          (v i, 0))) = 0 by rw [hzero, add_zero]
  cases k with
  | zero => simp
  | succ k' =>
    have hrew : ∑ i : Fin (k' + 2), (-1 : ℝ) ^ (i : ℕ) •
        ∑ j : Fin (k' + 1),
          β (f x) (Function.update (i.removeNth (fun m ↦ bastianiDeriv f x (v m))) j
            (bastianiDeriv (fun p : E × E ↦ bastianiDeriv f p.1 p.2) (x, i.removeNth v j)
              (v i, 0))) =
      ∑ i : Fin (k' + 2), ∑ j : Fin (k' + 1), (-1 : ℝ) ^ ((i : ℕ) + (j : ℕ)) •
        β (f x) (Fin.cons
          (bastianiDeriv (fun p : E × E ↦ bastianiDeriv f p.1 p.2) (x, i.removeNth v j) (v i, 0))
          (j.removeNth (i.removeNth (fun m ↦ bastianiDeriv f x (v m))))) :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by
          rw [← alternatingMap_cons_removeNth (β (f x)) _ j _, smul_smul, ← pow_add]
    rw [hrew]; refine alternating_double_sum_eq_zero _ fun p ↦ ?_
    obtain ⟨hv1, hv2⟩ := swapPair_eval v p
    rw [swapPair_removeNth (fun m ↦ bastianiDeriv f x (v m)) p, hv1, hv2,
      bastiani_schwarz_symmetry_contDiffOn hU (hf.of_le le_top) hx (v p.1) ((p.1.removeNth v) p.2)]

end Pullback

/-! ### Vector field bracket, Fréchet Lie derivative, and Cartan's magic formula -/

section LieDerivativeAndCartan

/-- **Lie bracket of smooth vector fields** $[X, Y](x) = D_x Y (X x) - D_x X (Y x)$. -/
@[expose]
noncomputable def vectorFieldBracket {E : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousSMul ℝ E]
    (X Y : E → E) (x : E) : E :=
  bastianiDeriv Y x (X x) - bastianiDeriv X x (Y x)

/-- Definitional characterization of `vectorFieldBracket`. -/
theorem vectorFieldBracket_def {E : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousSMul ℝ E]
    (X Y : E → E) :
    vectorFieldBracket X Y = fun x ↦ bastianiDeriv Y x (X x) - bastianiDeriv X x (Y x) := rfl

/-- Pointwise evaluation of `vectorFieldBracket`. -/
@[simp, grind =]
theorem vectorFieldBracket_apply {E : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousSMul ℝ E]
    (X Y : E → E) (x : E) :
    vectorFieldBracket X Y x = bastianiDeriv Y x (X x) - bastianiDeriv X x (Y x) := rfl

/-- The Lie bracket of two smooth vector fields on an open set `U` is smooth on `U`. -/
theorem contDiffOn_vectorFieldBracket {E : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [PolynormableSpace ℝ E] [ContinuousSMul ℝ E] [T2Space E]
    {U : Set E} (hU : IsOpen U) {X Y : E → E}
    (hX : ContDiffOn ⊤ X U) (hY : ContDiffOn ⊤ Y U) :
    ContDiffOn ⊤ (vectorFieldBracket X Y) U :=
  ((hY.contDiffOn_top_bastianiDeriv hU).comp ((ContDiff.id.contDiffOn).prodMk hX)
    hU (hU.prod isOpen_univ) fun _ hx ↦ ⟨hx, trivial⟩).sub
  ((hX.contDiffOn_top_bastianiDeriv hU).comp ((ContDiff.id.contDiffOn).prodMk hY)
    hU (hU.prod isOpen_univ) fun _ hx ↦ ⟨hx, trivial⟩)

section LieDerivDefAndAPI

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
  [IsTopologicalAddGroup F] [PolynormableSpace ℝ F] [ContinuousSMul ℝ F] [T2Space F]
  {U : Set E} (hU : IsOpen U) {X : E → E}

private noncomputable def lieDerivAltAt (X : E → E) {k : ℕ} (α : FrechetForm E F U k)
    {x : E} (hx : x ∈ U) : E [⋀^Fin k]→ₗ[ℝ] F where
  toFun v := bastianiDeriv (fun y : E ↦ α y v) x (X x) +
    ∑ j : Fin k, α x (Function.update v j (bastianiDeriv X x (v j)))
  map_update_add' := fun {_} v i a b ↦ by
    cases Subsingleton.elim ‹DecidableEq (Fin k)› (instDecidableEqFin k)
    have h1 : bastianiDeriv (fun y : E ↦ α y (Function.update v i (a + b))) x (X x) =
        bastianiDeriv (fun y : E ↦ α y (Function.update v i a)) x (X x) +
          bastianiDeriv (fun y : E ↦ α y (Function.update v i b)) x (X x) :=
      (evalAtBaseDerivLinear α hx (X x)).map_update_add v i a b
    have hsum : ∑ j : Fin k, α x (Function.update (Function.update v i (a + b)) j
          (bastianiDeriv X x (Function.update v i (a + b) j))) =
      (∑ j : Fin k, α x (Function.update (Function.update v i a) j
          (bastianiDeriv X x (Function.update v i a j)))) +
      ∑ j : Fin k, α x (Function.update (Function.update v i b) j
          (bastianiDeriv X x (Function.update v i b j))) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hji : j = i
      · subst hji; simp only [Function.update_self, Function.update_idem, map_add,
          (α x).map_update_add]
      · simp only [Function.update_of_ne hji]
        rw [Function.update_comm (Ne.symm hji),
          Function.update_comm (Ne.symm hji) (f := v) (v := a),
          Function.update_comm (Ne.symm hji) (f := v) (v := b), (α x).map_update_add]
    rw [h1, hsum]; abel
  map_update_smul' := fun {_} v i r a ↦ by
    cases Subsingleton.elim ‹DecidableEq (Fin k)› (instDecidableEqFin k)
    have h1 : bastianiDeriv (fun y : E ↦ α y (Function.update v i (r • a))) x (X x) =
        r • bastianiDeriv (fun y : E ↦ α y (Function.update v i a)) x (X x) :=
      (evalAtBaseDerivLinear α hx (X x)).map_update_smul v i r a
    have hsum : ∑ j : Fin k, α x (Function.update (Function.update v i (r • a)) j
          (bastianiDeriv X x (Function.update v i (r • a) j))) =
      r • ∑ j : Fin k, α x (Function.update (Function.update v i a) j
          (bastianiDeriv X x (Function.update v i a j))) := by
      rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hji : j = i
      · subst hji; simp only [Function.update_self, Function.update_idem, map_smul,
          (α x).map_update_smul]
      · simp only [Function.update_of_ne hji]
        rw [Function.update_comm (Ne.symm hji),
          Function.update_comm (Ne.symm hji) (f := v) (v := a), (α x).map_update_smul]
    rw [h1, hsum, smul_add]; rfl
  map_eq_zero_of_eq' v i j hij hne := by
    have h1 : bastianiDeriv (fun y : E ↦ α y v) x (X x) = 0 :=
      (evalAtBaseDerivLinear α hx (X x)).map_eq_zero_of_eq v hij hne
    rw [h1, zero_add]
    have hsub : ∀ m : Fin k, m ∉ ({i, j} : Finset (Fin k)) →
        α x (Function.update v m (bastianiDeriv X x (v m))) = 0 := fun m hm ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
      exact (α x).map_eq_zero_of_eq _ (i := i) (j := j)
        (by rw [Function.update_of_ne (Ne.symm hm.1), Function.update_of_ne (Ne.symm hm.2), hij])
        hne
    rw [← Finset.sum_subset (Finset.subset_univ ({i, j} : Finset (Fin k))) (fun m _ hm ↦ hsub m hm),
      Finset.sum_pair hne]
    have hswap : Function.update v j (bastianiDeriv X x (v j)) =
        (Function.update v i (bastianiDeriv X x (v i))) ∘ Equiv.swap i j := by
      ext m; by_cases hmi : m = i
      · subst hmi; simp only [Function.comp_apply, Equiv.swap_apply_left,
          Function.update_of_ne hne, Function.update_of_ne (Ne.symm hne), hij]
      · by_cases hmj : m = j
        · subst hmj; simp only [Function.comp_apply, Equiv.swap_apply_right,
            Function.update_self, hij]
        · simp [Function.update_of_ne hmi, Function.update_of_ne hmj,
            Equiv.swap_apply_of_ne_of_ne hmi hmj]
    rw [hswap, (α x).map_swap _ hne, add_neg_cancel]

/-- **Fréchet Lie derivative** $\mathcal{L}_X \alpha$ of a smooth `k`-form
`α : FrechetForm E F U k` along a smooth vector field `X` on an open set `U`. -/
noncomputable def frechetLieDeriv (hX : ContDiffOn ⊤ X U) {k : ℕ}
    (α : FrechetForm E F U k) : FrechetForm E F U k where
  toFun x := by
    classical
    exact if hx : x ∈ U then lieDerivAltAt X α hx else 0
  contDiffOn := by
    have hDα := α.contDiffOn.contDiffOn_top_bastianiDeriv (hU.prod isOpen_univ)
    have hDX := hX.contDiffOn_top_bastianiDeriv hU
    have hterm1 : ContDiffOn ⊤ (fun p : E × (Fin k → E) ↦
          bastianiDeriv (fun q : E × (Fin k → E) ↦ α q.1 q.2) (p.1, p.2) (X p.1, 0))
        (U ×ˢ Set.univ) :=
      hDα.comp ((ContDiff.id.contDiffOn).prodMk
        ((hX.comp_clm (ContinuousLinearMap.fst ℝ E (Fin k → E))
          fun (p : E × (Fin k → E)) (hp : p ∈ U ×ˢ Set.univ) ↦ hp.1).prodMk
          (ContDiffOn.const (0 : Fin k → E))))
        (hU.prod isOpen_univ) ((hU.prod isOpen_univ).prod isOpen_univ)
        fun p hp ↦ ⟨⟨hp.1, trivial⟩, trivial⟩
    have hsum : ContDiffOn ⊤ (fun p : E × (Fin k → E) ↦
          ∑ j : Fin k, α p.1 (Function.update p.2 j (bastianiDeriv X p.1 (p.2 j))))
        (U ×ˢ Set.univ) :=
      contDiffOn_sum Finset.univ fun j _ ↦ by
        have hupd : ContDiffOn ⊤ (fun p : E × (Fin k → E) ↦
              Function.update p.2 j (bastianiDeriv X p.1 (p.2 j))) (U ×ˢ Set.univ) := by
          rw [contDiffOn_pi]; intro m; by_cases hm : m = j
          · subst hm
            let A : (E × (Fin k → E)) →L[ℝ] E × E :=
              (ContinuousLinearMap.fst ℝ E (Fin k → E)).prod
                ((ContinuousLinearMap.proj (R := ℝ) m).comp
                  (ContinuousLinearMap.snd ℝ E (Fin k → E)))
            exact (hDX.comp_clm A fun (p : E × (Fin k → E)) (hp : p ∈ U ×ˢ Set.univ) ↦
              ⟨hp.1, trivial⟩).congr (hU.prod isOpen_univ) fun p _ ↦ by simp [A]
          · exact (ContDiffOn.clm ((ContinuousLinearMap.proj (R := ℝ) m).comp
              (ContinuousLinearMap.snd ℝ E (Fin k → E)))).congr (hU.prod isOpen_univ)
              fun p _ ↦ by simp [Function.update_of_ne hm]
        exact α.contDiffOn.comp
          ((ContDiffOn.clm (ContinuousLinearMap.fst ℝ E (Fin k → E))).prodMk hupd)
          (hU.prod isOpen_univ) (hU.prod isOpen_univ) fun p hp ↦ ⟨hp.1, trivial⟩
    refine (hterm1.add hsum).congr (hU.prod isOpen_univ) fun ⟨x, v⟩ hx ↦ ?_
    classical
    change (if h : x ∈ U then lieDerivAltAt X α h else 0) v = _
    split_ifs with h
    · change bastianiDeriv (fun y : E ↦ α y v) x (X x) + _ = _
      rw [α.baseDeriv_eq h v (X x)]
    · exact absurd hx.1 h

/-- Definitional pointwise characterization of `frechetLieDeriv`. -/
theorem frechetLieDeriv_def (hX : ContDiffOn ⊤ X U) {k : ℕ} (α : FrechetForm E F U k)
    (x : E) (v : Fin k → E) :
    frechetLieDeriv hU hX α x v = by
      classical
      exact if x ∈ U then bastianiDeriv (fun y : E ↦ α y v) x (X x) +
        ∑ j : Fin k, α x (Function.update v j (bastianiDeriv X x (v j))) else 0 := by
  classical
  change (if h : x ∈ U then lieDerivAltAt X α h else 0) v = _
  split_ifs with h <;> rfl

/-- Pointwise evaluation of `frechetLieDeriv hU hX α` at `x ∈ U`. -/
@[simp, grind =]
theorem frechetLieDeriv_apply (hX : ContDiffOn ⊤ X U) {k : ℕ} (α : FrechetForm E F U k)
    {x : E} (hx : x ∈ U) (v : Fin k → E) :
    frechetLieDeriv hU hX α x v =
      bastianiDeriv (fun y : E ↦ α y v) x (X x) +
        ∑ j : Fin k, α x (Function.update v j (bastianiDeriv X x (v j))) := by
  classical
  rw [frechetLieDeriv_def hU hX α x v, ite_eq_left_iff.mpr (fun h ↦ absurd hx h)]

/-- `frechetLieDeriv hU hX α` vanishes outside `U`. -/
@[simp, grind =]
theorem frechetLieDeriv_apply_of_notMem (hX : ContDiffOn ⊤ X U) {k : ℕ}
    (α : FrechetForm E F U k) {x : E} (hx : x ∉ U) :
    frechetLieDeriv hU hX α x = 0 := by
  classical
  ext v; rw [frechetLieDeriv_def hU hX α x v, ite_eq_right_iff.mpr (fun h ↦ absurd h hx)]; rfl

/-- Lie derivative of the zero form vanishes. -/
@[simp, grind =]
theorem frechetLieDeriv_zero (hX : ContDiffOn ⊤ X U) (k : ℕ) :
    frechetLieDeriv hU hX (0 : FrechetForm E F U k) = 0 := by
  ext x v; by_cases hx : x ∈ U
  · rw [frechetLieDeriv_apply hU hX _ hx]
    have h0 : (fun _ : E ↦ (0 : F)) = fun y ↦ (0 : FrechetForm E F U k) y v := rfl
    rw [← h0, (HasDirectionalDerivAt.const (0 : F) x).bastianiDeriv]; simp
  · simp [frechetLieDeriv_apply_of_notMem hU hX _ hx]

/-- Additivity of `frechetLieDeriv` in the differential form. -/
@[simp, grind =]
theorem frechetLieDeriv_add (hX : ContDiffOn ⊤ X U) {k : ℕ} (α₁ α₂ : FrechetForm E F U k) :
    frechetLieDeriv hU hX (α₁ + α₂) =
      frechetLieDeriv hU hX α₁ + frechetLieDeriv hU hX α₂ := by
  ext x v; by_cases hx : x ∈ U
  · simp only [FrechetForm.add_apply, add_apply, frechetLieDeriv_apply hU hX _ hx]
    have h1 := α₁.eval_hasDirectionalDerivAt hx v
    have h2 := α₂.eval_hasDirectionalDerivAt hx v
    rw [(h1.add h2).bastianiDeriv, add_apply, h1.bastianiDeriv, h2.bastianiDeriv,
      Finset.sum_add_distrib]; abel
  · simp [frechetLieDeriv_apply_of_notMem hU hX _ hx]

/-- Scalar homogeneity of `frechetLieDeriv` in the differential form. -/
@[simp, grind =]
theorem frechetLieDeriv_smul (hX : ContDiffOn ⊤ X U) (r : ℝ) {k : ℕ}
    (α : FrechetForm E F U k) :
    frechetLieDeriv hU hX (r • α) = r • frechetLieDeriv hU hX α := by
  ext x v; by_cases hx : x ∈ U
  · simp only [FrechetForm.smul_apply, smul_apply, frechetLieDeriv_apply hU hX _ hx]
    have h1 := α.eval_hasDirectionalDerivAt hx v
    rw [(h1.const_smul r).bastianiDeriv, smul_apply, h1.bastianiDeriv, ← Finset.smul_sum, smul_add]
  · simp [frechetLieDeriv_apply_of_notMem hU hX _ hx]

/-- On `0`-forms, $\mathcal{L}_X f = \iota_X (df)$ on `U`. -/
theorem frechetLieDeriv_zero_eq_interiorProduct_frechetExtDeriv (hX : ContDiffOn ⊤ X U)
    (f : FrechetForm E F U 0) {x : E} (hx : x ∈ U) :
    frechetLieDeriv hU hX f x = interiorProduct hU hX (frechetExtDeriv hU f) x := by
  ext v
  rw [frechetLieDeriv_apply hU hX f hx, interiorProduct_apply, frechetExtDeriv_apply hU f hx,
    Fin.sum_univ_one]
  simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, Fin.val_zero, pow_zero, one_smul,
    Fin.cons_zero]
  have hfun : (fun y : E ↦ f y v) =
      fun y : E ↦ f y ((0 : Fin 1).removeNth (Fin.cons (X x) v : Fin 1 → E)) :=
    funext fun y ↦ congrArg (f y) (funext fun i ↦ Fin.elim0 i)
  rw [hfun]

/-- **Cartan's magic formula** ($\mathcal{L}_X \alpha = \iota_X (d\alpha) + d(\iota_X \alpha)$)
for smooth Fréchet `(k + 1)`-forms on an open set `U`. -/
theorem frechetLieDeriv_eq_interiorProduct_frechetExtDeriv_add
    (hX : ContDiffOn ⊤ X U) {k : ℕ} (α : FrechetForm E F U (k + 1)) {x : E} (hx : x ∈ U) :
    frechetLieDeriv hU hX α x =
      (interiorProduct hU hX (frechetExtDeriv hU α) +
        frechetExtDeriv hU (interiorProduct hU hX α)) x := by
  ext v
  rw [frechetLieDeriv_apply hU hX α hx, FrechetForm.add_apply, add_apply,
    interiorProduct_apply, frechetExtDeriv_apply hU α hx,
    frechetExtDeriv_apply hU (interiorProduct hU hX α) hx]
  conv_rhs => lhs; rw [Fin.sum_univ_succ]
  have hcons0 : (0 : Fin (k + 2)).removeNth (Fin.cons (X x) v : Fin (k + 2) → E) = v := by
    ext j; simp [Fin.removeNth]
  have hcons_succ : ∀ j : Fin (k + 1),
      j.succ.removeNth (Fin.cons (X x) v : Fin (k + 2) → E) = Fin.cons (X x) (j.removeNth v) :=
    fun j ↦ by ext m; refine Fin.cases (by simp [Fin.removeNth]) (fun r ↦ by simp [Fin.removeNth]) m
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.cons_zero, hcons0, Fin.cons_succ, hcons_succ,
    interiorProduct_apply, form_cons_vecField_bastianiDeriv hU hX α hx, smul_add,
    Finset.sum_add_distrib]
  have hcancel : (∑ j : Fin (k + 1), (-1 : ℝ) ^ (j.succ : ℕ) •
        bastianiDeriv (fun y : E ↦ α y (Fin.cons (X x) (j.removeNth v))) x (v j)) +
      ∑ j : Fin (k + 1), (-1 : ℝ) ^ (j : ℕ) •
        bastianiDeriv (fun y : E ↦ α y (Fin.cons (X x) (j.removeNth v))) x (v j) = 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun j _ ↦ by
      rw [Fin.val_succ, pow_succ, mul_neg_one, neg_smul, neg_add_cancel]
  have hupd : ∑ j : Fin (k + 1), (-1 : ℝ) ^ (j : ℕ) •
        α x (Fin.cons (bastianiDeriv X x (v j)) (j.removeNth v)) =
      ∑ j : Fin (k + 1), α x (Function.update v j (bastianiDeriv X x (v j))) :=
    Finset.sum_congr rfl fun j _ ↦ alternatingMap_cons_removeNth (α x) v j _
  rw [hupd, add_assoc, ← add_assoc (∑ j : Fin (k + 1), _), hcancel, zero_add]

/-- **Commutation of Lie derivative and interior product**
($[\mathcal{L}_X, \iota_Y] = \iota_{[X, Y]}$) on an open set `U`. -/
theorem frechetLieDeriv_interiorProduct [PolynormableSpace ℝ E]
    {Y : E → E} (hX : ContDiffOn ⊤ X U) (hY : ContDiffOn ⊤ Y U)
    {k : ℕ} (α : FrechetForm E F U (k + 1)) {x : E} (hx : x ∈ U) :
    frechetLieDeriv hU hX (interiorProduct hU hY α) x -
      interiorProduct hU hY (frechetLieDeriv hU hX α) x =
      interiorProduct hU (contDiffOn_vectorFieldBracket hU hX hY) α x := by
  ext v
  rw [sub_apply, frechetLieDeriv_apply hU hX _ hx, interiorProduct_apply,
    frechetLieDeriv_apply hU hX α hx, interiorProduct_apply, vectorFieldBracket_apply]
  have hd_iota : bastianiDeriv (fun y : E ↦ interiorProduct hU hY α y v) x (X x) =
      bastianiDeriv (fun y : E ↦ α y (Fin.cons (Y x) v)) x (X x) +
        α x (Fin.cons (bastianiDeriv Y x (X x)) v) :=
    form_cons_vecField_bastianiDeriv hU hY α hx v (X x)
  rw [hd_iota, Fin.sum_univ_succ]
  have hupd0 : Function.update (Fin.cons (Y x) v : Fin (k + 1) → E) 0
      (bastianiDeriv X x ((Fin.cons (Y x) v : Fin (k + 1) → E) 0)) =
      Fin.cons (bastianiDeriv X x (Y x)) v := by
    ext m; refine Fin.cases (by simp) (fun r ↦ by simp) m
  have hupd_succ : ∀ j : Fin k,
      Function.update (Fin.cons (Y x) v : Fin (k + 1) → E) j.succ
        (bastianiDeriv X x ((Fin.cons (Y x) v : Fin (k + 1) → E) j.succ)) =
        Fin.cons (Y x) (Function.update v j (bastianiDeriv X x (v j))) := fun j ↦ by
    rw [Fin.cons_succ, cons_update_succ]
  simp only [interiorProduct_apply, hupd0, hupd_succ]
  have hsub_eq : α x (Fin.cons (bastianiDeriv Y x (X x)) v) -
      α x (Fin.cons (bastianiDeriv X x (Y x)) v) =
      α x (Fin.cons (bastianiDeriv Y x (X x) - bastianiDeriv X x (Y x)) v) :=
    (DFunLike.congr_fun
      (map_sub (α x).curryLeft (bastianiDeriv Y x (X x)) (bastianiDeriv X x (Y x))) v).symm
  rw [← hsub_eq]; abel

end LieDerivDefAndAPI

/-- **Commutation of Lie derivative and exterior derivative**
($\mathcal{L}_X \circ d = d \circ \mathcal{L}_X$) on an open set `U`. -/
theorem frechetLieDeriv_frechetExtDeriv {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [T2Space E] [AddCommGroup F] [Module ℝ F] [UniformSpace F]
    [hF : IsFrechetSpace ℝ F] {U : Set E} (hU : IsOpen U) {X : E → E} (hX : ContDiffOn ⊤ X U)
    {k : ℕ} (α : FrechetForm E F U k) {x : E} (hx : x ∈ U) :
    frechetLieDeriv hU hX (frechetExtDeriv hU α) x =
      frechetExtDeriv hU (frechetLieDeriv hU hX α) x := by
  have := hF.polynormableSpace; have := PolynormableSpace.continuousSMul ℝ F
  rw [frechetLieDeriv_eq_interiorProduct_frechetExtDeriv_add hU hX (frechetExtDeriv hU α) hx,
    frechetExtDeriv_frechetExtDeriv hU α, interiorProduct_zero, zero_add]
  cases k with
  | zero =>
    have heq : frechetLieDeriv hU hX α = interiorProduct hU hX (frechetExtDeriv hU α) := by
      ext y v; by_cases hy : y ∈ U
      · rw [frechetLieDeriv_zero_eq_interiorProduct_frechetExtDeriv hU hX α hy]
      · rw [frechetLieDeriv_apply_of_notMem hU hX α hy, interiorProduct_apply,
          frechetExtDeriv_apply_of_notMem hU α hy]; rfl
    rw [heq]
  | succ k' =>
    have heq : frechetLieDeriv hU hX α =
        interiorProduct hU hX (frechetExtDeriv hU α) +
          frechetExtDeriv hU (interiorProduct hU hX α) := by
      ext y v; by_cases hy : y ∈ U
      · rw [frechetLieDeriv_eq_interiorProduct_frechetExtDeriv_add hU hX α hy]
      · rw [frechetLieDeriv_apply_of_notMem hU hX α hy, FrechetForm.add_apply, add_apply,
          interiorProduct_apply, frechetExtDeriv_apply_of_notMem hU α hy,
          frechetExtDeriv_apply_of_notMem hU _ hy]; simp
    rw [heq, frechetExtDeriv_add, frechetExtDeriv_frechetExtDeriv hU, add_zero]

end LieDerivativeAndCartan

end BastianiDiff
