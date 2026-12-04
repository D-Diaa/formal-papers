/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.SpinMetric
public import Mathlib.LinearAlgebra.Trace

/-!
# Clifford Mask Trace, Schur Averaging, and Berezin Supertrace on Chiral Spinors

Establishes the pointwise `ℂ`-linear representation theory of the odd chiral Clifford action
`chiralClifford hD x` on `(Spos ×ᵇ Sneg) x` in dimension `4 * (k + 1)`:

- `TauCeti.spinChirality`: the `ℤ/2`-grading involution `(ψ, φ) ↦ (ψ, -φ)` on
  `(Spos ×ᵇ Sneg) x`.
- `TauCeti.trace_chiralCliffordMask_of_ne_false` and `TauCeti.trace_chiralCliffordMask_false`:
  `Tr_ℂ(Γ_f) = 2^{2(k+1)}` if `f ≡ false` and `0` otherwise.
- `TauCeti.eq_smul_id_of_comm_chiralClifford`: Schur's lemma — any `ℂ`-linear endomorphism
  commuting with `chiralClifford hD x v` for all `v` is `(2^{-2(k+1)} Tr_ℂ(T)) • id`.
- `TauCeti.chiralCliffordMask_allTrue`: for a positively oriented orthonormal basis `e`,
  `Γ_{allTrue} = (-1)^{k+1} • spinChirality`.
- `TauCeti.trace_spinChirality_comp_chiralCliffordMask`: Berezin supertrace
  `Tr_ℂ(τ ∘ Γ_f) = (-1)^{k+1} 2^{2(k+1)}` if `f ≡ true` and `0` otherwise.
-/

public section

noncomputable section

open Bundle FiberBundle Filter Module Set
open scoped ContDiff InnerProductSpace Manifold Topology

open TauCeti

namespace IndexTheory

section CliffordTrace

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  {k : ℕ} {o : Manifold.Orientation I M (Fin (4 * (k + 1)))}
  {Fpos : Type*} [NormedAddCommGroup Fpos] [InnerProductSpace ℂ Fpos] [FiniteDimensional ℂ Fpos]
  {Spos : M → Type*} [TopologicalSpace (TotalSpace Fpos Spos)]
  [∀ x, NormedAddCommGroup (Spos x)] [∀ x, InnerProductSpace ℂ (Spos x)]
  [FiberBundle Fpos Spos] [VectorBundle ℝ Fpos Spos] [VectorBundle ℂ Fpos Spos]
  [ContMDiffVectorBundle ∞ Fpos Spos I]
  {Fneg : Type*} [NormedAddCommGroup Fneg] [InnerProductSpace ℂ Fneg] [FiniteDimensional ℂ Fneg]
  {Sneg : M → Type*} [TopologicalSpace (TotalSpace Fneg Sneg)]
  [∀ x, NormedAddCommGroup (Sneg x)] [∀ x, InnerProductSpace ℂ (Sneg x)]
  [FiberBundle Fneg Sneg] [VectorBundle ℝ Fneg Sneg] [VectorBundle ℂ Fneg Sneg]
  [ContMDiffVectorBundle ∞ Fneg Sneg I]
  {Dpos :
    differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; Fpos, Spos⟯
      Cₛ^∞⟮I; Fneg, Sneg⟯ 1}
  {Dneg :
    differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; Fneg, Sneg⟯
      Cₛ^∞⟮I; Fpos, Spos⟯ 1}

/-- The `ℤ/2`-chirality involution `(ψ, φ) ↦ (ψ, -φ)` on `(Spos ×ᵇ Sneg) x`. -/
def spinChirality (_hD : IsChiralSpinDiracPair o Dpos Dneg) (x : M) :
    (Spos ×ᵇ Sneg) x →L[ℂ] (Spos ×ᵇ Sneg) x :=
  (ContinuousLinearMap.inl ℂ (Spos x) (Sneg x)).comp
      (ContinuousLinearMap.fst ℂ (Spos x) (Sneg x)) -
    (ContinuousLinearMap.inr ℂ (Spos x) (Sneg x)).comp
      (ContinuousLinearMap.snd ℂ (Spos x) (Sneg x))

@[simp]
theorem spinChirality_apply (hD : IsChiralSpinDiracPair o Dpos Dneg) (x : M)
    (ψ : Spos x) (φ : Sneg x) :
    spinChirality hD x (ψ, φ) = (ψ, -φ) := by
  simp [spinChirality]

@[simp]
theorem spinChirality_comp_self (hD : IsChiralSpinDiracPair o Dpos Dneg) (x : M) :
    (spinChirality hD x).comp (spinChirality hD x) =
      ContinuousLinearMap.id ℂ ((Spos ×ᵇ Sneg) x) := by
  refine ContinuousLinearMap.ext fun ⟨ψ, φ⟩ ↦ ?_
  simp

theorem spinChirality_comp_chiralClifford (hD : IsChiralSpinDiracPair o Dpos Dneg) (x : M)
    (v : TangentSpace I x) :
    (spinChirality hD x).comp (chiralClifford hD x v) =
      -((chiralClifford hD x v).comp (spinChirality hD x)) := by
  refine ContinuousLinearMap.ext fun ⟨ψ, φ⟩ ↦ ?_
  simp [map_neg]

theorem chiralClifford_comp_spinChirality (hD : IsChiralSpinDiracPair o Dpos Dneg) (x : M)
    (v : TangentSpace I x) :
    (chiralClifford hD x v).comp (spinChirality hD x) =
      -((spinChirality hD x).comp (chiralClifford hD x v)) := by
  rw [spinChirality_comp_chiralClifford, neg_neg]

private theorem id_mul_clm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (T : V →L[ℂ] V) : ContinuousLinearMap.id ℂ V * T = T :=
  ContinuousLinearMap.id_comp T

private theorem mul_id_clm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (T : V →L[ℂ] V) : T * ContinuousLinearMap.id ℂ V = T :=
  ContinuousLinearMap.comp_id T

theorem finrank_spinPos_fiber (hD : IsChiralSpinDiracPair o Dpos Dneg) (x : M) :
    Module.finrank ℂ (Spos x) = 2 ^ (2 * k + 1) := by
  have hx := mem_baseSet_trivializationAt Fpos Spos x
  have heq := ((trivializationAt Fpos Spos x).continuousLinearEquivAt ℂ x hx).toLinearEquiv
  rw [heq.finrank_eq]
  exact ((isChiralSpinDiracPair_def o Dpos Dneg).mp hD).2.2.2.1

theorem finrank_spinNeg_fiber (hD : IsChiralSpinDiracPair o Dpos Dneg) (x : M) :
    Module.finrank ℂ (Sneg x) = 2 ^ (2 * k + 1) := by
  have hx := mem_baseSet_trivializationAt Fneg Sneg x
  have heq := ((trivializationAt Fneg Sneg x).continuousLinearEquivAt ℂ x hx).toLinearEquiv
  rw [heq.finrank_eq]
  exact ((isChiralSpinDiracPair_def o Dpos Dneg).mp hD).2.2.2.2.1

theorem finrank_spinTotal_fiber (hD : IsChiralSpinDiracPair o Dpos Dneg) (x : M) :
    Module.finrank ℂ ((Spos ×ᵇ Sneg) x) = 2 ^ (2 * (k + 1)) := by
  change Module.finrank ℂ (Spos x × Sneg x) = 2 ^ (2 * (k + 1))
  let _ : FiniteDimensional ℂ (Spos x) := VectorBundle.finiteDimensional ℂ Fpos Spos x
  let _ : FiniteDimensional ℂ (Sneg x) := VectorBundle.finiteDimensional ℂ Fneg Sneg x
  rw [Module.finrank_prod, finrank_spinPos_fiber hD x, finrank_spinNeg_fiber hD x]
  ring

omit [TopologicalSpace M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [IsManifold I ∞ M] [BoundarylessManifold I M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
theorem trace_eq_zero_of_odd_end (x : M)
    [FiniteDimensional ℂ (Spos x)] [FiniteDimensional ℂ (Sneg x)]
    (T : (Spos ×ᵇ Sneg) x →L[ℂ] (Spos ×ᵇ Sneg) x)
    (h1 : ∀ ψ : Spos x, (T (ψ, 0)).1 = 0)
    (h2 : ∀ φ : Sneg x, (T (0, φ)).2 = 0) :
    LinearMap.trace ℂ ((Spos ×ᵇ Sneg) x) T.toLinearMap = 0 := by
  let b1 := Module.Free.chooseBasis ℂ (Spos x)
  let b2 := Module.Free.chooseBasis ℂ (Sneg x)
  let b := b1.prod b2
  rw [LinearMap.trace_eq_matrix_trace ℂ b]
  simp only [Matrix.trace, Fintype.sum_sum_type, Matrix.diag_apply, LinearMap.toMatrix_apply,
    ContinuousLinearMap.coe_coe]
  have s1 : ∑ i, b.repr (T (b (Sum.inl i))) (Sum.inl i) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hi : b (Sum.inl i) = (b1 i, (0 : Sneg x)) := by simp [b]
    rw [hi]
    change b1.repr (T (b1 i, 0)).1 i = 0
    rw [h1 (b1 i), map_zero, Finsupp.coe_zero, Pi.zero_apply]
  have s2 : ∑ j, b.repr (T (b (Sum.inr j))) (Sum.inr j) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hj : b (Sum.inr j) = ((0 : Spos x), b2 j) := by simp [b]
    rw [hj]
    change b2.repr (T (0, b2 j)).2 j = 0
    rw [h2 (b2 j), map_zero, Finsupp.coe_zero, Pi.zero_apply]
  rw [s1, s2, add_zero]

private theorem card_filter_bool_succ' {m : ℕ} (f : Fin (m + 1) → Bool) :
    (Finset.univ.filter fun a ↦ f a = true).card =
      (if f 0 = true then 1 else 0) +
        (Finset.univ.filter fun i : Fin m ↦ f i.succ = true).card := by
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]

private theorem clifford_mul_mask_of_ortho (hD : IsChiralSpinDiracPair o Dpos Dneg) (x : M)
    {m : ℕ} (e : Fin m → TangentSpace I x) (v : TangentSpace I x)
    (hperp : ∀ a, ⟪e a, v⟫_ℝ = 0) (f : Fin m → Bool) :
    chiralClifford hD x v * chiralCliffordMask hD x e f =
      ((-1 : ℝ) ^ (Finset.univ.filter fun a ↦ f a = true).card) •
        (chiralCliffordMask hD x e f * chiralClifford hD x v) := by
  have h := chiralCliffordMask_comm_of_ortho hD x e v hperp f
  have h1 := congrArg
    (fun T ↦ ((-1 : ℝ) ^ (Finset.univ.filter fun a ↦ f a = true).card) • T) h
  rw [smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul] at h1
  exact h1.symm

theorem chiralClifford_comm_chiralCliffordMask (hD : IsChiralSpinDiracPair o Dpos Dneg) (x : M)
    {m : ℕ} {e : Fin m → TangentSpace I x} (he : Orthonormal ℝ e)
    (f : Fin m → Bool) (a : Fin m) :
    chiralClifford hD x (e a) * chiralCliffordMask hD x e f =
      ((if f a then (-1 : ℝ) ^ ((Finset.univ.filter fun b ↦ f b = true).card - 1)
        else (-1 : ℝ) ^ (Finset.univ.filter fun b ↦ f b = true).card)) •
        (chiralCliffordMask hD x e f * chiralClifford hD x (e a)) := by
  induction m with
  | zero => exact a.elim0
  | succ m ih =>
    have hsplit := card_filter_bool_succ' f
    have he' : Orthonormal ℝ (fun i : Fin m ↦ e i.succ) :=
      ⟨fun i ↦ he.1 i.succ, fun {i j} hij ↦ he.2 ((Fin.succ_injective m).ne hij)⟩
    have hcomm_t := clifford_mul_mask_of_ortho hD x (fun i : Fin m ↦ e i.succ) (e 0)
      (fun i ↦ he.2 (Fin.succ_ne_zero i)) (fun i ↦ f i.succ)
    cases a using Fin.cases with
    | zero =>
      rw [chiralCliffordMask_cons]
      set Γt := chiralCliffordMask hD x (fun i : Fin m ↦ e i.succ) (fun i ↦ f i.succ)
      by_cases hf0 : f 0 = true
      · simp only [hf0, ↓reduceIte, hsplit, Nat.add_sub_cancel_left]
        set s : ℝ := (-1 : ℝ) ^ (Finset.univ.filter fun i : Fin m ↦ f i.succ = true).card
        have hs2 : s * s = 1 := by
          simp only [s, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
        have hcb := chiralCliffordMask_comm_of_ortho hD x (fun i : Fin m ↦ e i.succ) (e 0)
          (fun i ↦ he.2 (Fin.succ_ne_zero i)) (fun i ↦ f i.succ)
        change chiralClifford hD x (e 0) * (chiralClifford hD x (e 0) * Γt) =
          s • ((chiralClifford hD x (e 0) * Γt) * chiralClifford hD x (e 0))
        rw [mul_assoc, hcb, mul_smul_comm, smul_smul, hs2, one_smul]
      · have hf0' : f 0 = false := Bool.eq_false_iff.2 hf0
        simp only [hf0', Bool.false_eq_true, ↓reduceIte, hsplit, zero_add, id_mul_clm]
        exact hcomm_t
    | succ a =>
      have ih' := ih he' (fun i ↦ f i.succ) a
      rw [chiralCliffordMask_cons, hsplit]
      by_cases hf0 : f 0 = true
      · simp only [hf0, ↓reduceIte]
        have h0 : chiralClifford hD x (e a.succ) * chiralClifford hD x (e 0) =
            -(chiralClifford hD x (e 0) * chiralClifford hD x (e a.succ)) :=
          chiralClifford_anticomm_of_ortho hD x (he.2 (Fin.succ_ne_zero a))
        rw [← mul_assoc, h0, neg_mul, mul_assoc, ih', mul_smul_comm, ← neg_smul, ← mul_assoc]
        by_cases hfa : f a.succ = true
        · have hpos : 0 < (Finset.univ.filter fun i : Fin m ↦ f i.succ = true).card :=
            Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfa⟩⟩
          simp only [hfa, ↓reduceIte]
          congr 1
          rw [show 1 + (Finset.univ.filter fun i : Fin m ↦ f i.succ = true).card - 1 =
            ((Finset.univ.filter fun i : Fin m ↦ f i.succ = true).card - 1) + 1 by omega,
            pow_succ, mul_neg_one]
        · have hfa' : f a.succ = false := Bool.eq_false_iff.2 hfa
          simp only [hfa', Bool.false_eq_true, ↓reduceIte]
          congr 1
          rw [add_comm 1 _, pow_succ, mul_neg_one]
      · have hf0' : f 0 = false := Bool.eq_false_iff.2 hf0
        simp only [hf0', Bool.false_eq_true, ↓reduceIte, zero_add, id_mul_clm]
        exact ih'

theorem trace_chiralCliffordMask_of_ne_false (hD : IsChiralSpinDiracPair o Dpos Dneg) (x : M)
    {m : ℕ} {e : Fin m → TangentSpace I x} (he : Orthonormal ℝ e)
    {f : Fin m → Bool} (hf : f ≠ fun _ ↦ false) :
    LinearMap.trace ℂ ((Spos ×ᵇ Sneg) x) (chiralCliffordMask hD x e f).toLinearMap = 0 := by
  by_cases hev : Even (Finset.univ.filter fun a ↦ f a = true).card
  · obtain ⟨a, ha⟩ : ∃ a : Fin m, f a = true := by
      by_contra h
      push Not at h
      exact hf (funext fun b ↦ Bool.eq_false_iff.2 (h b))
    have hcard_pos : 0 < (Finset.univ.filter fun b ↦ f b = true).card :=
      Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩
    have hodd : (-1 : ℝ) ^ ((Finset.univ.filter fun b ↦ f b = true).card - 1) = -1 := by
      obtain ⟨r, hr⟩ := hev
      have hr' : (Finset.univ.filter fun b ↦ f b = true).card = 2 * r := by omega
      obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
      rw [hr', show 2 * (r' + 1) - 1 = 2 * r' + 1 by omega, pow_add, pow_mul]
      norm_num
    have hcomm := chiralClifford_comm_chiralCliffordMask hD x he f a
    simp only [ha, ↓reduceIte, hodd, neg_one_smul] at hcomm
    have hsq : chiralClifford hD x (e a) * chiralClifford hD x (e a) =
        -ContinuousLinearMap.id ℂ ((Spos ×ᵇ Sneg) x) :=
      chiralClifford_comp_self_of_norm_one hD x (he.1 a)
    have htr :
        LinearMap.trace ℂ ((Spos ×ᵇ Sneg) x) (chiralCliffordMask hD x e f).toLinearMap =
        -LinearMap.trace ℂ ((Spos ×ᵇ Sneg) x) (chiralCliffordMask hD x e f).toLinearMap := by
      calc
        LinearMap.trace ℂ _ (chiralCliffordMask hD x e f).toLinearMap
          = LinearMap.trace ℂ _
              ((-(chiralClifford hD x (e a) * chiralClifford hD x (e a))) *
                chiralCliffordMask hD x e f).toLinearMap := by
              rw [hsq, neg_neg, id_mul_clm]
        _ = -LinearMap.trace ℂ _
              ((chiralClifford hD x (e a)).toLinearMap *
                (chiralClifford hD x (e a) * chiralCliffordMask hD x e f).toLinearMap) := by
              rw [neg_mul, mul_assoc, ContinuousLinearMap.toLinearMap_neg, map_neg]
              rfl
        _ = -LinearMap.trace ℂ _
              ((chiralClifford hD x (e a) * chiralCliffordMask hD x e f).toLinearMap *
                (chiralClifford hD x (e a)).toLinearMap) := by
              rw [LinearMap.trace_mul_comm]
        _ = LinearMap.trace ℂ _
              ((chiralCliffordMask hD x e f *
                (chiralClifford hD x (e a) * chiralClifford hD x (e a)))).toLinearMap := by
              change -LinearMap.trace ℂ _
                (((chiralClifford hD x (e a) * chiralCliffordMask hD x e f) *
                  chiralClifford hD x (e a))).toLinearMap = _
              rw [hcomm, neg_mul, mul_assoc, ContinuousLinearMap.toLinearMap_neg, map_neg, neg_neg]
        _ = -LinearMap.trace ℂ _ (chiralCliffordMask hD x e f).toLinearMap := by
              rw [hsq, mul_neg]
              change LinearMap.trace ℂ _
                (-((chiralCliffordMask hD x e f).comp
                  (ContinuousLinearMap.id ℂ _))).toLinearMap = _
              rw [ContinuousLinearMap.comp_id, ContinuousLinearMap.toLinearMap_neg, map_neg]
    have h2 : (2 : ℂ) *
        LinearMap.trace ℂ ((Spos ×ᵇ Sneg) x)
          (chiralCliffordMask hD x e f).toLinearMap = 0 := by
      calc (2 : ℂ) * LinearMap.trace ℂ _ (chiralCliffordMask hD x e f).toLinearMap
          = LinearMap.trace ℂ _ (chiralCliffordMask hD x e f).toLinearMap +
              LinearMap.trace ℂ _ (chiralCliffordMask hD x e f).toLinearMap := by ring
        _ = 0 := eq_neg_iff_add_eq_zero.mp htr
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  · let _ : FiniteDimensional ℂ (Spos x) := VectorBundle.finiteDimensional ℂ Fpos Spos x
    let _ : FiniteDimensional ℂ (Sneg x) := VectorBundle.finiteDimensional ℂ Fneg Sneg x
    obtain ⟨h1, h2⟩ := (chiralCliffordMask_parity hD x e f).2 hev
    exact trace_eq_zero_of_odd_end x (chiralCliffordMask hD x e f) h1 h2

@[simp]
theorem chiralCliffordMask_false (hD : IsChiralSpinDiracPair o Dpos Dneg) (x : M)
    {m : ℕ} (e : Fin m → TangentSpace I x) :
    chiralCliffordMask hD x e (fun _ ↦ false) =
      ContinuousLinearMap.id ℂ ((Spos ×ᵇ Sneg) x) := by
  induction m with
  | zero => exact chiralCliffordMask_zero hD x e (fun _ ↦ false)
  | succ m ih =>
    rw [chiralCliffordMask_cons]
    simp only [Bool.false_eq_true, ↓reduceIte, id_mul_clm]
    exact ih (fun i ↦ e i.succ)

theorem trace_chiralCliffordMask_false (hD : IsChiralSpinDiracPair o Dpos Dneg) (x : M)
    {m : ℕ} (e : Fin m → TangentSpace I x) :
    LinearMap.trace ℂ ((Spos ×ᵇ Sneg) x)
        (chiralCliffordMask hD x e (fun _ ↦ false)).toLinearMap =
      (2 : ℂ) ^ (2 * (k + 1)) := by
  let _ : FiniteDimensional ℂ ((Spos ×ᵇ Sneg) x) :=
    VectorBundle.finiteDimensional ℂ (Fpos × Fneg) (Spos ×ᵇ Sneg) x
  rw [chiralCliffordMask_false]
  change LinearMap.trace ℂ ((Spos ×ᵇ Sneg) x) LinearMap.id = _
  rw [LinearMap.trace_id, finrank_spinTotal_fiber hD x]
  norm_cast

/-- Pointwise XOR of two Boolean Clifford masks. -/
def boolXor {m : ℕ} (f g : Fin m → Bool) : Fin m → Bool :=
  fun i ↦ xor (f i) (g i)

theorem boolXor_eq_false_iff {m : ℕ} (f g : Fin m → Bool) :
    boolXor f g = (fun _ ↦ false) ↔ f = g := by
  constructor
  · intro h
    ext i
    have hi := congrFun h i
    simpa [boolXor] using hi
  · rintro rfl
    ext i
    simp [boolXor]

theorem chiralCliffordMask_mul_chiralCliffordMask (hD : IsChiralSpinDiracPair o Dpos Dneg) (x : M)
    {m : ℕ} {e : Fin m → TangentSpace I x} (he : Orthonormal ℝ e) (f g : Fin m → Bool) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      chiralCliffordMask hD x e f * chiralCliffordMask hD x e g =
        ε • chiralCliffordMask hD x e (boolXor f g) := by
  induction m with
  | zero =>
    refine ⟨1, Or.inl rfl, ?_⟩
    rw [chiralCliffordMask_zero, chiralCliffordMask_zero, chiralCliffordMask_zero, one_smul,
      id_mul_clm]
  | succ m ih =>
    have he' : Orthonormal ℝ (fun i : Fin m ↦ e i.succ) :=
      ⟨fun i ↦ he.1 i.succ, fun {i j} hij ↦ he.2 ((Fin.succ_injective m).ne hij)⟩
    obtain ⟨ε, hε, ih'⟩ := ih he' (fun i ↦ f i.succ) (fun i ↦ g i.succ)
    have hbx : (fun i : Fin m ↦ boolXor f g i.succ) =
        boolXor (fun i ↦ f i.succ) (fun i ↦ g i.succ) := rfl
    have hc := chiralCliffordMask_comm_of_ortho hD x (fun i : Fin m ↦ e i.succ) (e 0)
      (fun i ↦ he.2 (Fin.succ_ne_zero i)) (fun i ↦ f i.succ)
    rw [chiralCliffordMask_cons, chiralCliffordMask_cons, chiralCliffordMask_cons]
    set Γft := chiralCliffordMask hD x (fun i : Fin m ↦ e i.succ) (fun i ↦ f i.succ)
    set Γgt := chiralCliffordMask hD x (fun i : Fin m ↦ e i.succ) (fun i ↦ g i.succ)
    by_cases hg0 : g 0 = true
    · set s : ℝ := (-1 : ℝ) ^ (Finset.univ.filter fun i : Fin m ↦ f i.succ = true).card
      have hs_sq : s = 1 ∨ s = -1 := by
        simp only [s]
        rcases Nat.even_or_odd (Finset.univ.filter fun i : Fin m ↦ f i.succ = true).card with
          ⟨r, hr⟩ | ⟨r, hr⟩
        · left; rw [hr, ← two_mul, pow_mul]; norm_num
        · right; rw [hr, pow_add, pow_mul]; norm_num
      simp only [hg0, ↓reduceIte]
      by_cases hf0 : f 0 = true
      · have hbx0 : boolXor f g 0 = false := by simp [boolXor, hf0, hg0]
        simp only [hf0, ↓reduceIte, hbx0, Bool.false_eq_true, id_mul_clm]
        have hsq : chiralClifford hD x (e 0) * chiralClifford hD x (e 0) =
            -(1 : (Spos ×ᵇ Sneg) x →L[ℂ] (Spos ×ᵇ Sneg) x) :=
          chiralClifford_comp_self_of_norm_one hD x (he.1 0)
        refine ⟨-s * ε, ?_, ?_⟩
        · rcases hs_sq with hs1 | hs1 <;> rcases hε with hε1 | hε1 <;> simp [hs1, hε1]
        · calc
            (chiralClifford hD x (e 0) * Γft) * (chiralClifford hD x (e 0) * Γgt)
              = chiralClifford hD x (e 0) * ((Γft * chiralClifford hD x (e 0)) * Γgt) := by
                  simp only [mul_assoc]
            _ = chiralClifford hD x (e 0) *
                  ((s • (chiralClifford hD x (e 0) * Γft)) * Γgt) := by
                  rw [hc]
            _ = s •
                  ((chiralClifford hD x (e 0) * chiralClifford hD x (e 0)) * (Γft * Γgt)) := by
                  simp only [smul_mul_assoc, mul_smul_comm, mul_assoc]
            _ = (-s * ε) •
                  chiralCliffordMask hD x (fun i ↦ e i.succ)
                    (fun i ↦ boolXor f g i.succ) := by
                  rw [hsq, hbx, ih', neg_mul, mul_smul_comm, ← smul_neg, ← neg_one_smul ℝ,
                    smul_smul, smul_smul]
                  congr 1; ring
      · have hf0' : f 0 = false := Bool.eq_false_iff.2 hf0
        have hbx0 : boolXor f g 0 = true := by simp [boolXor, hf0', hg0]
        simp only [hf0', Bool.false_eq_true, ↓reduceIte, hbx0, id_mul_clm]
        refine ⟨s * ε, ?_, ?_⟩
        · rcases hs_sq with hs1 | hs1 <;> rcases hε with hε1 | hε1 <;> simp [hs1, hε1]
        · calc
            Γft * (chiralClifford hD x (e 0) * Γgt)
              = (Γft * chiralClifford hD x (e 0)) * Γgt := by rw [← mul_assoc]
            _ = (s • (chiralClifford hD x (e 0) * Γft)) * Γgt := by rw [hc]
            _ = s • (chiralClifford hD x (e 0) * (Γft * Γgt)) := by
                  rw [smul_mul_assoc, mul_assoc]
            _ = (s * ε) • (chiralClifford hD x (e 0) *
                  chiralCliffordMask hD x (fun i ↦ e i.succ) (fun i ↦ boolXor f g i.succ)) := by
                  rw [hbx, ih', mul_smul_comm, smul_smul]
    · have hg0' : g 0 = false := Bool.eq_false_iff.2 hg0
      have hbx0 : boolXor f g 0 = f 0 := by simp [boolXor, hg0']
      simp only [hg0', Bool.false_eq_true, ↓reduceIte, hbx0, id_mul_clm]
      refine ⟨ε, hε, ?_⟩
      rw [mul_assoc, hbx, ih', mul_smul_comm]

/-- Explicit inverse of `chiralCliffordMask hD x e f` for an orthonormal family `e`. -/
def chiralCliffordMaskInv (hD : IsChiralSpinDiracPair o Dpos Dneg) (x : M)
    {m : ℕ} {e : Fin m → TangentSpace I x} (he : Orthonormal ℝ e) (f : Fin m → Bool) :
    (Spos ×ᵇ Sneg) x →L[ℂ] (Spos ×ᵇ Sneg) x :=
  (chiralCliffordMask_mul_chiralCliffordMask hD x he f f).choose •
    chiralCliffordMask hD x e f

theorem chiralCliffordMaskInv_mul_self (hD : IsChiralSpinDiracPair o Dpos Dneg) (x : M)
    {m : ℕ} {e : Fin m → TangentSpace I x} (he : Orthonormal ℝ e) (f : Fin m → Bool) :
    chiralCliffordMaskInv hD x he f * chiralCliffordMask hD x e f =
      ContinuousLinearMap.id ℂ ((Spos ×ᵇ Sneg) x) := by
  have hspec := (chiralCliffordMask_mul_chiralCliffordMask hD x he f f).choose_spec
  set ε := (chiralCliffordMask_mul_chiralCliffordMask hD x he f f).choose
  have hε2 : ε * ε = 1 := by rcases hspec.1 with h1 | h1 <;> rw [h1] <;> norm_num
  have hxor : boolXor f f = fun _ ↦ false := (boolXor_eq_false_iff f f).mpr rfl
  have hmul : chiralCliffordMask hD x e f * chiralCliffordMask hD x e f =
      ε • ContinuousLinearMap.id ℂ ((Spos ×ᵇ Sneg) x) := by
    have h2 := hspec.2
    rw [hxor, chiralCliffordMask_false] at h2
    exact h2
  change (ε • chiralCliffordMask hD x e f) * chiralCliffordMask hD x e f = _
  rw [smul_mul_assoc, hmul, smul_smul, hε2, one_smul]

theorem self_mul_chiralCliffordMaskInv (hD : IsChiralSpinDiracPair o Dpos Dneg) (x : M)
    {m : ℕ} {e : Fin m → TangentSpace I x} (he : Orthonormal ℝ e) (f : Fin m → Bool) :
    chiralCliffordMask hD x e f * chiralCliffordMaskInv hD x he f =
      ContinuousLinearMap.id ℂ ((Spos ×ᵇ Sneg) x) := by
  have hspec := (chiralCliffordMask_mul_chiralCliffordMask hD x he f f).choose_spec
  set ε := (chiralCliffordMask_mul_chiralCliffordMask hD x he f f).choose
  have hε2 : ε * ε = 1 := by rcases hspec.1 with h1 | h1 <;> rw [h1] <;> norm_num
  have hxor : boolXor f f = fun _ ↦ false := (boolXor_eq_false_iff f f).mpr rfl
  have hmul : chiralCliffordMask hD x e f * chiralCliffordMask hD x e f =
      ε • ContinuousLinearMap.id ℂ ((Spos ×ᵇ Sneg) x) := by
    have h2 := hspec.2
    rw [hxor, chiralCliffordMask_false] at h2
    exact h2
  change chiralCliffordMask hD x e f * (ε • chiralCliffordMask hD x e f) = _
  rw [mul_smul_comm, hmul, smul_smul, hε2, one_smul]

@[simp] theorem chiralCliffordMaskInv_false (hD : IsChiralSpinDiracPair o Dpos Dneg) (x : M)
    {m : ℕ} {e : Fin m → TangentSpace I x} (he : Orthonormal ℝ e) :
    chiralCliffordMaskInv hD x he (fun _ ↦ false) =
      ContinuousLinearMap.id ℂ ((Spos ×ᵇ Sneg) x) := by
  have h1 := self_mul_chiralCliffordMaskInv hD x he (fun _ ↦ false)
  rwa [chiralCliffordMask_false, id_mul_clm] at h1

theorem chiralCliffordMaskInv_comm_of_comm (hD : IsChiralSpinDiracPair o Dpos Dneg) (x : M)
    {m : ℕ} {e : Fin m → TangentSpace I x} (he : Orthonormal ℝ e) (f : Fin m → Bool)
    {S : (Spos ×ᵇ Sneg) x →L[ℂ] (Spos ×ᵇ Sneg) x}
    (hS : S * chiralCliffordMask hD x e f = chiralCliffordMask hD x e f * S) :
    S * chiralCliffordMaskInv hD x he f = chiralCliffordMaskInv hD x he f * S := by
  rw [chiralCliffordMaskInv, mul_smul_comm, smul_mul_assoc, hS]

theorem chiralCliffordMaskInv_fst_eq_zero (hD : IsChiralSpinDiracPair o Dpos Dneg) (x : M)
    {m : ℕ} {e : Fin m → TangentSpace I x} (he : Orthonormal ℝ e) (f : Fin m → Bool)
    {ψ : Spos x} (h : (chiralCliffordMask hD x e f (ψ, 0)).1 = 0) :
    (chiralCliffordMaskInv hD x he f (ψ, 0)).1 = 0 := by
  rw [chiralCliffordMaskInv, smul_apply, Prod.smul_fst, h, smul_zero]

theorem chiralCliffordMaskInv_snd_eq_zero (hD : IsChiralSpinDiracPair o Dpos Dneg) (x : M)
    {m : ℕ} {e : Fin m → TangentSpace I x} (he : Orthonormal ℝ e) (f : Fin m → Bool)
    {φ : Sneg x} (h : (chiralCliffordMask hD x e f (0, φ)).2 = 0) :
    (chiralCliffordMaskInv hD x he f (0, φ)).2 = 0 := by
  rw [chiralCliffordMaskInv, smul_apply, Prod.smul_snd, h, smul_zero]

theorem trace_chiralCliffordMaskInv_mul_of_ne (hD : IsChiralSpinDiracPair o Dpos Dneg) (x : M)
    {e : Fin (4 * (k + 1)) → TangentSpace I x} (he : Orthonormal ℝ e)
    {g f : Fin (4 * (k + 1)) → Bool} (hfg : f ≠ g) :
    LinearMap.trace ℂ ((Spos ×ᵇ Sneg) x)
      (chiralCliffordMaskInv hD x he g * chiralCliffordMask hD x e f).toLinearMap = 0 := by
  obtain ⟨ε, -, hmul'⟩ := chiralCliffordMask_mul_chiralCliffordMask hD x he g f
  have hne : boolXor g f ≠ fun _ ↦ false := fun h0 ↦
    hfg ((boolXor_eq_false_iff g f).mp h0).symm
  rw [chiralCliffordMaskInv, smul_mul_assoc, hmul', smul_smul,
    ContinuousLinearMap.toLinearMap_smul, LinearMap.map_smul_of_tower,
    trace_chiralCliffordMask_of_ne_false hD x he hne, smul_zero]

theorem linearIndependent_chiralCliffordMask (hD : IsChiralSpinDiracPair o Dpos Dneg) (x : M)
    {e : Fin (4 * (k + 1)) → TangentSpace I x} (he : Orthonormal ℝ e) :
    LinearIndependent ℂ
      (fun f : Fin (4 * (k + 1)) → Bool ↦ (chiralCliffordMask hD x e f).toLinearMap) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc g
  have hc' : ∑ f, c f • (chiralCliffordMask hD x e f) = 0 := by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    have h0 := LinearMap.congr_fun hc v
    simpa only [LinearMap.sum_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
      LinearMap.zero_apply, sum_apply, smul_apply, zero_apply] using h0
  have hmul :
      ∑ f, c f • (chiralCliffordMaskInv hD x he g * chiralCliffordMask hD x e f) = 0 := by
    have h1 := congrArg (fun T ↦ chiralCliffordMaskInv hD x he g * T) hc'
    simpa only [Finset.mul_sum, mul_smul_comm, mul_zero] using h1
  have htr : LinearMap.trace ℂ ((Spos ×ᵇ Sneg) x)
      (∑ f, c f • (chiralCliffordMaskInv hD x he g * chiralCliffordMask hD x e f)).toLinearMap =
      0 := by
    rw [hmul, ContinuousLinearMap.toLinearMap_zero, map_zero]
  have hsum : ∑ f, c f * LinearMap.trace ℂ ((Spos ×ᵇ Sneg) x)
      (chiralCliffordMaskInv hD x he g * chiralCliffordMask hD x e f).toLinearMap = 0 := by
    simpa only [ContinuousLinearMap.toLinearMap_sum, map_sum, ContinuousLinearMap.toLinearMap_smul,
      LinearMap.map_smul, smul_eq_mul] using htr
  have hsingle : ∀ f : Fin (4 * (k + 1)) → Bool,
      c f * LinearMap.trace ℂ ((Spos ×ᵇ Sneg) x)
        (chiralCliffordMaskInv hD x he g * chiralCliffordMask hD x e f).toLinearMap =
        if f = g then c g * (2 : ℂ) ^ (2 * (k + 1)) else 0 := by
    intro f
    by_cases hfg : f = g
    · subst hfg
      simp only [↓reduceIte]
      rw [chiralCliffordMaskInv_mul_self]
      let _ : FiniteDimensional ℂ ((Spos ×ᵇ Sneg) x) :=
        VectorBundle.finiteDimensional ℂ (Fpos × Fneg) (Spos ×ᵇ Sneg) x
      change c f * LinearMap.trace ℂ _ LinearMap.id = _
      rw [LinearMap.trace_id, finrank_spinTotal_fiber hD x]
      norm_cast
    · simp only [hfg, ↓reduceIte, trace_chiralCliffordMaskInv_mul_of_ne hD x he hfg, mul_zero]
  simp only [Finset.sum_congr rfl fun f _ ↦ hsingle f, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte] at hsum
  exact (mul_eq_zero.mp hsum).resolve_right (pow_ne_zero _ (by norm_num))

/-- Basis of `Module.End ℂ ((Spos ×ᵇ Sneg) x)` formed by the Clifford masks `{Γ_f}`. -/
def chiralCliffordMaskBasis (hD : IsChiralSpinDiracPair o Dpos Dneg) (x : M)
    {e : Fin (4 * (k + 1)) → TangentSpace I x} (he : Orthonormal ℝ e) :
    Module.Basis (Fin (4 * (k + 1)) → Bool) ℂ (Module.End ℂ ((Spos ×ᵇ Sneg) x)) :=
  basisOfLinearIndependentOfCardEqFinrank
    (linearIndependent_chiralCliffordMask hD x he) (by
      let _ : FiniteDimensional ℂ ((Spos ×ᵇ Sneg) x) :=
        VectorBundle.finiteDimensional ℂ (Fpos × Fneg) (Spos ×ᵇ Sneg) x
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        Module.finrank_linearMap, finrank_spinTotal_fiber hD x, ← pow_add]
      congr 1
      omega)

theorem chiralCliffordMaskBasis_sum_repr (hD : IsChiralSpinDiracPair o Dpos Dneg) (x : M)
    {e : Fin (4 * (k + 1)) → TangentSpace I x} (he : Orthonormal ℝ e)
    (T : (Spos ×ᵇ Sneg) x →L[ℂ] (Spos ×ᵇ Sneg) x) :
    ∑ f : Fin (4 * (k + 1)) → Bool,
      (chiralCliffordMaskBasis hD x he).repr T.toLinearMap f •
        chiralCliffordMask hD x e f = T := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  have hv := LinearMap.congr_fun ((chiralCliffordMaskBasis hD x he).sum_repr T.toLinearMap) v
  simp only [chiralCliffordMaskBasis, coe_basisOfLinearIndependentOfCardEqFinrank,
    LinearMap.sum_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
    sum_apply, smul_apply] at hv ⊢
  exact hv

private theorem chiralCliffordMask_comm_flipBit_aux (hD : IsChiralSpinDiracPair o Dpos Dneg)
    (x : M) {m : ℕ} {e : Fin m → TangentSpace I x} (he : Orthonormal ℝ e)
    (f g : Fin m → Bool) :
    chiralCliffordMask hD x e f * chiralCliffordMask hD x e g =
      ((-1 : ℝ) ^ (Finset.univ.filter fun p : Fin m × Fin m ↦
        p.1 ≠ p.2 ∧ f p.1 = true ∧ g p.2 = true).card) •
        (chiralCliffordMask hD x e g * chiralCliffordMask hD x e f) := by
  induction m with
  | zero =>
    have hc : (Finset.univ.filter fun p : Fin 0 × Fin 0 ↦
        p.1 ≠ p.2 ∧ f p.1 = true ∧ g p.2 = true).card = 0 := by simp
    rw [hc, pow_zero, one_smul, chiralCliffordMask_zero, chiralCliffordMask_zero]
  | succ m ih =>
    have he' : Orthonormal ℝ (fun i : Fin m ↦ e i.succ) :=
      ⟨fun i ↦ he.1 i.succ, fun {i j} hij ↦ he.2 ((Fin.succ_injective m).ne hij)⟩
    have ih' := ih he' (fun i ↦ f i.succ) (fun i ↦ g i.succ)
    have hcard_split :
        (Finset.univ.filter fun p : Fin (m + 1) × Fin (m + 1) ↦
          p.1 ≠ p.2 ∧ f p.1 = true ∧ g p.2 = true).card =
          (if f 0 = true then (Finset.univ.filter fun j : Fin m ↦ g j.succ = true).card else 0) +
          (if g 0 = true then (Finset.univ.filter fun i : Fin m ↦ f i.succ = true).card else 0) +
          (Finset.univ.filter fun p : Fin m × Fin m ↦
            p.1 ≠ p.2 ∧ f p.1.succ = true ∧ g p.2.succ = true).card := by
      let P (p : Fin (m + 1) × Fin (m + 1)) := p.1 ≠ p.2 ∧ f p.1 = true ∧ g p.2 = true
      have huniv : Finset.univ.filter P =
          ((Finset.univ.filter fun j : Fin m ↦ f 0 = true ∧ g j.succ = true).image
            (fun j ↦ ((0 : Fin (m + 1)), j.succ))) ∪
          (((Finset.univ.filter fun i : Fin m ↦ g 0 = true ∧ f i.succ = true).image
            (fun i ↦ (i.succ, (0 : Fin (m + 1))))) ∪
          ((Finset.univ.filter fun p : Fin m × Fin m ↦
            p.1 ≠ p.2 ∧ f p.1.succ = true ∧ g p.2.succ = true).image
            (fun p ↦ (p.1.succ, p.2.succ)))) := by
        ext ⟨a, b⟩
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
          true_and, P]
        cases a using Fin.cases with
        | zero =>
          cases b using Fin.cases with
          | zero => simp
          | succ b =>
            constructor
            · intro h
              exact Or.inl ⟨b, ⟨h.2.1, h.2.2⟩, rfl⟩
            · rintro (⟨j, hj, hmk⟩ | ⟨i, _, hmk⟩ | ⟨p, _, hmk⟩)
              · rcases Prod.mk.inj hmk with ⟨_, hjb⟩
                obtain rfl := Fin.succ_injective m hjb
                exact ⟨(Fin.succ_ne_zero _).symm, hj⟩
              · exact absurd (Prod.mk.inj hmk).1 (Fin.succ_ne_zero i)
              · exact absurd (Prod.mk.inj hmk).1 (Fin.succ_ne_zero p.1)
        | succ a =>
          cases b using Fin.cases with
          | zero =>
            constructor
            · intro h
              exact Or.inr (Or.inl ⟨a, ⟨h.2.2, h.2.1⟩, rfl⟩)
            · rintro (⟨j, _, hmk⟩ | ⟨i, hi, hmk⟩ | ⟨p, _, hmk⟩)
              · exact absurd (Prod.mk.inj hmk).2 (Fin.succ_ne_zero j)
              · rcases Prod.mk.inj hmk with ⟨hia, _⟩
                obtain rfl := Fin.succ_injective m hia
                exact ⟨Fin.succ_ne_zero _, hi.2, hi.1⟩
              · exact absurd (Prod.mk.inj hmk).2 (Fin.succ_ne_zero p.2)
          | succ b =>
            constructor
            · intro h
              exact Or.inr (Or.inr ⟨(a, b),
                ⟨fun hab ↦ h.1 (congrArg Fin.succ hab), h.2.1, h.2.2⟩, rfl⟩)
            · rintro (⟨j, _, hmk⟩ | ⟨i, _, hmk⟩ | ⟨p, hp, hmk⟩)
              · exact absurd (Prod.mk.inj hmk).1.symm (Fin.succ_ne_zero a)
              · exact absurd (Prod.mk.inj hmk).2 (Fin.succ_ne_zero b).symm
              · rcases Prod.mk.inj hmk with ⟨h1, h2⟩
                have hpa : p.1 = a := Fin.succ_injective m h1
                have hpb : p.2 = b := Fin.succ_injective m h2
                rw [← hpa, ← hpb]
                exact ⟨fun hab ↦ hp.1 (Fin.succ_injective m hab), hp.2⟩
      have hd1 : Disjoint
          ((Finset.univ.filter fun j : Fin m ↦ f 0 = true ∧ g j.succ = true).image
            (fun j ↦ ((0 : Fin (m + 1)), j.succ)))
          (((Finset.univ.filter fun i : Fin m ↦ g 0 = true ∧ f i.succ = true).image
            (fun i ↦ (i.succ, (0 : Fin (m + 1))))) ∪
          ((Finset.univ.filter fun p : Fin m × Fin m ↦
            p.1 ≠ p.2 ∧ f p.1.succ = true ∧ g p.2.succ = true).image
            (fun p ↦ (p.1.succ, p.2.succ)))) := by
        rw [Finset.disjoint_left]
        rintro ⟨a, b⟩ ha hb
        simp only [Finset.mem_image, Finset.mem_union, Prod.mk.injEq] at ha hb
        rcases ha with ⟨j, -, rfl, rfl⟩
        rcases hb with ⟨i, -, h1, _⟩ | ⟨p, -, h1, _⟩ <;> exact Fin.succ_ne_zero _ h1
      have hd2 : Disjoint
          ((Finset.univ.filter fun i : Fin m ↦ g 0 = true ∧ f i.succ = true).image
            (fun i ↦ (i.succ, (0 : Fin (m + 1)))))
          ((Finset.univ.filter fun p : Fin m × Fin m ↦
            p.1 ≠ p.2 ∧ f p.1.succ = true ∧ g p.2.succ = true).image
            (fun p ↦ (p.1.succ, p.2.succ))) := by
        rw [Finset.disjoint_left]
        rintro ⟨a, b⟩ ha hb
        simp only [Finset.mem_image, Prod.mk.injEq] at ha hb
        rcases ha with ⟨i, -, rfl, rfl⟩
        rcases hb with ⟨p, -, _, h2⟩
        exact Fin.succ_ne_zero _ h2
      rw [huniv, Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2,
        Finset.card_image_of_injective _
          (fun j₁ j₂ h ↦ Fin.succ_injective m (Prod.mk.inj h).2),
        Finset.card_image_of_injective _
          (fun i₁ i₂ h ↦ Fin.succ_injective m (Prod.mk.inj h).1),
        Finset.card_image_of_injective _ (fun p₁ p₂ h ↦
          Prod.ext (Fin.succ_injective m (Prod.mk.inj h).1)
            (Fin.succ_injective m (Prod.mk.inj h).2)), add_assoc]
      congr 1
      · by_cases hf0 : f 0 = true <;> simp [hf0]
      · congr 1
        by_cases hg0 : g 0 = true <;> simp [hg0]
    rw [chiralCliffordMask_cons, chiralCliffordMask_cons, hcard_split]
    set Γft := chiralCliffordMask hD x (fun i : Fin m ↦ e i.succ) (fun i ↦ f i.succ)
    set Γgt := chiralCliffordMask hD x (fun i : Fin m ↦ e i.succ) (fun i ↦ g i.succ)
    have hc_f := chiralCliffordMask_comm_of_ortho hD x (fun i : Fin m ↦ e i.succ) (e 0)
      (fun i ↦ he.2 (Fin.succ_ne_zero i)) (fun i ↦ f i.succ)
    have hc_g := chiralCliffordMask_comm_of_ortho hD x (fun i : Fin m ↦ e i.succ) (e 0)
      (fun i ↦ he.2 (Fin.succ_ne_zero i)) (fun i ↦ g i.succ)
    by_cases hf0 : f 0 = true <;> by_cases hg0 : g 0 = true
    · simp only [hf0, hg0, ↓reduceIte]
      calc
        (chiralClifford hD x (e 0) * Γft) * (chiralClifford hD x (e 0) * Γgt)
          = chiralClifford hD x (e 0) * ((Γft * chiralClifford hD x (e 0)) * Γgt) := by
              rw [mul_assoc (chiralClifford hD x (e 0)) Γft, ← mul_assoc Γft]
        _ = ((-1 : ℝ) ^ (Finset.univ.filter fun i : Fin m ↦ f i.succ = true).card) •
              ((chiralClifford hD x (e 0) * chiralClifford hD x (e 0)) * (Γft * Γgt)) := by
              rw [hc_f, smul_mul_assoc, mul_smul_comm, mul_assoc,
                ← mul_assoc (chiralClifford hD x (e 0)) (chiralClifford hD x (e 0))]
        _ = ((-1 : ℝ) ^ (Finset.univ.filter fun i : Fin m ↦ f i.succ = true).card *
              (-1 : ℝ) ^ (Finset.univ.filter fun p : Fin m × Fin m ↦
                p.1 ≠ p.2 ∧ f p.1.succ = true ∧ g p.2.succ = true).card) •
              ((chiralClifford hD x (e 0) * chiralClifford hD x (e 0)) * (Γgt * Γft)) := by
              rw [ih', mul_smul_comm, smul_smul]
        _ = ((-1 : ℝ) ^ (Finset.univ.filter fun j : Fin m ↦ g j.succ = true).card *
              (-1 : ℝ) ^ (Finset.univ.filter fun i : Fin m ↦ f i.succ = true).card *
              (-1 : ℝ) ^ (Finset.univ.filter fun p : Fin m × Fin m ↦
                p.1 ≠ p.2 ∧ f p.1.succ = true ∧ g p.2.succ = true).card) •
              ((chiralClifford hD x (e 0) * Γgt) * (chiralClifford hD x (e 0) * Γft)) := by
              have hrev :
                  chiralClifford hD x (e 0) * ((Γgt * chiralClifford hD x (e 0)) * Γft) =
                  ((-1 : ℝ) ^ (Finset.univ.filter fun j : Fin m ↦ g j.succ = true).card) •
                    ((chiralClifford hD x (e 0) * chiralClifford hD x (e 0)) * (Γgt * Γft)) := by
                rw [hc_g, smul_mul_assoc, mul_smul_comm, mul_assoc,
                  ← mul_assoc (chiralClifford hD x (e 0)) (chiralClifford hD x (e 0))]
              have hsq_comm :
                  ((chiralClifford hD x (e 0) * chiralClifford hD x (e 0)) * (Γgt * Γft)) =
                  ((-1 : ℝ) ^ (Finset.univ.filter fun j : Fin m ↦ g j.succ = true).card) •
                    ((chiralClifford hD x (e 0) * Γgt) * (chiralClifford hD x (e 0) * Γft)) := by
                have hback := congrArg
                  (fun T ↦ ((-1 : ℝ) ^
                    (Finset.univ.filter fun j : Fin m ↦ g j.succ = true).card) • T) hrev
                rw [smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow,
                  one_smul] at hback
                rw [← hback]
                congr 1
              rw [hsq_comm, smul_smul]
              congr 1; ring
        _ = _ := by
              congr 1; simp only [pow_add, mul_assoc]
    · have hg0' : g 0 = false := Bool.eq_false_iff.2 hg0
      simp only [hf0, hg0', Bool.false_eq_true, ↓reduceIte, add_zero, id_mul_clm]
      calc
        chiralClifford hD x (e 0) * Γft * Γgt
          = chiralClifford hD x (e 0) * (Γft * Γgt) := by rw [mul_assoc]
        _ = ((-1 : ℝ) ^ (Finset.univ.filter fun p : Fin m × Fin m ↦
              p.1 ≠ p.2 ∧ f p.1.succ = true ∧ g p.2.succ = true).card) •
              (chiralClifford hD x (e 0) * (Γgt * Γft)) := by rw [ih', mul_smul_comm]
        _ = ((-1 : ℝ) ^ (Finset.univ.filter fun j : Fin m ↦ g j.succ = true).card *
              (-1 : ℝ) ^ (Finset.univ.filter fun p : Fin m × Fin m ↦
                p.1 ≠ p.2 ∧ f p.1.succ = true ∧ g p.2.succ = true).card) •
              (Γgt * (chiralClifford hD x (e 0) * Γft)) := by
              have hback : Γgt * (chiralClifford hD x (e 0) * Γft) =
                  ((-1 : ℝ) ^ (Finset.univ.filter fun j : Fin m ↦ g j.succ = true).card) •
                    (chiralClifford hD x (e 0) * (Γgt * Γft)) := by
                rw [← mul_assoc, hc_g, smul_mul_assoc, mul_assoc]
              have hback' := congrArg
                (fun T ↦ ((-1 : ℝ) ^
                  (Finset.univ.filter fun j : Fin m ↦ g j.succ = true).card) • T) hback
              rw [smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow,
                one_smul] at hback'
              rw [← hback', smul_smul]
              congr 1; ring
        _ = _ := by rw [← pow_add]
    · have hf0' : f 0 = false := Bool.eq_false_iff.2 hf0
      simp only [hf0', hg0, Bool.false_eq_true, ↓reduceIte, zero_add, id_mul_clm]
      calc
        Γft * (chiralClifford hD x (e 0) * Γgt)
          = (Γft * chiralClifford hD x (e 0)) * Γgt := by rw [← mul_assoc]
        _ = ((-1 : ℝ) ^ (Finset.univ.filter fun i : Fin m ↦ f i.succ = true).card) •
              (chiralClifford hD x (e 0) * (Γft * Γgt)) := by
              rw [hc_f, smul_mul_assoc, mul_assoc]
        _ = _ := by
              rw [ih', mul_smul_comm, smul_smul, ← pow_add, ← mul_assoc]
    · have hf0' : f 0 = false := Bool.eq_false_iff.2 hf0
      have hg0' : g 0 = false := Bool.eq_false_iff.2 hg0
      simp only [hf0', hg0', Bool.false_eq_true, ↓reduceIte, zero_add, id_mul_clm]
      exact ih'

theorem schur_sum_chiralCliffordMask (hD : IsChiralSpinDiracPair o Dpos Dneg) (x : M)
    {e : Fin (4 * (k + 1)) → TangentSpace I x} (he : Orthonormal ℝ e)
    (T : (Spos ×ᵇ Sneg) x →L[ℂ] (Spos ×ᵇ Sneg) x) :
    ∑ f : Fin (4 * (k + 1)) → Bool,
        chiralCliffordMaskInv hD x he f * T * chiralCliffordMask hD x e f =
      ((2 : ℂ) ^ (2 * (k + 1)) *
        LinearMap.trace ℂ ((Spos ×ᵇ Sneg) x) T.toLinearMap) •
        ContinuousLinearMap.id ℂ ((Spos ×ᵇ Sneg) x) := by
  let b := chiralCliffordMaskBasis hD x he
  have hT_exp : T = ∑ g : Fin (4 * (k + 1)) → Bool,
      b.repr T.toLinearMap g • chiralCliffordMask hD x e g := by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    have hv := LinearMap.congr_fun (b.sum_repr T.toLinearMap) v
    simp only [b, chiralCliffordMaskBasis, coe_basisOfLinearIndependentOfCardEqFinrank,
      LinearMap.sum_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
      sum_apply, smul_apply] at hv ⊢
    exact hv.symm
  have hbase : ∀ g : Fin (4 * (k + 1)) → Bool,
      ∑ f : Fin (4 * (k + 1)) → Bool,
        chiralCliffordMaskInv hD x he f * chiralCliffordMask hD x e g *
          chiralCliffordMask hD x e f =
      ((2 : ℂ) ^ (2 * (k + 1)) *
        LinearMap.trace ℂ ((Spos ×ᵇ Sneg) x) (chiralCliffordMask hD x e g).toLinearMap) •
        ContinuousLinearMap.id ℂ ((Spos ×ᵇ Sneg) x) := by
    intro g
    by_cases hg0 : g = fun _ ↦ false
    · subst hg0
      rw [chiralCliffordMask_false]
      have hterm : ∀ f : Fin (4 * (k + 1)) → Bool,
          chiralCliffordMaskInv hD x he f * ContinuousLinearMap.id ℂ ((Spos ×ᵇ Sneg) x) *
            chiralCliffordMask hD x e f = ContinuousLinearMap.id ℂ ((Spos ×ᵇ Sneg) x) := by
        intro f
        change (chiralCliffordMaskInv hD x he f).comp (ContinuousLinearMap.id ℂ _) * _ = _
        rw [ContinuousLinearMap.comp_id, chiralCliffordMaskInv_mul_self]
      rw [Finset.sum_congr rfl fun f _ ↦ hterm f, Finset.sum_const, Finset.card_univ,
        Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      let _ : FiniteDimensional ℂ ((Spos ×ᵇ Sneg) x) :=
        VectorBundle.finiteDimensional ℂ (Fpos × Fneg) (Spos ×ᵇ Sneg) x
      change (2 ^ (4 * (k + 1))) • ContinuousLinearMap.id ℂ _ =
        ((2 : ℂ) ^ (2 * (k + 1)) * LinearMap.trace ℂ _ LinearMap.id) •
          ContinuousLinearMap.id ℂ _
      rw [LinearMap.trace_id, finrank_spinTotal_fiber hD x, ← Nat.cast_smul_eq_nsmul ℂ]
      congr 1
      push_cast
      rw [← pow_add]
      congr 1
      omega
    · rw [trace_chiralCliffordMask_of_ne_false hD x he hg0, mul_zero, zero_smul]
      have hex_a : ∃ a : Fin (4 * (k + 1)),
          (Even (Finset.univ.filter fun c ↦ g c = true).card → g a = true) ∧
          (¬ Even (Finset.univ.filter fun c ↦ g c = true).card → g a = false) := by
        by_cases hev : Even (Finset.univ.filter fun c ↦ g c = true).card
        · obtain ⟨a, ha⟩ : ∃ a, g a = true := by
            by_contra h
            push Not at h
            exact hg0 (funext fun c ↦ Bool.eq_false_iff.2 (h c))
          exact ⟨a, fun _ ↦ ha, fun h ↦ absurd hev h⟩
        · obtain ⟨a, ha⟩ : ∃ a, g a = false := by
            by_contra h
            push Not at h
            have hall : (Finset.univ.filter fun c ↦ g c = true) = Finset.univ := by
              ext c
              simp [Bool.eq_true_of_not_eq_false (h c)]
            have hcard : (Finset.univ.filter fun c ↦ g c = true).card = 4 * (k + 1) := by
              rw [hall, Finset.card_univ, Fintype.card_fin]
            exact hev ⟨2 * (k + 1), by rw [hcard]; omega⟩
          exact ⟨a, fun h ↦ absurd h hev, fun _ ↦ ha⟩
      obtain ⟨a, ha_ev, ha_odd⟩ := hex_a
      have hflip_neg : ∀ f : Fin (4 * (k + 1)) → Bool,
          chiralCliffordMaskInv hD x he (flipBit a f) * chiralCliffordMask hD x e g *
            chiralCliffordMask hD x e (flipBit a f) =
          -(chiralCliffordMaskInv hD x he f * chiralCliffordMask hD x e g *
            chiralCliffordMask hD x e f) := by
        intro f
        have hcomm_f : chiralCliffordMask hD x e g * chiralCliffordMask hD x e f =
            ((-1 : ℝ) ^ (Finset.univ.filter fun p : Fin (4 * (k + 1)) × Fin (4 * (k + 1)) ↦
              p.1 ≠ p.2 ∧ f p.1 = true ∧ g p.2 = true).card) •
              (chiralCliffordMask hD x e f * chiralCliffordMask hD x e g) := by
          have h1 := congrArg (fun T ↦ ((-1 : ℝ) ^ (Finset.univ.filter fun p :
              Fin (4 * (k + 1)) × Fin (4 * (k + 1)) ↦
              p.1 ≠ p.2 ∧ f p.1 = true ∧ g p.2 = true).card) • T)
            (chiralCliffordMask_comm_flipBit_aux hD x he f g)
          rw [smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul] at h1
          exact h1.symm
        have hcomm_ff : chiralCliffordMask hD x e g * chiralCliffordMask hD x e (flipBit a f) =
            ((-1 : ℝ) ^ (Finset.univ.filter fun p : Fin (4 * (k + 1)) × Fin (4 * (k + 1)) ↦
              p.1 ≠ p.2 ∧ flipBit a f p.1 = true ∧ g p.2 = true).card) •
              (chiralCliffordMask hD x e (flipBit a f) * chiralCliffordMask hD x e g) := by
          have h1 := congrArg (fun T ↦ ((-1 : ℝ) ^ (Finset.univ.filter fun p :
              Fin (4 * (k + 1)) × Fin (4 * (k + 1)) ↦
              p.1 ≠ p.2 ∧ flipBit a f p.1 = true ∧ g p.2 = true).card) • T)
            (chiralCliffordMask_comm_flipBit_aux hD x he (flipBit a f) g)
          rw [smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul] at h1
          exact h1.symm
        have hf_step : chiralCliffordMaskInv hD x he f * chiralCliffordMask hD x e g *
            chiralCliffordMask hD x e f =
            ((-1 : ℝ) ^ (Finset.univ.filter fun p : Fin (4 * (k + 1)) × Fin (4 * (k + 1)) ↦
              p.1 ≠ p.2 ∧ f p.1 = true ∧ g p.2 = true).card) •
              chiralCliffordMask hD x e g := by
          rw [mul_assoc, hcomm_f, mul_smul_comm, ← mul_assoc, chiralCliffordMaskInv_mul_self,
            id_mul_clm]
        have hff_step : chiralCliffordMaskInv hD x he (flipBit a f) * chiralCliffordMask hD x e g *
            chiralCliffordMask hD x e (flipBit a f) =
            ((-1 : ℝ) ^ (Finset.univ.filter fun p : Fin (4 * (k + 1)) × Fin (4 * (k + 1)) ↦
              p.1 ≠ p.2 ∧ flipBit a f p.1 = true ∧ g p.2 = true).card) •
              chiralCliffordMask hD x e g := by
          rw [mul_assoc, hcomm_ff, mul_smul_comm, ← mul_assoc, chiralCliffordMaskInv_mul_self,
            id_mul_clm]
        rw [hf_step, hff_step, ← neg_smul]
        congr 1
        let N (h : Fin (4 * (k + 1)) → Bool) :=
          (Finset.univ.filter fun p : Fin (4 * (k + 1)) × Fin (4 * (k + 1)) ↦
            p.1 ≠ p.2 ∧ h p.1 = true ∧ g p.2 = true).card
        have hN : ∀ h, N h = ∑ c : Fin (4 * (k + 1)), if h c = true then
            (Finset.univ.filter fun b : Fin (4 * (k + 1)) ↦ c ≠ b ∧ g b = true).card
            else 0 := by
          intro h
          dsimp only [N]
          simp only [Finset.card_filter, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          by_cases hc : h c = true <;> simp [hc]
        have hdiff_mod : (N (flipBit a f) + N f) % 2 = 1 := by
          rw [hN (flipBit a f), hN f, ← Finset.sum_add_distrib]
          have hterm : ∀ c : Fin (4 * (k + 1)),
              (if flipBit a f c = true then
                (Finset.univ.filter fun b : Fin (4 * (k + 1)) ↦ c ≠ b ∧ g b = true).card
                else 0) +
              (if f c = true then
                (Finset.univ.filter fun b : Fin (4 * (k + 1)) ↦ c ≠ b ∧ g b = true).card
                else 0) =
              if c = a then
                (Finset.univ.filter fun b : Fin (4 * (k + 1)) ↦ a ≠ b ∧ g b = true).card
              else
                2 * (if f c = true then
                  (Finset.univ.filter fun b : Fin (4 * (k + 1)) ↦ c ≠ b ∧ g b = true).card
                  else 0) := by
            intro c
            by_cases hca : c = a
            · subst hca
              by_cases hfa : f c = true <;> simp [hfa]
            · by_cases hfc : f c = true <;> simp [hca, hfc]; ring
          simp_rw [hterm]
          have hsum_mod : (∑ c : Fin (4 * (k + 1)), if c = a then
                (Finset.univ.filter fun b : Fin (4 * (k + 1)) ↦ a ≠ b ∧ g b = true).card
              else 2 * (if f c = true then
                (Finset.univ.filter fun b : Fin (4 * (k + 1)) ↦ c ≠ b ∧ g b = true).card
                else 0)) % 2 =
              (Finset.univ.filter
                fun b : Fin (4 * (k + 1)) ↦ a ≠ b ∧ g b = true).card % 2 := by
            have hsplit : (∑ c : Fin (4 * (k + 1)), if c = a then
                (Finset.univ.filter fun b : Fin (4 * (k + 1)) ↦ a ≠ b ∧ g b = true).card
              else 2 * (if f c = true then
                (Finset.univ.filter fun b : Fin (4 * (k + 1)) ↦ c ≠ b ∧ g b = true).card
                else 0)) =
              (Finset.univ.filter fun b : Fin (4 * (k + 1)) ↦ a ≠ b ∧ g b = true).card +
              2 * ∑ c ∈ Finset.univ.erase a, (if f c = true then
                (Finset.univ.filter fun b : Fin (4 * (k + 1)) ↦ c ≠ b ∧ g b = true).card
                else 0) := by
              rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
              simp only [↓reduceIte]
              congr 1
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun c hc ↦ ?_
              simp only [Finset.ne_of_mem_erase hc, ↓reduceIte]
            rw [hsplit, Nat.add_mul_mod_self_left]
          rw [hsum_mod]
          by_cases hev : Even (Finset.univ.filter fun c ↦ g c = true).card
          · have ha := ha_ev hev
            have hfilt : (Finset.univ.filter fun b : Fin (4 * (k + 1)) ↦ a ≠ b ∧ g b = true) =
                (Finset.univ.filter fun b : Fin (4 * (k + 1)) ↦ g b = true).erase a := by
              ext b
              simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
              tauto
            have hmem_a : a ∈ Finset.univ.filter fun b : Fin (4 * (k + 1)) ↦ g b = true :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩
            have hpos := Finset.card_pos.mpr ⟨a, hmem_a⟩
            have hcard := Finset.card_erase_of_mem hmem_a
            rw [hfilt, hcard]
            obtain ⟨r, hr⟩ := hev
            omega
          · have ha := ha_odd hev
            have hfilt : (Finset.univ.filter fun b : Fin (4 * (k + 1)) ↦ a ≠ b ∧ g b = true) =
                (Finset.univ.filter fun b : Fin (4 * (k + 1)) ↦ g b = true) := by
              ext b
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
              rintro hb rfl
              rw [ha] at hb
              exact Bool.false_ne_true hb
            rw [hfilt]
            exact Nat.not_even_iff.mp hev
        have hp_neg : (-1 : ℝ) ^ (N (flipBit a f) + N f) = -1 := by
          rw [← Nat.div_add_mod (N (flipBit a f) + N f) 2, hdiff_mod, pow_add, pow_mul]
          norm_num
        calc (-1 : ℝ) ^ N (flipBit a f)
            = (-1 : ℝ) ^ (N (flipBit a f) + N f) * (-1 : ℝ) ^ N f := by
                rw [pow_add, mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow,
                  mul_one]
          _ = -((-1 : ℝ) ^ N f) := by rw [hp_neg, neg_one_mul]
      set S := ∑ f : Fin (4 * (k + 1)) → Bool,
        chiralCliffordMaskInv hD x he f * chiralCliffordMask hD x e g *
          chiralCliffordMask hD x e f
      have hS_neg : S = -S := by
        calc S = ∑ f : Fin (4 * (k + 1)) → Bool,
              chiralCliffordMaskInv hD x he (flipBit a f) * chiralCliffordMask hD x e g *
                chiralCliffordMask hD x e (flipBit a f) := by
              symm
              refine Finset.sum_bij (fun f _ ↦ flipBit a f) (fun f _ ↦ Finset.mem_univ _)
                (fun f₁ _ f₂ _ h ↦ by
                  have h' := congrArg (flipBit a) h
                  simpa only [flipBit_flipBit] using h')
                (fun h _ ↦ ⟨flipBit a h, Finset.mem_univ _, flipBit_flipBit a h⟩)
                fun _ _ ↦ rfl
          _ = ∑ f : Fin (4 * (k + 1)) → Bool,
              -(chiralCliffordMaskInv hD x he f * chiralCliffordMask hD x e g *
                chiralCliffordMask hD x e f) := Finset.sum_congr rfl fun f _ ↦ hflip_neg f
          _ = -S := by
              dsimp only [S]
              rw [Finset.sum_neg_distrib]
      have h2S : (2 : ℝ) • S = 0 := by
        rw [two_smul]
        exact eq_neg_iff_add_eq_zero.mp hS_neg
      exact smul_eq_zero_iff_right (by norm_num : (2 : ℝ) ≠ 0) |>.mp h2S
  conv_lhs => rw [hT_exp]
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
  rw [Finset.sum_comm]
  simp_rw [← Finset.smul_sum, hbase, smul_smul]
  rw [← Finset.sum_smul]
  congr 1
  calc
    ∑ x_1, (b.repr T.toLinearMap) x_1 * ((2 : ℂ) ^ (2 * (k + 1)) *
        LinearMap.trace ℂ ((Spos ×ᵇ Sneg) x) (chiralCliffordMask hD x e x_1).toLinearMap)
      = (2 : ℂ) ^ (2 * (k + 1)) * ∑ x_1, (b.repr T.toLinearMap) x_1 *
          LinearMap.trace ℂ ((Spos ×ᵇ Sneg) x)
            (chiralCliffordMask hD x e x_1).toLinearMap := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = (2 : ℂ) ^ (2 * (k + 1)) * LinearMap.trace ℂ ((Spos ×ᵇ Sneg) x) T.toLinearMap := by
          congr 1
          conv_rhs => rw [hT_exp]
          simp only [ContinuousLinearMap.toLinearMap_sum, map_sum,
            ContinuousLinearMap.toLinearMap_smul, LinearMap.map_smul, smul_eq_mul]

theorem eq_smul_id_of_comm_chiralClifford (hD : IsChiralSpinDiracPair o Dpos Dneg) (x : M)
    {T : (Spos ×ᵇ Sneg) x →L[ℂ] (Spos ×ᵇ Sneg) x}
    (hT : ∀ v : TangentSpace I x, T * chiralClifford hD x v = chiralClifford hD x v * T) :
    T = ((2 : ℂ) ^ (-(2 * (k + 1) : ℤ)) *
      LinearMap.trace ℂ ((Spos ×ᵇ Sneg) x) T.toLinearMap) •
      ContinuousLinearMap.id ℂ ((Spos ×ᵇ Sneg) x) := by
  let e : OrthonormalBasis (Fin (4 * (k + 1))) ℝ (TangentSpace I x) :=
    (stdOrthonormalBasis ℝ (TangentSpace I x)).reindex
      (finCongr (by rw [TauCeti.finrank_tangentSpace, ← o.card_eq, Fintype.card_fin]))
  have hTe : ∀ (m : ℕ) (e' : Fin m → TangentSpace I x) (f : Fin m → Bool),
      T * chiralCliffordMask hD x e' f = chiralCliffordMask hD x e' f * T := by
    intro m e' f
    induction m with
    | zero =>
      rw [chiralCliffordMask_zero, mul_id_clm, id_mul_clm]
    | succ m ih =>
      rw [chiralCliffordMask_cons]
      by_cases hf0 : f 0 = true
      · simp only [hf0, ↓reduceIte]
        rw [← mul_assoc, hT (e' 0), mul_assoc, ih (fun i ↦ e' i.succ) (fun i ↦ f i.succ),
          mul_assoc]
      · have hf0' : f 0 = false := Bool.eq_false_iff.2 hf0
        simp only [hf0', Bool.false_eq_true, ↓reduceIte, id_mul_clm]
        exact ih (fun i ↦ e' i.succ) (fun i ↦ f i.succ)
  have hsum : ∑ f : Fin (4 * (k + 1)) → Bool,
      chiralCliffordMaskInv hD x e.orthonormal f * T *
        chiralCliffordMask hD x e f =
      (2 : ℂ) ^ (4 * (k + 1)) • T := by
    have hterm : ∀ f : Fin (4 * (k + 1)) → Bool,
        chiralCliffordMaskInv hD x e.orthonormal f * T * chiralCliffordMask hD x e f = T := by
      intro f
      rw [mul_assoc, hTe _ _ f, ← mul_assoc,
        chiralCliffordMaskInv_mul_self hD x e.orthonormal f, id_mul_clm]
    rw [Finset.sum_congr rfl fun f _ ↦ hterm f, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ]
    norm_cast
  have hschur := schur_sum_chiralCliffordMask hD x e.orthonormal T
  rw [hsum] at hschur
  have hmul := congrArg (fun S ↦ (2 : ℂ) ^ (-(4 * (k + 1) : ℤ)) • S) hschur
  have hL : (2 : ℂ) ^ (-(4 * (k + 1) : ℤ)) • ((2 : ℂ) ^ (4 * (k + 1)) • T) = T := by
    rw [smul_smul, zpow_neg,
      show (2 : ℂ) ^ (4 * (k + 1) : ℤ) = (2 : ℂ) ^ (4 * (k + 1)) by norm_cast,
      inv_mul_cancel₀ (pow_ne_zero _ (by norm_num)), one_smul]
  have hR : (2 : ℂ) ^ (-(4 * (k + 1) : ℤ)) •
      (((2 : ℂ) ^ (2 * (k + 1)) *
        LinearMap.trace ℂ ((Spos ×ᵇ Sneg) x) T.toLinearMap) •
        ContinuousLinearMap.id ℂ ((Spos ×ᵇ Sneg) x)) =
      ((2 : ℂ) ^ (-(2 * (k + 1) : ℤ)) *
        LinearMap.trace ℂ ((Spos ×ᵇ Sneg) x) T.toLinearMap) •
        ContinuousLinearMap.id ℂ ((Spos ×ᵇ Sneg) x) := by
    rw [smul_smul]
    congr 1
    rw [← mul_assoc]
    congr 1
    rw [zpow_neg, zpow_neg,
      show (2 : ℂ) ^ (4 * (k + 1) : ℤ) = (2 : ℂ) ^ (4 * (k + 1)) by norm_cast,
      show (2 : ℂ) ^ (2 * (k + 1) : ℤ) = (2 : ℂ) ^ (2 * (k + 1)) by norm_cast,
      show (2 : ℂ) ^ (4 * (k + 1)) = (2 : ℂ) ^ (2 * (k + 1)) * (2 : ℂ) ^ (2 * (k + 1)) by
        rw [← pow_add]; congr 1; omega,
      mul_inv, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (by norm_num)), mul_one]
  rw [hL, hR] at hmul
  exact hmul

private theorem chiralCliffordMask_reindex (hD : IsChiralSpinDiracPair o Dpos Dneg) (x : M)
    {m₁ m₂ : ℕ} (h : m₁ = m₂)
    (e : Fin m₁ → TangentSpace I x) (f : Fin m₁ → Bool) :
    chiralCliffordMask hD x (fun i : Fin m₂ ↦ e ((finCongr h).symm i))
      (fun i : Fin m₂ ↦ f ((finCongr h).symm i)) = chiralCliffordMask hD x e f := by
  subst h
  rfl

private theorem chiralCliffordMask_allTrue_eq_pair (hD : IsChiralSpinDiracPair o Dpos Dneg) (x : M)
    (e : OrthonormalBasis (Fin (4 * (k + 1))) ℝ (TangentSpace I x)) :
    ∀ ψ : Spos x,
      chiralCliffordMask hD x e (fun _ ↦ true) (ψ, 0) =
        (chiralVolumeSymbol Dpos Dneg x e ψ, 0) := by
  intro ψ
  let σp (v : TangentSpace I x) :=
    tangentPrincipalSymbol I Fpos Spos Fneg Sneg Dpos x BoundarylessManifold.isInteriorPoint v
  let σn (v : TangentSpace I x) :=
    tangentPrincipalSymbol I Fneg Sneg Fpos Spos Dneg x BoundarylessManifold.isInteriorPoint v
  let P (m : ℕ) : Prop := ∀ (v : Fin (2 * m) → TangentSpace I x) (ψ₀ : Spos x),
      chiralCliffordMask hD x v (fun _ ↦ true) (ψ₀, 0) =
        ((List.ofFn fun a : Fin m ↦
          (σn (v ⟨2 * a.1, by omega⟩)).comp
            (σp (v ⟨2 * a.1 + 1, by omega⟩))).prod ψ₀, 0)
  have hP : ∀ m, P m := by
    intro m
    induction m with
    | zero =>
      intro v ψ₀
      rw [chiralCliffordMask_zero]
      simp
    | succ m ih =>
      intro v ψ₀
      rw [chiralCliffordMask_cons]
      simp only [↓reduceIte]
      rw [chiralCliffordMask_cons]
      simp only [↓reduceIte]
      have ih' := ih (fun i : Fin (2 * m) ↦ v i.succ.succ) ψ₀
      change chiralClifford hD x (v 0) (chiralClifford hD x (v (0 : Fin (2 * m + 1)).succ)
        (chiralCliffordMask hD x (fun i : Fin (2 * m) ↦ v i.succ.succ) (fun _ ↦ true)
          (ψ₀, 0))) = _
      rw [ih', chiralClifford_apply, chiralClifford_apply, map_zero, map_zero, sigmaNegCLM_apply,
        sigmaPosCLM_apply, List.ofFn_succ, List.prod_cons]
      rw [Prod.mk.injEq]
      refine ⟨?_, rfl⟩
      change ((σn (v 0)).comp (σp (v (0 : Fin (2 * m + 1)).succ)) *
        (List.ofFn fun a : Fin m ↦
          (σn (v (⟨2 * a.1, by omega⟩ : Fin (2 * m)).succ.succ)).comp
            (σp (v (⟨2 * a.1 + 1, by omega⟩ : Fin (2 * m)).succ.succ))).prod) ψ₀ =
        ((σn (v ⟨2 * (0 : Fin (m + 1)).1, by omega⟩)).comp
            (σp (v ⟨2 * (0 : Fin (m + 1)).1 + 1, by omega⟩)) *
          (List.ofFn fun a : Fin m ↦
            (σn (v ⟨2 * a.succ.1, by omega⟩)).comp
              (σp (v ⟨2 * a.succ.1 + 1, by omega⟩))).prod) ψ₀
      refine LinearMap.congr_fun (congrArg₂ ((· * ·) : Module.End ℝ (Spos x) → _ → _) ?_
        (congrArg List.prod (congrArg List.ofFn (funext fun a ↦ ?_)))) ψ₀
      · exact congrArg₂ LinearMap.comp
          (congrArg σn (congrArg v (Fin.ext rfl)))
          (congrArg σp (congrArg v (Fin.ext rfl)))
      · exact congrArg₂ LinearMap.comp
          (congrArg σn (congrArg v (Fin.ext (by simp; omega))))
          (congrArg σp (congrArg v (Fin.ext (by simp; omega))))
  have h4 : 4 * (k + 1) = 2 * (2 * (k + 1)) := by omega
  let e' : OrthonormalBasis (Fin (2 * (2 * (k + 1)))) ℝ (TangentSpace I x) :=
    e.reindex (finCongr h4)
  have heq : chiralCliffordMask hD x e (fun _ ↦ true) =
      chiralCliffordMask hD x e' (fun _ ↦ true) := by
    have h1 := (chiralCliffordMask_reindex hD x h4 e (fun _ ↦ true)).symm
    have h2 : (fun i ↦ e ((finCongr h4).symm i)) = (e' : _ → _) := by
      ext i
      simp [e']
    rwa [h2] at h1
  rw [heq, hP (2 * (k + 1)) e' ψ, chiralVolumeSymbol_def]
  congr 2
  refine congrArg List.prod (congrArg List.ofFn (funext fun a ↦ ?_))
  exact congrArg₂ LinearMap.comp
    (congrArg σn (by simp [e']))
    (congrArg σp (by simp [e']))

theorem chiralCliffordMask_allTrue (hD : IsChiralSpinDiracPair o Dpos Dneg) (x : M)
    (e : OrthonormalBasis (Fin (4 * (k + 1))) ℝ (TangentSpace I x))
    (hvol : riemannianVolumeForm o x e = 1) :
    chiralCliffordMask hD x e (fun _ ↦ true) =
      (-1 : ℝ) ^ (k + 1) • spinChirality hD x := by
  have hD' := (isChiralSpinDiracPair_def o Dpos Dneg).mp hD
  have hpos : ∀ ψ : Spos x,
      chiralCliffordMask hD x e (fun _ ↦ true) (ψ, 0) =
        ((-1 : ℝ) ^ (k + 1) • ψ, 0) := fun ψ ↦ by
    rw [chiralCliffordMask_allTrue_eq_pair]
    have hvol' := hD'.2.2.2.2.2.1 x e hvol
    have hneg : chiralVolumeSymbol Dpos Dneg x e ψ = (-1 : ℝ) ^ (k + 1) • ψ := by
      have h1 := LinearMap.congr_fun hvol' ψ
      simp only [LinearMap.smul_apply, LinearMap.id_apply] at h1
      have h2 := congrArg (fun u ↦ (-1 : ℝ) ^ (k + 1) • u) h1
      rw [smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul] at h2
      exact h2
    rw [hneg]
  have hneg : ∀ φ : Sneg x,
      chiralCliffordMask hD x e (fun _ ↦ true) (0, φ) =
        (0, -((-1 : ℝ) ^ (k + 1) • φ)) := fun φ ↦ by
    let ψ₀ : Spos x := -(sigmaNegCLM hD x (e 0) φ)
    have h0 : chiralClifford hD x (e 0) (ψ₀, 0) = (0, φ) := by
      rw [chiralClifford_apply]
      refine Prod.ext (by simp) ?_
      change sigmaPosCLM hD x (e 0) (-(sigmaNegCLM hD x (e 0) φ)) = φ
      rw [sigmaPosCLM_apply, sigmaNegCLM_apply]
      have hsq := LinearMap.congr_fun ((hD'.2.2.1 x).comp_self_right (e 0)) φ
      simp only [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.id_apply,
        e.orthonormal.1 0, one_pow, one_smul] at hsq
      exact hsq
    have hcomm := chiralClifford_comm_chiralCliffordMask hD x e.orthonormal (fun _ ↦ true) 0
    simp only [↓reduceIte, Finset.filter_true, Finset.card_univ, Fintype.card_fin] at hcomm
    have hpow : (-1 : ℝ) ^ (4 * (k + 1) - 1) = -1 := by
      rw [show 4 * (k + 1) - 1 = 2 * (2 * k + 1) + 1 by omega, pow_add, pow_mul]
      norm_num
    rw [hpow, neg_one_smul] at hcomm
    have hcomm' := congrArg (fun T ↦ T (ψ₀, 0)) hcomm
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, neg_apply] at hcomm'
    rw [h0, hpos ψ₀] at hcomm'
    have hswap : chiralCliffordMask hD x e (fun _ ↦ true) (0, φ) =
        -(chiralClifford hD x (e 0) ((-1 : ℝ) ^ (k + 1) • ψ₀, 0)) := by
      rw [← neg_inj, neg_neg]
      exact hcomm'.symm
    rw [hswap, show ((-1 : ℝ) ^ (k + 1) • ψ₀, (0 : Sneg x)) =
        (-1 : ℝ) ^ (k + 1) • (ψ₀, (0 : Sneg x)) from by simp [Prod.smul_mk],
      (chiralClifford hD x (e 0)).map_smul_of_tower, h0]
    simp [Prod.smul_mk]
  refine ContinuousLinearMap.ext fun ⟨ψ, φ⟩ ↦ ?_
  rw [show ((ψ, φ) : (Spos ×ᵇ Sneg) x) = (ψ, 0) + (0, φ) from
    Prod.ext (add_zero ψ).symm (zero_add φ).symm, map_add, map_add]
  simp [hpos ψ, hneg φ]

theorem trace_spinChirality_comp_chiralCliffordMask (hD : IsChiralSpinDiracPair o Dpos Dneg)
    (x : M) (e : OrthonormalBasis (Fin (4 * (k + 1))) ℝ (TangentSpace I x))
    (hvol : riemannianVolumeForm o x e = 1) (f : Fin (4 * (k + 1)) → Bool) :
    LinearMap.trace ℂ ((Spos ×ᵇ Sneg) x)
        ((spinChirality hD x).comp (chiralCliffordMask hD x e f)).toLinearMap =
      if f = fun _ ↦ true then (-1 : ℂ) ^ (k + 1) * (2 : ℂ) ^ (2 * (k + 1)) else 0 := by
  by_cases hft : f = fun _ ↦ true
  · subst hft
    simp only [↓reduceIte]
    rw [chiralCliffordMask_allTrue hD x e hvol]
    change LinearMap.trace ℂ _ ((spinChirality hD x).comp
      ((-1 : ℝ) ^ (k + 1) • spinChirality hD x)).toLinearMap = _
    rw [ContinuousLinearMap.comp_smul, ContinuousLinearMap.toLinearMap_smul,
      LinearMap.map_smul_of_tower, spinChirality_comp_self]
    let _ : FiniteDimensional ℂ ((Spos ×ᵇ Sneg) x) :=
      VectorBundle.finiteDimensional ℂ (Fpos × Fneg) (Spos ×ᵇ Sneg) x
    change (-1 : ℝ) ^ (k + 1) • LinearMap.trace ℂ _ LinearMap.id = _
    rw [LinearMap.trace_id, finrank_spinTotal_fiber hD x, Complex.real_smul]
    norm_cast
  · simp only [hft, ↓reduceIte]
    by_cases hev : Even (Finset.univ.filter fun a ↦ f a = true).card
    · obtain ⟨a, ha⟩ : ∃ a : Fin (4 * (k + 1)), f a = false := by
        by_contra h
        push Not at h
        exact hft (funext fun c ↦ Bool.eq_true_of_not_eq_false (h c))
      have hcomm := chiralClifford_comm_chiralCliffordMask hD x e.orthonormal f a
      have hpow : (-1 : ℝ) ^ (Finset.univ.filter fun b ↦ f b = true).card = 1 := by
        obtain ⟨r, hr⟩ := hev
        rw [hr, ← two_mul, pow_mul]; norm_num
      simp only [ha, Bool.false_eq_true, ↓reduceIte, hpow, one_smul] at hcomm
      have hsq : chiralClifford hD x (e a) * chiralClifford hD x (e a) =
          -ContinuousLinearMap.id ℂ ((Spos ×ᵇ Sneg) x) :=
        chiralClifford_comp_self_of_norm_one hD x (e.orthonormal.1 a)
      have hanti := chiralClifford_comp_spinChirality hD x (e a)
      have htr : LinearMap.trace ℂ ((Spos ×ᵇ Sneg) x)
            ((spinChirality hD x).comp (chiralCliffordMask hD x e f)).toLinearMap =
          -LinearMap.trace ℂ ((Spos ×ᵇ Sneg) x)
            ((spinChirality hD x).comp (chiralCliffordMask hD x e f)).toLinearMap := by
        calc
          LinearMap.trace ℂ _
              ((spinChirality hD x).comp (chiralCliffordMask hD x e f)).toLinearMap
            = LinearMap.trace ℂ _
                ((-(chiralClifford hD x (e a) * chiralClifford hD x (e a))) *
                  (spinChirality hD x * chiralCliffordMask hD x e f)).toLinearMap := by
                rw [hsq, neg_neg, id_mul_clm]
                rfl
          _ = -LinearMap.trace ℂ _
                ((chiralClifford hD x (e a)).toLinearMap *
                  ((chiralClifford hD x (e a) * spinChirality hD x) *
                    chiralCliffordMask hD x e f).toLinearMap) := by
                rw [neg_mul, mul_assoc, mul_assoc, ContinuousLinearMap.toLinearMap_neg, map_neg]
                rfl
          _ = -LinearMap.trace ℂ _
                ((((chiralClifford hD x (e a) * spinChirality hD x) *
                  chiralCliffordMask hD x e f).toLinearMap) *
                  (chiralClifford hD x (e a)).toLinearMap) := by
                rw [LinearMap.trace_mul_comm]
          _ = LinearMap.trace ℂ _
                ((spinChirality hD x * chiralClifford hD x (e a)) *
                  (chiralCliffordMask hD x e f * chiralClifford hD x (e a))).toLinearMap := by
                change -LinearMap.trace ℂ _ (((((chiralClifford hD x (e a)).comp
                  (spinChirality hD x)) * _) * _)).toLinearMap = _
                rw [hanti, neg_mul, neg_mul, ContinuousLinearMap.toLinearMap_neg, map_neg,
                  neg_neg, mul_assoc]
                rfl
          _ = LinearMap.trace ℂ _
                ((spinChirality hD x * chiralCliffordMask hD x e f) *
                  (chiralClifford hD x (e a) * chiralClifford hD x (e a))).toLinearMap := by
                simp only [mul_assoc]
                rw [← mul_assoc (chiralClifford hD x (e a)) (chiralCliffordMask hD x e f),
                  hcomm, mul_assoc (chiralCliffordMask hD x e f)]
          _ = -LinearMap.trace ℂ _
                ((spinChirality hD x).comp (chiralCliffordMask hD x e f)).toLinearMap := by
                rw [hsq, mul_neg, mul_id_clm, ContinuousLinearMap.toLinearMap_neg, map_neg]
                rfl
      have h2 : (2 : ℂ) * LinearMap.trace ℂ ((Spos ×ᵇ Sneg) x)
          ((spinChirality hD x).comp (chiralCliffordMask hD x e f)).toLinearMap = 0 := by
        calc (2 : ℂ) * _ = _ + _ := by ring
          _ = 0 := eq_neg_iff_add_eq_zero.mp htr
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
    · let _ : FiniteDimensional ℂ (Spos x) := VectorBundle.finiteDimensional ℂ Fpos Spos x
      let _ : FiniteDimensional ℂ (Sneg x) := VectorBundle.finiteDimensional ℂ Fneg Sneg x
      obtain ⟨h1, h2⟩ := (chiralCliffordMask_parity hD x e f).2 hev
      refine trace_eq_zero_of_odd_end x ((spinChirality hD x).comp (chiralCliffordMask hD x e f))
        (fun ψ ↦ ?_) (fun φ ↦ ?_)
      · rw [ContinuousLinearMap.comp_apply]
        rcases hp : chiralCliffordMask hD x e f (ψ, 0) with ⟨a, b⟩
        have ha := h1 ψ
        simp only [hp] at ha
        subst ha
        simp
      · rw [ContinuousLinearMap.comp_apply]
        rcases hp : chiralCliffordMask hD x e f (0, φ) with ⟨a, b⟩
        have hb := h2 φ
        simp only [hp] at hb
        subst hb
        simp

end CliffordTrace

end IndexTheory
