module

public import PaperLib.Algebra.BiHomLie.Unshuffle

import Mathlib.GroupTheory.Perm.Fin

/-!
# Currying and Zero-Arity Identities for Unshuffle Contraction

This module establishes the zero-arity reduction formulas and first-argument currying Leibniz law
(`AlternatingMap.curryLeft_unshuffleAlternating`) for `AlternatingMap.unshuffleAlternating`, using
an explicit Pascal bijection on unshuffle cosets.

## Main declarations

- `AlternatingMap.curryLeftCodomain`: curries the first argument of the inner alternating map.
- `AlternatingMap.unshuffleAlternating_fin_zero_left`,
  `AlternatingMap.unshuffleAlternating_fin_zero_right`: zero-arity evaluations.
- `AlternatingMap.curryLeft_unshuffleAlternating`: first-argument currying formula for
  `unshuffleAlternating`.
-/

universe u v w

namespace AlternatingMap

open Equiv

section UnshuffleCurry

variable {R : Type u} {M : Type v} {N : Type w}
  [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- Curry the first argument of the codomain alternating map in
`Φ : M [⋀^ιa]→ₗ[R] (M [⋀^Fin (b + 1)]→ₗ[R] N)`. -/
@[expose]
public def curryLeftCodomain {ιa : Type*} {b : ℕ}
    (Φ : M [⋀^ιa]→ₗ[R] (M [⋀^Fin (b + 1)]→ₗ[R] N)) (x : M) :
    M [⋀^ιa]→ₗ[R] (M [⋀^Fin b]→ₗ[R] N) where
  toFun u := (Φ u).curryLeft x
  map_update_add' := fun {_} u i y z ↦ by ext w; simp
  map_update_smul' := fun {_} u i c y ↦ by ext w; simp
  map_eq_zero_of_eq' u i j hv hij := by
    rw [Φ.map_eq_zero_of_eq u hv hij]
    simp

@[simp]
public theorem curryLeftCodomain_apply {ιa : Type*} {b : ℕ}
    (Φ : M [⋀^ιa]→ₗ[R] (M [⋀^Fin (b + 1)]→ₗ[R] N)) (x : M) (u : ιa → M) :
    curryLeftCodomain Φ x u = (Φ u).curryLeft x := rfl

private lemma subsingleton_modSumCongr_fin_zero_left (b : ℕ) :
    Subsingleton (Perm.ModSumCongr (Fin 0) (Fin b)) := by
  refine ⟨fun q₁ q₂ ↦ ?_⟩
  induction q₁ using Quotient.inductionOn' with | _ σ₁
  induction q₂ using Quotient.inductionOn' with | _ σ₂
  apply Quotient.sound'
  rw [QuotientGroup.leftRel_apply]
  let τ := σ₁⁻¹ * σ₂
  have hR : ∀ j : Fin b, ∃ j' : Fin b, τ (Sum.inr j) = Sum.inr j' := fun j ↦ by
    cases h : τ (Sum.inr j) with
    | inl i => exact i.elim0
    | inr j' => exact ⟨j', rfl⟩
  have hL : ∀ j : Fin b, ∃ j' : Fin b, τ⁻¹ (Sum.inr j) = Sum.inr j' := fun j ↦ by
    cases h : τ⁻¹ (Sum.inr j) with
    | inl i => exact i.elim0
    | inr j' => exact ⟨j', rfl⟩
  let sr : Perm (Fin b) :=
    { toFun := fun j ↦ (hR j).choose
      invFun := fun j ↦ (hL j).choose
      left_inv := fun j ↦ by
        have h1 : Sum.inr ((hR j).choose) = τ (Sum.inr j) := (hR j).choose_spec.symm
        have h2 : Sum.inr ((hL (hR j).choose).choose) = τ⁻¹ (Sum.inr (hR j).choose) :=
          (hL (hR j).choose).choose_spec.symm
        have h3 : (Sum.inr ((hL (hR j).choose).choose) : Fin 0 ⊕ Fin b) = Sum.inr j := by
          rw [h2, h1]; simp
        exact Sum.inr.inj h3
      right_inv := fun j ↦ by
        have h1 : Sum.inr ((hL j).choose) = τ⁻¹ (Sum.inr j) := (hL j).choose_spec.symm
        have h2 : Sum.inr ((hR (hL j).choose).choose) = τ (Sum.inr (hL j).choose) :=
          (hR (hL j).choose).choose_spec.symm
        have h3 : (Sum.inr ((hR (hL j).choose).choose) : Fin 0 ⊕ Fin b) = Sum.inr j := by
          rw [h2, h1]; simp
        exact Sum.inr.inj h3 }
  refine ⟨(1, sr), ?_⟩
  ext x
  rcases x with i | j
  · exact i.elim0
  · exact (hR j).choose_spec.symm

private lemma subsingleton_modSumCongr_fin_zero_right (a : ℕ) :
    Subsingleton (Perm.ModSumCongr (Fin a) (Fin 0)) := by
  refine ⟨fun q₁ q₂ ↦ ?_⟩
  induction q₁ using Quotient.inductionOn' with | _ σ₁
  induction q₂ using Quotient.inductionOn' with | _ σ₂
  apply Quotient.sound'
  rw [QuotientGroup.leftRel_apply]
  let τ := σ₁⁻¹ * σ₂
  have hR : ∀ i : Fin a, ∃ i' : Fin a, τ (Sum.inl i) = Sum.inl i' := fun i ↦ by
    cases h : τ (Sum.inl i) with
    | inl i' => exact ⟨i', rfl⟩
    | inr j => exact j.elim0
  have hL : ∀ i : Fin a, ∃ i' : Fin a, τ⁻¹ (Sum.inl i) = Sum.inl i' := fun i ↦ by
    cases h : τ⁻¹ (Sum.inl i) with
    | inl i' => exact ⟨i', rfl⟩
    | inr j => exact j.elim0
  let sl : Perm (Fin a) :=
    { toFun := fun i ↦ (hR i).choose
      invFun := fun i ↦ (hL i).choose
      left_inv := fun i ↦ by
        have h1 : Sum.inl ((hR i).choose) = τ (Sum.inl i) := (hR i).choose_spec.symm
        have h2 : Sum.inl ((hL (hR i).choose).choose) = τ⁻¹ (Sum.inl (hR i).choose) :=
          (hL (hR i).choose).choose_spec.symm
        have h3 : (Sum.inl ((hL (hR i).choose).choose) : Fin a ⊕ Fin 0) = Sum.inl i := by
          rw [h2, h1]; simp
        exact Sum.inl.inj h3
      right_inv := fun i ↦ by
        have h1 : Sum.inl ((hL i).choose) = τ⁻¹ (Sum.inl i) := (hL i).choose_spec.symm
        have h2 : Sum.inl ((hR (hL i).choose).choose) = τ (Sum.inl (hL i).choose) :=
          (hR (hL i).choose).choose_spec.symm
        have h3 : (Sum.inl ((hR (hL i).choose).choose) : Fin a ⊕ Fin 0) = Sum.inl i := by
          rw [h2, h1]; simp
        exact Sum.inl.inj h3 }
  refine ⟨(sl, 1), ?_⟩
  ext x
  rcases x with i | j
  · exact (hR i).choose_spec.symm
  · exact j.elim0

/-- Evaluating `unshuffleAlternating` when the left block has arity `0`. -/
public theorem unshuffleAlternating_fin_zero_left {b : ℕ}
    (Φ : M [⋀^Fin 0]→ₗ[R] (M [⋀^Fin b]→ₗ[R] N)) (v : Fin (0 + b) → M) :
    ((unshuffleAlternating Φ).domDomCongr finSumFinEquiv) v =
      Φ ![] (v ∘ finCongr (Nat.zero_add b).symm) := by
  have hsub : Subsingleton (Perm.ModSumCongr (Fin 0) (Fin b)) :=
    subsingleton_modSumCongr_fin_zero_left b
  have huniv : (Finset.univ : Finset (Perm.ModSumCongr (Fin 0) (Fin b))) =
      {Quotient.mk'' 1} := by
    ext q
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact hsub.elim q _
  simp only [domDomCongr_apply, unshuffleAlternating_apply]
  change ∑ σ ∈ Finset.univ, unshuffleSummand Φ σ (v ∘ ⇑finSumFinEquiv) = _
  rw [huniv, Finset.sum_singleton, unshuffleSummand_mk, Perm.sign_one, one_smul]
  have h0 : (v ∘ ⇑finSumFinEquiv) ∘ ⇑(1 : Perm (Fin 0 ⊕ Fin b)) ∘ Sum.inl = ![] := by
    ext i; exact i.elim0
  have hb : (v ∘ ⇑finSumFinEquiv) ∘ ⇑(1 : Perm (Fin 0 ⊕ Fin b)) ∘ Sum.inr =
      v ∘ finCongr (Nat.zero_add b).symm := by
    ext j; simp [finSumFinEquiv_apply_right]
  rw [h0, hb]

/-- Evaluating `unshuffleAlternating` when the right block has arity `0`. -/
public theorem unshuffleAlternating_fin_zero_right {a : ℕ}
    (Φ : M [⋀^Fin a]→ₗ[R] (M [⋀^Fin 0]→ₗ[R] N)) (v : Fin (a + 0) → M) :
    ((unshuffleAlternating Φ).domDomCongr finSumFinEquiv) v = Φ v ![] := by
  have hsub : Subsingleton (Perm.ModSumCongr (Fin a) (Fin 0)) :=
    subsingleton_modSumCongr_fin_zero_right a
  have huniv : (Finset.univ : Finset (Perm.ModSumCongr (Fin a) (Fin 0))) =
      {Quotient.mk'' 1} := by
    ext q
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact hsub.elim q _
  simp only [domDomCongr_apply, unshuffleAlternating_apply]
  change ∑ σ ∈ Finset.univ, unshuffleSummand Φ σ (v ∘ ⇑finSumFinEquiv) = _
  rw [huniv, Finset.sum_singleton, unshuffleSummand_mk, Perm.sign_one, one_smul]
  have ha : (v ∘ ⇑finSumFinEquiv) ∘ ⇑(1 : Perm (Fin a ⊕ Fin 0)) ∘ Sum.inl = v := by
    ext i; exact congrArg v (Fin.ext (by
      dsimp; rw [finSumFinEquiv_apply_left, Fin.val_castAdd]))
  have h0 : (v ∘ ⇑finSumFinEquiv) ∘ ⇑(1 : Perm (Fin a ⊕ Fin 0)) ∘ Sum.inr = ![] := by
    ext j; exact j.elim0
  rw [ha, h0]

private lemma viaFintypeEmbedding_inj {α β : Type*} [Fintype α] [DecidableEq β]
    (emb : α ↪ β) : Function.Injective (fun p : Perm α ↦ Perm.viaFintypeEmbedding p emb) := by
  intro p₁ p₂ hp
  ext x
  apply emb.injective
  have h := congrArg (fun q : Perm β ↦ q (emb x)) hp
  simpa [Perm.viaFintypeEmbedding_apply_image] using h

private def pascalEmbL (a b : ℕ) : Fin a ⊕ Fin (b + 1) ↪ Fin (a + 1) ⊕ Fin (b + 1) where
  toFun := Sum.map Fin.succ id
  inj' := Sum.map_injective.mpr ⟨Fin.succ_injective a, Function.injective_id⟩

private def pascalLiftL (a b : ℕ) (τ : Perm (Fin a ⊕ Fin (b + 1))) :
    Perm (Fin (a + 1) ⊕ Fin (b + 1)) :=
  Perm.viaFintypeEmbedding τ (pascalEmbL a b)

private def pascalCycle (a b : ℕ) : Perm (Fin ((a + 1) + (b + 1))) :=
  Fin.cycleRange ⟨a + 1, by omega⟩

private def pascalLiftR (a b : ℕ) (τ : Perm (Fin (a + 1) ⊕ Fin b)) :
    Perm (Fin (a + 1) ⊕ Fin (b + 1)) :=
  finSumFinEquiv.symm.permCongr
    ((Perm.viaFintypeEmbedding (finSumFinEquiv.permCongr τ) (Fin.succEmb _)) * pascalCycle a b)

private lemma pascalLiftL_inl_zero (a b : ℕ) (τ : Perm (Fin a ⊕ Fin (b + 1))) :
    pascalLiftL a b τ (Sum.inl 0) = Sum.inl 0 := by
  apply Perm.viaFintypeEmbedding_apply_notMem_range
  rintro ⟨x, hx⟩
  rcases x with i | j <;> simp [pascalEmbL] at hx

private lemma pascalLiftR_inr_zero (a b : ℕ) (τ : Perm (Fin (a + 1) ⊕ Fin b)) :
    pascalLiftR a b τ (Sum.inr 0) = Sum.inl 0 := by
  dsimp only [pascalLiftR, Equiv.permCongr_apply, Equiv.symm_symm, Perm.mul_apply]
  have hc : pascalCycle a b (finSumFinEquiv (Sum.inr 0)) = 0 := by
    have hidx : finSumFinEquiv (m := a + 1) (n := b + 1) (Sum.inr 0) = ⟨a + 1, by omega⟩ := by
      ext; simp [finSumFinEquiv_apply_right, Fin.val_natAdd]
    rw [hidx, pascalCycle, Fin.cycleRange_self]
  rw [hc, Perm.viaFintypeEmbedding_apply_notMem_range _ _ (by
      rintro ⟨i, hi⟩; exact Fin.succ_ne_zero i hi)]
  rw [Equiv.symm_apply_eq]
  ext; simp [finSumFinEquiv_apply_left]

private lemma pascalLiftL_mul_sumCongr (a b : ℕ) (τ : Perm (Fin a ⊕ Fin (b + 1)))
    (sl : Perm (Fin a)) (sr : Perm (Fin (b + 1))) :
    pascalLiftL a b (τ * Perm.sumCongr sl sr) =
      pascalLiftL a b τ * Perm.sumCongr (Perm.viaFintypeEmbedding sl (Fin.succEmb a)) sr := by
  ext x
  rw [Perm.mul_apply]
  rcases x with i | j
  · cases i using Fin.cases with
    | zero =>
      rw [pascalLiftL_inl_zero]
      have h0 : Perm.sumCongr (Perm.viaFintypeEmbedding sl (Fin.succEmb a)) sr (Sum.inl 0) =
          Sum.inl 0 := by
        simp only [Perm.sumCongr_apply, Sum.map_inl]
        congr 1
        apply Perm.viaFintypeEmbedding_apply_notMem_range
        rintro ⟨k, hk⟩; exact Fin.succ_ne_zero k hk
      rw [h0, pascalLiftL_inl_zero]
    | succ i' =>
      have hi : Sum.inl i'.succ = pascalEmbL a b (Sum.inl i') := rfl
      have hsr : Perm.sumCongr (Perm.viaFintypeEmbedding sl (Fin.succEmb a)) sr (Sum.inl i'.succ) =
          pascalEmbL a b (Perm.sumCongr sl sr (Sum.inl i')) := by
        simp only [Perm.sumCongr_apply, Sum.map_inl, pascalEmbL, Function.Embedding.coeFn_mk]
        rw [show i'.succ = Fin.succEmb a i' from rfl, Perm.viaFintypeEmbedding_apply_image]
        rfl
      rw [hsr]
      dsimp only [pascalLiftL]
      rw [hi, Perm.viaFintypeEmbedding_apply_image, Perm.viaFintypeEmbedding_apply_image,
        Perm.mul_apply]
  · have hj : Sum.inr j = pascalEmbL a b (Sum.inr j) := rfl
    have hsr : Perm.sumCongr (Perm.viaFintypeEmbedding sl (Fin.succEmb a)) sr (Sum.inr j) =
        pascalEmbL a b (Perm.sumCongr sl sr (Sum.inr j)) := rfl
    rw [hsr]
    dsimp only [pascalLiftL]
    rw [hj, Perm.viaFintypeEmbedding_apply_image, Perm.viaFintypeEmbedding_apply_image,
      Perm.mul_apply]

private lemma pascalCycle_lt (a b : ℕ) {i : Fin ((a + 1) + (b + 1))} (hi : (i : ℕ) < a + 1) :
    pascalCycle a b i = ⟨(i : ℕ) + 1, by omega⟩ := by
  have hlt : i < ⟨a + 1, by omega⟩ := Fin.mk_lt_mk.mpr hi
  rw [pascalCycle, Fin.cycleRange_of_lt hlt]
  ext
  rw [Fin.val_add_one_of_lt (lt_of_lt_of_le hlt (Fin.le_last _))]

private lemma pascalCycle_gt (a b : ℕ) {i : Fin ((a + 1) + (b + 1))} (hi : a + 1 < (i : ℕ)) :
    pascalCycle a b i = i := by
  have hgt : (⟨a + 1, by omega⟩ : Fin ((a + 1) + (b + 1))) < i := Fin.mk_lt_mk.mpr hi
  exact Fin.cycleRange_of_gt hgt

private lemma pascalLiftR_mul_sumCongr (a b : ℕ) (τ : Perm (Fin (a + 1) ⊕ Fin b))
    (sl : Perm (Fin (a + 1))) (sr : Perm (Fin b)) :
    pascalLiftR a b (τ * Perm.sumCongr sl sr) =
      pascalLiftR a b τ * Perm.sumCongr sl (Perm.viaFintypeEmbedding sr (Fin.succEmb b)) := by
  ext x
  rw [Perm.mul_apply]
  dsimp only [pascalLiftR, Equiv.permCongr_apply, Equiv.symm_symm, Perm.mul_apply]
  congr 1
  rcases x with i | j
  · simp only [Perm.sumCongr_apply, Sum.map_inl]
    have h1 : finSumFinEquiv (m := a + 1) (n := b + 1) (Sum.inl (sl i)) =
        ⟨(sl i : ℕ), by omega⟩ := by
      ext; simp [finSumFinEquiv_apply_left]
    have h2 : finSumFinEquiv (m := a + 1) (n := b + 1) (Sum.inl i) =
        ⟨(i : ℕ), by omega⟩ := by
      ext; simp [finSumFinEquiv_apply_left]
    rw [h1, h2, pascalCycle_lt a b (by simpa using i.isLt),
      pascalCycle_lt a b (by simpa using (sl i).isLt)]
    have hsl : (⟨(sl i : ℕ) + 1, by omega⟩ : Fin ((a + 1) + (b + 1))) =
        Fin.succEmb ((a + 1) + b) ⟨(sl i : ℕ), by omega⟩ := by ext; simp
    have hi : (⟨(i : ℕ) + 1, by omega⟩ : Fin ((a + 1) + (b + 1))) =
        Fin.succEmb ((a + 1) + b) ⟨(i : ℕ), by omega⟩ := by ext; simp
    rw [hsl, hi, Perm.viaFintypeEmbedding_apply_image, Perm.viaFintypeEmbedding_apply_image]
    congr 1
    rw [Equiv.permCongr_apply, Equiv.permCongr_apply, Perm.mul_apply]
    congr 1
    rw [show (⟨(sl i : ℕ), by omega⟩ : Fin ((a + 1) + b)) =
        finSumFinEquiv (m := a + 1) (n := b) (Sum.inl (sl i)) from by
      ext; simp [finSumFinEquiv_apply_left],
      show (⟨(i : ℕ), by omega⟩ : Fin ((a + 1) + b)) =
        finSumFinEquiv (m := a + 1) (n := b) (Sum.inl i) from by
      ext; simp [finSumFinEquiv_apply_left]]
    simp
  · simp only [Perm.sumCongr_apply, Sum.map_inr]
    cases j using Fin.cases with
    | zero =>
      have hsr : Perm.viaFintypeEmbedding sr (Fin.succEmb b) 0 = 0 := by
        apply Perm.viaFintypeEmbedding_apply_notMem_range
        rintro ⟨k, hk⟩; exact Fin.succ_ne_zero k hk
      rw [hsr]
      have hidx : finSumFinEquiv (m := a + 1) (n := b + 1) (Sum.inr 0) = ⟨a + 1, by omega⟩ := by
        ext; simp [finSumFinEquiv_apply_right, Fin.val_natAdd]
      rw [hidx, pascalCycle, Fin.cycleRange_self,
        Perm.viaFintypeEmbedding_apply_notMem_range _ _ (by
          rintro ⟨k, hk⟩; exact Fin.succ_ne_zero k hk),
        Perm.viaFintypeEmbedding_apply_notMem_range _ _ (by
          rintro ⟨k, hk⟩; exact Fin.succ_ne_zero k hk)]
    | succ j' =>
      have hsr : Perm.viaFintypeEmbedding sr (Fin.succEmb b) j'.succ = (sr j').succ :=
        Perm.viaFintypeEmbedding_apply_image sr (Fin.succEmb b) j'
      rw [hsr]
      have h1 : finSumFinEquiv (m := a + 1) (n := b + 1) (Sum.inr (sr j').succ) =
          ⟨a + 1 + ((sr j' : ℕ) + 1), by omega⟩ := by
        ext; simp [finSumFinEquiv_apply_right, Fin.val_natAdd]
      have h2 : finSumFinEquiv (m := a + 1) (n := b + 1) (Sum.inr j'.succ) =
          ⟨a + 1 + ((j' : ℕ) + 1), by omega⟩ := by
        ext; simp [finSumFinEquiv_apply_right, Fin.val_natAdd]
      rw [h1, h2, pascalCycle_gt a b (by simp), pascalCycle_gt a b (by simp)]
      have h1' : (⟨a + 1 + ((sr j' : ℕ) + 1), by omega⟩ : Fin ((a + 1) + (b + 1))) =
          Fin.succEmb ((a + 1) + b) ⟨a + 1 + (sr j' : ℕ), by omega⟩ := by ext; simp; omega
      have h2' : (⟨a + 1 + ((j' : ℕ) + 1), by omega⟩ : Fin ((a + 1) + (b + 1))) =
          Fin.succEmb ((a + 1) + b) ⟨a + 1 + (j' : ℕ), by omega⟩ := by ext; simp; omega
      rw [h1', h2', Perm.viaFintypeEmbedding_apply_image, Perm.viaFintypeEmbedding_apply_image]
      congr 1
      rw [Equiv.permCongr_apply, Equiv.permCongr_apply, Perm.mul_apply]
      congr 1
      have ha : (⟨a + 1 + (sr j' : ℕ), by omega⟩ : Fin ((a + 1) + b)) =
          finSumFinEquiv (m := a + 1) (n := b) (Sum.inr (sr j')) := by
        ext; simp [finSumFinEquiv_apply_right]
      have hb : (⟨a + 1 + (j' : ℕ), by omega⟩ : Fin ((a + 1) + b)) =
          finSumFinEquiv (m := a + 1) (n := b) (Sum.inr j') := by
        ext; simp [finSumFinEquiv_apply_right]
      rw [ha, hb]
      simp

private def pascalRestrictFin {n : ℕ} (p : Perm (Fin (n + 1))) (hp : p 0 = 0) : Perm (Fin n) :=
  let hnz : ∀ i : Fin n, p i.succ ≠ 0 := fun i hi ↦
    Fin.succ_ne_zero i (p.injective (hi.trans hp.symm))
  let hnz' : ∀ i : Fin n, p⁻¹ i.succ ≠ 0 := fun i hi ↦
    Fin.succ_ne_zero i (by simpa [hp] using congrArg p hi)
  { toFun := fun i ↦ Fin.pred (p i.succ) (hnz i)
    invFun := fun i ↦ Fin.pred (p⁻¹ i.succ) (hnz' i)
    left_inv := fun i ↦ by ext; simp
    right_inv := fun i ↦ by ext; simp }

private lemma pascalRestrictFin_viaFintypeEmbedding {n : ℕ} (p : Perm (Fin (n + 1)))
    (hp : p 0 = 0) :
    Perm.viaFintypeEmbedding (pascalRestrictFin p hp) (Fin.succEmb n) = p := by
  ext i
  cases i using Fin.cases with
  | zero =>
    rw [Perm.viaFintypeEmbedding_apply_notMem_range _ _ (by
      rintro ⟨k, hk⟩; exact Fin.succ_ne_zero k hk), hp]
  | succ i' =>
    rw [show i'.succ = Fin.succEmb n i' from rfl, Perm.viaFintypeEmbedding_apply_image]
    simp [pascalRestrictFin]

private def pascalUnEmbL (a b : ℕ) :
    ∀ z : Fin (a + 1) ⊕ Fin (b + 1), z ≠ Sum.inl 0 → Fin a ⊕ Fin (b + 1)
  | Sum.inl i, hz => Sum.inl (Fin.pred i fun hi ↦ hz (by rw [hi]))
  | Sum.inr j, _ => Sum.inr j

private lemma pascalEmbL_unEmbL (a b : ℕ) (z : Fin (a + 1) ⊕ Fin (b + 1)) (hz : z ≠ Sum.inl 0) :
    pascalEmbL a b (pascalUnEmbL a b z hz) = z := by
  rcases z with i | j
  · simp [pascalUnEmbL, pascalEmbL]
  · rfl

private def pascalRestrictL {a b : ℕ} (σ : Perm (Fin (a + 1) ⊕ Fin (b + 1)))
    (h0 : σ (Sum.inl 0) = Sum.inl 0) : Perm (Fin a ⊕ Fin (b + 1)) :=
  have hmem : ∀ x : Fin a ⊕ Fin (b + 1), σ (pascalEmbL a b x) ≠ Sum.inl 0 := fun x hx ↦ by
    have hinj := σ.injective (hx.trans h0.symm)
    rcases x with i | j <;> simp [pascalEmbL] at hinj
  have hmem' : ∀ x : Fin a ⊕ Fin (b + 1), σ⁻¹ (pascalEmbL a b x) ≠ Sum.inl 0 := fun x hx ↦ by
    have hinj := congrArg σ hx
    simp only [Perm.inv_def, Equiv.apply_symm_apply, h0] at hinj
    rcases x with i | j <;> simp [pascalEmbL] at hinj
  { toFun := fun x ↦ pascalUnEmbL a b (σ (pascalEmbL a b x)) (hmem x)
    invFun := fun x ↦ pascalUnEmbL a b (σ⁻¹ (pascalEmbL a b x)) (hmem' x)
    left_inv := fun x ↦ (pascalEmbL a b).injective (by
      rw [pascalEmbL_unEmbL, pascalEmbL_unEmbL]; simp)
    right_inv := fun x ↦ (pascalEmbL a b).injective (by
      rw [pascalEmbL_unEmbL, pascalEmbL_unEmbL]; simp) }

private lemma pascalLiftL_restrictL {a b : ℕ} (σ : Perm (Fin (a + 1) ⊕ Fin (b + 1)))
    (h0 : σ (Sum.inl 0) = Sum.inl 0) :
    pascalLiftL a b (pascalRestrictL σ h0) = σ := by
  ext z
  rcases z with i | j
  · cases i using Fin.cases with
    | zero => rw [pascalLiftL_inl_zero, h0]
    | succ i' =>
      have hi : Sum.inl i'.succ = pascalEmbL a b (Sum.inl i') := rfl
      rw [hi]
      dsimp only [pascalLiftL]
      rw [Perm.viaFintypeEmbedding_apply_image]
      exact pascalEmbL_unEmbL a b _ _
  · have hj : Sum.inr j = pascalEmbL a b (Sum.inr j) := rfl
    rw [hj]
    dsimp only [pascalLiftL]
    rw [Perm.viaFintypeEmbedding_apply_image]
    exact pascalEmbL_unEmbL a b _ _

private def pascalToFun (a b : ℕ) :
    Perm.ModSumCongr (Fin a) (Fin (b + 1)) ⊕ Perm.ModSumCongr (Fin (a + 1)) (Fin b) →
      Perm.ModSumCongr (Fin (a + 1)) (Fin (b + 1)) :=
  Sum.elim
    (Quotient.map' (pascalLiftL a b) fun τ₁ τ₂ H ↦ by
      rw [QuotientGroup.leftRel_apply] at H ⊢
      obtain ⟨⟨sl, sr⟩, h⟩ := H
      have hτ : τ₂ = τ₁ * Perm.sumCongr sl sr := inv_mul_eq_iff_eq_mul.mp h.symm
      refine ⟨(Perm.viaFintypeEmbedding sl (Fin.succEmb a), sr), ?_⟩
      rw [hτ, pascalLiftL_mul_sumCongr, Perm.sumCongrHom_apply, inv_mul_cancel_left])
    (Quotient.map' (pascalLiftR a b) fun τ₁ τ₂ H ↦ by
      rw [QuotientGroup.leftRel_apply] at H ⊢
      obtain ⟨⟨sl, sr⟩, h⟩ := H
      have hτ : τ₂ = τ₁ * Perm.sumCongr sl sr := inv_mul_eq_iff_eq_mul.mp h.symm
      refine ⟨(sl, Perm.viaFintypeEmbedding sr (Fin.succEmb b)), ?_⟩
      rw [hτ, pascalLiftR_mul_sumCongr, Perm.sumCongrHom_apply, inv_mul_cancel_left])

private lemma pascalToFun_inj (a b : ℕ) : Function.Injective (pascalToFun a b) := by
  intro x₁ x₂ hx
  rcases x₁ with q₁ | q₁ <;> rcases x₂ with q₂ | q₂
  · induction q₁ using Quotient.inductionOn' with | _ τ₁
    induction q₂ using Quotient.inductionOn' with | _ τ₂
    congr 1
    obtain ⟨⟨sl, sr⟩, h⟩ := QuotientGroup.leftRel_apply.mp (Quotient.exact' hx)
    have h2 : pascalLiftL a b τ₂ = pascalLiftL a b τ₁ * Perm.sumCongr sl sr :=
      inv_mul_eq_iff_eq_mul.mp h.symm
    have h0' : sl 0 = 0 := by
      have hApp := congrArg (fun p : Perm (Fin (a + 1) ⊕ Fin (b + 1)) ↦ p (Sum.inl 0)) h2
      rw [pascalLiftL_inl_zero, Perm.mul_apply, Perm.sumCongr_apply, Sum.map_inl] at hApp
      have hEq := (pascalLiftL a b τ₁).injective
        ((pascalLiftL_inl_zero a b τ₁).trans hApp)
      exact Sum.inl.inj hEq.symm
    apply Quotient.sound'
    rw [QuotientGroup.leftRel_apply]
    refine ⟨(pascalRestrictFin sl h0', sr), ?_⟩
    have h2' : pascalLiftL a b τ₂ =
        pascalLiftL a b (τ₁ * Perm.sumCongr (pascalRestrictFin sl h0') sr) := by
      rw [pascalLiftL_mul_sumCongr, pascalRestrictFin_viaFintypeEmbedding]
      exact h2
    have h3 : τ₂ = τ₁ * Perm.sumCongr (pascalRestrictFin sl h0') sr :=
      viaFintypeEmbedding_inj (pascalEmbL a b) h2'
    rw [Perm.sumCongrHom_apply]
    rw [← inv_mul_eq_iff_eq_mul] at h3
    exact h3.symm
  · exfalso
    induction q₁ using Quotient.inductionOn' with | _ τ₁
    induction q₂ using Quotient.inductionOn' with | _ τ₂
    obtain ⟨⟨sl, sr⟩, h⟩ := QuotientGroup.leftRel_apply.mp (Quotient.exact' hx)
    have h2 : pascalLiftR a b τ₂ = pascalLiftL a b τ₁ * Perm.sumCongr sl sr :=
      inv_mul_eq_iff_eq_mul.mp h.symm
    have hApp := congrArg (fun p : Perm (Fin (a + 1) ⊕ Fin (b + 1)) ↦ p (Sum.inr 0)) h2
    rw [pascalLiftR_inr_zero, Perm.mul_apply, Perm.sumCongr_apply, Sum.map_inr] at hApp
    have hEq := (pascalLiftL a b τ₁).injective
      ((pascalLiftL_inl_zero a b τ₁).trans hApp)
    cases hEq
  · exfalso
    induction q₁ using Quotient.inductionOn' with | _ τ₁
    induction q₂ using Quotient.inductionOn' with | _ τ₂
    obtain ⟨⟨sl, sr⟩, h⟩ := QuotientGroup.leftRel_apply.mp (Quotient.exact' hx)
    have h2 : pascalLiftL a b τ₂ = pascalLiftR a b τ₁ * Perm.sumCongr sl sr :=
      inv_mul_eq_iff_eq_mul.mp h.symm
    have hApp := congrArg (fun p : Perm (Fin (a + 1) ⊕ Fin (b + 1)) ↦ p (Sum.inl 0)) h2
    rw [pascalLiftL_inl_zero, Perm.mul_apply, Perm.sumCongr_apply, Sum.map_inl] at hApp
    have hEq := (pascalLiftR a b τ₁).injective
      ((pascalLiftR_inr_zero a b τ₁).trans hApp)
    cases hEq
  · induction q₁ using Quotient.inductionOn' with | _ τ₁
    induction q₂ using Quotient.inductionOn' with | _ τ₂
    congr 1
    obtain ⟨⟨sl, sr⟩, h⟩ := QuotientGroup.leftRel_apply.mp (Quotient.exact' hx)
    have h2 : pascalLiftR a b τ₂ = pascalLiftR a b τ₁ * Perm.sumCongr sl sr :=
      inv_mul_eq_iff_eq_mul.mp h.symm
    have h0' : sr 0 = 0 := by
      have hApp := congrArg (fun p : Perm (Fin (a + 1) ⊕ Fin (b + 1)) ↦ p (Sum.inr 0)) h2
      rw [pascalLiftR_inr_zero, Perm.mul_apply, Perm.sumCongr_apply, Sum.map_inr] at hApp
      have hEq := (pascalLiftR a b τ₁).injective
        ((pascalLiftR_inr_zero a b τ₁).trans hApp)
      exact Sum.inr.inj hEq.symm
    apply Quotient.sound'
    rw [QuotientGroup.leftRel_apply]
    refine ⟨(sl, pascalRestrictFin sr h0'), ?_⟩
    have h2' : pascalLiftR a b τ₂ =
        pascalLiftR a b (τ₁ * Perm.sumCongr sl (pascalRestrictFin sr h0')) := by
      rw [pascalLiftR_mul_sumCongr, pascalRestrictFin_viaFintypeEmbedding]
      exact h2
    have hinj : Function.Injective (pascalLiftR a b) := fun u₁ u₂ hu ↦ by
      have hu' := finSumFinEquiv.symm.permCongr.injective hu
      have hc := mul_right_cancel hu'
      exact finSumFinEquiv.permCongr.injective
        (viaFintypeEmbedding_inj (Fin.succEmb ((a + 1) + b)) hc)
    have h3 : τ₂ = τ₁ * Perm.sumCongr sl (pascalRestrictFin sr h0') := hinj h2'
    rw [Perm.sumCongrHom_apply]
    rw [← inv_mul_eq_iff_eq_mul] at h3
    exact h3.symm

private lemma pascalToFun_surj (a b : ℕ) : Function.Surjective (pascalToFun a b) := by
  intro q
  induction q using Quotient.inductionOn' with | _ σ
  rcases h0 : σ⁻¹ (Sum.inl 0) with i₀ | j₀
  · have hi : σ (Sum.inl i₀) = Sum.inl 0 := (Perm.inv_eq_iff_eq.mp h0).symm
    let σ' := σ * Perm.sumCongr (Equiv.swap 0 i₀) 1
    have hσ' : σ' (Sum.inl 0) = Sum.inl 0 := by simp [σ', hi]
    refine ⟨Sum.inl (Quotient.mk'' (pascalRestrictL σ' hσ')), ?_⟩
    apply Quotient.sound'
    rw [QuotientGroup.leftRel_apply]
    refine ⟨(Equiv.swap 0 i₀, 1), ?_⟩
    rw [pascalLiftL_restrictL σ' hσ']
    simp [σ', Perm.sumCongrHom_apply]
  · have hj : σ (Sum.inr j₀) = Sum.inl 0 := (Perm.inv_eq_iff_eq.mp h0).symm
    let σ' := σ * Perm.sumCongr 1 (Equiv.swap 0 j₀)
    have hσ' : σ' (Sum.inr 0) = Sum.inl 0 := by simp [σ', hj]
    let σFin : Perm (Fin ((a + 1) + (b + 1))) :=
      (finSumFinEquiv.permCongr σ') * (pascalCycle a b)⁻¹
    have h0Fin : σFin 0 = 0 := by
      dsimp only [σFin, Perm.mul_apply, Equiv.permCongr_apply]
      have hcyc : (pascalCycle a b)⁻¹ 0 = ⟨a + 1, by omega⟩ := by
        rw [Perm.inv_eq_iff_eq]
        exact (Fin.cycleRange_self _).symm
      rw [hcyc]
      have hidx : finSumFinEquiv.symm (⟨a + 1, by omega⟩ : Fin ((a + 1) + (b + 1))) =
          Sum.inr 0 := by
        rw [Equiv.symm_apply_eq]
        ext; simp [finSumFinEquiv_apply_right, Fin.val_natAdd]
      rw [hidx, hσ']
      ext; simp [finSumFinEquiv_apply_left]
    let τFin : Perm (Fin ((a + 1) + b)) := pascalRestrictFin σFin h0Fin
    let τ : Perm (Fin (a + 1) ⊕ Fin b) := finSumFinEquiv.symm.permCongr τFin
    refine ⟨Sum.inr (Quotient.mk'' τ), ?_⟩
    have hlift : pascalLiftR a b τ = σ' := by
      dsimp only [pascalLiftR, τ]
      have h1 : finSumFinEquiv.permCongr (finSumFinEquiv.symm.permCongr τFin) = τFin := by
        ext k; simp [Equiv.permCongr_apply]
      rw [h1, show τFin.viaFintypeEmbedding (Fin.succEmb ((a + 1) + b)) = σFin from
        pascalRestrictFin_viaFintypeEmbedding σFin h0Fin]
      ext z
      simp [σFin, Equiv.permCongr_apply]
    apply Quotient.sound'
    rw [QuotientGroup.leftRel_apply]
    refine ⟨(1, Equiv.swap 0 j₀), ?_⟩
    rw [hlift]
    simp [σ', Perm.sumCongrHom_apply]

private noncomputable def pascalEquiv (a b : ℕ) :
    Perm.ModSumCongr (Fin a) (Fin (b + 1)) ⊕ Perm.ModSumCongr (Fin (a + 1)) (Fin b) ≃
      Perm.ModSumCongr (Fin (a + 1)) (Fin (b + 1)) :=
  Equiv.ofBijective (pascalToFun a b) ⟨pascalToFun_inj a b, pascalToFun_surj a b⟩

/-- First-argument currying of `unshuffleAlternating` on `Fin (a + 1) ⊕ Fin (b + 1)`:
`(unshuffleAlternating Φ).curryLeft x` splits into currying `Φ` on the left plus
`(-1)^(a + 1)` times currying the codomain of `Φ` on the right. -/
public theorem curryLeft_unshuffleAlternating {a b : ℕ}
    (Φ : M [⋀^Fin (a + 1)]→ₗ[R] (M [⋀^Fin (b + 1)]→ₗ[R] N)) (x : M) :
    ((unshuffleAlternating Φ).domDomCongr finSumFinEquiv).curryLeft x =
      ((unshuffleAlternating (Φ.curryLeft x)).domDomCongr finSumFinEquiv).domDomCongr
          (finCongr (by omega : a + (b + 1) = (a + 1) + b)) +
        ((-1 : ℤˣ) ^ (a + 1)) •
          ((unshuffleAlternating (curryLeftCodomain Φ x)).domDomCongr finSumFinEquiv) := by
  ext v
  simp only [curryLeft_apply_apply, add_apply, smul_apply, domDomCongr_apply,
    unshuffleAlternating_apply]
  rw [← Fintype.sum_equiv (pascalEquiv a b) _ _ (fun _ ↦ rfl), Fintype.sum_sum_type,
    Finset.smul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun τ _ ↦ ?_
    induction τ using Quotient.inductionOn' with | _ τ
    have hq : pascalEquiv a b (Sum.inl (Quotient.mk'' τ)) =
        Quotient.mk'' (pascalLiftL a b τ) := rfl
    rw [hq, unshuffleSummand_mk, unshuffleSummand_mk]
    have hsgn : Perm.sign (pascalLiftL a b τ) = Perm.sign τ :=
      Perm.viaFintypeEmbedding_sign _ _
    rw [hsgn]
    have hL : (Matrix.vecCons x v ∘ ⇑finSumFinEquiv) ∘ ⇑(pascalLiftL a b τ) ∘ Sum.inl =
        Matrix.vecCons x
          ((v ∘ ⇑(finCongr (by omega : a + (b + 1) = (a + 1) + b)) ∘ ⇑finSumFinEquiv) ∘
            ⇑τ ∘ Sum.inl) := by
      ext i
      cases i using Fin.cases with
      | zero =>
        simp only [Function.comp_apply, pascalLiftL_inl_zero, finSumFinEquiv_apply_left]
        rfl
      | succ i' =>
        simp only [Function.comp_apply, Matrix.cons_val_succ]
        have hi : (pascalLiftL a b τ) (Sum.inl i'.succ) = pascalEmbL a b (τ (Sum.inl i')) :=
          Perm.viaFintypeEmbedding_apply_image _ _ (Sum.inl i')
        rw [hi]
        rcases τ (Sum.inl i') with k | l
        · rfl
        · simp only [pascalEmbL, Function.Embedding.coeFn_mk, Sum.map_inr, id_eq,
            finSumFinEquiv_apply_right]
          have hidx : (Fin.natAdd (a + 1) l : Fin ((a + 1) + (b + 1))) =
              Fin.succ (Fin.cast (Nat.succ_add a b).symm (Fin.natAdd a l)) := by
            ext; simp only [Fin.val_natAdd, Fin.val_succ, Fin.val_cast]; omega
          rw [hidx, Matrix.cons_val_succ]
          rfl
    have hR : (Matrix.vecCons x v ∘ ⇑finSumFinEquiv) ∘ ⇑(pascalLiftL a b τ) ∘ Sum.inr =
        (v ∘ ⇑(finCongr (by omega : a + (b + 1) = (a + 1) + b)) ∘ ⇑finSumFinEquiv) ∘
          ⇑τ ∘ Sum.inr := by
      ext j
      simp only [Function.comp_apply]
      have hj : (pascalLiftL a b τ) (Sum.inr j) = pascalEmbL a b (τ (Sum.inr j)) :=
        Perm.viaFintypeEmbedding_apply_image _ _ (Sum.inr j)
      rw [hj]
      rcases τ (Sum.inr j) with k | l
      · rfl
      · simp only [pascalEmbL, Function.Embedding.coeFn_mk, Sum.map_inr, id_eq,
          finSumFinEquiv_apply_right]
        have hidx : (Fin.natAdd (a + 1) l : Fin ((a + 1) + (b + 1))) =
            Fin.succ (Fin.cast (Nat.succ_add a b).symm (Fin.natAdd a l)) := by
          ext; simp only [Fin.val_natAdd, Fin.val_succ, Fin.val_cast]; omega
        rw [hidx, Matrix.cons_val_succ]
        rfl
    rw [hL, hR]
    rfl
  · refine Finset.sum_congr rfl fun τ _ ↦ ?_
    induction τ using Quotient.inductionOn' with | _ τ
    have hq : pascalEquiv a b (Sum.inr (Quotient.mk'' τ)) =
        Quotient.mk'' (pascalLiftR a b τ) := rfl
    rw [hq, unshuffleSummand_mk, unshuffleSummand_mk, smul_smul]
    have hsgn : Perm.sign (pascalLiftR a b τ) = (-1 : ℤˣ) ^ (a + 1) * Perm.sign τ := by
      dsimp only [pascalLiftR]
      rw [Perm.sign_permCongr, Perm.sign_mul, Perm.viaFintypeEmbedding_sign,
        Perm.sign_permCongr, pascalCycle, Fin.sign_cycleRange, mul_comm]
    rw [hsgn]
    have hL : (Matrix.vecCons x v ∘ ⇑finSumFinEquiv) ∘ ⇑(pascalLiftR a b τ) ∘ Sum.inl =
        (v ∘ ⇑finSumFinEquiv) ∘ ⇑τ ∘ Sum.inl := by
      ext i
      dsimp only [Function.comp_apply, pascalLiftR, Equiv.permCongr_apply, Equiv.symm_symm,
        Perm.mul_apply]
      rw [Equiv.apply_symm_apply]
      have hi : finSumFinEquiv (m := a + 1) (n := b + 1) (Sum.inl i) =
          ⟨(i : ℕ), by omega⟩ := by ext; simp [finSumFinEquiv_apply_left]
      rw [hi, pascalCycle_lt a b i.isLt]
      have hi' : (⟨(i : ℕ) + 1, by omega⟩ : Fin ((a + 1) + (b + 1))) =
          Fin.succEmb ((a + 1) + b) ⟨(i : ℕ), by omega⟩ := by ext; simp
      rw [hi', Perm.viaFintypeEmbedding_apply_image]
      simp only [Fin.succEmb, Function.Embedding.coeFn_mk, Matrix.cons_val_succ]
      congr 1
      rw [Equiv.permCongr_apply,
        show (⟨(i : ℕ), by omega⟩ : Fin ((a + 1) + b)) =
          finSumFinEquiv (m := a + 1) (n := b) (Sum.inl i) from by
          ext; simp [finSumFinEquiv_apply_left],
        Equiv.symm_apply_apply]
    have hR : (Matrix.vecCons x v ∘ ⇑finSumFinEquiv) ∘ ⇑(pascalLiftR a b τ) ∘ Sum.inr =
        Matrix.vecCons x ((v ∘ ⇑finSumFinEquiv) ∘ ⇑τ ∘ Sum.inr) := by
      ext j
      cases j using Fin.cases with
      | zero =>
        simp only [Function.comp_apply, Matrix.cons_val_zero]
        rw [pascalLiftR_inr_zero]
        rfl
      | succ j' =>
        dsimp only [Function.comp_apply, Matrix.cons_val_succ, pascalLiftR,
          Equiv.permCongr_apply, Equiv.symm_symm, Perm.mul_apply]
        rw [Equiv.apply_symm_apply]
        have hj : finSumFinEquiv (m := a + 1) (n := b + 1) (Sum.inr j'.succ) =
            ⟨a + 1 + ((j' : ℕ) + 1), by omega⟩ := by
          ext; simp [finSumFinEquiv_apply_right, Fin.val_natAdd]
        rw [hj, pascalCycle_gt a b (by simp)]
        have hj' : (⟨a + 1 + ((j' : ℕ) + 1), by omega⟩ : Fin ((a + 1) + (b + 1))) =
            Fin.succEmb ((a + 1) + b) ⟨a + 1 + (j' : ℕ), by omega⟩ := by ext; simp; omega
        rw [hj', Perm.viaFintypeEmbedding_apply_image]
        simp only [Fin.succEmb, Function.Embedding.coeFn_mk, Matrix.cons_val_succ]
        congr 1
        rw [Equiv.permCongr_apply,
          show (⟨a + 1 + (j' : ℕ), by omega⟩ : Fin ((a + 1) + b)) =
            finSumFinEquiv (m := a + 1) (n := b) (Sum.inr j') from by
            ext; simp [finSumFinEquiv_apply_right],
          Equiv.symm_apply_apply]
        rfl
    rw [hL, hR]
    rfl

end UnshuffleCurry

end AlternatingMap
