/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ModularForms.BeilinsonSiegelCupElement.RatFuncPlaces

import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Milnor's Exact Sequence and Splitting for $K_{n+1}^{\mathrm{M}}(F(X))$

Importing the finite and infinite place maps, tame support finiteness, and polynomial-degree
filtration `PaperLib.MilnorK.ratFuncDegreeFiltration`, this module constructs the degree-$d$
lifting sections on $L_d / L_{d-1}$, proves Milnor's exact sequence, establishes surjectivity of
the total finite tame residue homomorphism, and builds the canonical splitting isomorphism via
specialization at $\infty$ under standard Lean axioms.

## Main definitions

* `PaperLib.MilnorK.ratFuncMilnorSplitEquiv`: canonical additive splitting isomorphism
  $K_{n+1}^{\mathrm{M}}(F(X)) \simeq_+ K_{n+1}^{\mathrm{M}}(F) \times \bigoplus_{\pi}
  K_n^{\mathrm{M}}(\mathrm{AdjoinRoot}\; \pi)$.

## Main results

* `PaperLib.MilnorK.ker_ratFuncTameSum_eq_range_map`: Milnor's exact sequence identifying the
  kernel of `PaperLib.MilnorK.ratFuncTameSum` with the image of
  $K_{n+1}^{\mathrm{M}}(F) \to K_{n+1}^{\mathrm{M}}(F(X))$.
* `PaperLib.MilnorK.ratFuncTameSum_surjective`: surjectivity of the total finite tame residue
  homomorphism `PaperLib.MilnorK.ratFuncTameSum`.
* `PaperLib.MilnorK.ratFuncMilnorSplitEquiv_apply`,
  `PaperLib.MilnorK.ratFuncMilnorSplitEquiv_symm_zero`: evaluation and inverse-on-constants
  identities for `PaperLib.MilnorK.ratFuncMilnorSplitEquiv`.

## References

* [J. Milnor, *Algebraic $K$-theory and quadratic forms*][milnor1970] (1970), Invent. Math. 9,
  318--344.
* [H. Bass and J. Tate, *The Milnor ring of a global field*][bass-tate1973] (1973), Lecture Notes
  in Math. 342, Springer, 349--446.
-/

public section

open scoped DirectSum Polynomial

namespace PaperLib.MilnorK

open _root_.MilnorKTheory

section ExactSequence

section

variable {F : Type*} [Field F]

private theorem ratFuncPolyUnit_mul {p q : F[X]} (hp : p ≠ 0) (hq : q ≠ 0) :
    ratFuncPolyUnit (mul_ne_zero hp hq) = ratFuncPolyUnit hp * ratFuncPolyUnit hq := by
  ext; simp [map_mul]

private theorem ratFuncPolyUnit_one : ratFuncPolyUnit (one_ne_zero : (1 : F[X]) ≠ 0) = 1 := by
  ext; simp

private theorem mk_eq_zero_iff {A : Type*} [AddCommGroup A] (H : AddSubgroup A) (x : A) :
    (QuotientAddGroup.mk x : A ⧸ H) = 0 ↔ x ∈ H := by
  rw [← QuotientAddGroup.mk_zero, QuotientAddGroup.eq, add_zero, neg_mem_iff]

private theorem ratFuncPoly_sub_dvd_or_eq_zero {p : F[X]} (hp : p.Monic)
    {r₁ r₂ : F[X]} (hr₁ : r₁.natDegree < p.natDegree) (hr₂ : r₂.natDegree < p.natDegree)
    (heq : AdjoinRoot.mk p r₁ = AdjoinRoot.mk p r₂) : r₁ = r₂ := by
  have hdvd : p ∣ r₁ - r₂ := AdjoinRoot.mk_eq_mk.mp heq
  by_contra hne
  have hlt : (r₁ - r₂).natDegree < p.natDegree :=
    (Polynomial.natDegree_sub_le r₁ r₂).trans_lt (max_lt hr₁ hr₂)
  exact hp.not_dvd_of_natDegree_lt (sub_ne_zero.mpr hne) hlt hdvd

private noncomputable def liftPoly {p : F[X]} (hp : p.Monic) (a : (AdjoinRoot p)ˣ) : F[X] :=
  AdjoinRoot.modByMonicHom hp (a : AdjoinRoot p)

private theorem mk_liftPoly {p : F[X]} (hp : p.Monic) (a : (AdjoinRoot p)ˣ) :
    AdjoinRoot.mk p (liftPoly hp a) = (a : AdjoinRoot p) :=
  AdjoinRoot.mk_leftInverse hp (a : AdjoinRoot p)

private theorem liftPoly_ne_zero {p : F[X]} (hp : p.Monic) [Nontrivial (AdjoinRoot p)]
    (a : (AdjoinRoot p)ˣ) :
    liftPoly hp a ≠ 0 := by
  intro h0
  have h := mk_liftPoly hp a
  rw [h0, map_zero] at h
  exact a.ne_zero h.symm

private theorem liftPoly_natDegree_lt {p : F[X]} (hp : p.Monic) (hq : Irreducible p)
    (a : (AdjoinRoot p)ˣ) : (liftPoly hp a).natDegree < p.natDegree := by
  obtain ⟨r, hr⟩ := AdjoinRoot.mk_surjective (g := p) (a : AdjoinRoot p)
  rw [liftPoly, ← hr, AdjoinRoot.modByMonicHom_mk]
  exact Polynomial.natDegree_modByMonic_lt r hp hq.ne_one

private theorem liftPoly_eq_of_lt {p : F[X]} (hp : p.Monic)
    (a : (AdjoinRoot p)ˣ) {r : F[X]} (hr : r.natDegree < p.natDegree)
    (hmk : AdjoinRoot.mk p r = (a : AdjoinRoot p)) : liftPoly hp a = r := by
  obtain ⟨s, hs⟩ := AdjoinRoot.mk_surjective (g := p) (a : AdjoinRoot p)
  have hlt : (liftPoly hp a).natDegree < p.natDegree := by
    by_cases hp1 : p = 1
    · subst hp1; simp at hr
    · rw [liftPoly, ← hs, AdjoinRoot.modByMonicHom_mk]
      exact Polynomial.natDegree_modByMonic_lt s hp hp1
  exact ratFuncPoly_sub_dvd_or_eq_zero hp hlt hr ((mk_liftPoly hp a).trans hmk.symm)

private theorem liftPoly_one {p : F[X]} (hp : p.Monic) (hq : Irreducible p) :
    liftPoly hp (1 : (AdjoinRoot p)ˣ) = 1 :=
  liftPoly_eq_of_lt hp 1 (by simpa using hq.natDegree_pos) (map_one _)

private theorem liftPoly_add_eq_one {p : F[X]} (hp : p.Monic) (hq : Irreducible p)
    {u w : (AdjoinRoot p)ˣ} (huw : (u : AdjoinRoot p) + (w : AdjoinRoot p) = 1) :
    liftPoly hp u + liftPoly hp w = 1 := by
  refine ratFuncPoly_sub_dvd_or_eq_zero hp ?_ (by simpa using hq.natDegree_pos) ?_
  · exact (Polynomial.natDegree_add_le _ _).trans_lt
      (max_lt (liftPoly_natDegree_lt hp hq u) (liftPoly_natDegree_lt hp hq w))
  · rw [map_add, mk_liftPoly, mk_liftPoly, huw, map_one]

private theorem fin_zero_ne_one (k : ℕ) : (0 : Fin (k + 2)) ≠ 1 := by
  intro h
  have hv := congrArg Fin.val h
  change 0 = 1 % (k + 2) at hv
  rw [Nat.mod_eq_of_lt (by omega)] at hv
  exact absurd hv (by decide)

private theorem exists_perm_apply_zero_one {k : ℕ} {i j : Fin (k + 2)} (hij : i ≠ j) :
    ∃ σ : Equiv.Perm (Fin (k + 2)), σ 0 = i ∧ σ 1 = j := by
  have h0_ne_1 : (0 : Fin (k + 2)) ≠ 1 := fin_zero_ne_one k
  let σ₀ := Equiv.swap (0 : Fin (k + 2)) i
  have hj0 : σ₀.symm j ≠ 0 := fun h ↦ hij (by
    calc i = σ₀ 0 := (Equiv.swap_apply_left 0 i).symm
      _ = σ₀ (σ₀.symm j) := congrArg σ₀ h.symm
      _ = j := σ₀.apply_symm_apply j)
  let σ₁ := Equiv.swap (1 : Fin (k + 2)) (σ₀.symm j)
  refine ⟨σ₀ * σ₁, ?_, ?_⟩
  · change σ₀ (σ₁ 0) = i
    rw [Equiv.swap_apply_of_ne_of_ne h0_ne_1 hj0.symm, Equiv.swap_apply_left]
  · change σ₀ (σ₁ 1) = j
    rw [Equiv.swap_apply_left, Equiv.apply_symm_apply]

private theorem symbol_mem_of_symbol₂_diff {R : Type*} [Field R] {n : ℕ}
    (H : AddSubgroup (MilnorKGroup R (n + 2)))
    (S : Set Rˣ)
    (hH : ∀ v : Fin (n + 2) → Rˣ, (∀ k, v k ∈ S) → symbol v ∈ H)
    {i j : Fin (n + 2)} (hij : i ≠ j)
    (base : Fin (n + 2) → Rˣ) (hbase : ∀ k, k ≠ i → k ≠ j → base k ∈ S)
    {a₁ a₂ b₁ b₂ : Rˣ}
    (h₂ : symbol₂ a₁ b₁ - symbol₂ a₂ b₂ ∈
      AddSubgroup.closure (Set.range fun p : {x : Rˣ // x ∈ S} × {y : Rˣ // y ∈ S} ↦
        symbol₂ p.1.1 p.2.1)) :
    symbol (Function.update (Function.update base j b₁) i a₁) -
      symbol (Function.update (Function.update base j b₂) i a₂) ∈ H := by
  obtain ⟨σ, hσ0, hσ1⟩ := exists_perm_apply_zero_one hij
  obtain ⟨s, hs⟩ := exists_sign_perm (R := R) σ
  let tail : Fin n → Rˣ := fun k ↦ base (σ k.succ.succ)
  have htail : ∀ k : Fin n, tail k ∈ S := fun k ↦ by
    refine hbase _ (fun hki ↦ ?_) (fun hkj ↦ ?_)
    · have : k.succ.succ = 0 := σ.injective (hki.trans hσ0.symm)
      exact Fin.succ_ne_zero _ this
    · have : k.succ.succ = 1 := σ.injective (hkj.trans hσ1.symm)
      have hv := congrArg Fin.val this
      simp at hv
  have hcomp (a b : Rˣ) :
      Function.update (Function.update base j b) i a ∘ σ = Fin.cons a (Fin.cons b tail) := by
    ext k
    rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨k', rfl⟩
    · simp [hσ0]
    · rcases Fin.eq_zero_or_eq_succ k' with rfl | ⟨k'', rfl⟩
      · simp [show (0 : Fin (n + 1)).succ = 1 from rfl, hσ1, Function.update_of_ne hij.symm]
      · simp only [Function.comp_apply, Fin.cons_succ]
        have hne0 : σ k''.succ.succ ≠ i :=
          fun h ↦ Fin.succ_ne_zero _ (σ.injective (h.trans hσ0.symm))
        have hne1 : σ k''.succ.succ ≠ j := fun h ↦ by
          have := congrArg Fin.val (σ.injective (h.trans hσ1.symm))
          simp at this
        rw [Function.update_of_ne hne0, Function.update_of_ne hne1]
  have hdiff : symbol (Function.update (Function.update base j b₁) i a₁) -
      symbol (Function.update (Function.update base j b₂) i a₂) =
      (s : ℤ) • (symbol (Fin.cons a₁ (Fin.cons b₁ tail)) -
        symbol (Fin.cons a₂ (Fin.cons b₂ tail))) := by
    have hs₁ := hs (Function.update (Function.update base j b₁) i a₁)
    have hs₂ := hs (Function.update (Function.update base j b₂) i a₂)
    rw [hcomp] at hs₁ hs₂
    have h₁ : symbol (Function.update (Function.update base j b₁) i a₁) =
        (s : ℤ) • symbol (Fin.cons a₁ (Fin.cons b₁ tail)) := by
      rw [hs₁, smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]
    have h₂' : symbol (Function.update (Function.update base j b₂) i a₂) =
        (s : ℤ) • symbol (Fin.cons a₂ (Fin.cons b₂ tail)) := by
      rw [hs₂, smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]
    rw [h₁, h₂', smul_sub]
  rw [hdiff]
  refine H.zsmul_mem ?_ s
  let mulTail : MilnorKGroup R 2 →+ MilnorKGroup R (n + 2) :=
    { toFun := fun z ↦ ⟨z.1 * (symbol tail : MilnorKAlgebra R),
        Nat.add_comm 2 n ▸ SetLike.GradedMul.mul_mem z.2 (symbol tail).2⟩
      map_zero' := by ext; simp
      map_add' := fun _ _ ↦ by ext; simp [add_mul] }
  have hmulTail_sym (x y : Rˣ) :
      mulTail (symbol₂ x y) = symbol (Fin.cons x (Fin.cons y tail)) := by
    ext
    change (symbol₂ x y : MilnorKAlgebra R) * (symbol tail : MilnorKAlgebra R) = _
    rw [coe_symbol₂, coe_symbol_cons, coe_symbol_cons, mul_assoc]
  rw [← hmulTail_sym a₁ b₁, ← hmulTail_sym a₂ b₂, ← map_sub]
  have hclosure : ∀ z ∈ AddSubgroup.closure
      (Set.range fun p : {x : Rˣ // x ∈ S} × {y : Rˣ // y ∈ S} ↦ symbol₂ p.1.1 p.2.1),
      mulTail z ∈ H := by
    intro z hz
    induction hz using AddSubgroup.closure_induction with
    | mem _ hp =>
      obtain ⟨⟨⟨x, hx⟩, ⟨y, hy⟩⟩, rfl⟩ := hp
      rw [hmulTail_sym]
      refine hH _ fun k ↦ ?_
      rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨k', rfl⟩
      · exact hx
      · rcases Fin.eq_zero_or_eq_succ k' with rfl | ⟨k'', rfl⟩
        · exact hy
        · exact htail k''
    | zero => rw [map_zero]; exact H.zero_mem
    | add _ _ _ _ ih₁ ih₂ => rw [map_add]; exact H.add_mem ih₁ ih₂
    | neg _ _ ih => rw [map_neg]; exact H.neg_mem ih
  exact hclosure _ h₂

private theorem ratFunc_poly_mul_mod_relation {p r₁ r₂ r₃ : F[X]} (hp : p.Monic)
    (hq : Irreducible p) (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0) (hr₃ : r₃ ≠ 0)
    (hr₁deg : r₁.natDegree < p.natDegree) (hr₂deg : r₂.natDegree < p.natDegree)
    (hr₃deg : r₃.natDegree < p.natDegree) (hmod : r₃ = (r₁ * r₂) %ₘ p) :
    symbol₂ (ratFuncPolyUnit hr₃) (ratFuncPolyUnit hp.ne_zero) -
      (symbol₂ (ratFuncPolyUnit hr₁) (ratFuncPolyUnit hp.ne_zero) +
        symbol₂ (ratFuncPolyUnit hr₂) (ratFuncPolyUnit hp.ne_zero)) ∈
      AddSubgroup.closure (Set.range fun z :
        {x : (RatFunc F)ˣ // ∃ t : F[X], t ≠ 0 ∧ t.natDegree ≤ p.natDegree - 1 ∧
          (x : RatFunc F) = algebraMap F[X] (RatFunc F) t} ×
        {y : (RatFunc F)ˣ // ∃ t : F[X], t ≠ 0 ∧ t.natDegree ≤ p.natDegree - 1 ∧
          (y : RatFunc F) = algebraMap F[X] (RatFunc F) t} ↦
        symbol₂ z.1.1 z.2.1) := by
  set q := (r₁ * r₂) /ₘ p
  have hdiv : r₁ * r₂ = q * p + r₃ := by
    rw [hmod]
    dsimp only [q]
    rw [Polynomial.modByMonic_eq_sub_mul_div, mul_comm p _]
    ring
  by_cases hq0 : q = 0
  · have heq : r₃ = r₁ * r₂ := by rw [hdiv, hq0, zero_mul, zero_add]
    have hu : ratFuncPolyUnit hr₃ = ratFuncPolyUnit hr₁ * ratFuncPolyUnit hr₂ :=
      Units.ext (by simp [heq, map_mul])
    rw [hu, symbol₂_mul_left, sub_self]
    exact AddSubgroup.zero_mem _
  · have hdpos : 0 < p.natDegree := hq.natDegree_pos
    have h12_deg : (r₁ * r₂).natDegree ≤ (p.natDegree - 1) + (p.natDegree - 1) :=
      (Polynomial.natDegree_mul_le).trans (add_le_add (by omega) (by omega))
    have hq_deg : q.natDegree ≤ p.natDegree - 1 := by
      have hqp : q * p = r₁ * r₂ - r₃ := by linear_combination -hdiv
      have hqp_deg : (q * p).natDegree = q.natDegree + p.natDegree :=
        Polynomial.natDegree_mul hq0 hp.ne_zero
      have hsub_deg : (r₁ * r₂ - r₃).natDegree ≤ (p.natDegree - 1) + (p.natDegree - 1) :=
        (Polynomial.natDegree_sub_le _ _).trans (max_le h12_deg (by omega))
      rw [hqp] at hqp_deg
      omega
    let u₁ := ratFuncPolyUnit hr₁
    let u₂ := ratFuncPolyUnit hr₂
    let u₁₂ := u₁ * u₂
    let u₃ := ratFuncPolyUnit hr₃
    let uq := ratFuncPolyUnit hq0
    let up := ratFuncPolyUnit hp.ne_zero
    have hst :
        (u₃ * u₁₂⁻¹ : (RatFunc F)ˣ) + (uq * up * u₁₂⁻¹ : (RatFunc F)ˣ) = (1 : RatFunc F) := by
      simp only [Units.val_mul, Units.val_inv_eq_inv_val, coe_ratFuncPolyUnit, u₁₂, u₁, u₂, u₃,
        uq, up, ← map_mul]
      have hden0 : algebraMap F[X] (RatFunc F) (r₁ * r₂) ≠ 0 :=
        RatFunc.algebraMap_ne_zero (mul_ne_zero hr₁ hr₂)
      rw [← add_mul, ← map_add, add_comm r₃ (q * p), ← hdiv, mul_inv_cancel₀ hden0]
    have h0 := symbol₂_eq_zero_of_add_eq_one hst
    simp only [symbol₂_mul_left, symbol₂_mul_right, symbol₂_inv_left, symbol₂_inv_right] at h0
    have hneg1_eq : (-1 : (RatFunc F)ˣ) =
        ratFuncPolyUnit (neg_ne_zero.mpr (one_ne_zero : (1 : F[X]) ≠ 0)) := by
      ext; simp
    have hself12 : symbol₂ u₁₂ u₁₂ =
        symbol₂ u₁₂ (ratFuncPolyUnit (neg_ne_zero.mpr (one_ne_zero : (1 : F[X]) ≠ 0))) := by
      rw [← hneg1_eq]
      exact symbol₂_self_eq_neg_one u₁₂
    have hdiff : symbol₂ u₃ up - (symbol₂ u₁ up + symbol₂ u₂ up) =
        symbol₂ u₁ uq + symbol₂ u₂ uq + symbol₂ u₃ u₁ + symbol₂ u₃ u₂ - symbol₂ u₃ uq -
          symbol₂ u₁ (ratFuncPolyUnit (neg_ne_zero.mpr (one_ne_zero : (1 : F[X]) ≠ 0))) -
          symbol₂ u₂ (ratFuncPolyUnit (neg_ne_zero.mpr (one_ne_zero : (1 : F[X]) ≠ 0))) := by
      have hu₁₂_uq : symbol₂ u₁₂ uq = symbol₂ u₁ uq + symbol₂ u₂ uq := symbol₂_mul_left u₁ u₂ uq
      have hu₁₂_up : symbol₂ u₁₂ up = symbol₂ u₁ up + symbol₂ u₂ up := symbol₂_mul_left u₁ u₂ up
      have hu₃_u₁₂ : symbol₂ u₃ u₁₂ = symbol₂ u₃ u₁ + symbol₂ u₃ u₂ := symbol₂_mul_right u₃ u₁ u₂
      have hu₁₂_neg :
          symbol₂ u₁₂ (ratFuncPolyUnit (neg_ne_zero.mpr (one_ne_zero : (1 : F[X]) ≠ 0))) =
            symbol₂ u₁ (ratFuncPolyUnit (neg_ne_zero.mpr (one_ne_zero : (1 : F[X]) ≠ 0))) +
              symbol₂ u₂ (ratFuncPolyUnit (neg_ne_zero.mpr (one_ne_zero : (1 : F[X]) ≠ 0))) :=
        symbol₂_mul_left u₁ u₂ _
      rw [← sub_eq_zero, ← h0, hu₁₂_uq, hu₁₂_up, hu₃_u₁₂, hself12, hu₁₂_neg]
      abel
    rw [hdiff]
    let memS (t : F[X]) (ht0 : t ≠ 0) (htd : t.natDegree ≤ p.natDegree - 1) :
        {x : (RatFunc F)ˣ // ∃ s : F[X], s ≠ 0 ∧ s.natDegree ≤ p.natDegree - 1 ∧
          (x : RatFunc F) = algebraMap F[X] (RatFunc F) s} :=
      ⟨ratFuncPolyUnit ht0, t, ht0, htd, coe_ratFuncPolyUnit ht0⟩
    let hS₁ := memS r₁ hr₁ (by omega)
    let hS₂ := memS r₂ hr₂ (by omega)
    let hS₃ := memS r₃ hr₃ (by omega)
    let hSq := memS q hq0 hq_deg
    let hSn := memS (-1) (neg_ne_zero.mpr one_ne_zero) (by simp)
    refine AddSubgroup.sub_mem _ (AddSubgroup.sub_mem _ (AddSubgroup.sub_mem _ ?_ ?_) ?_) ?_
    · exact AddSubgroup.add_mem _
        (AddSubgroup.add_mem _
          (AddSubgroup.add_mem _ (AddSubgroup.subset_closure ⟨(hS₁, hSq), rfl⟩)
            (AddSubgroup.subset_closure ⟨(hS₂, hSq), rfl⟩))
          (AddSubgroup.subset_closure ⟨(hS₃, hS₁), rfl⟩))
        (AddSubgroup.subset_closure ⟨(hS₃, hS₂), rfl⟩)
    · exact AddSubgroup.subset_closure ⟨(hS₃, hSq), rfl⟩
    · exact AddSubgroup.subset_closure ⟨(hS₁, hSn), rfl⟩
    · exact AddSubgroup.subset_closure ⟨(hS₂, hSn), rfl⟩

private noncomputable def liftSection {p : F[X]} (hp : p.Monic) (hq : Irreducible p) :
    ∀ n : ℕ, MilnorKGroup (AdjoinRoot p) n →+
      MilnorKGroup (RatFunc F) (n + 1) ⧸
        ratFuncDegreeFiltration F (n + 1) (p.natDegree - 1)
  | 0 =>
    let zsmulHom : ℤ →+ MilnorKGroup (RatFunc F) 1 ⧸
        ratFuncDegreeFiltration F 1 (p.natDegree - 1) :=
      AddMonoidHom.mk' (fun k : ℤ ↦ k • QuotientAddGroup.mk (symbol₁ (ratFuncPolyUnit hp.ne_zero)))
        (fun a b ↦ add_zsmul _ a b)
    zsmulHom.comp (degreeZeroAddEquiv (AdjoinRoot p)).toAddMonoidHom
  | m + 1 =>
    have : Fact (Irreducible p) := ⟨hq⟩
    let H := ratFuncDegreeFiltration F (m + 2) (p.natDegree - 1)
    let toSym : (Fin (m + 1) → Additive (AdjoinRoot p)ˣ) →
        MilnorKGroup (RatFunc F) (m + 2) ⧸ H := fun v ↦
      QuotientAddGroup.mk <| symbol <| Fin.snoc (α := fun _ ↦ (RatFunc F)ˣ)
        (fun j ↦ ratFuncPolyUnit (liftPoly_ne_zero hp (Additive.toMul (v j))))
        (ratFuncPolyUnit hp.ne_zero)
    have hzero : ∀ (v : Fin (m + 1) → Additive (AdjoinRoot p)ˣ) (i : Fin (m + 1)),
        v i = 0 → toSym v = 0 := by
      intro v i hi
      dsimp only [toSym]
      have h1 : liftPoly hp (Additive.toMul (v i)) = 1 := by
        rw [hi, toMul_zero, liftPoly_one hp hq]
      have hupd : Fin.snoc (α := fun _ ↦ (RatFunc F)ˣ)
            (fun j ↦ ratFuncPolyUnit (liftPoly_ne_zero hp (Additive.toMul (v j))))
            (ratFuncPolyUnit hp.ne_zero) =
          Function.update (Fin.snoc (α := fun _ ↦ (RatFunc F)ˣ)
            (fun j ↦ ratFuncPolyUnit (liftPoly_ne_zero hp (Additive.toMul (v j))))
            (ratFuncPolyUnit hp.ne_zero)) i.castSucc 1 := by
        ext k
        refine Fin.lastCases ?_ (fun j ↦ ?_) k
        · simp [Function.update_of_ne (Fin.castSucc_lt_last i).ne']
        · by_cases hj : j = i
          · subst hj; simp [h1, ratFuncPolyUnit_one]
          · simp [Function.update_of_ne ((Fin.castSucc_injective (m + 1)).ne hj)]
      rw [hupd, symbol_update_one, QuotientAddGroup.mk_zero]
    have hadd : ∀ (v : Fin (m + 1) → Additive (AdjoinRoot p)ˣ) (i : Fin (m + 1))
        (a b : Additive (AdjoinRoot p)ˣ),
        toSym (Function.update v i (a + b)) =
          toSym (Function.update v i a) + toSym (Function.update v i b) := by
      intro v i a b
      let ua := Additive.toMul a
      let ub := Additive.toMul b
      let r₁ := liftPoly hp ua
      let r₂ := liftPoly hp ub
      have hr₁ : r₁ ≠ 0 := liftPoly_ne_zero hp ua
      have hr₂ : r₂ ≠ 0 := liftPoly_ne_zero hp ub
      let r₃ := liftPoly hp (ua * ub)
      have hr₃ : r₃ ≠ 0 := liftPoly_ne_zero hp (ua * ub)
      have hr₃_mod : r₃ = (r₁ * r₂) %ₘ p := by
        refine liftPoly_eq_of_lt hp (ua * ub)
          (Polynomial.natDegree_modByMonic_lt _ hp hq.ne_one) ?_
        calc AdjoinRoot.mk p ((r₁ * r₂) %ₘ p)
            = AdjoinRoot.mk p (r₁ * r₂) := AdjoinRoot.mk_eq_mk.mpr (by
                rw [Polynomial.modByMonic_eq_sub_mul_div, sub_sub_cancel_left, dvd_neg]
                exact dvd_mul_right _ _)
          _ = ((ua * ub : (AdjoinRoot p)ˣ) : AdjoinRoot p) := by
                rw [map_mul, mk_liftPoly, mk_liftPoly, Units.val_mul]
      let base : Fin (m + 2) → (RatFunc F)ˣ :=
        Fin.snoc (α := fun _ ↦ (RatFunc F)ˣ)
          (fun j ↦ ratFuncPolyUnit (liftPoly_ne_zero hp (Additive.toMul (v j))))
          (ratFuncPolyUnit hp.ne_zero)
      have hsym_eq (x : (AdjoinRoot p)ˣ) :
          symbol (Fin.snoc (α := fun _ ↦ (RatFunc F)ˣ) (fun j ↦ ratFuncPolyUnit
              (liftPoly_ne_zero hp (Additive.toMul (Function.update v i (Additive.ofMul x) j))))
              (ratFuncPolyUnit hp.ne_zero)) =
            symbol (Function.update base i.castSucc (ratFuncPolyUnit (liftPoly_ne_zero hp x))) := by
        congr 1; ext k
        refine Fin.lastCases ?_ (fun j ↦ ?_) k
        · simp [base, Function.update_of_ne (Fin.castSucc_lt_last i).ne']
        · by_cases hj : j = i
          · subst hj; simp [base]
          · simp [base, Function.update_of_ne ((Fin.castSucc_injective (m + 1)).ne hj),
              Function.update_of_ne hj]
      have hmul_split :
          symbol (Function.update base i.castSucc (ratFuncPolyUnit (mul_ne_zero hr₁ hr₂))) =
            symbol (Function.update base i.castSucc (ratFuncPolyUnit hr₁)) +
              symbol (Function.update base i.castSucc (ratFuncPolyUnit hr₂)) := by
        rw [ratFuncPolyUnit_mul, symbol_update_mul]
      dsimp only [toSym]
      have hsym_eq₃ : ratFuncPolyUnit (liftPoly_ne_zero hp (ua * ub)) = ratFuncPolyUnit hr₃ :=
        Units.ext (by simp [r₃])
      rw [show a + b = Additive.ofMul (ua * ub) from rfl,
        show a = Additive.ofMul ua from rfl, show b = Additive.ofMul ub from rfl,
        hsym_eq (ua * ub), hsym_eq₃, hsym_eq ua, hsym_eq ub, ← QuotientAddGroup.mk_add,
        ← hmul_split]
      symm
      rw [QuotientAddGroup.eq, neg_add_eq_sub]
      let S : Set (RatFunc F)ˣ :=
        {w | ∃ q : F[X], q ≠ 0 ∧ q.natDegree ≤ p.natDegree - 1 ∧
          (w : RatFunc F) = algebraMap F[X] (RatFunc F) q}
      have hrel := ratFunc_poly_mul_mod_relation hp hq hr₁ hr₂ hr₃
        (liftPoly_natDegree_lt hp hq ua) (liftPoly_natDegree_lt hp hq ub)
        (liftPoly_natDegree_lt hp hq (ua * ub)) hr₃_mod
      have hupd_eq (z : (RatFunc F)ˣ) :
          Function.update base i.castSucc z =
            Function.update (Function.update base (Fin.last (m + 1))
              (ratFuncPolyUnit hp.ne_zero)) i.castSucc z := by
        have hlast : ratFuncPolyUnit hp.ne_zero = base (Fin.last (m + 1)) := by
          dsimp only [base]
          exact (Fin.snoc_last (α := fun _ ↦ (RatFunc F)ˣ) _ _).symm
        congr 1
        exact (Function.update_eq_self_iff.mpr hlast).symm
      have hmem_core := symbol_mem_of_symbol₂_diff H S
        (fun v hv ↦ by
          change symbol v ∈ ratFuncDegreeFiltration F (m + 2) (p.natDegree - 1)
          rw [ratFuncDegreeFiltration_def]
          exact AddSubgroup.subset_closure ⟨v, hv, rfl⟩)
        (Fin.castSucc_lt_last i).ne base
        (fun k _ hkl ↦ by
          induction k using Fin.lastCases with
          | last => exact absurd rfl hkl
          | cast j =>
            change ∃ q : F[X], q ≠ 0 ∧ q.natDegree ≤ p.natDegree - 1 ∧
              (base j.castSucc : RatFunc F) = algebraMap F[X] (RatFunc F) q
            refine ⟨liftPoly hp (Additive.toMul (v j)), liftPoly_ne_zero hp _, ?_,
              by simp [base]⟩
            have hlt := liftPoly_natDegree_lt hp hq (Additive.toMul (v j))
            omega)
        (b₁ := ratFuncPolyUnit hp.ne_zero) (b₂ := ratFuncPolyUnit hp.ne_zero)
        (a₁ := ratFuncPolyUnit hr₃) (a₂ := ratFuncPolyUnit hr₁ * ratFuncPolyUnit hr₂) (by
          rw [symbol₂_mul_left]
          convert hrel using 2)
      rw [← ratFuncPolyUnit_mul hr₁ hr₂, ← hupd_eq (ratFuncPolyUnit hr₃),
        ← hupd_eq (ratFuncPolyUnit (mul_ne_zero hr₁ hr₂))] at hmem_core
      exact hmem_core
    have hst : ∀ (v : Fin (m + 1) → Additive (AdjoinRoot p)ˣ) (i : ℕ) (hi : i + 1 < m + 1)
        (u w : (AdjoinRoot p)ˣ),
        v ⟨i, Nat.lt_of_succ_lt hi⟩ = Additive.ofMul u →
        v ⟨i + 1, hi⟩ = Additive.ofMul w →
        (u : AdjoinRoot p) + (w : AdjoinRoot p) = 1 →
        multilinearMapOfAdd toSym hzero hadd v = 0 := by
      intro v i hi u w hu hw huw
      rw [multilinearMapOfAdd_apply]
      dsimp only [toSym]
      have hsum1 : liftPoly hp u + liftPoly hp w = 1 := liftPoly_add_eq_one hp hq huw
      have hst_rf :
          (ratFuncPolyUnit (liftPoly_ne_zero hp (Additive.toMul (v ⟨i, Nat.lt_of_succ_lt hi⟩))) :
            RatFunc F) +
          (ratFuncPolyUnit (liftPoly_ne_zero hp (Additive.toMul (v ⟨i + 1, hi⟩))) :
            RatFunc F) = 1 := by
        rw [hu, hw, toMul_ofMul, toMul_ofMul, coe_ratFuncPolyUnit, coe_ratFuncPolyUnit,
          ← map_add, hsum1, map_one]
      have hsym0 : symbol (Fin.snoc (α := fun _ ↦ (RatFunc F)ˣ)
          (fun j ↦ ratFuncPolyUnit (liftPoly_ne_zero hp (Additive.toMul (v j))))
          (ratFuncPolyUnit hp.ne_zero)) = 0 := by
        ext
        rw [coe_symbol, Submodule.coe_zero]
        let L := List.ofFn fun k : Fin (m + 2) ↦
          ofUnit (Fin.snoc (α := fun _ ↦ (RatFunc F)ˣ)
            (fun j ↦ ratFuncPolyUnit (liftPoly_ne_zero hp (Additive.toMul (v j))))
            (ratFuncPolyUnit hp.ne_zero) k)
        change L.prod = 0
        have hi2 : i + 1 < L.length := by simp [L]; omega
        have heq_mul : L[i] * L[i + 1] = 0 := by
          simp only [L, List.getElem_ofFn, Fin.snoc]
          simp only [show i < m + 1 by omega, show i + 1 < m + 1 by omega, ↓reduceDIte]
          exact ofUnit_mul_ofUnit_eq_zero hst_rf
        have hdrop := List.take_append_drop i L
        have hdrop2 : L.drop i = L[i] :: L[i + 1] :: L.drop (i + 2) := by
          rw [← List.cons_getElem_drop_succ (h := by omega),
            ← List.cons_getElem_drop_succ (h := hi2)]
        rw [← hdrop, hdrop2, List.prod_append, List.prod_cons, List.prod_cons, ← mul_assoc L[i],
          heq_mul, zero_mul, mul_zero]
      rw [hsym0, QuotientAddGroup.mk_zero]
    liftDegree (multilinearMapOfAdd toSym hzero hadd) hst

private theorem liftSection_symbol {p : F[X]} (hp : p.Monic) (hq : Irreducible p) (n : ℕ)
    (r : Fin n → F[X]) (hr0 : ∀ i, r i ≠ 0) (hrdeg : ∀ i, (r i).natDegree < p.natDegree) :
    have : Fact (Irreducible p) := ⟨hq⟩
    liftSection hp hq n (symbol fun i ↦ Units.mk0 (AdjoinRoot.mk p (r i)) (fun h0 ↦
        hp.not_dvd_of_natDegree_lt (hr0 i) (hrdeg i) (AdjoinRoot.mk_eq_zero.mp h0))) =
      QuotientAddGroup.mk (symbol (Fin.snoc (α := fun _ ↦ (RatFunc F)ˣ)
        (fun i ↦ ratFuncPolyUnit (hr0 i)) (ratFuncPolyUnit hp.ne_zero))) := by
  have : Fact (Irreducible p) := ⟨hq⟩
  cases n with
  | zero =>
    dsimp only [liftSection, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
    have hsym0 : symbol (fun i : Fin 0 ↦ Units.mk0 (AdjoinRoot.mk p (r i)) (fun h0 ↦
        hp.not_dvd_of_natDegree_lt (hr0 i) (hrdeg i) (AdjoinRoot.mk_eq_zero.mp h0))) =
        ⟨1, SetLike.GradedOne.one_mem⟩ := by
      ext; exact coe_symbol_zero _
    have h0_snoc : Fin.snoc (α := fun _ ↦ (RatFunc F)ˣ)
        (fun i : Fin 0 ↦ ratFuncPolyUnit (hr0 i)) (ratFuncPolyUnit hp.ne_zero) 0 =
        ratFuncPolyUnit hp.ne_zero := Fin.snoc_last _ _
    have hsnoc0 : symbol (Fin.snoc (α := fun _ ↦ (RatFunc F)ˣ)
        (fun i : Fin 0 ↦ ratFuncPolyUnit (hr0 i)) (ratFuncPolyUnit hp.ne_zero)) =
        symbol₁ (ratFuncPolyUnit hp.ne_zero) := by
      ext
      simp only [coe_symbol, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil,
        mul_one, coe_symbol₁, h0_snoc]
    rw [hsym0, degreeZeroAddEquiv_one, AddMonoidHom.mk'_apply, one_zsmul, hsnoc0]
  | succ m =>
    dsimp only [liftSection]
    rw [liftDegree_symbol, multilinearMapOfAdd_apply]
    refine congrArg QuotientAddGroup.mk (congrArg (symbol (R := RatFunc F) (n := m + 2)) ?_)
    ext k
    refine Fin.lastCases (by simp) (fun j ↦ ?_) k
    have hlp : liftPoly hp (Units.mk0 (AdjoinRoot.mk p (r j)) fun h0 ↦
        hp.not_dvd_of_natDegree_lt (hr0 j) (hrdeg j) (AdjoinRoot.mk_eq_zero.mp h0)) = r j :=
      liftPoly_eq_of_lt hp _ (hrdeg j) rfl
    simp [hlp]

private theorem ratFuncTame_eq_zero_of_natDegree_lt {p : F[X]} (hp : Irreducible p)
    {n d : ℕ} (hd : d < p.natDegree) {x : MilnorKGroup (RatFunc F) (n + 1)}
    (hx : x ∈ ratFuncDegreeFiltration F (n + 1) d) :
    ratFuncTame hp n x = 0 := by
  rw [ratFuncDegreeFiltration_def] at hx
  induction hx using AddSubgroup.closure_induction with
  | mem _ hy =>
    obtain ⟨u, hu, rfl⟩ := hy
    choose q hq0 hqdeg hqu using hu
    refine ratFuncTame_eq_zero_of_forall_mem_adicUnits hp u fun i ↦ ?_
    have hndvd : ¬ p ∣ q i := fun hdvd ↦
      absurd ((Polynomial.natDegree_le_of_dvd hdvd (hq0 i)).trans (hqdeg i)) (not_le.mpr hd)
    refine ⟨(ratFuncPoly_isUnit_adicIntegers hp hndvd).unit, ?_⟩
    simp [hqu i]
  | zero => simp
  | add _ _ _ _ iha ihb => simp [map_add, iha, ihb]
  | neg _ _ iha => simp [map_neg, iha]

end

private noncomputable def ratFuncDegSection (F : Type*) [Field F] (n d : ℕ) :
    (⨁ p : {p : F[X] // p.Monic ∧ Irreducible p}, MilnorKGroup (AdjoinRoot p.1) n) →+
      (MilnorKGroup (RatFunc F) (n + 1) ⧸ ratFuncDegreeFiltration F (n + 1) (d - 1)) := by
  classical
  exact DirectSum.toAddMonoid fun p ↦
    if h : p.1.natDegree = d then
      (QuotientAddGroup.map (ratFuncDegreeFiltration F (n + 1) (p.1.natDegree - 1))
        (ratFuncDegreeFiltration F (n + 1) (d - 1)) (AddMonoidHom.id _)
        (by rw [h]; exact le_rfl)).comp (liftSection p.2.1 p.2.2 n)
    else 0

private theorem ratFuncDegSection_of_forall_deg_eq_zero (F : Type*) [Field F] (n d : ℕ)
    (ξ : ⨁ p : {p : F[X] // p.Monic ∧ Irreducible p}, MilnorKGroup (AdjoinRoot p.1) n)
    (hzero : ∀ p : {p : F[X] // p.Monic ∧ Irreducible p}, p.1.natDegree = d → ξ p = 0) :
    ratFuncDegSection F n d ξ = 0 := by
  classical
  conv_lhs => rw [← DirectSum.sum_support_of ξ]
  rw [map_sum]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  dsimp only [ratFuncDegSection]
  rw [DirectSum.toAddMonoid_of]
  split_ifs with h
  · rw [hzero p h, map_zero]
  · rfl

private theorem ratFuncDegSection_of_unique_support (F : Type*) [Field F] (n d : ℕ)
    (p₀ : {p : F[X] // p.Monic ∧ Irreducible p}) (hp₀ : p₀.1.natDegree = d)
    (ξ : ⨁ p : {p : F[X] // p.Monic ∧ Irreducible p}, MilnorKGroup (AdjoinRoot p.1) n)
    (hsupp : ∀ q : {p : F[X] // p.Monic ∧ Irreducible p},
      q.1.natDegree = d → q ≠ p₀ → ξ q = 0) :
    ratFuncDegSection F n d ξ =
      QuotientAddGroup.map (ratFuncDegreeFiltration F (n + 1) (p₀.1.natDegree - 1))
        (ratFuncDegreeFiltration F (n + 1) (d - 1)) (AddMonoidHom.id _)
        (by rw [hp₀]; exact le_rfl) (liftSection p₀.2.1 p₀.2.2 n (ξ p₀)) := by
  classical
  conv_lhs => rw [← DirectSum.sum_support_of ξ]
  rw [map_sum]
  by_cases hp₀_mem : p₀ ∈ ξ.support
  · rw [Finset.sum_eq_single_of_mem p₀ hp₀_mem]
    · dsimp only [ratFuncDegSection]
      rw [DirectSum.toAddMonoid_of]
      split_ifs
      rfl
    · intro q _ hqp
      dsimp only [ratFuncDegSection]
      rw [DirectSum.toAddMonoid_of]
      split_ifs with hqd
      · rw [hsupp q hqd hqp, map_zero]
      · rfl
  · have hξ0 : ξ p₀ = 0 := by
      simpa only [DFinsupp.mem_support_iff, ne_eq, not_not] using hp₀_mem
    rw [hξ0, map_zero]
    refine Finset.sum_eq_zero fun q hq ↦ ?_
    dsimp only [ratFuncDegSection]
    rw [DirectSum.toAddMonoid_of]
    split_ifs with hqd
    · have hne : q ≠ p₀ := fun h ↦ hp₀_mem (h ▸ hq)
      rw [hsupp q hqd hne, map_zero]
    · rfl

section

variable {F : Type*} [Field F]

private theorem poly_mem_subgroup_closure_factors {q : F[X]} (hq : q ≠ 0) {d : ℕ}
    (hqdeg : q.natDegree ≤ d) :
    ratFuncPolyUnit hq ∈ Subgroup.closure
      ({w : (RatFunc F)ˣ | ∃ c : Fˣ, (w : RatFunc F) = algebraMap F (RatFunc F) c} ∪
        {w : (RatFunc F)ˣ | ∃ p : F[X], p.Monic ∧ Irreducible p ∧ p.natDegree ≤ d ∧
          (w : RatFunc F) = algebraMap F[X] (RatFunc F) p}) := by
  classical
  let S : Set (RatFunc F)ˣ :=
    {w : (RatFunc F)ˣ | ∃ c : Fˣ, (w : RatFunc F) = algebraMap F (RatFunc F) c} ∪
      {w : (RatFunc F)ˣ | ∃ p : F[X], p.Monic ∧ Irreducible p ∧ p.natDegree ≤ d ∧
        (w : RatFunc F) = algebraMap F[X] (RatFunc F) p}
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.prod_normalizedFactors hq
  obtain ⟨c, hcu⟩ := Polynomial.isUnit_iff.mp u.isUnit
  have hc0 : c ≠ 0 := hcu.1.ne_zero
  have hprod_mem : ∀ (L : Multiset F[X]),
      (∀ m ∈ L, Irreducible m ∧ m.Monic ∧ m.natDegree ≤ d) →
      ∃ h0 : L.prod ≠ 0, ratFuncPolyUnit h0 ∈ Subgroup.closure S := by
    intro L hL
    induction L using Multiset.induction_on with
    | empty =>
      have h0 : (0 : Multiset F[X]).prod ≠ 0 := by simp
      refine ⟨h0, ?_⟩
      have heq : ratFuncPolyUnit h0 = 1 := Units.ext (by simp)
      rw [heq]
      exact Subgroup.one_mem _
    | cons a s ih =>
      obtain ⟨ha_irr, ha_mon, ha_deg⟩ := hL a (Multiset.mem_cons_self a s)
      obtain ⟨hs0, ihs⟩ := ih fun m hm ↦ hL m (Multiset.mem_cons_of_mem hm)
      have h0 : (a ::ₘ s).prod ≠ 0 := by
        rw [Multiset.prod_cons]
        exact mul_ne_zero ha_irr.ne_zero hs0
      refine ⟨h0, ?_⟩
      have heq : ratFuncPolyUnit h0 = ratFuncPolyUnit ha_irr.ne_zero * ratFuncPolyUnit hs0 :=
        Units.ext (by simp [Multiset.prod_cons, map_mul])
      rw [heq]
      exact Subgroup.mul_mem _
        (Subgroup.subset_closure
          (Or.inr ⟨a, ha_mon, ha_irr, ha_deg, coe_ratFuncPolyUnit ha_irr.ne_zero⟩))
        ihs
  obtain ⟨hprod0, hprod_sub⟩ :=
    hprod_mem (UniqueFactorizationMonoid.normalizedFactors q) fun m hm ↦ by
      obtain ⟨hi, hmon, hdvd⟩ := (Polynomial.mem_normalizedFactors_iff hq).mp hm
      exact ⟨hi, hmon, (Polynomial.natDegree_le_of_dvd hdvd hq).trans hqdeg⟩
  have hC_mem : ratFuncPolyUnit (Polynomial.C_ne_zero.mpr hc0) ∈ Subgroup.closure S :=
    Subgroup.subset_closure (Or.inl ⟨Units.mk0 c hc0, by simp [RatFunc.algebraMap_C]⟩)
  have hq_eq : ratFuncPolyUnit hq =
      ratFuncPolyUnit hprod0 * ratFuncPolyUnit (Polynomial.C_ne_zero.mpr hc0) := by
    ext
    simp only [Units.val_mul, coe_ratFuncPolyUnit]
    rw [← map_mul, hcu.2, hu]
  rw [hq_eq]
  exact Subgroup.mul_mem _ hprod_sub hC_mem

private theorem ratFuncDegSection_ratFuncTameSum (n d : ℕ) (hd : 0 < d)
    {x : MilnorKGroup (RatFunc F) (n + 1)} (hx : x ∈ ratFuncDegreeFiltration F (n + 1) d) :
    ratFuncDegSection F n d (ratFuncTameSum F n x) = QuotientAddGroup.mk x := by
  classical
  let Q := MilnorKGroup (RatFunc F) (n + 1) ⧸ ratFuncDegreeFiltration F (n + 1) (d - 1)
  let Δ : MilnorKGroup (RatFunc F) (n + 1) →+ Q :=
    QuotientAddGroup.mk' (ratFuncDegreeFiltration F (n + 1) (d - 1)) -
      (ratFuncDegSection F n d).comp (ratFuncTameSum F n)
  suffices hker : ratFuncDegreeFiltration F (n + 1) d ≤ Δ.ker by
    have h0 : Δ x = 0 := hker hx
    exact (sub_eq_zero.mp h0).symm
  have hsub_le : ratFuncDegreeFiltration F (n + 1) (d - 1) ≤ Δ.ker := by
    intro z hz
    change QuotientAddGroup.mk z - ratFuncDegSection F n d (ratFuncTameSum F n z) = 0
    have hmk : (QuotientAddGroup.mk z : Q) = 0 := (mk_eq_zero_iff _ _).mpr hz
    have hsec : ratFuncDegSection F n d (ratFuncTameSum F n z) = 0 :=
      ratFuncDegSection_of_forall_deg_eq_zero F n d _ fun p hp ↦ by
        rw [ratFuncTameSum_apply]
        exact ratFuncTame_eq_zero_of_natDegree_lt p.2.2 (by omega) hz
    rw [hmk, hsec, sub_zero]
  let S : Set (RatFunc F)ˣ :=
    {w : (RatFunc F)ˣ | ∃ c : Fˣ, (w : RatFunc F) = algebraMap F (RatFunc F) c} ∪
      {w : (RatFunc F)ˣ | ∃ p : F[X], p.Monic ∧ Irreducible p ∧ p.natDegree ≤ d ∧
        (w : RatFunc F) = algebraMap F[X] (RatFunc F) p}
  let S_lt : Set (RatFunc F)ˣ :=
    {w : (RatFunc F)ˣ | ∃ c : Fˣ, (w : RatFunc F) = algebraMap F (RatFunc F) c} ∪
      {w : (RatFunc F)ˣ | ∃ p : F[X], p.Monic ∧ Irreducible p ∧ p.natDegree ≤ d - 1 ∧
        (w : RatFunc F) = algebraMap F[X] (RatFunc F) p}
  let degDSet (u : Fin (n + 1) → (RatFunc F)ˣ) : Finset (Fin (n + 1)) :=
    Finset.univ.filter fun i ↦
      ∃ p : F[X], p.Monic ∧ Irreducible p ∧ p.natDegree = d ∧
        (u i : RatFunc F) = algebraMap F[X] (RatFunc F) p
  have hS_ind : ∀ (m : ℕ) (u : Fin (n + 1) → (RatFunc F)ˣ),
      (∀ i, u i ∈ S) → (degDSet u).card ≤ m → symbol u ∈ Δ.ker := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro u hu hcard
      by_cases h0 : (degDSet u).card = 0
      · have hmem_lt : symbol u ∈ ratFuncDegreeFiltration F (n + 1) (d - 1) := by
          rw [ratFuncDegreeFiltration_def]
          refine AddSubgroup.subset_closure ⟨u, fun i ↦ ?_, rfl⟩
          have hnot : i ∉ degDSet u := by
            rw [Finset.card_eq_zero.mp h0]; exact Finset.notMem_empty i
          simp only [degDSet, Finset.mem_filter, Finset.mem_univ, true_and, not_exists,
            not_and] at hnot
          rcases hu i with ⟨c, hc⟩ | ⟨p, hpm, hpi, hpd, hp⟩
          · exact ⟨Polynomial.C (c : F), Polynomial.C_ne_zero.mpr c.ne_zero, by simp,
              by rw [hc, RatFunc.algebraMap_eq_C, RatFunc.algebraMap_C]⟩
          · refine ⟨p, hpi.ne_zero, ?_, hp⟩
            have hne : p.natDegree ≠ d := fun heq ↦ hnot p hpm hpi heq hp
            omega
        exact hsub_le hmem_lt
      · by_cases h1 : (degDSet u).card = 1
        · obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp h1
          have hi₀_mem : i₀ ∈ degDSet u := by rw [hi₀]; exact Finset.mem_singleton_self i₀
          simp only [degDSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi₀_mem
          obtain ⟨p₀, hp₀_mon, hp₀_irr, hp₀_deg, hp₀_eq⟩ := hi₀_mem
          let σ := Equiv.swap i₀ (Fin.last n)
          obtain ⟨s, hs⟩ := exists_sign_perm (R := RatFunc F) σ
          have hu_perm : symbol u = (s : ℤ) • symbol (u ∘ σ) := by
            rw [hs u, smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]
          rw [hu_perm]
          refine Δ.ker.zsmul_mem ?_ s
          have hcomp_j : ∀ j : Fin n, ∃ r : F[X], r ≠ 0 ∧ r.natDegree ≤ d - 1 ∧
              ((u ∘ σ) j.castSucc : RatFunc F) = algebraMap F[X] (RatFunc F) r := by
            intro j
            have hne : σ j.castSucc ≠ i₀ := by
              intro h
              have : j.castSucc = σ.symm i₀ :=
                σ.injective (h.trans (Equiv.symm_apply_apply σ i₀).symm)
              have hswap : σ.symm i₀ = Fin.last n := by simp [σ]
              rw [hswap] at this
              exact (Fin.castSucc_lt_last j).ne this
            have hnot : σ j.castSucc ∉ degDSet u := by
              rw [hi₀, Finset.mem_singleton]; exact hne
            simp only [degDSet, Finset.mem_filter, Finset.mem_univ, true_and, not_exists,
              not_and] at hnot
            rcases hu (σ j.castSucc) with ⟨c, hc⟩ | ⟨p, hpm, hpi, hpd, hp⟩
            · exact ⟨Polynomial.C (c : F), Polynomial.C_ne_zero.mpr c.ne_zero, by simp,
                by rw [Function.comp_apply, hc, RatFunc.algebraMap_eq_C, RatFunc.algebraMap_C]⟩
            · have hne_deg : p.natDegree ≠ d := fun heq ↦ hnot p hpm hpi heq hp
              exact ⟨p, hpi.ne_zero, by omega, by simpa [Function.comp_apply] using hp⟩
          choose r hr0 hrdeg hreq using hcomp_j
          have hsnoc : u ∘ σ = Fin.snoc (α := fun _ ↦ (RatFunc F)ˣ)
              (fun j ↦ ratFuncPolyUnit (hr0 j)) (ratFuncPolyUnit hp₀_irr.ne_zero) := by
            ext k
            refine Fin.lastCases ?_ (fun j ↦ ?_) k
            · simp [σ, hp₀_eq]
            · simpa [Fin.snoc_castSucc] using hreq j
          rw [hsnoc]
          have hr_ndvd : ∀ j : Fin n, ¬ p₀ ∣ r j := fun j hdvd ↦ by
            have := (Polynomial.natDegree_le_of_dvd hdvd (hr0 j)).trans (hrdeg j)
            omega
          have hsupp_q : ∀ q : {p : F[X] // p.Monic ∧ Irreducible p}, q.1.natDegree = d →
              q ≠ ⟨p₀, hp₀_mon, hp₀_irr⟩ →
              ratFuncTameSum F n (symbol (Fin.snoc (α := fun _ ↦ (RatFunc F)ˣ)
                (fun j ↦ ratFuncPolyUnit (hr0 j)) (ratFuncPolyUnit hp₀_irr.ne_zero))) q = 0 := by
            intro q hqd hqne
            rw [ratFuncTameSum_apply]
            refine ratFuncTame_eq_zero_of_forall_mem_adicUnits q.2.2 _ fun k ↦ ?_
            refine Fin.lastCases ?_ (fun j ↦ ?_) k
            · simp only [Fin.snoc_last]
              have hndvd : ¬ q.1 ∣ p₀ := fun hdvd ↦ hqne <| Subtype.ext <|
                Polynomial.eq_of_monic_of_associated q.2.1 hp₀_mon
                  (q.2.2.associated_of_dvd hp₀_irr hdvd)
              exact ⟨(ratFuncPoly_isUnit_adicIntegers q.2.2 hndvd).unit, coe_ratFuncPolyUnit _⟩
            · simp only [Fin.snoc_castSucc]
              have hndvd : ¬ q.1 ∣ r j := fun hdvd ↦ by
                have := (Polynomial.natDegree_le_of_dvd hdvd (hr0 j)).trans (hrdeg j)
                omega
              exact ⟨(ratFuncPoly_isUnit_adicIntegers q.2.2 hndvd).unit, coe_ratFuncPolyUnit _⟩
          have : Fact (Irreducible p₀) := ⟨hp₀_irr⟩
          change QuotientAddGroup.mk _ - ratFuncDegSection F n d _ = 0
          rw [ratFuncDegSection_of_unique_support F n d ⟨p₀, hp₀_mon, hp₀_irr⟩ hp₀_deg _ hsupp_q,
            ratFuncTameSum_apply, ratFuncTame_symbolSnoc_polynomial_mk hp₀_irr r hr_ndvd,
            liftSection_symbol hp₀_mon hp₀_irr n r hr0 (fun j ↦ by
              have := hrdeg j; omega)]
          simp only [QuotientAddGroup.map_mk, AddMonoidHom.id_apply, sub_self]
        · have h2 : 1 < (degDSet u).card := by omega
          have hn_pos : 0 < n := by
            have := Finset.card_le_univ (degDSet u)
            rw [Fintype.card_fin] at this
            omega
          obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn_pos.ne'
          obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp h2
          simp only [degDSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
          obtain ⟨p₁, hp₁_mon, hp₁_irr, hp₁_deg, hp₁_eq⟩ := hi
          obtain ⟨p₂, hp₂_mon, hp₂_irr, hp₂_deg, hp₂_eq⟩ := hj
          obtain ⟨σ, hσ0, hσ1⟩ := exists_perm_apply_zero_one hij
          obtain ⟨s, hs⟩ := exists_sign_perm (R := RatFunc F) σ
          have hu_perm : symbol u = (s : ℤ) • symbol (u ∘ σ) := by
            rw [hs u, smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]
          rw [hu_perm]
          refine Δ.ker.zsmul_mem ?_ s
          let tail : Fin k → (RatFunc F)ˣ := fun t ↦ u (σ t.succ.succ)
          have hcons_eq (x y : (RatFunc F)ˣ) :
              Fin.cons x (Fin.cons y tail) =
                Function.update (Function.update (u ∘ σ) 1 y) 0 x := by
            ext t
            rcases Fin.eq_zero_or_eq_succ t with rfl | ⟨t', rfl⟩
            · simp
            · rcases Fin.eq_zero_or_eq_succ t' with rfl | ⟨t'', rfl⟩
              · simp [show (0 : Fin (k + 1)).succ = 1 from rfl]
              · have hne0 : t''.succ.succ ≠ (0 : Fin (k + 2)) := Fin.succ_ne_zero _
                have hne1 : t''.succ.succ ≠ (1 : Fin (k + 2)) := fun h ↦ by
                  have hv := congrArg Fin.val h; simp at hv
                rw [Function.update_of_ne hne0, Function.update_of_ne hne1]
                rfl
          have hu_cons : symbol (u ∘ σ) =
              symbol (Function.update (Function.update (u ∘ σ) 1 (u j)) 0 (u i)) := by
            congr 1; ext t
            rcases Fin.eq_zero_or_eq_succ t with rfl | ⟨t', rfl⟩
            · simp [hσ0]
            · rcases Fin.eq_zero_or_eq_succ t' with rfl | ⟨t'', rfl⟩
              · simp [show (0 : Fin (k + 1)).succ = 1 from rfl, hσ1]
              · have hne0 : t''.succ.succ ≠ (0 : Fin (k + 2)) := Fin.succ_ne_zero _
                have hne1 : t''.succ.succ ≠ (1 : Fin (k + 2)) := fun h ↦ by
                  have hv := congrArg Fin.val h; simp at hv
                rw [Function.update_of_ne hne0, Function.update_of_ne hne1]
          have hmem_upd_lt : ∀ (a : (RatFunc F)ˣ), a ∈ S → ∀ (w : (RatFunc F)ˣ),
              w ∈ Subgroup.closure S_lt →
              symbol (Function.update (Function.update (u ∘ σ) 1 w) 0 a) ∈ Δ.ker := by
            intro a ha w hw
            have h0_ne_1 : (0 : Fin (k + 2)) ≠ 1 := fin_zero_ne_one k
            induction hw using Subgroup.closure_induction with
            | mem z hz =>
              have hlt_S : z ∈ S := by
                rcases hz with ⟨c, hc⟩ | ⟨q, hqm, hqi, hqd, hqe⟩
                · exact Or.inl ⟨c, hc⟩
                · exact Or.inr ⟨q, hqm, hqi, by omega, hqe⟩
              have hforall : ∀ t, Function.update (Function.update (u ∘ σ) 1 z) 0 a t ∈ S := by
                intro t
                rcases Fin.eq_zero_or_eq_succ t with rfl | ⟨t', rfl⟩
                · simp [ha]
                · rcases Fin.eq_zero_or_eq_succ t' with rfl | ⟨t'', rfl⟩
                  · simp [show (0 : Fin (k + 1)).succ = 1 from rfl, hlt_S]
                  · have hne0 : t''.succ.succ ≠ (0 : Fin (k + 2)) := Fin.succ_ne_zero _
                    have hne1 : t''.succ.succ ≠ (1 : Fin (k + 2)) := fun h ↦ by
                      have hv := congrArg Fin.val h; simp at hv
                    rw [Function.update_of_ne hne0, Function.update_of_ne hne1]
                    exact hu _
              have hdeg_le :
                  (degDSet (Function.update (Function.update (u ∘ σ) 1 z) 0 a)).card ≤ m - 1 := by
                have hnot1 : (1 : Fin (k + 2)) ∉
                    degDSet (Function.update (Function.update (u ∘ σ) 1 z) 0 a) := by
                  simp only [degDSet, Finset.mem_filter, Finset.mem_univ, true_and,
                    Function.update_of_ne h0_ne_1.symm, Function.update_self, not_exists, not_and]
                  intro q _ _ hqd hqe
                  rcases hz with ⟨c, hc⟩ | ⟨q', _, _, hq'd, hq'e⟩
                  · have : Polynomial.C (c : F) = q := RatFunc.algebraMap_injective _
                      (by rw [← hqe, hc, RatFunc.algebraMap_eq_C, RatFunc.algebraMap_C])
                    have : q.natDegree = 0 := by rw [← this, Polynomial.natDegree_C]
                    omega
                  · have hqq : q' = q := RatFunc.algebraMap_injective _ (hq'e.symm.trans hqe)
                    rw [← hqq] at hqd
                    omega
                have hsub : Finset.image σ
                    (degDSet (Function.update (Function.update (u ∘ σ) 1 z) 0 a)) ⊆
                    insert i ((degDSet u).erase j) := by
                  intro t₁ ht₁
                  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp ht₁
                  by_cases ht0 : t = 0
                  · subst ht0; rw [hσ0]; exact Finset.mem_insert_self _ _
                  · have ht1 : t ≠ 1 := fun h ↦ hnot1 (h ▸ ht)
                    rw [Finset.mem_insert]
                    right; rw [Finset.mem_erase]
                    refine ⟨fun h ↦ ht1 (σ.injective (h.trans hσ1.symm)), ?_⟩
                    simp only [degDSet, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
                    rwa [Function.update_of_ne ht0, Function.update_of_ne ht1] at ht
                have hi_mem : i ∈ degDSet u := by
                  simp only [degDSet, Finset.mem_filter, Finset.mem_univ, true_and]
                  exact ⟨p₁, hp₁_mon, hp₁_irr, hp₁_deg, hp₁_eq⟩
                have hj_mem : j ∈ degDSet u := by
                  simp only [degDSet, Finset.mem_filter, Finset.mem_univ, true_and]
                  exact ⟨p₂, hp₂_mon, hp₂_irr, hp₂_deg, hp₂_eq⟩
                have hcard_ins : (insert i ((degDSet u).erase j)).card ≤ (degDSet u).card - 1 := by
                  have hie : i ∈ (degDSet u).erase j := Finset.mem_erase.mpr ⟨hij, hi_mem⟩
                  rw [Finset.insert_eq_of_mem hie, Finset.card_erase_of_mem hj_mem]
                calc (degDSet (Function.update (Function.update (u ∘ σ) 1 z) 0 a)).card
                    = (Finset.image σ _).card :=
                        (Finset.card_image_of_injective _ σ.injective).symm
                  _ ≤ (insert i ((degDSet u).erase j)).card := Finset.card_le_card hsub
                  _ ≤ (degDSet u).card - 1 := hcard_ins
                  _ ≤ m - 1 := Nat.sub_le_sub_right hcard 1
              refine ih (m - 1) (by omega) _ hforall hdeg_le
            | one =>
              rw [Function.update_comm h0_ne_1.symm, symbol_update_one]
              exact Δ.ker.zero_mem
            | mul x y _ _ ihx ihy =>
              rw [Function.update_comm h0_ne_1.symm, symbol_update_mul,
                Function.update_comm h0_ne_1, Function.update_comm h0_ne_1]
              exact Δ.ker.add_mem ihx ihy
            | inv x _ ihx =>
              rw [Function.update_comm h0_ne_1.symm, symbol_update_inv,
                Function.update_comm h0_ne_1]
              exact Δ.ker.neg_mem ihx
          have hneg1_S : (-1 : (RatFunc F)ˣ) ∈ S_lt := Or.inl ⟨-1, by simp⟩
          have hmul_sym (a b : (RatFunc F)ˣ) :
              (symbol (Function.update (Function.update (u ∘ σ) 1 b) 0 a) :
                  MilnorKAlgebra (RatFunc F)) =
                (symbol₂ a b : MilnorKAlgebra (RatFunc F)) *
                  (symbol tail : MilnorKAlgebra (RatFunc F)) := by
            rw [← hcons_eq a b, coe_symbol_cons, coe_symbol_cons, coe_symbol₂, mul_assoc]
          by_cases hp_eq : p₁ = p₂
          · have hu_ij : u j = u i := Units.ext (by rw [hp₂_eq, hp₁_eq, hp_eq])
            have hself : symbol₂ (u i) (u j) = symbol₂ (u i) (-1) := by
              rw [hu_ij]; exact symbol₂_self_eq_neg_one (u i)
            have hperm_sym : symbol (Function.update (Function.update (u ∘ σ) 1 (u j)) 0 (u i)) =
                symbol (Function.update (Function.update (u ∘ σ) 1 (-1)) 0 (u i)) := by
              ext
              rw [hmul_sym, hmul_sym, hself]
            rw [hu_cons, hperm_sym]
            exact hmem_upd_lt (u i) (hu i) (-1) (Subgroup.subset_closure hneg1_S)
          · let q := p₁ - p₂
            have hq_ne : q ≠ 0 := sub_ne_zero.mpr hp_eq
            have hq_deg : q.natDegree ≤ d - 1 := by
              have hle : q.natDegree ≤ d :=
                (Polynomial.natDegree_sub_le p₁ p₂).trans (max_le hp₁_deg.le hp₂_deg.le)
              have hcoeff : q.coeff d = 0 := by
                dsimp only [q]
                rw [Polynomial.coeff_sub, ← hp₁_deg, Polynomial.coeff_natDegree,
                  hp₁_mon.leadingCoeff, hp₁_deg, ← hp₂_deg, Polynomial.coeff_natDegree,
                  hp₂_mon.leadingCoeff, sub_self]
              have hne_d : q.natDegree ≠ d := fun h ↦ by
                have := Polynomial.leadingCoeff_ne_zero.mpr hq_ne
                rw [Polynomial.leadingCoeff, h, hcoeff] at this
                exact this rfl
              omega
            let uq := ratFuncPolyUnit hq_ne
            have hst : (u j : RatFunc F) * (u i : RatFunc F)⁻¹ +
                (uq : RatFunc F) * (u i : RatFunc F)⁻¹ = 1 := by
              rw [← add_mul, hp₂_eq, hp₁_eq, coe_ratFuncPolyUnit, ← map_add,
                show p₂ + q = p₁ by dsimp [q]; ring,
                mul_inv_cancel₀ (RatFunc.algebraMap_ne_zero hp₁_irr.ne_zero)]
            have h0 := symbol₂_eq_zero_of_add_eq_one (u := u j * (u i)⁻¹) (v := uq * (u i)⁻¹)
              (by simpa using hst)
            simp only [symbol₂_mul_left, symbol₂_mul_right, symbol₂_inv_left,
              symbol₂_inv_right] at h0
            have hself : symbol₂ (u i) (u i) = symbol₂ (u i) (-1) := symbol₂_self_eq_neg_one (u i)
            have hsym_id : symbol₂ (u i) (u j) =
                -(symbol₂ (u j) uq - symbol₂ (u i) uq + symbol₂ (u i) (-1)) := by
              rw [symbol₂_symm (u i) (u j)]
              congr 1
              rw [← hself, ← sub_eq_zero, ← neg_zero, ← h0]
              abel
            have huq_mem : uq ∈ Subgroup.closure S_lt := by
              have := poly_mem_subgroup_closure_factors hq_ne hq_deg
              convert this using 2
            have hrel_main :
                symbol (Function.update (Function.update (u ∘ σ) 1 (u j)) 0 (u i)) =
                  -(symbol (Function.update (Function.update (u ∘ σ) 1 uq) 0 (u j)) -
                    symbol (Function.update (Function.update (u ∘ σ) 1 uq) 0 (u i)) +
                    symbol (Function.update (Function.update (u ∘ σ) 1 (-1)) 0 (u i))) := by
              ext
              simp only [Submodule.coe_neg, Submodule.coe_add, Submodule.coe_sub]
              rw [hmul_sym, hmul_sym, hmul_sym, hmul_sym, ← sub_mul, ← add_mul, ← neg_mul]
              congr 1
              have := congrArg (Subtype.val : MilnorKGroup (RatFunc F) 2 → _) hsym_id
              simpa using this
            rw [hu_cons, hrel_main]
            exact Δ.ker.neg_mem (Δ.ker.add_mem (Δ.ker.sub_mem
              (hmem_upd_lt (u j) (hu j) uq huq_mem)
              (hmem_upd_lt (u i) (hu i) uq huq_mem))
              (hmem_upd_lt (u i) (hu i) (-1) (Subgroup.subset_closure hneg1_S)))
  rw [ratFuncDegreeFiltration_def, AddSubgroup.closure_le]
  rintro _ ⟨u, hu, rfl⟩
  choose q hq0 hqdeg hqu using hu
  refine symbol_mem_closure_of_forall_mem_subgroup_closure S Δ.ker
    (fun v hv ↦ hS_ind (n + 1) v hv (by simpa using Finset.card_le_univ (degDSet v)))
    u fun i ↦ ?_
  have hu_eq : u i = ratFuncPolyUnit (hq0 i) :=
    Units.ext ((hqu i).trans (coe_ratFuncPolyUnit (hq0 i)).symm)
  rw [hu_eq]
  exact poly_mem_subgroup_closure_factors (hq0 i) (hqdeg i)

end

/-- **Milnor's exact sequence for $K_{n+1}^{\mathrm{M}}(F(X))$**: the kernel of the total finite
tame residue homomorphism `ratFuncTameSum F n` is precisely the image of
$K_{n+1}^{\mathrm{M}}(F) \to K_{n+1}^{\mathrm{M}}(F(X))$. -/
theorem ker_ratFuncTameSum_eq_range_map (F : Type*) [Field F] (n : ℕ) :
    (ratFuncTameSum F n).ker =
      (MilnorKGroup.map (n + 1) (algebraMap F (RatFunc F))).range := by
  refine le_antisymm ?_ ?_
  · intro x hx
    have hx_sup : x ∈ ⨆ d : ℕ, ratFuncDegreeFiltration F (n + 1) d := by
      rw [iSup_ratFuncDegreeFiltration]; trivial
    obtain ⟨d, hxd⟩ := (AddSubgroup.mem_iSup_of_directed
      (fun d₁ d₂ ↦ ⟨max d₁ d₂, ratFuncDegreeFiltration_mono F (n + 1) (le_max_left _ _),
        ratFuncDegreeFiltration_mono F (n + 1) (le_max_right _ _)⟩)).mp hx_sup
    rw [← ratFuncDegreeFiltration_zero]
    induction d with
    | zero => exact hxd
    | succ d ih =>
      apply ih
      have heq := ratFuncDegSection_ratFuncTameSum n (d + 1) (Nat.succ_pos d) hxd
      rw [hx, map_zero] at heq
      exact (mk_eq_zero_iff _ _).mp heq.symm
  · rintro _ ⟨y, rfl⟩
    exact ratFuncTameSum_map_const F n y

/-- **Surjectivity of the total finite tame residue homomorphism** `ratFuncTameSum F n` onto
$\bigoplus_{\pi} K_n^{\mathrm{M}}(\mathrm{AdjoinRoot}\; \pi)$. -/
theorem ratFuncTameSum_surjective (F : Type*) [Field F] (n : ℕ) :
    Function.Surjective (ratFuncTameSum F n) := by
  classical
  have hsingle : ∀ (p : {p : F[X] // p.Monic ∧ Irreducible p})
      (y : MilnorKGroup (AdjoinRoot p.1) n),
      ∃ x : MilnorKGroup (RatFunc F) (n + 1),
        ratFuncTame p.2.2 n x = y ∧
        ∀ q : {p : F[X] // p.Monic ∧ Irreducible p},
          p.1.natDegree ≤ q.1.natDegree → q ≠ p → ratFuncTame q.2.2 n x = 0 := by
    intro p y
    have : Fact (Irreducible p.1) := ⟨p.2.2⟩
    have hy : y ∈ AddSubgroup.closure (Set.range (symbol (R := AdjoinRoot p.1) (n := n))) := by
      rw [span_symbol_eq_top]; trivial
    induction hy using AddSubgroup.closure_induction with
    | mem _ hz =>
      obtain ⟨u, rfl⟩ := hz
      let r : Fin n → F[X] := fun i ↦ liftPoly p.2.1 (u i)
      have hr0 : ∀ i, r i ≠ 0 := fun i ↦ liftPoly_ne_zero p.2.1 (u i)
      have hrdeg : ∀ i, (r i).natDegree < p.1.natDegree :=
        fun i ↦ liftPoly_natDegree_lt p.2.1 p.2.2 (u i)
      have hr_ndvd : ∀ i, ¬ p.1 ∣ r i :=
        fun i hdvd ↦ (hrdeg i).not_ge (Polynomial.natDegree_le_of_dvd hdvd (hr0 i))
      let x := symbol (Fin.snoc (α := fun _ ↦ (RatFunc F)ˣ)
        (fun i ↦ ratFuncPolyUnit (hr0 i)) (ratFuncPolyUnit p.2.2.ne_zero))
      refine ⟨x, ?_, fun q hqd hqne ↦ ?_⟩
      · rw [ratFuncTame_symbolSnoc_polynomial_mk p.2.2 r hr_ndvd]
        congr 1; funext i; exact Units.ext (mk_liftPoly p.2.1 (u i))
      · refine ratFuncTame_eq_zero_of_forall_mem_adicUnits q.2.2 _ fun k ↦ ?_
        refine Fin.lastCases ?_ (fun j ↦ ?_) k
        · simp only [Fin.snoc_last]
          have hndvd : ¬ q.1 ∣ p.1 := fun hdvd ↦ hqne <| Subtype.ext <|
            Polynomial.eq_of_monic_of_associated q.2.1 p.2.1 (q.2.2.associated_of_dvd p.2.2 hdvd)
          exact ⟨(ratFuncPoly_isUnit_adicIntegers q.2.2 hndvd).unit, coe_ratFuncPolyUnit _⟩
        · simp only [Fin.snoc_castSucc]
          have hndvd : ¬ q.1 ∣ r j := fun hdvd ↦ by
            have hlt := (Polynomial.natDegree_le_of_dvd hdvd (hr0 j)).trans_lt
              ((hrdeg j).trans_le hqd)
            omega
          exact ⟨(ratFuncPoly_isUnit_adicIntegers q.2.2 hndvd).unit, coe_ratFuncPolyUnit _⟩
    | zero => exact ⟨0, map_zero _, fun _ _ _ ↦ map_zero _⟩
    | add _ _ _ _ ih₁ ih₂ =>
      obtain ⟨x₁, hx₁, hq₁⟩ := ih₁
      obtain ⟨x₂, hx₂, hq₂⟩ := ih₂
      exact ⟨x₁ + x₂, by rw [map_add, hx₁, hx₂],
        fun q hqd hqne ↦ by rw [map_add, hq₁ q hqd hqne, hq₂ q hqd hqne, add_zero]⟩
    | neg _ _ ih =>
      obtain ⟨x, hx, hq⟩ := ih
      exact ⟨-x, by rw [map_neg, hx], fun q hqd hqne ↦ by rw [map_neg, hq q hqd hqne, neg_zero]⟩
  suffices hbound : ∀ (D : ℕ)
      (ξ : ⨁ p : {p : F[X] // p.Monic ∧ Irreducible p}, MilnorKGroup (AdjoinRoot p.1) n),
      (∀ p ∈ ξ.support, p.1.natDegree ≤ D) →
      ∃ x : MilnorKGroup (RatFunc F) (n + 1), ratFuncTameSum F n x = ξ by
    intro ξ
    exact hbound (ξ.support.sup fun p ↦ p.1.natDegree) ξ fun p hp ↦
      Finset.le_sup (f := fun q : {q : F[X] // q.Monic ∧ Irreducible q} ↦ q.1.natDegree) hp
  intro D
  induction D with
  | zero =>
    intro ξ hle
    refine ⟨0, ?_⟩
    refine DFinsupp.ext fun p ↦ ?_
    by_cases hp : p ∈ ξ.support
    · have := hle p hp
      have := p.2.2.natDegree_pos
      omega
    · simp only [map_zero, DFinsupp.zero_apply]
      symm
      exact DFinsupp.notMem_support_iff.mp hp
  | succ d ih =>
    intro ξ hle
    let topP := ξ.support.filter fun p ↦ p.1.natDegree = d + 1
    choose liftP hP_eq hP_other using fun p : {p : F[X] // p.Monic ∧ Irreducible p} ↦
      hsingle p (ξ p)
    let x₁ := ∑ p ∈ topP, liftP p
    obtain ⟨x₂, hx₂⟩ := ih (ξ - ratFuncTameSum F n x₁) fun q hq ↦ by
      have hne : (ξ - ratFuncTameSum F n x₁) q ≠ 0 := DFinsupp.mem_support_iff.mp hq
      by_contra hgt
      apply hne
      rw [DFinsupp.sub_apply, sub_eq_zero]
      have hx₁_q : ratFuncTameSum F n x₁ q = ∑ p ∈ topP, ratFuncTame q.2.2 n (liftP p) := by
        rw [ratFuncTameSum_apply, map_sum]
      by_cases hq_mem : q ∈ topP
      · rw [hx₁_q, Finset.sum_eq_single q]
        · exact (hP_eq q).symm
        · intro p hp hne_p
          have hpd : p.1.natDegree = d + 1 := (Finset.mem_filter.mp hp).2
          exact hP_other p q (by omega) hne_p.symm
        · intro hq'; exact absurd hq_mem hq'
      · have hξq : ξ q = 0 := by
          by_contra hξq0
          have hqsupp : q ∈ ξ.support := DFinsupp.mem_support_iff.mpr hξq0
          have hqle := hle q hqsupp
          exact hq_mem (Finset.mem_filter.mpr ⟨hqsupp, by omega⟩)
        rw [hξq, hx₁_q, eq_comm]
        refine Finset.sum_eq_zero fun p hp ↦ ?_
        have hpd : p.1.natDegree = d + 1 := (Finset.mem_filter.mp hp).2
        have hne_pq : q ≠ p := fun h ↦ hq_mem (h ▸ hp)
        exact hP_other p q (by omega) hne_pq
    exact ⟨x₁ + x₂, by rw [map_add, hx₂, add_sub_cancel]⟩

/-- **Canonical Milnor splitting isomorphism**: via specialization at $\infty$ and total finite
tame residues,
$$K_{n+1}^{\mathrm{M}}(F(X)) \simeq_+ K_{n+1}^{\mathrm{M}}(F) \times
\bigoplus_{\pi \text{ monic irred}} K_n^{\mathrm{M}}(\mathrm{AdjoinRoot}\; \pi).$$ -/
noncomputable def ratFuncMilnorSplitEquiv (F : Type*) [Field F] (n : ℕ) :
    MilnorKGroup (RatFunc F) (n + 1) ≃+
      MilnorKGroup F (n + 1) ×
        (⨁ p : {p : F[X] // p.Monic ∧ Irreducible p}, MilnorKGroup (AdjoinRoot p.1) n) :=
  AddEquiv.ofBijective
    ((ratFuncInftySpec F (n + 1)).prod (ratFuncTameSum F n))
    ⟨(injective_iff_map_eq_zero _).mpr fun x hx ↦ by
        obtain ⟨hx1, hx2⟩ := Prod.ext_iff.mp hx
        simp only [AddMonoidHom.prod_apply, Prod.fst_zero, Prod.snd_zero] at hx1 hx2
        have hmem : x ∈ (ratFuncTameSum F n).ker := hx2
        rw [ker_ratFuncTameSum_eq_range_map] at hmem
        obtain ⟨y, rfl⟩ := hmem
        rw [ratFuncInftySpec_map_const] at hx1
        rw [hx1, map_zero],
      fun ⟨z, ξ⟩ ↦ by
        obtain ⟨x₀, hx₀⟩ := ratFuncTameSum_surjective F n ξ
        refine ⟨x₀ - MilnorKGroup.map (n + 1) (algebraMap F (RatFunc F))
            (ratFuncInftySpec F (n + 1) x₀) +
            MilnorKGroup.map (n + 1) (algebraMap F (RatFunc F)) z, Prod.ext ?_ ?_⟩
        · dsimp only [AddMonoidHom.prod_apply]
          rw [map_add, map_sub, ratFuncInftySpec_map_const, ratFuncInftySpec_map_const,
            sub_self, zero_add]
        · dsimp only [AddMonoidHom.prod_apply]
          rw [map_add, map_sub, ratFuncTameSum_map_const, ratFuncTameSum_map_const,
            sub_zero, add_zero, hx₀]⟩

/-- Evaluation of `ratFuncMilnorSplitEquiv F n` returns
`(ratFuncInftySpec F (n + 1) x, ratFuncTameSum F n x)`. -/
@[grind =] theorem ratFuncMilnorSplitEquiv_apply (F : Type*) [Field F] (n : ℕ)
    (x : MilnorKGroup (RatFunc F) (n + 1)) :
    ratFuncMilnorSplitEquiv F n x = (ratFuncInftySpec F (n + 1) x, ratFuncTameSum F n x) := by
  rfl

/-- Under `(ratFuncMilnorSplitEquiv F n).symm`, elements `(z, 0)` recover the image of
$K_{n+1}^{\mathrm{M}}(F) \to K_{n+1}^{\mathrm{M}}(F(X))$. -/
@[grind =] theorem ratFuncMilnorSplitEquiv_symm_zero (F : Type*) [Field F] (n : ℕ)
    (z : MilnorKGroup F (n + 1)) :
    (ratFuncMilnorSplitEquiv F n).symm (z, 0) =
      MilnorKGroup.map (n + 1) (algebraMap F (RatFunc F)) z := by
  apply (ratFuncMilnorSplitEquiv F n).injective
  simp only [AddEquiv.apply_symm_apply, ratFuncMilnorSplitEquiv_apply, ratFuncInftySpec_map_const,
    ratFuncTameSum_map_const]

/-- Non-vacuous witness over $\mathbb{Q}(X)$ showing nontriviality of `ratFuncTameSum ℚ 1` and
`ratFuncMilnorSplitEquiv ℚ 1` on the explicit symbol
$\{2, X\} \in K_2^{\mathrm{M}}(\mathbb{Q}(X))$. -/
private theorem ratFuncMilnorSplitEquiv_rat_witness :
    let u₂ : (RatFunc ℚ)ˣ := Units.mk0 (algebraMap ℚ (RatFunc ℚ) 2) (by simp)
    let uX : (RatFunc ℚ)ˣ := Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero
    let pX : {p : ℚ[X] // p.Monic ∧ Irreducible p} :=
      ⟨Polynomial.X, Polynomial.monic_X, Polynomial.irreducible_X⟩
    (ratFuncMilnorSplitEquiv ℚ 1 (symbol₂ u₂ uX)).2 pX ≠ 0 := by
  intro u₂ uX pX
  dsimp only [pX]
  rw [ratFuncMilnorSplitEquiv_apply, ratFuncTameSum_apply]
  have hsnoc : symbol₂ u₂ uX = symbol (Fin.snoc (α := fun _ ↦ (RatFunc ℚ)ˣ)
      (fun _ : Fin 1 ↦ ratFuncPolyUnit (Polynomial.C_ne_zero.mpr (by norm_num : (2 : ℚ) ≠ 0)))
      (ratFuncPolyUnit Polynomial.X_ne_zero)) := by
    ext
    simp only [coe_symbol₂, coe_symbol, List.ofFn_succ, List.ofFn_zero, List.prod_cons,
      List.prod_nil, mul_one, u₂, uX]
    congr 2
    · ext; simp [RatFunc.algebraMap_C]
    · ext
      rw [show (Fin.succ 0 : Fin 2) = Fin.last 1 from rfl, Fin.snoc_last]
      simp
  rw [hsnoc]
  have : Fact (Irreducible (Polynomial.X : ℚ[X])) := ⟨Polynomial.irreducible_X⟩
  rw [ratFuncTame_symbolSnoc_polynomial_mk Polynomial.irreducible_X
      (fun _ : Fin 1 ↦ Polynomial.C (2 : ℚ))
      (fun _ hdvd ↦ by
        have := Polynomial.natDegree_le_of_dvd hdvd (Polynomial.C_ne_zero.mpr (by norm_num))
        simp at this)]
  have hc2_ne : AdjoinRoot.mk (Polynomial.X : ℚ[X]) (Polynomial.C (2 : ℚ)) ≠ 0 :=
    fun h0 ↦ by
      have hdvd := AdjoinRoot.mk_eq_zero.mp h0
      have hdeg := Polynomial.natDegree_le_of_dvd hdvd (Polynomial.C_ne_zero.mpr (by norm_num))
      simp at hdeg
  have heq : symbol (fun _ : Fin 1 ↦ Units.mk0 (AdjoinRoot.mk (Polynomial.X : ℚ[X])
      (Polynomial.C (2 : ℚ))) hc2_ne) =
      MilnorKGroup.map 1 (AdjoinRoot.of (Polynomial.X : ℚ[X]))
        (symbol₁ (Units.mk0 (2 : ℚ) (by norm_num))) := by
    rw [symbol_single, MilnorKGroup.map_symbol₁]
    congr 1; ext; simp [AdjoinRoot.of]
  change (symbol fun _ : Fin 1 ↦ Units.mk0 (AdjoinRoot.mk (Polynomial.X : ℚ[X])
      (Polynomial.C (2 : ℚ))) hc2_ne) ≠ 0
  rw [heq]
  have hinj : Function.Injective (MilnorKGroup.map 1 (AdjoinRoot.of (Polynomial.X : ℚ[X]))) := by
    intro a b hab
    have h1 := congrArg (degreeOneMulEquiv (AdjoinRoot (Polynomial.X : ℚ[X]))).symm
      (congrArg Multiplicative.ofAdd hab)
    have h2 : ∀ x : MilnorKGroup ℚ 1,
        (degreeOneMulEquiv (AdjoinRoot (Polynomial.X : ℚ[X]))).symm
          (Multiplicative.ofAdd (MilnorKGroup.map 1 (AdjoinRoot.of Polynomial.X) x)) =
          Units.map (AdjoinRoot.of (Polynomial.X : ℚ[X]) : ℚ →* _)
            ((degreeOneMulEquiv ℚ).symm (Multiplicative.ofAdd x)) := by
      intro x
      obtain ⟨c, hc⟩ := (degreeOneAddEquiv ℚ).surjective x
      subst hc
      simp [degreeOneAddEquiv_apply]
    rw [h2 a, h2 b] at h1
    have hunit : (degreeOneMulEquiv ℚ).symm (Multiplicative.ofAdd a) =
        (degreeOneMulEquiv ℚ).symm (Multiplicative.ofAdd b) := Units.ext <|
      AdjoinRoot.coe_injective' (congrArg Units.val h1)
    exact Multiplicative.ofAdd.injective ((degreeOneMulEquiv ℚ).symm.injective hunit)
  intro h0
  have h1 : symbol₁ (Units.mk0 (2 : ℚ) (by norm_num)) = 0 := hinj (h0.trans (map_zero _).symm)
  have h2 := congrArg (degreeOneAddEquiv ℚ).symm h1
  simp only [degreeOneAddEquiv_symm_symbol₁, map_zero] at h2
  have : Units.mk0 (2 : ℚ) (by norm_num) = 1 := congrArg Additive.toMul h2
  have : (2 : ℚ) = 1 := congrArg Units.val this
  norm_num at this

end ExactSequence

end PaperLib.MilnorK
