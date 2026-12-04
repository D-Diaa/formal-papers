/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.TensorProduct.Prod
public import Mathlib.LinearAlgebra.TensorProduct.Quotient
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Regular.RegularSequence
public import TauCeti.RingTheory.Kaehler.Hypersurface
public import TauCeti.RingTheory.Syntomic.FittingIdeal
import Mathlib.RingTheory.Localization.FractionRing

/-!
# DVR regular-sequence lifting, node-smoothing Fitting criterion, and 2-term Euler characteristic

This module provides the DVR algebraic toolkit for the Hartshorne–Hirschowitz unobstructed
smoothing theorem:

1. Lifting weakly regular sequences and flat ideals from the special fiber `Q ⧸ (t)` to a local
   Noetherian ring `Q` (`isWeaklyRegular_lift_of_quotient`, `ideal_eq_of_map_quotient_eq`).
2. The node-smoothing Jacobian/Fitting ideal criterion (`mem_ideal_of_quad_add_unit_mul`,
   `map_coord_compDer_eq_of_quotient`, `algebraMap_mem_fittingIdeal_of_node_smoothing`).
3. DVR rank-difference formula (`dvr_finrank_quot_sub_ker_eq_fractionRing`) and 2-term complex
   Euler characteristic invariance and base change (`dvr_twoTerm_eulerChar_eq`,
   `dvr_twoTerm_subsingleton_of_specialFiber`).
-/

@[expose] public section

noncomputable section

open IsLocalRing KaehlerDifferential Module TensorProduct TauCeti

namespace TauCeti.AlgebraicGeometry.BrillNoetherModuli

/-! ### Section 1: Lifting regular sequences and flat ideals from `Q ⧸ (t)` to `Q` -/

/-- Auxiliary equivalence `QuotSMulTop r R ≃ₗ[R ⧸ (r)] R ⧸ (r)`. -/
private def quotSMulTopEquivQuotSpan' {R : Type*} [CommRing R] (r : R) :
    QuotSMulTop r R ≃ₗ[R ⧸ Ideal.span {r}] (R ⧸ Ideal.span {r}) :=
  (Submodule.quotEquivOfEq _ _ (by
    ext x
    simp only [Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top, true_and,
      Ideal.mem_span_singleton, dvd_iff_exists_eq_mul_right, smul_eq_mul,
      eq_comm])).extendScalarsOfSurjective
    Ideal.Quotient.mk_surjective

/-- Transfer `IsWeaklyRegular` across a ring isomorphism `e : A ≃+* B`. -/
private theorem isWeaklyRegular_of_ringEquiv :
    ∀ {A B : Type*} [CommRing A] [CommRing B] (e : A ≃+* B) (rs : List A),
      RingTheory.Sequence.IsWeaklyRegular A rs →
      RingTheory.Sequence.IsWeaklyRegular B (rs.map e)
  | _, _, _, _, _, [], _ => RingTheory.Sequence.IsWeaklyRegular.nil _ _
  | A, B, _, _, e, r :: rs, h => by
    rw [List.map_cons]
    rw [RingTheory.Sequence.isWeaklyRegular_cons_iff'] at h ⊢
    obtain ⟨hr, hrs⟩ := h
    refine ⟨?_, ?_⟩
    · intro x y hxy
      apply e.symm.injective
      apply hr
      change r * e.symm x = r * e.symm y
      apply e.injective
      simpa only [map_mul, RingEquiv.apply_symm_apply, smul_eq_mul] using hxy
    · have hmap : Ideal.span {e r} = (Ideal.span {r}).map (e : A →+* B) := by
        rw [Ideal.map_span, Set.image_singleton]
        rfl
      let eQ : (A ⧸ Ideal.span {r}) ≃+* (B ⧸ Ideal.span {e r}) :=
        Ideal.quotientEquiv (Ideal.span {r}) (Ideal.span {e r}) e hmap
      have hrsQ : RingTheory.Sequence.IsWeaklyRegular (A ⧸ Ideal.span {r})
          (rs.map (Ideal.Quotient.mk (Ideal.span {r}))) :=
        ((quotSMulTopEquivQuotSpan' r).isWeaklyRegular_congr _).1 hrs
      have hih := isWeaklyRegular_of_ringEquiv eQ _ hrsQ
      have hlist : (rs.map (Ideal.Quotient.mk (Ideal.span {r}))).map eQ =
          (rs.map e).map (Ideal.Quotient.mk (Ideal.span {e r})) := by
        rw [List.map_map, List.map_map]
        exact congrArg (fun f => List.map f rs) (funext fun a => Ideal.quotientEquiv_mk _ _ _ _ a)
      rw [hlist] at hih
      exact ((quotSMulTopEquivQuotSpan' (e r)).symm.isWeaklyRegular_congr _).1 hih
termination_by _ _ _ _ _ rs _ => rs.length
decreasing_by simp

/-- **Flatness/regular-sequence lifting criterion.**
If `Q` is a local Noetherian ring, `t ∈ 𝔪_Q` is `Q`-regular, and `G : Fin c → Q` in `𝔪_Q`
reduces modulo `(t)` to a weakly regular sequence on `Q ⧸ (t)`, then `G` is a weakly regular
sequence on `Q` AND `t` remains regular on `Q ⧸ (G)`. -/
theorem isWeaklyRegular_lift_of_quotient :
    ∀ {c : ℕ} {Q : Type*} [CommRing Q] [IsLocalRing Q] [IsNoetherianRing Q]
      {t : Q} (_ : t ∈ maximalIdeal Q) (_ : IsSMulRegular Q t)
      {G : Fin c → Q} (_ : ∀ i, G i ∈ maximalIdeal Q)
      (_ : RingTheory.Sequence.IsWeaklyRegular (Q ⧸ Ideal.span {t})
        (List.ofFn (Ideal.Quotient.mk (Ideal.span {t}) ∘ G))),
      RingTheory.Sequence.IsWeaklyRegular Q (List.ofFn G) ∧
        IsSMulRegular (Q ⧸ Ideal.span (Set.range G))
          (Ideal.Quotient.mk (Ideal.span (Set.range G)) t)
  | 0, Q, _, _, _, t, _, ht_reg, G, _, _ => by
    rw [List.ofFn_zero]
    refine ⟨RingTheory.Sequence.IsWeaklyRegular.nil Q Q, ?_⟩
    have hbot : Ideal.span (Set.range G) = ⊥ := by
      rw [Set.range_eq_empty, Ideal.span_empty]
    let e : (Q ⧸ Ideal.span (Set.range G)) ≃+* Q :=
      (Ideal.quotEquivOfEq hbot).trans (RingEquiv.quotientBot Q)
    intro x y hxy
    apply e.injective
    have hxy' : e (Ideal.Quotient.mk (Ideal.span (Set.range G)) t * x) =
        e (Ideal.Quotient.mk (Ideal.span (Set.range G)) t * y) := congrArg e hxy
    rw [map_mul, map_mul] at hxy'
    have het : e (Ideal.Quotient.mk (Ideal.span (Set.range G)) t) = t := rfl
    rw [het] at hxy'
    exact ht_reg hxy'
  | c + 1, Q, _, _, _, t, htm, ht_reg, G, hGm, hreg_mod => by
    rw [List.ofFn_succ] at hreg_mod ⊢
    rw [RingTheory.Sequence.isWeaklyRegular_cons_iff'] at hreg_mod
    obtain ⟨hreg0_mod, hreg_tail_mod⟩ := hreg_mod
    -- Step 1: `G 0` is regular on `Q` by Nakayama on its annihilator ideal `A`.
    have hreg0 : IsSMulRegular Q (G 0) := by
      let A : Ideal Q :=
        { carrier := {x : Q | G 0 * x = 0}
          add_mem' := fun {a b} ha hb => by
            have ha' : G 0 * a = 0 := ha
            have hb' : G 0 * b = 0 := hb
            change G 0 * (a + b) = 0
            rw [mul_add, ha', hb', add_zero]
          zero_mem' := by simp
          smul_mem' := fun r {x} hx => by
            have hx' : G 0 * x = 0 := hx
            change G 0 * (r * x) = 0
            rw [← mul_assoc, mul_comm (G 0) r, mul_assoc, hx', mul_zero] }
      have hA_le : A ≤ Ideal.span {t} • A := by
        intro x hx
        have hmod : Ideal.Quotient.mk (Ideal.span {t}) (G 0) *
            Ideal.Quotient.mk (Ideal.span {t}) x = 0 := by
          rw [← map_mul, hx, map_zero]
        have hx_mod : Ideal.Quotient.mk (Ideal.span {t}) x = 0 := by
          apply hreg0_mod
          simpa using hmod
        rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hx_mod
        obtain ⟨y, rfl⟩ := hx_mod
        have hyA : y ∈ A := by
          change G 0 * y = 0
          apply ht_reg
          change t * (G 0 * y) = t * 0
          rw [mul_zero, ← mul_assoc, mul_comm t (G 0), mul_assoc]
          exact hx
        exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self t) hyA
      have hA_bot : A = ⊥ :=
        Submodule.eq_bot_of_le_smul_of_le_jacobson (Ideal.span {t}) A
          (IsNoetherian.noetherian A) hA_le
          ((Ideal.span_singleton_le_iff_mem _).2
            ((IsLocalRing.ringJacobson_eq_maximalIdeal Q).symm ▸ htm))
      intro a b hab
      have hab' : G 0 * a = G 0 * b := hab
      have hsub : a - b ∈ A := by
        change G 0 * (a - b) = 0
        rw [mul_sub, hab', sub_self]
      rw [hA_bot, Ideal.mem_bot, sub_eq_zero] at hsub
      exact hsub
    -- Step 2: `t` remains regular on `Q' := Q ⧸ (G 0)`.
    let Q' := Q ⧸ Ideal.span {G 0}
    let q0 := Ideal.Quotient.mk (Ideal.span {G 0})
    have _ : Nontrivial Q' := Ideal.Quotient.nontrivial_iff.2 (ne_top_of_le_ne_top
      (maximalIdeal.isMaximal Q).ne_top ((Ideal.span_singleton_le_iff_mem _).2 (hGm 0)))
    have _ : IsLocalRing Q' := IsLocalRing.of_surjective' q0 Ideal.Quotient.mk_surjective
    have _ : IsNoetherianRing Q' := Ideal.Quotient.isNoetherianRing _
    have ht'_reg : IsSMulRegular Q' (q0 t) := by
      intro x y hxy
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
      have hsub : q0 (t * (a - b)) = 0 := by
        rw [map_mul, map_sub, mul_sub]
        exact sub_eq_zero.2 hxy
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton'] at hsub
      obtain ⟨r, hr⟩ := hsub
      have hr_mod : Ideal.Quotient.mk (Ideal.span {t}) (G 0) *
          Ideal.Quotient.mk (Ideal.span {t}) r = 0 := by
        rw [← map_mul, mul_comm, hr, map_mul,
          Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self t), zero_mul]
      have hr0 : Ideal.Quotient.mk (Ideal.span {t}) r = 0 := by
        apply hreg0_mod
        simpa using hr_mod
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hr0
      obtain ⟨r', rfl⟩ := hr0
      have hab : a - b = r' * G 0 := by
        apply ht_reg
        change t * (a - b) = t * (r' * G 0)
        rw [← hr]; ring
      rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem, hab]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
    -- Step 3: Compare `Q' ⧸ (q0 t)` with `(Q ⧸ (t)) ⧸ (mk t (G 0))` and apply IH.
    let qt := Ideal.Quotient.mk (Ideal.span {t})
    have hsup1 : Ideal.span {q0 t} = (Ideal.span {t}).map q0 := by
      rw [Ideal.map_span, Set.image_singleton]
    have hsup2 : Ideal.span {qt (G 0)} = (Ideal.span {G 0}).map qt := by
      rw [Ideal.map_span, Set.image_singleton]
    let eDouble : ((Q ⧸ Ideal.span {t}) ⧸ Ideal.span {qt (G 0)}) ≃+* (Q' ⧸ Ideal.span {q0 t}) :=
      (Ideal.quotEquivOfEq hsup2).trans <|
      (DoubleQuot.quotQuotEquivQuotSup (Ideal.span {t}) (Ideal.span {G 0})).trans <|
      (Ideal.quotEquivOfEq (sup_comm _ _)).trans <|
      (DoubleQuot.quotQuotEquivQuotSup (Ideal.span {G 0}) (Ideal.span {t})).symm.trans
      (Ideal.quotEquivOfEq hsup1.symm)
    have heDouble : ∀ x : Q,
        eDouble (Ideal.Quotient.mk (Ideal.span {qt (G 0)}) (qt x)) =
          Ideal.Quotient.mk (Ideal.span {q0 t}) (q0 x) := fun x => by
      have h1 := DoubleQuot.quotQuotEquivQuotSup_quotQuotMk (Ideal.span {t}) (Ideal.span {G 0}) x
      have h2 := DoubleQuot.quotQuotEquivQuotSup_quotQuotMk (Ideal.span {G 0}) (Ideal.span {t}) x
      simp only [eDouble, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk]
      have h1' : DoubleQuot.quotQuotEquivQuotSup (Ideal.span {t}) (Ideal.span {G 0})
          (Ideal.Quotient.mk ((Ideal.span {G 0}).map qt) (qt x)) =
          Ideal.Quotient.mk (Ideal.span {t} ⊔ Ideal.span {G 0}) x := h1
      rw [h1', Ideal.quotEquivOfEq_mk]
      have h2' : (DoubleQuot.quotQuotEquivQuotSup (Ideal.span {G 0}) (Ideal.span {t})).symm
          (Ideal.Quotient.mk (Ideal.span {G 0} ⊔ Ideal.span {t}) x) =
          Ideal.Quotient.mk ((Ideal.span {t}).map q0) (q0 x) :=
        (DoubleQuot.quotQuotEquivQuotSup (Ideal.span {G 0}) (Ideal.span {t})).symm_apply_eq.2
          h2.symm
      rw [h2', Ideal.quotEquivOfEq_mk]
    have hreg_Q0 : RingTheory.Sequence.IsWeaklyRegular
        ((Q ⧸ Ideal.span {t}) ⧸ Ideal.span {qt (G 0)})
        ((List.ofFn (fun i : Fin c => qt (G i.succ))).map
          (Ideal.Quotient.mk (Ideal.span {qt (G 0)}))) :=
      ((quotSMulTopEquivQuotSpan' (qt (G 0))).isWeaklyRegular_congr _).1 hreg_tail_mod
    have hreg_Q't : RingTheory.Sequence.IsWeaklyRegular (Q' ⧸ Ideal.span {q0 t})
        (List.ofFn (Ideal.Quotient.mk (Ideal.span {q0 t}) ∘ (q0 ∘ G ∘ Fin.succ))) := by
      have htr := isWeaklyRegular_of_ringEquiv eDouble _ hreg_Q0
      have hlist : ((List.ofFn (fun i : Fin c => qt (G i.succ))).map
          (Ideal.Quotient.mk (Ideal.span {qt (G 0)}))).map eDouble =
          List.ofFn (Ideal.Quotient.mk (Ideal.span {q0 t}) ∘ (q0 ∘ G ∘ Fin.succ)) := by
        rw [List.map_map, List.map_ofFn]
        exact congrArg List.ofFn (funext fun i => heDouble (G i.succ))
      rwa [hlist] at htr
    have ht'_m : q0 t ∈ maximalIdeal Q' := by
      rw [← map_maximalIdeal_of_surjective q0 Ideal.Quotient.mk_surjective]
      exact Ideal.mem_map_of_mem q0 htm
    have hG'_m : ∀ i : Fin c, q0 (G i.succ) ∈ maximalIdeal Q' := fun i => by
      rw [← map_maximalIdeal_of_surjective q0 Ideal.Quotient.mk_surjective]
      exact Ideal.mem_map_of_mem q0 (hGm i.succ)
    obtain ⟨hreg_tail, ht_quot_reg⟩ :=
      isWeaklyRegular_lift_of_quotient ht'_m ht'_reg hG'_m hreg_Q't
    refine ⟨?_, ?_⟩
    · refine RingTheory.Sequence.IsWeaklyRegular.cons' hreg0 ?_
      have hmap : (List.ofFn (fun i : Fin c => G i.succ)).map q0 =
          List.ofFn (q0 ∘ G ∘ Fin.succ) := by rw [List.map_ofFn]; rfl
      rw [hmap]
      exact ((quotSMulTopEquivQuotSpan' (G 0)).symm.isWeaklyRegular_congr _).1 hreg_tail
    · have hspan_eq : Ideal.span (Set.range G) =
          Ideal.span {G 0} ⊔ Ideal.span (Set.range (G ∘ Fin.succ)) := by
        rw [← Ideal.span_union]
        congr 1
        ext x
        simp only [Set.mem_range, Set.mem_union, Set.mem_singleton_iff, Function.comp_apply]
        constructor
        · rintro ⟨i, rfl⟩
          exact Fin.cases (Or.inl rfl) (fun j => Or.inr ⟨j, rfl⟩) i
        · rintro (rfl | ⟨j, rfl⟩)
          · exact ⟨0, rfl⟩
          · exact ⟨j.succ, rfl⟩
      have hmap_tail : Ideal.span (Set.range (q0 ∘ G ∘ Fin.succ)) =
          (Ideal.span (Set.range (G ∘ Fin.succ))).map q0 := by
        rw [Ideal.map_span, Set.range_comp]
      let eQuot : (Q' ⧸ Ideal.span (Set.range (q0 ∘ G ∘ Fin.succ))) ≃+*
          (Q ⧸ Ideal.span (Set.range G)) :=
        (Ideal.quotEquivOfEq hmap_tail).trans <|
        (DoubleQuot.quotQuotEquivQuotSup (Ideal.span {G 0})
          (Ideal.span (Set.range (G ∘ Fin.succ)))).trans
        (Ideal.quotEquivOfEq hspan_eq.symm)
      have heQuot_t : eQuot (Ideal.Quotient.mk _ (q0 t)) =
          Ideal.Quotient.mk (Ideal.span (Set.range G)) t := by
        have h := DoubleQuot.quotQuotEquivQuotSup_quotQuotMk (Ideal.span {G 0})
          (Ideal.span (Set.range (G ∘ Fin.succ))) t
        simp only [eQuot, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk]
        have h' : DoubleQuot.quotQuotEquivQuotSup (Ideal.span {G 0})
            (Ideal.span (Set.range (G ∘ Fin.succ)))
            (Ideal.Quotient.mk ((Ideal.span (Set.range (G ∘ Fin.succ))).map q0) (q0 t)) =
            Ideal.Quotient.mk (Ideal.span {G 0} ⊔ Ideal.span (Set.range (G ∘ Fin.succ))) t := h
        rw [h', Ideal.quotEquivOfEq_mk]
      intro x y hxy
      have hxy' : Ideal.Quotient.mk (Ideal.span (Set.range G)) t * x =
          Ideal.Quotient.mk (Ideal.span (Set.range G)) t * y := hxy
      apply eQuot.symm.injective
      apply ht_quot_reg
      apply eQuot.injective
      change eQuot (Ideal.Quotient.mk _ (q0 t) * eQuot.symm x) =
        eQuot (Ideal.Quotient.mk _ (q0 t) * eQuot.symm y)
      rw [map_mul, map_mul, heQuot_t,
        RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
      exact hxy'

/-- **Ideal equality from special-fiber equality for a `t`-torsion-free quotient.**
If `Q` is local Noetherian, `t ∈ 𝔪_Q`, `K ≤ J`, `t` is a nonzerodivisor on `Q ⧸ J`, and `K` and
`J` have the same image modulo `(t)`, then `J = K`. -/
theorem ideal_eq_of_map_quotient_eq {Q : Type*} [CommRing Q] [IsLocalRing Q] [IsNoetherianRing Q]
    {t : Q} (htm : t ∈ maximalIdeal Q) {K J : Ideal Q} (hKJ : K ≤ J)
    (htJ : IsSMulRegular (Q ⧸ J) (Ideal.Quotient.mk J t))
    (hmod : J.map (Ideal.Quotient.mk (Ideal.span {t})) =
      K.map (Ideal.Quotient.mk (Ideal.span {t}))) :
    J = K := by
  refine le_antisymm ?_ hKJ
  refine Submodule.le_of_le_smul_of_le_jacobson (I := Ideal.span {t})
    (IsNoetherian.noetherian J)
    ((Ideal.span_singleton_le_iff_mem _).2
      ((IsLocalRing.ringJacobson_eq_maximalIdeal Q).symm ▸ htm)) ?_
  intro x hx
  have hx_mod : Ideal.Quotient.mk (Ideal.span {t}) x ∈
      K.map (Ideal.Quotient.mk (Ideal.span {t})) := hmod ▸ Ideal.mem_map_of_mem _ hx
  rw [Ideal.mem_quotient_iff_mem_sup] at hx_mod
  obtain ⟨y, hy, w, hw, hyw⟩ := Submodule.mem_sup.1 hx_mod
  obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton.1 hw
  have htz : t * z ∈ J := by
    have : t * z = x - y := by linear_combination hyw
    rw [this]
    exact sub_mem hx (hKJ hy)
  have hzJ : z ∈ J := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    apply htJ
    change Ideal.Quotient.mk J t * Ideal.Quotient.mk J z = Ideal.Quotient.mk J t * 0
    rw [mul_zero, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
    exact htz
  rw [← hyw]
  exact Submodule.add_mem_sup hy (Submodule.smul_mem_smul (Ideal.mem_span_singleton_self t) hzJ)

/-! ### Section 2: Node-smoothing Jacobian criterion -/

/-- **6-line core algebraic lemma for smoothing a node.**
In a local ring `W` with `t ∈ 𝔪_W`, if `f = q + t * u` where `u` is a unit, `q ∈ (y₀, y₁)²`,
and `(y₀, y₁) ≤ K ⊔ (t)` for an ideal `K` containing `f`, then `t ∈ K`. -/
theorem mem_ideal_of_quad_add_unit_mul
    {W : Type*} [CommRing W] [IsLocalRing W] {t f q u : W} {y : Fin 2 → W} {K : Ideal W}
    (htm : t ∈ maximalIdeal W) (hfK : f ∈ K) (hf_eq : f = q + t * u) (hu : IsUnit u)
    (hq : q ∈ Ideal.span (Set.range y) ^ 2)
    (hy_le : Ideal.span (Set.range y) ≤ K ⊔ Ideal.span {t}) :
    t ∈ K := by
  have hsq : (K ⊔ Ideal.span {t}) ^ 2 ≤ K ⊔ Ideal.span {t} ^ 2 := by
    rw [pow_two, Ideal.mul_le]
    intro a ha b hb
    rcases Submodule.mem_sup.1 ha with ⟨a1, ha1, a2, ha2, rfl⟩
    rcases Submodule.mem_sup.1 hb with ⟨b1, hb1, b2, hb2, rfl⟩
    rw [add_mul, mul_add, mul_add]
    refine add_mem (add_mem (Ideal.mem_sup_left (Ideal.mul_mem_right _ K ha1))
      (Ideal.mem_sup_left (Ideal.mul_mem_right _ K ha1)))
      (add_mem (Ideal.mem_sup_left (Ideal.mul_mem_left _ _ hb1))
        (Ideal.mem_sup_right (by rw [pow_two]; exact Ideal.mul_mem_mul ha2 hb2)))
  have hq_mem : q ∈ K ⊔ Ideal.span {t} ^ 2 := by
    apply hsq
    rw [pow_two] at hq ⊢
    exact Ideal.mul_mono hy_le hy_le hq
  have htu : t * u ∈ K ⊔ Ideal.span {t} ^ 2 := by
    have : t * u = f - q := by linear_combination -hf_eq
    rw [this]
    exact sub_mem (Ideal.mem_sup_left hfK) hq_mem
  have ht_mem : t ∈ K ⊔ Ideal.span {t} ^ 2 := by
    obtain ⟨v, hv⟩ := hu.exists_right_inv
    have hmul := Ideal.mul_mem_right v _ htu
    rwa [mul_assoc, hv, mul_one] at hmul
  obtain ⟨k0, hk0, w, hw, hkw⟩ := Submodule.mem_sup.1 ht_mem
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hw
  obtain ⟨r, rfl⟩ := hw
  have hfac : t * (1 - t * r) = k0 := by linear_combination -hkw
  have hunit : IsUnit (1 - t * r) := by
    rw [← notMem_maximalIdeal]
    intro hmem
    have h1 : (1 : W) ∈ maximalIdeal W := by
      have : (1 : W) = (1 - t * r) + t * r := by ring
      rw [this]
      exact add_mem hmem (Ideal.mul_mem_right r _ htm)
    exact (maximalIdeal.isMaximal W).ne_top ((Ideal.eq_top_iff_one _).2 h1)
  obtain ⟨v, hv⟩ := hunit.exists_right_inv
  have : t = k0 * v := by
    calc t = t * ((1 - t * r) * v) := by rw [hv, mul_one]
      _ = (t * (1 - t * r)) * v := by ring
      _ = k0 * v := by rw [hfac]
  rw [this]
  exact Ideal.mul_mem_right v K hk0

/-- Partial derivatives along a basis of `Ω[W⁄R]` commute with reduction modulo `(t)` to a basis of
`Ω[W₀⁄k]`. -/
theorem map_coord_compDer_eq_of_quotient
    {R k W W₀ : Type*} [CommRing R] [CommRing k] [CommRing W] [CommRing W₀]
    [Algebra R W] [Algebra R k] [Algebra k W₀] [Algebra R W₀] [IsScalarTower R k W₀]
    (q : W →ₐ[R] W₀) {ι : Type*}
    (bW : Module.Basis ι W Ω[W⁄R]) {y : ι → W} (hbW : ∀ i, bW i = D R W (y i))
    (b₀ : Module.Basis ι W₀ Ω[W₀⁄k]) (hb₀ : ∀ i, b₀ i = D k W₀ (q (y i)))
    (j : ι) (f : W) :
    q ((bW.coord j).compDer (D R W) f) = (b₀.coord j).compDer (D k W₀) (q f) := by
  let _ : Algebra W W₀ := q.toRingHom.toAlgebra
  have _ : IsScalarTower R W W₀ := IsScalarTower.of_algebraMap_eq fun r => (q.commutes r).symm
  let δ₁ : Derivation R W W₀ :=
    (Algebra.ofId W W₀).toLinearMap.compDer ((bW.coord j).compDer (D R W))
  let δ₀ : Derivation k W₀ W₀ := (b₀.coord j).compDer (D k W₀)
  let δ₂ : Derivation R W W₀ :=
    { toFun := fun w => δ₀ (q w)
      map_add' := fun a b => by simp [δ₀]
      map_smul' := fun r a => by
        change δ₀ (q (r • a)) = r • δ₀ (q a)
        rw [map_smul, Algebra.smul_def, Algebra.smul_def, IsScalarTower.algebraMap_apply R k W₀,
          ← Algebra.smul_def, δ₀.map_smul, Algebra.smul_def,
          ← IsScalarTower.algebraMap_apply R k W₀, ← Algebra.smul_def]
      map_one_eq_zero' := by simp [δ₀]
      leibniz' := fun a b => by
        change δ₀ (q (a * b)) = a • δ₀ (q b) + b • δ₀ (q a)
        rw [map_mul, δ₀.leibniz (q a) (q b)]
        rfl }
  have hEq : δ₁.liftKaehlerDifferential = δ₂.liftKaehlerDifferential := by
    apply bW.ext
    intro i
    rw [hbW i, Derivation.liftKaehlerDifferential_comp_D, Derivation.liftKaehlerDifferential_comp_D]
    change q ((bW.coord j) (D R W (y i))) = (b₀.coord j) (D k W₀ (q (y i)))
    rw [← hbW i, ← hb₀ i]
    simp only [Module.Basis.coord_apply, Module.Basis.repr_self]
    by_cases hij : i = j <;> simp [hij]
  have hf := congrArg (fun L => L (D R W f)) hEq
  rw [Derivation.liftKaehlerDifferential_comp_D, Derivation.liftKaehlerDifferential_comp_D] at hf
  exact hf

/-- **Node-smoothing Fitting ideal criterion.**
Let `Q_R` be a local `R`-algebra with `t_Q := algebraMap R Q_R t ∈ 𝔪_{Q_R}`, equipped with
`G : Fin c → Q_R` (`G i ∈ 𝔪_{Q_R}`) and `Y : Fin 2 → Q_R` whose differentials form a basis `b`
of `Ω[Q_R⁄R]`. Let `W_R := Q_R ⧸ (G)`, and let `G' ∈ Q_R` be an equation such that:
1. `mkW G' = q + t_W * u` with `q ∈ (mkW ∘ Y)²` and `IsUnit u` in `W_R`,
2. Modulo `t_W` (via `q₀ : W_R →ₐ[R] W₀` with `ker q₀ = (t_W)`), the Jacobian ideal of `q₀ (mkW G')`
   with respect to a basis `b₀` of `Ω[W₀⁄k]` at `q₀ (mkW (Y j))` equals `(q₀ (mkW (Y j)))`.
Then **`algebraMap R (Q_R ⧸ ((G) ⊔ (G'))) t ∈ fittingIdeal _ Ω[_⁄R] 1`**! -/
theorem algebraMap_mem_fittingIdeal_of_node_smoothing
    {R k Q_R W₀ : Type*} [CommRing R] [CommRing k] [CommRing Q_R] [IsLocalRing Q_R] [CommRing W₀]
    [Algebra R Q_R] [Algebra R k] [Algebra k W₀] [Algebra R W₀] [IsScalarTower R k W₀]
    {t : R} (htm : algebraMap R Q_R t ∈ maximalIdeal Q_R)
    {c : ℕ} {G : Fin c → Q_R} (hGm : ∀ i, G i ∈ maximalIdeal Q_R)
    {Y : Fin 2 → Q_R}
    (b : Module.Basis (Fin c ⊕ Fin 2) Q_R Ω[Q_R⁄R])
    (hb : ∀ s, b s = D R Q_R (Sum.elim G Y s))
    {G' : Q_R}
    [Module.Finite (Q_R ⧸ (Ideal.span (Set.range G) ⊔ Ideal.span {G'}))
      Ω[(Q_R ⧸ (Ideal.span (Set.range G) ⊔ Ideal.span {G'}))⁄R]]
    {q u : Q_R ⧸ Ideal.span (Set.range G)}
    (hu : IsUnit u)
    (hq : q ∈ Ideal.span (Set.range (Ideal.Quotient.mk (Ideal.span (Set.range G)) ∘ Y)) ^ 2)
    (hG'_eq : Ideal.Quotient.mk (Ideal.span (Set.range G)) G' =
      q + algebraMap R (Q_R ⧸ Ideal.span (Set.range G)) t * u)
    (q₀ : (Q_R ⧸ Ideal.span (Set.range G)) →ₐ[R] W₀)
    (hq₀_surj : Function.Surjective q₀)
    (hq₀_ker : RingHom.ker (q₀ : (Q_R ⧸ Ideal.span (Set.range G)) →+* W₀) =
      Ideal.span {algebraMap R (Q_R ⧸ Ideal.span (Set.range G)) t})
    (b₀ : Module.Basis (Fin 2) W₀ Ω[W₀⁄k])
    (hb₀ : ∀ j, b₀ j = D k W₀ (q₀ (Ideal.Quotient.mk (Ideal.span (Set.range G)) (Y j))))
    (hjac₀ : Ideal.span (insert
        (q₀ (Ideal.Quotient.mk (Ideal.span (Set.range G)) G'))
        (Set.range fun j : Fin 2 =>
          (b₀.coord j).compDer (D k W₀)
            (q₀ (Ideal.Quotient.mk (Ideal.span (Set.range G)) G')))) =
      Ideal.span (Set.range fun j : Fin 2 =>
        q₀ (Ideal.Quotient.mk (Ideal.span (Set.range G)) (Y j)))) :
    let J := Ideal.span (Set.range G) ⊔ Ideal.span {G'}
    algebraMap R (Q_R ⧸ J) t ∈ fittingIdeal (Q_R ⧸ J) Ω[(Q_R ⧸ J)⁄R] 1 := by
  classical
  let Jg : Ideal Q_R := Ideal.span (Set.range G)
  let J : Ideal Q_R := Jg ⊔ Ideal.span {G'}
  let W_R := Q_R ⧸ Jg
  let mkW := Ideal.Quotient.mk Jg
  have _ : Nontrivial W_R := Ideal.Quotient.nontrivial_iff.2 (ne_top_of_le_ne_top
    (maximalIdeal.isMaximal Q_R).ne_top (Ideal.span_le.2 (Set.range_subset_iff.2 hGm)))
  have _ : IsLocalRing W_R := IsLocalRing.of_surjective' mkW Ideal.Quotient.mk_surjective
  have htW_m : algebraMap R W_R t ∈ maximalIdeal W_R := by
    rw [IsScalarTower.algebraMap_apply R Q_R W_R, Ideal.Quotient.algebraMap_eq,
      ← map_maximalIdeal_of_surjective mkW Ideal.Quotient.mk_surjective]
    exact Ideal.mem_map_of_mem mkW htm
  have hbasis_ex := TauCeti.exists_basis_kaehlerDifferential_quotient b hb
  rw [Sum.elim_comp_inl] at hbasis_ex
  obtain ⟨bW, hbW⟩ := hbasis_ex
  have hbW' : ∀ j : Fin 2, bW j = D R W_R (mkW (Y j)) := hbW
  let gW : W_R := mkW G'
  let K : Ideal W_R := Ideal.span (insert gW (Set.range fun j : Fin 2 =>
    (bW.coord j).compDer (D R W_R) gW))
  have hK_map : K.map (q₀ : W_R →+* W₀) =
      (Ideal.span (Set.range (mkW ∘ Y))).map (q₀ : W_R →+* W₀) := by
    rw [Ideal.map_span, Ideal.map_span, Set.image_insert_eq, ← Set.range_comp, ← Set.range_comp]
    have hfun : (fun j : Fin 2 => q₀ ((bW.coord j).compDer (D R W_R) gW)) =
        (fun j : Fin 2 => (b₀.coord j).compDer (D k W₀) (q₀ gW)) := funext fun j =>
      map_coord_compDer_eq_of_quotient q₀ bW hbW' b₀ hb₀ j gW
    simpa only [AlgHom.coe_toRingHom, Function.comp_def, hfun] using hjac₀
  have hy_le : Ideal.span (Set.range (mkW ∘ Y)) ≤ K ⊔ Ideal.span {algebraMap R W_R t} := by
    have h1 := congrArg (Ideal.comap (q₀ : W_R →+* W₀)) hK_map
    rw [Ideal.comap_map_of_surjective' (q₀ : W_R →+* W₀) hq₀_surj,
      Ideal.comap_map_of_surjective' (q₀ : W_R →+* W₀) hq₀_surj, hq₀_ker] at h1
    exact le_sup_left.trans h1.symm.le
  have htW_K : algebraMap R W_R t ∈ K :=
    mem_ideal_of_quad_add_unit_mul htW_m (Ideal.subset_span (Set.mem_insert _ _))
      hG'_eq hu hq hy_le
  have _ : Module.Finite (W_R ⧸ Ideal.span {gW}) Ω[(W_R ⧸ Ideal.span {gW})⁄R] := by
    have _ : Module.Finite (W_R ⧸ Ideal.span {gW}) ((W_R ⧸ Ideal.span {gW}) ⊗[W_R] Ω[W_R⁄R]) :=
      Module.Finite.of_basis (Algebra.TensorProduct.basis (W_R ⧸ Ideal.span {gW}) bW)
    exact Module.Finite.of_surjective (KaehlerDifferential.mapBaseChange R W_R _)
      (KaehlerDifferential.mapBaseChange_surjective R W_R _ Ideal.Quotient.mk_surjective)
  have hcomap := TauCeti.comap_fittingIdeal_kaehlerDifferential_quotient_span_singleton gW bW
  have ht_fittW : algebraMap R (W_R ⧸ Ideal.span {gW}) t ∈
      fittingIdeal (W_R ⧸ Ideal.span {gW}) Ω[(W_R ⧸ Ideal.span {gW})⁄R] 1 := by
    rw [IsScalarTower.algebraMap_apply R W_R (W_R ⧸ Ideal.span {gW}),
      Ideal.Quotient.algebraMap_eq]
    have hmem : algebraMap R W_R t ∈
        (fittingIdeal (W_R ⧸ Ideal.span {gW}) Ω[(W_R ⧸ Ideal.span {gW})⁄R] 1).comap
          (Ideal.Quotient.mk (Ideal.span {gW})) := by
      rw [show (1 : ℕ) = Fintype.card (Fin 2) - 1 by norm_num, hcomap]
      simpa [K] using htW_K
    exact hmem
  have hmap_gW : Ideal.span {gW} = (Ideal.span {G'}).map (Ideal.Quotient.mkₐ R Jg) := by
    rw [Ideal.map_span, Set.image_singleton]; rfl
  let e : (W_R ⧸ Ideal.span {gW}) ≃ₐ[R] (Q_R ⧸ J) :=
    (Ideal.quotientEquivAlgOfEq R hmap_gW).trans
      (DoubleQuot.quotQuotEquivQuotSupₐ R Jg (Ideal.span {G'}))
  change algebraMap R (Q_R ⧸ J) t ∈ fittingIdeal (Q_R ⧸ J) Ω[(Q_R ⧸ J)⁄R] 1
  rw [fittingIdeal_kaehlerDifferential_eq_map_algEquiv e 1, ← e.commutes t]
  exact Ideal.mem_map_of_mem _ ht_fittW

/-! ### Section 3: DVR rank-difference and 2-term complex Euler characteristic invariance -/

/-- Canonical `(R ⧸ maximalIdeal R)`-module structure on an `R`-module killed by
`maximalIdeal R`. -/
abbrev quotMaximalModuleOfKill {R M : Type*} [CommRing R] [IsLocalRing R]
    [AddCommGroup M] [Module R M]
    (hkill : ∀ r ∈ maximalIdeal R, ∀ x : M, r • x = 0) :
    Module (R ⧸ maximalIdeal R) M :=
  let φ : (R ⧸ maximalIdeal R) →+* AddMonoid.End M :=
    Ideal.Quotient.lift (maximalIdeal R)
      { toFun := fun r =>
          { toFun := fun x => r • x
            map_zero' := smul_zero r
            map_add' := smul_add r }
        map_one' := AddMonoidHom.ext fun x => one_smul R x
        map_mul' := fun a b => AddMonoidHom.ext fun x => mul_smul a b x
        map_zero' := AddMonoidHom.ext fun x => zero_smul R x
        map_add' := fun a b => AddMonoidHom.ext fun x => add_smul a b x }
      (fun r hr => AddMonoidHom.ext fun x => hkill r hr x)
  { smul := fun a x => φ a x
    one_smul := fun x => by change φ 1 x = x; rw [map_one]; rfl
    mul_smul := fun a b x => by change φ (a * b) x = φ a (φ b x); rw [map_mul]; rfl
    smul_zero := fun a => (φ a).map_zero
    smul_add := fun a x y => (φ a).map_add x y
    add_smul := fun a b x => by change φ (a + b) x = φ a x + φ b x; rw [map_add]; rfl
    zero_smul := fun x => by change φ 0 x = 0; rw [map_zero]; rfl }

/-- Over a DVR `(R, t)`, any `R`-module killed by `t` is killed by `maximalIdeal R`. -/
lemma killMaximal_of_smul_uniformizer {R M : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {t : R} (ht : Irreducible t)
    [AddCommGroup M] [Module R M] (hzero : ∀ x : M, t • x = 0) :
    ∀ r ∈ maximalIdeal R, ∀ x : M, r • x = 0 := by
  have hmax : maximalIdeal R = Ideal.span {t} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer t).1 ht
  intro r hr x
  rw [hmax, Ideal.mem_span_singleton'] at hr
  obtain ⟨s, rfl⟩ := hr
  rw [mul_smul, hzero x, smul_zero]

/-- In a DVR `(R, t)`, `maximalIdeal R • ⊤ = range (lsmul R M t)`. -/
lemma maximalIdeal_smul_top_eq_range_lsmul {R M : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {t : R} (ht : Irreducible t)
    [AddCommGroup M] [Module R M] :
    (maximalIdeal R • (⊤ : Submodule R M)) = LinearMap.range (LinearMap.lsmul R M t) := by
  have hmax : maximalIdeal R = Ideal.span {t} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer t).1 ht
  rw [hmax]
  refine le_antisymm ?_ ?_
  · rw [Submodule.smul_le]
    intro r hr x _
    rw [Ideal.mem_span_singleton'] at hr
    obtain ⟨s, rfl⟩ := hr
    exact ⟨s • x, by change t • (s • x) = (s * t) • x; rw [mul_comm, mul_smul]⟩
  · rintro _ ⟨y, rfl⟩
    exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self t) Submodule.mem_top

/-- For a finitely generated `R`-module `T` over a DVR `(R, t)` killed by `t ^ N`,
`finrank_κ (T ⧸ 𝔪 • ⊤) = finrank_κ (ker (· t on T))`. -/
theorem dvr_finrank_torsion_quot_eq_ker
    {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {t : R} (ht : Irreducible t) :
    ∀ (N : ℕ) {T : Type*} [AddCommGroup T] [Module R T] [Module.Finite R T]
      (_ : ∀ x : T, (t ^ N) • x = 0),
      let _ : Module (R ⧸ maximalIdeal R) (LinearMap.ker (LinearMap.lsmul R T t)) :=
        quotMaximalModuleOfKill (killMaximal_of_smul_uniformizer ht fun x => by
          ext; exact x.2)
      finrank (R ⧸ maximalIdeal R) (T ⧸ (maximalIdeal R • (⊤ : Submodule R T))) =
        finrank (R ⧸ maximalIdeal R) (LinearMap.ker (LinearMap.lsmul R T t))
  | 0, T, _, _, _, hkill => by
    intro
    have _ : Subsingleton T := ⟨fun x y => by
      have hx := hkill x; have hy := hkill y
      simp only [pow_zero, one_smul] at hx hy
      rw [hx, hy]⟩
    have _ : Subsingleton (T ⧸ (maximalIdeal R • (⊤ : Submodule R T))) :=
      Submodule.Quotient.subsingleton_iff.2 (Subsingleton.elim _ _)
    have _ : Subsingleton (LinearMap.ker (LinearMap.lsmul R T t)) := inferInstance
    rw [Module.finrank_zero_of_subsingleton, Module.finrank_zero_of_subsingleton]
  | N + 1, T, _, _, _, hkill => by
    intro
    let κ := R ⧸ maximalIdeal R
    let _ : Field κ := Ideal.Quotient.field (maximalIdeal R)
    let _ : Module κ (LinearMap.ker (LinearMap.lsmul R T t)) :=
      quotMaximalModuleOfKill (killMaximal_of_smul_uniformizer ht fun x => by
        ext; exact x.2)
    have _ : IsScalarTower R κ (LinearMap.ker (LinearMap.lsmul R T t)) :=
      IsScalarTower.of_algebraMap_smul fun r x => rfl
    let S : Submodule R T := LinearMap.range (LinearMap.lsmul R T t)
    have _ : Module.Finite R S := Module.Finite.of_surjective
      (LinearMap.rangeRestrict (LinearMap.lsmul R T t))
      (LinearMap.surjective_rangeRestrict _)
    have hSkill : ∀ y : S, (t ^ N) • y = 0 := fun ⟨y, x, hx⟩ => by
      ext
      change (t ^ N) • y = 0
      rw [← hx, LinearMap.lsmul_apply, ← mul_smul, ← pow_succ]
      exact hkill x
    let _ : Module κ (LinearMap.ker (LinearMap.lsmul R S t)) :=
      quotMaximalModuleOfKill (killMaximal_of_smul_uniformizer ht fun x => Subtype.ext x.2)
    have _ : IsScalarTower R κ (LinearMap.ker (LinearMap.lsmul R S t)) :=
      IsScalarTower.of_algebraMap_smul fun r x => rfl
    have hIH := dvr_finrank_torsion_quot_eq_ker ht N hSkill
    have _ : Module.Finite κ (T ⧸ (maximalIdeal R • (⊤ : Submodule R T))) :=
      Module.Finite.of_restrictScalars_finite R _ _
    have _ : Module.Finite κ (S ⧸ (maximalIdeal R • (⊤ : Submodule R S))) :=
      Module.Finite.of_restrictScalars_finite R _ _
    have _ : Module.Finite R (LinearMap.ker (LinearMap.lsmul R T t)) :=
      Module.Finite.iff_fg.2 (IsNoetherian.noetherian _)
    have _ : Module.Finite κ (LinearMap.ker (LinearMap.lsmul R T t)) :=
      Module.Finite.of_restrictScalars_finite R _ _
    -- Map `α : ker (· t on T) →ₗ[κ] T ⧸ 𝔪 • ⊤`.
    let αR : LinearMap.ker (LinearMap.lsmul R T t) →ₗ[R]
        (T ⧸ (maximalIdeal R • (⊤ : Submodule R T))) :=
      (maximalIdeal R • (⊤ : Submodule R T)).mkQ.comp
        (LinearMap.ker (LinearMap.lsmul R T t)).subtype
    let α : LinearMap.ker (LinearMap.lsmul R T t) →ₗ[κ]
        (T ⧸ (maximalIdeal R • (⊤ : Submodule R T))) :=
      αR.extendScalarsOfSurjective Ideal.Quotient.mk_surjective
    -- `ker α ≃ₗ[κ] ker (· t on S)`.
    let eKerR : LinearMap.ker α →ₗ[R] LinearMap.ker (LinearMap.lsmul R S t) :=
      { toFun := fun ⟨⟨x, hx⟩, hα⟩ =>
          have hxS : x ∈ S := by
            dsimp only [S]
            rw [← maximalIdeal_smul_top_eq_range_lsmul ht]
            exact (Submodule.Quotient.mk_eq_zero _).1 hα
          ⟨⟨x, hxS⟩, by ext; exact hx⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have heKer_bij : Function.Bijective eKerR := by
      constructor
      · intro ⟨⟨x₁, _⟩, _⟩ ⟨⟨x₂, _⟩, _⟩ h
        have hx : x₁ = x₂ := congrArg (fun z => (z.1 : T)) h
        subst hx; rfl
      · rintro ⟨⟨x, hxS⟩, htx⟩
        have htx' : t • x = 0 := congrArg Subtype.val htx
        have hxM : x ∈ maximalIdeal R • (⊤ : Submodule R T) := by
          rwa [maximalIdeal_smul_top_eq_range_lsmul ht]
        exact ⟨⟨⟨x, htx'⟩, (Submodule.Quotient.mk_eq_zero _).2 hxM⟩, rfl⟩
    let eKer : LinearMap.ker α ≃ₗ[κ] LinearMap.ker (LinearMap.lsmul R S t) :=
      (LinearEquiv.ofBijective eKerR heKer_bij).extendScalarsOfSurjective
        Ideal.Quotient.mk_surjective
    -- Map `β : T ⧸ 𝔪 • ⊤ →ₗ[κ] S ⧸ 𝔪 • ⊤` sending `[x] ↦ [t • x]`.
    let β0 : T →ₗ[R] (S ⧸ (maximalIdeal R • (⊤ : Submodule R S))) :=
      (maximalIdeal R • (⊤ : Submodule R S)).mkQ.comp
        (LinearMap.rangeRestrict (LinearMap.lsmul R T t))
    have hβ0_ker : maximalIdeal R • (⊤ : Submodule R T) ≤ LinearMap.ker β0 := by
      rw [maximalIdeal_smul_top_eq_range_lsmul ht]
      rintro _ ⟨y, rfl⟩
      rw [LinearMap.mem_ker]
      change Submodule.Quotient.mk (⟨t • (t • y), ⟨t • y, rfl⟩⟩ : S) = 0
      rw [Submodule.Quotient.mk_eq_zero, maximalIdeal_smul_top_eq_range_lsmul ht]
      exact ⟨⟨t • y, ⟨y, rfl⟩⟩, rfl⟩
    let βR : (T ⧸ (maximalIdeal R • (⊤ : Submodule R T))) →ₗ[R]
        (S ⧸ (maximalIdeal R • (⊤ : Submodule R S))) :=
      Submodule.liftQ (maximalIdeal R • (⊤ : Submodule R T)) β0 hβ0_ker
    let β : (T ⧸ (maximalIdeal R • (⊤ : Submodule R T))) →ₗ[κ]
        (S ⧸ (maximalIdeal R • (⊤ : Submodule R S))) :=
      βR.extendScalarsOfSurjective Ideal.Quotient.mk_surjective
    have hβ_surj : Function.Surjective β := fun q => by
      obtain ⟨⟨y, x, rfl⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      exact ⟨Submodule.Quotient.mk x, rfl⟩
    have hβ_ker : LinearMap.ker β = LinearMap.range α := by
      ext q
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      constructor
      · intro hq
        change Submodule.Quotient.mk (⟨t • x, ⟨x, rfl⟩⟩ : S) = 0 at hq
        rw [Submodule.Quotient.mk_eq_zero, maximalIdeal_smul_top_eq_range_lsmul ht] at hq
        obtain ⟨⟨y, hyS⟩, hty⟩ := hq
        have htxy : t • (x - y) = 0 := by
          have hy' : t • y = t • x := congrArg Subtype.val hty
          rw [smul_sub, hy', sub_self]
        refine ⟨⟨x - y, htxy⟩, ?_⟩
        change Submodule.Quotient.mk (x - y) = Submodule.Quotient.mk x
        rw [Submodule.Quotient.eq, sub_sub_cancel_left, neg_mem_iff,
          maximalIdeal_smul_top_eq_range_lsmul ht]
        exact hyS
      · rintro ⟨⟨z, hz⟩, hzx⟩
        change Submodule.Quotient.mk z = Submodule.Quotient.mk x at hzx
        rw [Submodule.Quotient.eq, maximalIdeal_smul_top_eq_range_lsmul ht] at hzx
        obtain ⟨w, hw⟩ := hzx
        change Submodule.Quotient.mk (⟨t • x, ⟨x, rfl⟩⟩ : S) = 0
        rw [Submodule.Quotient.mk_eq_zero, maximalIdeal_smul_top_eq_range_lsmul ht]
        refine ⟨⟨-(t • w), ⟨-w, by simp⟩⟩, ?_⟩
        ext
        change t • (-(t • w)) = t • x
        have hxw : x = z - t • w := by
          have hw' : z - x = t • w := hw.symm
          rw [← hw', sub_sub_cancel]
        have hz' : t • z = 0 := hz
        rw [hxw, smul_sub, hz', zero_sub, smul_neg]
    have hα_rn := LinearMap.finrank_range_add_finrank_ker α
    have hβ_rn := LinearMap.finrank_range_add_finrank_ker β
    rw [LinearMap.range_eq_top.2 hβ_surj, finrank_top, hβ_ker] at hβ_rn
    rw [eKer.finrank_eq, ← hIH] at hα_rn
    dsimp only [κ] at hα_rn hβ_rn
    omega

/-- **DVR rank-difference formula.**
For any finitely generated module `M` over a discrete valuation ring `R` with uniformizer `t`,
residue field `κ = R ⧸ maximalIdeal R`, and fraction field `K`:
`dim_κ (M ⧸ 𝔪 M) - dim_κ (ker (· t on M)) = dim_K (K ⊗_R M)`. -/
theorem dvr_finrank_quot_sub_ker_eq_fractionRing
    {R M : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {t : R} (ht : Irreducible t) [AddCommGroup M] [Module R M] [Module.Finite R M] :
    let _ : Module (R ⧸ maximalIdeal R) (LinearMap.ker (LinearMap.lsmul R M t)) :=
      quotMaximalModuleOfKill (killMaximal_of_smul_uniformizer ht fun x => by
        ext; exact x.2)
    (finrank (R ⧸ maximalIdeal R) (M ⧸ (maximalIdeal R • (⊤ : Submodule R M))) : ℤ) -
      (finrank (R ⧸ maximalIdeal R) (LinearMap.ker (LinearMap.lsmul R M t)) : ℤ) =
    (finrank (FractionRing R) (FractionRing R ⊗[R] M) : ℤ) := by
  classical
  intro
  let κ := R ⧸ maximalIdeal R
  let _ : Field κ := Ideal.Quotient.field (maximalIdeal R)
  let K := FractionRing R
  let _ : Module κ (LinearMap.ker (LinearMap.lsmul R M t)) :=
    quotMaximalModuleOfKill (killMaximal_of_smul_uniformizer ht fun x => by
      ext; exact x.2)
  have _ : IsScalarTower R κ (LinearMap.ker (LinearMap.lsmul R M t)) :=
    IsScalarTower.of_algebraMap_smul fun r x => rfl
  -- Split `M ≃ₗ[R] T × F` where `T` is torsion and `F = M ⧸ T` is finite free.
  let T : Submodule R M := Submodule.torsion R M
  let F := M ⧸ T
  have _ : Module.Finite R T := Module.Finite.iff_fg.2 (IsNoetherian.noetherian T)
  have _ : Module.Finite R F := Module.Finite.of_surjective T.mkQ T.mkQ_surjective
  have _ : IsTorsionFree R F := by
    rw [Module.isTorsionFree_iff_smul_eq_zero]
    intro r x hrx
    by_cases hr : r = 0
    · exact Or.inl hr
    · right
      obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hrx
      rw [Submodule.Quotient.mk_eq_zero]
      obtain ⟨⟨s, hs0⟩, hs⟩ := hrx
      refine ⟨⟨s * r, mul_mem hs0 (mem_nonZeroDivisors_of_ne_zero hr)⟩, ?_⟩
      change (s * r) • m = 0
      rw [mul_smul]
      exact hs
  have _ : Module.Free R F := Module.free_of_finite_type_torsion_free'
  have _ : Module.Projective R F := Module.Projective.of_free
  obtain ⟨s, hs⟩ := Module.projective_lifting_property T.mkQ LinearMap.id T.mkQ_surjective
  let eSplit : M ≃ₗ[R] T × F :=
    { toFun := fun m => (⟨m - s (T.mkQ m), by
          rw [← Submodule.Quotient.mk_eq_zero]
          change T.mkQ (m - s (T.mkQ m)) = 0
          rw [map_sub, show T.mkQ (s (T.mkQ m)) = T.mkQ m from congrArg (fun f => f (T.mkQ m)) hs,
            sub_self]⟩,
        T.mkQ m)
      invFun := fun p => p.1.1 + s p.2
      left_inv := fun m => by simp [sub_add_cancel]
      right_inv := fun ⟨⟨x, hx⟩, y⟩ => by
        have hsy : T.mkQ (x + s y) = y := by
          rw [map_add, show T.mkQ x = 0 from (Submodule.Quotient.mk_eq_zero T).2 hx, zero_add]
          exact congrArg (fun f => f y) hs
        ext
        · change x + s y - s (T.mkQ (x + s y)) = x
          rw [hsy, add_sub_cancel_right]
        · exact hsy
      map_add' := fun a b => by
        ext
        · simp [sub_add_sub_comm]
        · simp
      map_smul' := fun r a => by
        ext
        · simp [smul_sub]
        · simp }
  -- `T` is killed by `t ^ N` for some `N`.
  obtain ⟨G, hG⟩ := Module.Finite.fg_top (R := R) (M := T)
  have hkill_g : ∀ g ∈ G, ∃ n : ℕ, (t ^ n) • g = 0 := fun g _ => by
    obtain ⟨⟨r, hr0⟩, hrg⟩ := g.2
    have hr_ne : r ≠ 0 := nonZeroDivisors.ne_zero hr0
    obtain ⟨n, u, hru⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hr_ne ht
    refine ⟨n, ?_⟩
    ext
    change (t ^ n) • g.1 = 0
    have h1 : ((u : R) * t ^ n) • g.1 = 0 := by rw [← hru]; exact hrg
    rw [mul_smul] at h1
    exact (u.isUnit.smul_eq_zero).1 h1
  choose nG hnG using hkill_g
  let N := G.attach.sum (fun g => nG g.1 g.2)
  have hTkill : ∀ x : T, (t ^ N) • x = 0 := by
    intro x
    have hx : x ∈ Submodule.span R (G : Set T) := hG.symm ▸ Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem g hg =>
      have hle : nG g hg ≤ N :=
        Finset.single_le_sum (f := fun y : {y // y ∈ G} => nG y.1 y.2)
          (fun _ _ => Nat.zero_le _) (Finset.mem_attach G ⟨g, hg⟩)
      rw [← Nat.sub_add_cancel hle, pow_add, mul_smul, hnG g hg, smul_zero]
    | zero => exact smul_zero _
    | add a b _ _ ha hb => rw [smul_add, ha, hb, add_zero]
    | smul r a _ ha => rw [smul_comm, ha, smul_zero]
  -- `K ⊗[R] T = 0` since `t ^ N` is a unit in `K`.
  have hKT_sub : Subsingleton (K ⊗[R] T) := by
    refine ⟨fun a b => ?_⟩
    suffices h0 : ∀ z : K ⊗[R] T, z = 0 by rw [h0 a, h0 b]
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul c x =>
      have ht_ne : algebraMap R K t ≠ 0 := fun h =>
        ht.ne_zero (FaithfulSMul.algebraMap_injective R K (by simpa using h))
      have htN_ne : algebraMap R K (t ^ N) ≠ 0 := by
        rw [map_pow]
        exact pow_ne_zero N ht_ne
      calc c ⊗ₜ[R] x = (c * (algebraMap R K (t ^ N))⁻¹ * algebraMap R K (t ^ N)) ⊗ₜ[R] x := by
            rw [mul_assoc, inv_mul_cancel₀ htN_ne, mul_one]
        _ = (c * (algebraMap R K (t ^ N))⁻¹) ⊗ₜ[R] ((t ^ N) • x) := by
            rw [mul_comm _ (algebraMap R K (t ^ N)), ← Algebra.smul_def, smul_tmul]
        _ = 0 := by rw [hTkill x, TensorProduct.tmul_zero]
    | add x y hx hy => rw [hx, hy, add_zero]
  -- Compare `ker (· t on M)` with `ker (· t on T)`.
  let _ : Module κ (LinearMap.ker (LinearMap.lsmul R T t)) :=
    quotMaximalModuleOfKill (killMaximal_of_smul_uniformizer ht fun x => Subtype.ext x.2)
  have _ : IsScalarTower R κ (LinearMap.ker (LinearMap.lsmul R T t)) :=
    IsScalarTower.of_algebraMap_smul fun r x => rfl
  let eKerR : LinearMap.ker (LinearMap.lsmul R M t) →ₗ[R] LinearMap.ker (LinearMap.lsmul R T t) :=
    { toFun := fun ⟨m, hm⟩ => ⟨(eSplit m).1, by
        have hm' : t • m = 0 := hm
        have h1 : t • eSplit m = 0 := by rw [← map_smul, hm', map_zero]
        exact congrArg Prod.fst h1⟩
      map_add' := fun a b => by ext; simp
      map_smul' := fun r a => by ext; simp }
  have heKer_bij : Function.Bijective eKerR := by
    constructor
    · intro ⟨m₁, hm₁⟩ ⟨m₂, hm₂⟩ h
      have hfst : (eSplit m₁).1 = (eSplit m₂).1 := congrArg Subtype.val h
      have hsnd1 : (eSplit m₁).2 = 0 := by
        have hm1' : t • m₁ = 0 := hm₁
        have ht2 : t • (eSplit m₁).2 = 0 :=
          congrArg Prod.snd (show t • eSplit m₁ = 0 by rw [← map_smul, hm1', map_zero])
        exact (smul_eq_zero.1 ht2).resolve_left ht.ne_zero
      have hsnd2 : (eSplit m₂).2 = 0 := by
        have hm2' : t • m₂ = 0 := hm₂
        have ht2 : t • (eSplit m₂).2 = 0 :=
          congrArg Prod.snd (show t • eSplit m₂ = 0 by rw [← map_smul, hm2', map_zero])
        exact (smul_eq_zero.1 ht2).resolve_left ht.ne_zero
      ext
      exact eSplit.injective (Prod.ext hfst (hsnd1.trans hsnd2.symm))
    · rintro ⟨x, hx⟩
      refine ⟨⟨eSplit.symm (x, 0), ?_⟩, ?_⟩
      · change t • eSplit.symm (x, 0) = 0
        rw [← map_smul]
        have h0 : t • ((x, (0 : F)) : T × F) = 0 := Prod.ext hx (smul_zero t)
        rw [h0, map_zero]
      · ext
        simp [eKerR]
  let eKer : LinearMap.ker (LinearMap.lsmul R M t) ≃ₗ[κ] LinearMap.ker (LinearMap.lsmul R T t) :=
    (LinearEquiv.ofBijective eKerR heKer_bij).extendScalarsOfSurjective
      Ideal.Quotient.mk_surjective
  -- Compare `M ⧸ 𝔪 • ⊤` with `(T ⧸ 𝔪 • ⊤) × (F ⧸ 𝔪 • ⊤)`.
  let eQuotR : (M ⧸ (maximalIdeal R • (⊤ : Submodule R M))) ≃ₗ[R]
      (T ⧸ (maximalIdeal R • (⊤ : Submodule R T))) ×
        (F ⧸ (maximalIdeal R • (⊤ : Submodule R F))) :=
    (TensorProduct.quotTensorEquivQuotSMul M (maximalIdeal R)).symm.trans <|
      (LinearEquiv.lTensor κ eSplit).trans <|
      (TensorProduct.prodRight R R κ T F).trans <|
      LinearEquiv.prodCongr (TensorProduct.quotTensorEquivQuotSMul T (maximalIdeal R))
        (TensorProduct.quotTensorEquivQuotSMul F (maximalIdeal R))
  let eQuotκ : (M ⧸ (maximalIdeal R • (⊤ : Submodule R M))) ≃ₗ[κ]
      (T ⧸ (maximalIdeal R • (⊤ : Submodule R T))) ×
        (F ⧸ (maximalIdeal R • (⊤ : Submodule R F))) :=
    eQuotR.extendScalarsOfSurjective Ideal.Quotient.mk_surjective
  -- Compare `K ⊗[R] M` with `K ⊗[R] F`.
  let eK : (K ⊗[R] M) ≃ₗ[K] (K ⊗[R] F) :=
    (AlgebraTensorModule.congr (LinearEquiv.refl K K) eSplit).trans <|
    (TensorProduct.prodRight R K K T F).trans <|
    { toFun := Prod.snd
      invFun := fun y => (0, y)
      left_inv := fun p => Prod.ext (Subsingleton.elim _ _) rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  -- For free `F`, `finrank_κ (F ⧸ 𝔪 • ⊤) = finrank R F = finrank_K (K ⊗[R] F)`.
  let bF := Module.Free.chooseBasis R F
  let eFκ : (κ ⊗[R] F) ≃ₗ[κ] (F ⧸ (maximalIdeal R • (⊤ : Submodule R F))) :=
    (TensorProduct.quotTensorEquivQuotSMul F (maximalIdeal R)).extendScalarsOfSurjective
      Ideal.Quotient.mk_surjective
  have hFκ : finrank κ (F ⧸ (maximalIdeal R • (⊤ : Submodule R F))) =
      Fintype.card (Module.Free.ChooseBasisIndex R F) := by
    rw [← eFκ.finrank_eq, Module.finrank_eq_card_basis (Algebra.TensorProduct.basis κ bF)]
  have hFK : finrank K (K ⊗[R] F) = Fintype.card (Module.Free.ChooseBasisIndex R F) :=
    Module.finrank_eq_card_basis (Algebra.TensorProduct.basis K bF)
  have _ : Module.Finite κ (T ⧸ (maximalIdeal R • (⊤ : Submodule R T))) :=
    Module.Finite.of_restrictScalars_finite R _ _
  have _ : Module.Finite κ (F ⧸ (maximalIdeal R • (⊤ : Submodule R F))) :=
    Module.Finite.of_restrictScalars_finite R _ _
  have hT_eq := dvr_finrank_torsion_quot_eq_ker ht N hTkill
  rw [eQuotκ.finrank_eq, Module.finrank_prod, eKer.finrank_eq, eK.finrank_eq, hFκ, hFK, hT_eq]
  dsimp only [κ]
  omega

/-- Reduction modulo `maximalIdeal R` of an `R`-linear map `d : C0 →ₗ[R] C1`. -/
def redModMaximal {R C0 C1 : Type*} [CommRing R] [IsLocalRing R]
    [AddCommGroup C0] [Module R C0] [AddCommGroup C1] [Module R C1]
    (d : C0 →ₗ[R] C1) :
    (C0 ⧸ (maximalIdeal R • (⊤ : Submodule R C0))) →ₗ[R ⧸ maximalIdeal R]
      (C1 ⧸ (maximalIdeal R • (⊤ : Submodule R C1))) :=
  (Submodule.mapQ (maximalIdeal R • (⊤ : Submodule R C0))
    (maximalIdeal R • (⊤ : Submodule R C1)) d (by
      rw [← Submodule.map_le_iff_le_comap, Submodule.map_smul'', Submodule.map_top]
      exact Submodule.smul_mono le_rfl le_top)).extendScalarsOfSurjective
    Ideal.Quotient.mk_surjective

/-- **Euler characteristic invariance for 2-term complexes over a DVR.**
Let `d : C0 →ₗ[R] C1` be an `R`-linear map between `t`-torsion-free modules over a DVR `(R, t)`
with finitely generated `H⁰ = ker d` and `H¹ = C1 ⧸ range d`. Let `d̄` be the reduction of `d`
modulo `𝔪_R`. Then:
`dim_κ (ker d̄) - dim_κ (coker d̄) = dim_K (K ⊗_R ker d) - dim_K (K ⊗_R (C1 ⧸ range d))`. -/
theorem dvr_twoTerm_eulerChar_eq
    {R C0 C1 : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {t : R} (ht : Irreducible t)
    [AddCommGroup C0] [Module R C0] [AddCommGroup C1] [Module R C1]
    (hC0 : IsSMulRegular C0 t) (hC1 : IsSMulRegular C1 t)
    (d : C0 →ₗ[R] C1)
    [Module.Finite R (LinearMap.ker d)] [Module.Finite R (C1 ⧸ LinearMap.range d)] :
    (finrank (R ⧸ maximalIdeal R) (LinearMap.ker (redModMaximal d)) : ℤ) -
      (finrank (R ⧸ maximalIdeal R)
        ((C1 ⧸ (maximalIdeal R • (⊤ : Submodule R C1))) ⧸ LinearMap.range (redModMaximal d)) : ℤ) =
    (finrank (FractionRing R) (FractionRing R ⊗[R] LinearMap.ker d) : ℤ) -
      (finrank (FractionRing R) (FractionRing R ⊗[R] (C1 ⧸ LinearMap.range d)) : ℤ) := by
  classical
  let κ := R ⧸ maximalIdeal R
  let _ : Field κ := Ideal.Quotient.field (maximalIdeal R)
  let K := FractionRing R
  let H0 := LinearMap.ker d
  let H1 := C1 ⧸ LinearMap.range d
  let _ : Module κ (LinearMap.ker (LinearMap.lsmul R H1 t)) :=
    quotMaximalModuleOfKill (killMaximal_of_smul_uniformizer ht fun x => by
      ext; exact x.2)
  have _ : IsScalarTower R κ (LinearMap.ker (LinearMap.lsmul R H1 t)) :=
    IsScalarTower.of_algebraMap_smul fun r x => rfl
  let _ : Module κ (LinearMap.ker (LinearMap.lsmul R H0 t)) :=
    quotMaximalModuleOfKill (killMaximal_of_smul_uniformizer ht fun x => Subtype.ext x.2)
  -- Step 1: `coker d̄ ≃ₗ[κ] H1 ⧸ 𝔪 • ⊤`.
  let φ1R : (C1 ⧸ (maximalIdeal R • (⊤ : Submodule R C1))) →ₗ[R]
      (H1 ⧸ (maximalIdeal R • (⊤ : Submodule R H1))) :=
    Submodule.mapQ (maximalIdeal R • (⊤ : Submodule R C1))
      (maximalIdeal R • (⊤ : Submodule R H1)) (LinearMap.range d).mkQ (by
        rw [← Submodule.map_le_iff_le_comap, Submodule.map_smul'', Submodule.map_top,
          Submodule.range_mkQ])
  have hφ1_ker : LinearMap.ker φ1R = (LinearMap.range (redModMaximal d)).restrictScalars R := by
    ext q
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    change Submodule.Quotient.mk (Submodule.Quotient.mk y : H1) = 0 ↔
      Submodule.Quotient.mk y ∈ LinearMap.range (redModMaximal d)
    rw [Submodule.Quotient.mk_eq_zero, maximalIdeal_smul_top_eq_range_lsmul ht]
    constructor
    · rintro ⟨w, hw⟩
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ w
      change Submodule.Quotient.mk (t • z) = Submodule.Quotient.mk y at hw
      rw [Submodule.Quotient.eq] at hw
      obtain ⟨x, hx⟩ := hw
      refine ⟨Submodule.Quotient.mk (-x), ?_⟩
      change Submodule.Quotient.mk (d (-x)) = Submodule.Quotient.mk y
      rw [map_neg, hx, neg_sub, Submodule.Quotient.eq, maximalIdeal_smul_top_eq_range_lsmul ht]
      refine ⟨-z, ?_⟩
      change t • (-z) = y - t • z - y
      rw [smul_neg, sub_sub_cancel_left]
    · rintro ⟨u, hu⟩
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ u
      change Submodule.Quotient.mk (d x) = Submodule.Quotient.mk y at hu
      rw [Submodule.Quotient.eq, maximalIdeal_smul_top_eq_range_lsmul ht] at hu
      obtain ⟨z, hz⟩ := hu
      have hz' : t • z = d x - y := hz
      refine ⟨Submodule.Quotient.mk (-z), ?_⟩
      change Submodule.Quotient.mk (t • (-z)) = Submodule.Quotient.mk y
      rw [Submodule.Quotient.eq]
      refine ⟨-x, ?_⟩
      rw [map_neg, smul_neg, hz']
      abel
  have hφ1_surj : Function.Surjective φ1R := fun q => by
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ w
    exact ⟨Submodule.Quotient.mk y, rfl⟩
  let φ1 : (C1 ⧸ (maximalIdeal R • (⊤ : Submodule R C1))) →ₗ[κ]
      (H1 ⧸ (maximalIdeal R • (⊤ : Submodule R H1))) :=
    φ1R.extendScalarsOfSurjective Ideal.Quotient.mk_surjective
  have hφ1_ker' : LinearMap.ker φ1 = LinearMap.range (redModMaximal d) := by
    ext x
    exact SetLike.ext_iff.1 hφ1_ker x
  let eCoker : ((C1 ⧸ (maximalIdeal R • (⊤ : Submodule R C1))) ⧸
      LinearMap.range (redModMaximal d)) ≃ₗ[κ]
      (H1 ⧸ (maximalIdeal R • (⊤ : Submodule R H1))) :=
    (Submodule.quotEquivOfEq _ _ hφ1_ker'.symm).trans
      (LinearMap.quotKerEquivOfSurjective φ1 hφ1_surj)
  -- Step 2: Exact sequence `0 → H0 ⧸ 𝔪 • ⊤ → ker d̄ → ker (· t on H1) → 0`.
  let ιR : (H0 ⧸ (maximalIdeal R • (⊤ : Submodule R H0))) →ₗ[R]
      LinearMap.ker (redModMaximal d) :=
    Submodule.liftQ (maximalIdeal R • (⊤ : Submodule R H0))
      { toFun := fun ⟨x, hx⟩ => ⟨Submodule.Quotient.mk x, by
          change Submodule.Quotient.mk (d x) = 0
          rw [show d x = 0 from hx]
          rfl⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      (by
        rw [maximalIdeal_smul_top_eq_range_lsmul ht]
        rintro _ ⟨⟨x, hx⟩, rfl⟩
        rw [LinearMap.mem_ker]
        ext
        change Submodule.Quotient.mk (t • x) = 0
        rw [Submodule.Quotient.mk_eq_zero, maximalIdeal_smul_top_eq_range_lsmul ht]
        exact ⟨x, rfl⟩)
  let ι : (H0 ⧸ (maximalIdeal R • (⊤ : Submodule R H0))) →ₗ[κ]
      LinearMap.ker (redModMaximal d) :=
    ιR.extendScalarsOfSurjective Ideal.Quotient.mk_surjective
  have hι_inj : Function.Injective ι := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro q hq
    obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    have hmk0 : Submodule.Quotient.mk x = (0 : C0 ⧸ (maximalIdeal R • (⊤ : Submodule R C0))) :=
      congrArg Subtype.val hq
    rw [Submodule.Quotient.mk_eq_zero, maximalIdeal_smul_top_eq_range_lsmul ht] at hmk0
    obtain ⟨y, hy⟩ := hmk0
    have hy' : t • y = x := hy
    have hdy : d y = 0 := by
      apply hC1
      change t • d y = t • 0
      rw [smul_zero, ← map_smul, hy']
      exact hx
    rw [Submodule.Quotient.mk_eq_zero, maximalIdeal_smul_top_eq_range_lsmul ht]
    exact ⟨⟨y, hdy⟩, Subtype.ext hy'⟩
  -- Connecting map `δ : ker d̄ →ₗ[κ] ker (· t on H1)`.
  have hδ_ex : ∀ v : LinearMap.ker (redModMaximal d),
      ∃ z : H1, t • z = 0 ∧ ∀ x : C0, Submodule.Quotient.mk x = v.1 →
        ∃ w : C1, d x = t • w ∧ Submodule.Quotient.mk w = z := by
    intro ⟨u, hu⟩
    obtain ⟨x₀, hx₀⟩ := Submodule.Quotient.mk_surjective _ u
    have hdx0 : d x₀ ∈ maximalIdeal R • (⊤ : Submodule R C1) := by
      rw [← Submodule.Quotient.mk_eq_zero]
      change redModMaximal d (Submodule.Quotient.mk x₀) = 0
      rw [hx₀]; exact hu
    rw [maximalIdeal_smul_top_eq_range_lsmul ht] at hdx0
    obtain ⟨w₀, hw₀⟩ := hdx0
    have hw₀' : t • w₀ = d x₀ := hw₀
    refine ⟨Submodule.Quotient.mk w₀, ?_, fun x hx => ?_⟩
    · change Submodule.Quotient.mk (t • w₀) = 0
      rw [Submodule.Quotient.mk_eq_zero, hw₀']
      exact ⟨x₀, rfl⟩
    · have hdiff : x - x₀ ∈ maximalIdeal R • (⊤ : Submodule R C0) := by
        rw [← Submodule.Quotient.eq, hx, hx₀]
      rw [maximalIdeal_smul_top_eq_range_lsmul ht] at hdiff
      obtain ⟨y, hy⟩ := hdiff
      have hy' : t • y = x - x₀ := hy
      refine ⟨w₀ + d y, ?_, ?_⟩
      · rw [smul_add, hw₀', ← map_smul, hy', map_sub, add_sub_cancel]
      · rw [Submodule.Quotient.eq, add_sub_cancel_left]
        exact ⟨y, rfl⟩
  choose δVal hδ_t hδ_spec using hδ_ex
  let δR : LinearMap.ker (redModMaximal d) →ₗ[R] LinearMap.ker (LinearMap.lsmul R H1 t) :=
    { toFun := fun v => ⟨δVal v, hδ_t v⟩
      map_add' := fun u v => by
        obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ u.1
        obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ v.1
        obtain ⟨wx, hwx, hwxq⟩ := hδ_spec u x hx
        obtain ⟨wy, hwy, hwyq⟩ := hδ_spec v y hy
        obtain ⟨wxy, hwxy, hwxyq⟩ := hδ_spec (u + v) (x + y)
          (by rw [Submodule.Quotient.mk_add, hx, hy]; rfl)
        ext
        change δVal (u + v) = δVal u + δVal v
        rw [← hwxyq, ← hwxq, ← hwyq, ← Submodule.Quotient.mk_add]
        have heq : wxy = wx + wy := hC1 (by
          change t • wxy = t • (wx + wy)
          rw [smul_add, ← hwx, ← hwy, ← hwxy, map_add])
        rw [heq]
      map_smul' := fun r u => by
        obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ u.1
        obtain ⟨wx, hwx, hwxq⟩ := hδ_spec u x hx
        obtain ⟨wrx, hwrx, hwrxq⟩ := hδ_spec (r • u) (r • x)
          (by rw [Submodule.Quotient.mk_smul, hx]; rfl)
        ext
        change δVal (r • u) = r • δVal u
        rw [← hwrxq, ← hwxq, ← Submodule.Quotient.mk_smul]
        have heq : wrx = r • wx := hC1 (by
          change t • wrx = t • (r • wx)
          rw [smul_comm, ← hwx, ← hwrx, map_smul])
        rw [heq] }
  let δ : LinearMap.ker (redModMaximal d) →ₗ[κ] LinearMap.ker (LinearMap.lsmul R H1 t) :=
    δR.extendScalarsOfSurjective Ideal.Quotient.mk_surjective
  have hδ_surj : Function.Surjective δ := by
    rintro ⟨z, hz⟩
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    have htw : t • w ∈ LinearMap.range d := (Submodule.Quotient.mk_eq_zero _).1 hz
    obtain ⟨x, hx⟩ := htw
    let v : LinearMap.ker (redModMaximal d) := ⟨Submodule.Quotient.mk x, by
      change Submodule.Quotient.mk (d x) = 0
      rw [Submodule.Quotient.mk_eq_zero, maximalIdeal_smul_top_eq_range_lsmul ht]
      exact ⟨w, hx.symm⟩⟩
    refine ⟨v, ?_⟩
    obtain ⟨w', hw', hw'q⟩ := hδ_spec v x rfl
    ext
    change δVal v = Submodule.Quotient.mk w
    rw [← hw'q]
    have heq : w' = w := hC1 (hw'.symm.trans hx)
    rw [heq]
  have hδ_ker : LinearMap.ker δ = LinearMap.range ι := by
    ext v
    obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ v.1
    obtain ⟨w, hw, hwq⟩ := hδ_spec v x hx
    constructor
    · intro hv
      have hw0 : Submodule.Quotient.mk w = (0 : H1) := hwq.trans (congrArg Subtype.val hv)
      obtain ⟨y, hy⟩ := (Submodule.Quotient.mk_eq_zero _).1 hw0
      have hker0 : d (x - t • y) = 0 := by
        rw [map_sub, map_smul, hy, hw, sub_self]
      refine ⟨Submodule.Quotient.mk ⟨x - t • y, hker0⟩, ?_⟩
      ext
      change Submodule.Quotient.mk (x - t • y) = v.1
      rw [← hx, Submodule.Quotient.eq, sub_sub_cancel_left, neg_mem_iff,
        maximalIdeal_smul_top_eq_range_lsmul ht]
      exact ⟨y, rfl⟩
    · rintro ⟨q, rfl⟩
      obtain ⟨⟨x₀, hx₀⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      obtain ⟨w₀, hw₀, hw₀q⟩ := hδ_spec (ι (Submodule.Quotient.mk ⟨x₀, hx₀⟩)) x₀ rfl
      ext
      change δVal (ι (Submodule.Quotient.mk ⟨x₀, hx₀⟩)) = 0
      rw [← hw₀q]
      have hw₀0 : w₀ = 0 := hC1 (by
        change t • w₀ = t • 0
        rw [smul_zero, ← hw₀]
        exact hx₀)
      rw [hw₀0]
      rfl
  -- Step 3: `ker (· t on H0) = 0` since `H0 ⊆ C0` is `t`-torsion-free.
  have _ : Subsingleton (LinearMap.ker (LinearMap.lsmul R H0 t)) := ⟨fun a b => by
    ext
    have ha : t • a.1.1 = 0 := congrArg Subtype.val a.2
    have hb : t • b.1.1 = 0 := congrArg Subtype.val b.2
    exact hC0 (ha.trans hb.symm)⟩
  have hH0_rank := dvr_finrank_quot_sub_ker_eq_fractionRing (M := H0) ht
  have hH1_rank := dvr_finrank_quot_sub_ker_eq_fractionRing (M := H1) ht
  dsimp only at hH0_rank hH1_rank
  have hH0_ker0 : finrank (R ⧸ maximalIdeal R) (LinearMap.ker (LinearMap.lsmul R H0 t)) = 0 :=
    Module.finrank_zero_of_subsingleton
  rw [hH0_ker0, Nat.cast_zero, sub_zero] at hH0_rank
  -- Step 4: Rank-nullity on `δ` and finiteness of `ker d̄`.
  have _ : Module.Finite κ (H0 ⧸ (maximalIdeal R • (⊤ : Submodule R H0))) :=
    Module.Finite.of_restrictScalars_finite R _ _
  have _ : Module.Finite R (LinearMap.ker (LinearMap.lsmul R H1 t)) :=
    Module.Finite.iff_fg.2 (IsNoetherian.noetherian _)
  have _ : Module.Finite κ (LinearMap.ker (LinearMap.lsmul R H1 t)) :=
    Module.Finite.of_restrictScalars_finite R _ _
  have _ : Module.Finite κ (LinearMap.ker δ) := by
    rw [hδ_ker]
    exact Module.Finite.of_surjective ι.rangeRestrict (LinearMap.surjective_rangeRestrict _)
  have _ : Module.Finite κ (LinearMap.ker (redModMaximal d) ⧸ LinearMap.ker δ) :=
    Module.Finite.equiv (LinearMap.quotKerEquivOfSurjective δ hδ_surj).symm
  have _ : Module.Finite κ (LinearMap.ker (redModMaximal d)) :=
    Module.Finite.of_submodule_quotient (LinearMap.ker δ)
  have hδ_rn := LinearMap.finrank_range_add_finrank_ker δ
  rw [LinearMap.range_eq_top.2 hδ_surj, finrank_top, hδ_ker,
    LinearMap.finrank_range_of_inj hι_inj] at hδ_rn
  rw [eCoker.finrank_eq]
  have hδ_rnZ : (finrank κ (LinearMap.ker (LinearMap.lsmul R H1 t)) : ℤ) +
      (finrank κ (H0 ⧸ (maximalIdeal R • (⊤ : Submodule R H0))) : ℤ) =
      (finrank κ (LinearMap.ker (redModMaximal d)) : ℤ) := by exact_mod_cast hδ_rn
  dsimp only [κ] at hδ_rnZ
  linarith

/-- **Special-fiber vanishing implies global vanishing & base change for 2-term DVR complexes.**
If `coker d̄` is subsingleton, then `H¹ = C1 ⧸ range d` is subsingleton (so `K ⊗_R H¹ = 0`) and
`H⁰ ⧸ 𝔪 H⁰ ≃ₗ[κ] ker d̄`. -/
theorem dvr_twoTerm_subsingleton_of_specialFiber
    {R C0 C1 : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {t : R} (ht : Irreducible t)
    [AddCommGroup C0] [Module R C0] [AddCommGroup C1] [Module R C1]
    (hC1 : IsSMulRegular C1 t)
    (d : C0 →ₗ[R] C1) [Module.Finite R (C1 ⧸ LinearMap.range d)]
    (h1 : Subsingleton
      ((C1 ⧸ (maximalIdeal R • (⊤ : Submodule R C1))) ⧸ LinearMap.range (redModMaximal d))) :
    Subsingleton (C1 ⧸ LinearMap.range d) ∧
      Nonempty ((LinearMap.ker d ⧸ (maximalIdeal R • (⊤ : Submodule R (LinearMap.ker d)))) ≃ₗ[
        R ⧸ maximalIdeal R] LinearMap.ker (redModMaximal d)) := by
  classical
  let H0 := LinearMap.ker d
  let H1 := C1 ⧸ LinearMap.range d
  -- First show `H1 ≤ 𝔪 • H1`, hence `H1 = 0` by Nakayama.
  have hH1_le : (⊤ : Submodule R H1) ≤ maximalIdeal R • (⊤ : Submodule R H1) := by
    intro w _
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ w
    have h0 : Submodule.Quotient.mk (Submodule.Quotient.mk y :
        C1 ⧸ (maximalIdeal R • (⊤ : Submodule R C1))) =
        (0 : (C1 ⧸ (maximalIdeal R • (⊤ : Submodule R C1))) ⧸
          LinearMap.range (redModMaximal d)) := Subsingleton.elim _ _
    rw [Submodule.Quotient.mk_eq_zero] at h0
    obtain ⟨u, hu⟩ := h0
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ u
    change Submodule.Quotient.mk (d x) = Submodule.Quotient.mk y at hu
    rw [Submodule.Quotient.eq, maximalIdeal_smul_top_eq_range_lsmul ht] at hu
    obtain ⟨z, hz⟩ := hu
    have hz' : t • z = d x - y := hz
    rw [maximalIdeal_smul_top_eq_range_lsmul ht]
    refine ⟨Submodule.Quotient.mk (-z), ?_⟩
    change Submodule.Quotient.mk (t • (-z)) = Submodule.Quotient.mk y
    rw [Submodule.Quotient.eq]
    refine ⟨-x, ?_⟩
    rw [map_neg, smul_neg, hz']
    abel
  have hH1_bot : (⊤ : Submodule R H1) = ⊥ :=
    Submodule.eq_bot_of_le_smul_of_le_jacobson (maximalIdeal R) ⊤
      (Module.Finite.fg_top (R := R) (M := H1)) hH1_le
      (IsLocalRing.ringJacobson_eq_maximalIdeal R).ge
  have hH1_sub : Subsingleton H1 := ⟨fun a b => by
    have ha : a ∈ (⊥ : Submodule R H1) := hH1_bot ▸ Submodule.mem_top
    have hb : b ∈ (⊥ : Submodule R H1) := hH1_bot ▸ Submodule.mem_top
    rw [Submodule.mem_bot] at ha hb
    rw [ha, hb]⟩
  refine ⟨hH1_sub, ?_⟩
  let ιR : (H0 ⧸ (maximalIdeal R • (⊤ : Submodule R H0))) →ₗ[R]
      LinearMap.ker (redModMaximal d) :=
    Submodule.liftQ (maximalIdeal R • (⊤ : Submodule R H0))
      { toFun := fun ⟨x, hx⟩ => ⟨Submodule.Quotient.mk x, by
          change Submodule.Quotient.mk (d x) = 0
          rw [show d x = 0 from hx]
          rfl⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      (by
        rw [maximalIdeal_smul_top_eq_range_lsmul ht]
        rintro _ ⟨⟨x, hx⟩, rfl⟩
        rw [LinearMap.mem_ker]
        ext
        change Submodule.Quotient.mk (t • x) = 0
        rw [Submodule.Quotient.mk_eq_zero, maximalIdeal_smul_top_eq_range_lsmul ht]
        exact ⟨x, rfl⟩)
  let ι : (H0 ⧸ (maximalIdeal R • (⊤ : Submodule R H0))) →ₗ[R ⧸ maximalIdeal R]
      LinearMap.ker (redModMaximal d) :=
    ιR.extendScalarsOfSurjective Ideal.Quotient.mk_surjective
  have hι_bij : Function.Bijective ι := by
    constructor
    · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro q hq
      obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      have hmk0 : Submodule.Quotient.mk x = (0 : C0 ⧸ (maximalIdeal R • (⊤ : Submodule R C0))) :=
        congrArg Subtype.val hq
      rw [Submodule.Quotient.mk_eq_zero, maximalIdeal_smul_top_eq_range_lsmul ht] at hmk0
      obtain ⟨y, hy⟩ := hmk0
      have hy' : t • y = x := hy
      have hdy : d y = 0 := hC1 (by
        change t • d y = t • 0
        rw [smul_zero, ← map_smul, hy']
        exact hx)
      rw [Submodule.Quotient.mk_eq_zero, maximalIdeal_smul_top_eq_range_lsmul ht]
      exact ⟨⟨y, hdy⟩, Subtype.ext hy'⟩
    · intro ⟨u, hu⟩
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ u
      have hdx : d x ∈ maximalIdeal R • (⊤ : Submodule R C1) :=
        (Submodule.Quotient.mk_eq_zero _).1 hu
      rw [maximalIdeal_smul_top_eq_range_lsmul ht] at hdx
      obtain ⟨w, hw⟩ := hdx
      have hw' : t • w = d x := hw
      have hw_range : w ∈ LinearMap.range d :=
        (Submodule.Quotient.mk_eq_zero _).1 (Subsingleton.elim _ _)
      obtain ⟨y, hy⟩ := hw_range
      refine ⟨Submodule.Quotient.mk ⟨x - t • y, by
        change d (x - t • y) = 0
        rw [map_sub, map_smul, hy, hw', sub_self]⟩, ?_⟩
      ext
      change Submodule.Quotient.mk (x - t • y) = Submodule.Quotient.mk x
      rw [Submodule.Quotient.eq, sub_sub_cancel_left, neg_mem_iff,
        maximalIdeal_smul_top_eq_range_lsmul ht]
      exact ⟨y, rfl⟩
  exact ⟨LinearEquiv.ofBijective ι hι_bij⟩

end TauCeti.AlgebraicGeometry.BrillNoetherModuli
