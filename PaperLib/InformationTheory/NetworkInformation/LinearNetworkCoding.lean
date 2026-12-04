module

public import PaperLib.InformationTheory.NetworkInformation.AcyclicNetwork
public import PaperLib.InformationTheory.NetworkInformation.RandomLinearMulticast
public import Mathlib.Algebra.Field.ZMod

import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Combinatorics.Network.Walk

/-!
# Linear Network Coding Multicast Max-Flow Min-Cut Theorem

This module formalizes the Li–Yeung–Cai finite-field linear network-coding multicast max-flow
min-cut theorem (`linearNetworkCoding_multicast_minCut`) over finite fields with
`T.card < Fintype.card F`, together with finite-field union-of-subspaces avoidance
(`exists_mem_notMem_of_card_le`) and a concrete butterfly-network witness over `ZMod 3`.
-/

open scoped BigOperators
open InformationTheory

public section

namespace PaperLib.InformationTheory.NetworkInformation

/-! ### Section 3: Linear Network Coding Multicast Max-Flow Min-Cut Theorem (`|F| > |T|`) -/

/-- **Finite-field union-of-subspaces avoidance**: over a finite field `F`, any nonzero
finite-dimensional subspace `S` is not covered by at most `Fintype.card F` subspaces none of
which contains `S`. -/
theorem exists_mem_notMem_of_card_le {F V ι : Type*} [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {S : Submodule F V} (hS : S ≠ ⊥) {T : Finset ι} {H : ι → Submodule F V}
    (hH : ∀ t ∈ T, ¬ S ≤ H t) (hcard : T.card ≤ Fintype.card F) :
    ∃ v ∈ S, ∀ t ∈ T, v ∉ H t := by
  classical
  have _ : Finite V := Module.finite_of_finite F; have _ : Fintype S := Fintype.ofFinite S
  let q := Fintype.card F; let d := Module.finrank F S; have hq : 2 ≤ q := Fintype.one_lt_card
  have hd : 1 ≤ d := by
    obtain ⟨x, hxS, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS
    exact Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨x, hxS⟩, by simpa using hx0⟩
  let B : ι → Finset S := fun t ↦ (Finset.univ.filter fun x : S ↦ x.1 ∈ H t).erase 0
  have hB : ∀ t ∈ T, (B t).card ≤ q ^ (d - 1) - 1 := fun t ht ↦ by
    let Kt : Submodule F S := (H t).comap S.subtype; have _ : Fintype Kt := Fintype.ofFinite Kt
    have hfr : Module.finrank F Kt < d := by
      simpa [finrank_top F S] using Submodule.finrank_lt_finrank_of_lt
        (lt_top_iff_ne_top.mpr fun htop ↦ hH t ht fun x hx ↦
          show (⟨x, hx⟩ : S) ∈ Kt by rw [htop]; trivial)
    rw [Finset.card_erase_of_mem (by simp), show (Finset.univ.filter fun x : S ↦ x.1 ∈ H t).card =
        q ^ Module.finrank F Kt by
      rw [← Module.card_eq_pow_finrank (K := F) (V := Kt), ← Fintype.card_coe]
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ by simp [Kt])]
    exact Nat.sub_le_sub_right (Nat.pow_le_pow_right (by omega) (by omega)) 1
  have hU : (T.biUnion B).card < (Finset.univ.erase (0 : S)).card := by
    have h1 : (T.biUnion B).card ≤ q * (q ^ (d - 1) - 1) := Finset.card_biUnion_le.trans
      ((Finset.sum_le_sum hB).trans
        (by rw [Finset.sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ hcard))
    have hpow : q * q ^ (d - 1) = q ^ d := by rw [← pow_succ', show d - 1 + 1 = d by omega]
    have hq_le : q ≤ q ^ d := hpow ▸ Nat.le_mul_of_pos_right q (Nat.one_le_pow _ _ (by omega))
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Module.card_eq_pow_finrank (K := F) (V := S)]
    rw [Nat.mul_sub, mul_one, hpow] at h1; dsimp only [q, d] at h1 hpow hq_le ⊢; omega
  obtain ⟨x, hx0, hxU⟩ := Finset.exists_mem_notMem_of_card_lt_card hU
  exact ⟨x.1, x.2, fun t ht hxH ↦ hxU (Finset.mem_biUnion.mpr ⟨t, ht, Finset.mem_erase.mpr
    ⟨(Finset.mem_erase.mp hx0).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxH⟩⟩⟩)⟩

private abbrev Wire {V : Type*} (c : V → V → ℕ) := Σ u : V, Σ v : V, Fin (c u v)

private def varWire {V : Type*} {c : V → V → ℕ} {s : V} {M : ℕ} : RLNCVar c s M → Wire c
  | .inl ⟨_, ⟨v, j⟩⟩ => ⟨s, v, j⟩
  | .inr ⟨⟨u, _⟩, ⟨_, _, ⟨v, j⟩⟩⟩ => ⟨u, v, j⟩

private noncomputable def wireVec {V R : Type*} [Fintype V] [CommSemiring R]
    {c : V → V → ℕ} {s : V} {M : ℕ} (hc : IsAcyclicCapacity c)
    (θ : RLNCVar c s M → R) (e : Wire c) : Fin M → R :=
  fun m ↦ rlncTransfer hc θ e.1 e.2.1 m e.2.2

private lemma wireVec_congr_of_depth_le {V R : Type*} [Fintype V] [CommSemiring R]
    {c : V → V → ℕ} {s : V} {M : ℕ} (hc : IsAcyclicCapacity c) {θ₁ θ₂ : RLNCVar c s M → R}
    {e₀ : Wire c} (hθ : ∀ x, varWire x ≠ e₀ → θ₁ x = θ₂ x) :
    ∀ (d : ℕ) (e : Wire c), ancestorDepth c e.1 = d → e ≠ e₀ →
      ancestorDepth c e.1 ≤ ancestorDepth c e₀.1 → wireVec hc θ₁ e = wireVec hc θ₂ e := by
  intro d; induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro ⟨u, v, j⟩ hd hne hle; dsimp only at hd hle; funext m; dsimp only [wireVec]
    by_cases hu : u = s
    · subst hu; rw [rlncTransfer_source, rlncTransfer_source]; exact hθ (.inl (m, ⟨v, j⟩)) hne
    · rw [rlncTransfer_of_ne_source hc θ₁ hu, rlncTransfer_of_ne_source hc θ₂ hu]
      refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      have hlt : ancestorDepth c w < ancestorDepth c u :=
        hc.ancestorDepth_add_one_le (Nat.pos_of_ne_zero (Fin.pos i).ne')
      have hw_ne : (⟨w, u, i⟩ : Wire c) ≠ e₀ := fun heq ↦ by
        have := congrArg (fun x : Wire c ↦ ancestorDepth c x.1) heq; dsimp only at this; omega
      have hvm : rlncTransfer hc θ₁ w u m i = rlncTransfer hc θ₂ w u m i :=
        congrFun (ih (ancestorDepth c w) (by omega) ⟨w, u, i⟩ rfl hw_ne (by dsimp only; omega)) m
      rw [hvm, hθ (.inr ⟨⟨u, hu⟩, ⟨w, i, v, j⟩⟩) hne]

private lemma exists_rlnc_update_wire {V F : Type*} [Fintype V] [Field F]
    {c : V → V → ℕ} {s : V} {M : ℕ} (hc : IsAcyclicCapacity c)
    (θ : RLNCVar c s M → F) (e₀ : Wire c) (v : Fin M → F)
    (hv : e₀.1 = s ∨ v ∈ Submodule.span F (Set.range fun e' : {e' : Wire c // e'.2.1 = e₀.1} ↦
      wireVec hc θ e'.1)) :
    ∃ θ' : RLNCVar c s M → F, (∀ x, varWire x ≠ e₀ → θ' x = θ x) ∧ wireVec hc θ' e₀ = v := by
  classical
  rcases e₀ with ⟨u₀, v₀, j₀⟩
  by_cases hu : u₀ = s
  · subst hu
    refine ⟨fun x ↦ match x with
        | .inl ⟨m, ⟨v', j'⟩⟩ => if (⟨u₀, v', j'⟩ : Wire c) = ⟨u₀, v₀, j₀⟩ then v m else θ x
        | .inr _ => θ x, fun x hx ↦ ?_, funext fun _ ↦ by
      dsimp only [wireVec]; rw [rlncTransfer_source]; simp⟩
    cases x with
    | inl a => rcases a with ⟨_, ⟨_, _⟩⟩; exact ite_eq_right_iff.mpr fun h ↦ absurd h hx
    | inr _ => rfl
  · have _ : Fintype {e' : Wire c // e'.2.1 = u₀} := Fintype.ofFinite _
    obtain ⟨α, hα⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp (hv.resolve_left hu)
    let β : (w : V) → Fin (c w u₀) → F := fun w i ↦ α ⟨⟨w, u₀, i⟩, rfl⟩
    let θ' : RLNCVar c s M → F := fun x ↦ match x with
      | .inl _ => θ x
      | .inr ⟨⟨u, _⟩, ⟨w, i, v', j'⟩⟩ => if h : (⟨u, v', j'⟩ : Wire c) = ⟨u₀, v₀, j₀⟩ then
          β w (cast (congrArg (fun z : Wire c ↦ Fin (c w z.1)) h) i) else θ x
    have hagree : ∀ x, varWire x ≠ ⟨u₀, v₀, j₀⟩ → θ' x = θ x := fun x hx ↦ by
      cases x with
      | inl _ => rfl
      | inr a =>
        rcases a with ⟨⟨_, _⟩, ⟨_, _, _, _⟩⟩; exact dite_eq_right_iff.mpr fun h ↦ absurd h hx
    refine ⟨θ', hagree, funext fun m ↦ ?_⟩
    dsimp only [wireVec]; rw [rlncTransfer_of_ne_source hc θ' hu]
    have hsum : (∑ w : V, ∑ i : Fin (c w u₀), rlncTransfer hc θ' w u₀ m i *
        θ' (.inr ⟨⟨u₀, hu⟩, ⟨w, i, v₀, j₀⟩⟩)) =
        ∑ w : V, ∑ i : Fin (c w u₀), β w i * wireVec hc θ ⟨w, u₀, i⟩ m :=
      Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun i _ ↦ by
        have hlt : ancestorDepth c w < ancestorDepth c u₀ :=
          hc.ancestorDepth_add_one_le (Nat.pos_of_ne_zero (Fin.pos i).ne')
        have hw_ne : (⟨w, u₀, i⟩ : Wire c) ≠ ⟨u₀, v₀, j₀⟩ := fun h ↦ by
          have hwu : w = u₀ := congrArg Sigma.fst h; subst hwu; omega
        rw [show θ' (.inr ⟨⟨u₀, hu⟩, ⟨w, i, v₀, j₀⟩⟩) = β w i by simp [θ'], mul_comm]
        congr 1; exact congrFun (wireVec_congr_of_depth_le hc hagree _ ⟨w, u₀, i⟩ rfl hw_ne
          hlt.le) m
    let eqv : (Σ w : V, Fin (c w u₀)) ≃ {e' : Wire c // e'.2.1 = u₀} :=
      ⟨fun p ↦ ⟨⟨p.1, u₀, p.2⟩, rfl⟩,
        fun ⟨⟨u, _, j'⟩, h⟩ ↦ ⟨u, by dsimp only at h; subst h; exact j'⟩,
        fun ⟨_, _⟩ ↦ rfl, fun ⟨⟨_, _, _⟩, h⟩ ↦ by dsimp only at h; subst h; rfl⟩
    rw [hsum, ← hα, Finset.sum_apply, ← eqv.sum_comp, Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by simp [eqv, β]

private lemma arrows_target_depth_le {V : Type*} [Fintype V] {c : V → V → ℕ}
    (hc : IsAcyclicCapacity c) {s t : V} (p : TauCeti.ArrowWalk (UnitCapHom c) s t) :
    ∀ e ∈ p.arrows, ancestorDepth c e.2.1 ≤ ancestorDepth c t := by
  induction p with
  | nil => simp [TauCeti.ArrowWalk.arrows_nil]
  | cons p₀ a ih =>
    intro e he; rw [TauCeti.ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton] at he
    rcases he with he₀ | rfl
    · exact (ih e he₀).trans
        (by have := hc.ancestorDepth_add_one_le (Nat.pos_of_ne_zero (Fin.pos a).ne'); omega)
    · exact le_rfl

private lemma arrows_split_of_mem {V : Type*} [Fintype V] {c : V → V → ℕ}
    (hc : IsAcyclicCapacity c) {s t : V} (p : TauCeti.ArrowWalk (UnitCapHom c) s t) :
    ∀ e ∈ p.arrows, ∃ pre post : List (Wire c), p.arrows = pre ++ e :: post ∧
      (∀ b ∈ pre, ancestorDepth c b.1 < ancestorDepth c e.1) ∧
      (∀ b ∈ post, ancestorDepth c e.1 < ancestorDepth c b.1) ∧
      (e.1 ≠ s → ∃ e' : Wire c, pre.getLast? = some e' ∧ e'.2.1 = e.1) := by
  induction p with
  | nil => simp [TauCeti.ArrowWalk.arrows_nil]
  | @cons w t p₀ a ih =>
    intro e he; rw [TauCeti.ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton] at he
    rcases he with he₀ | rfl
    · obtain ⟨pre, post, hsp, hpre, hpost, hpred⟩ := ih e he₀
      refine ⟨pre, post ++ [⟨w, t, a⟩], by rw [TauCeti.ArrowWalk.arrows_cons, hsp]; simp,
        hpre, fun b hb ↦ ?_, hpred⟩
      rcases List.mem_append.mp hb with hb | hb
      · exact hpost b hb
      · rw [List.mem_singleton.mp hb]
        have := hc.ancestorDepth_add_one_le (Nat.pos_of_ne_zero (Fin.pos e.2.2).ne')
        have := arrows_target_depth_le hc p₀ e he₀; dsimp only; omega
    · refine ⟨TauCeti.ArrowWalk.arrows p₀, [], by rw [TauCeti.ArrowWalk.arrows_cons],
        fun b hb ↦ by
          have := hc.ancestorDepth_add_one_le (Nat.pos_of_ne_zero (Fin.pos b.2.2).ne')
          have := arrows_target_depth_le hc p₀ b hb; dsimp only; omega,
        by simp, fun hne ↦ by
          obtain ⟨u, j, _, rfl⟩ := exists_init_and_last_unitCapArrow (Ne.symm hne) p₀
          exact ⟨⟨u, w, j⟩, by rw [TauCeti.ArrowWalk.arrows_cons]; simp, rfl⟩⟩

private lemma linearIndependent_update_of_notMem_span {F V : Type*} [Field F]
    [AddCommGroup V] [Module F V] {M : ℕ} {f : Fin M → V} (hf : LinearIndependent F f)
    (m₀ : Fin M) {v : V} (hv : v ∉ Submodule.span F (f '' {m₀}ᶜ)) :
    LinearIndependent F (Function.update f m₀ v) := by
  rw [Fintype.linearIndependent_iff]; intro g hg
  have hgm0 : g m₀ = 0 := by
    by_contra h0
    have h1 := Finset.add_sum_erase Finset.univ (fun m ↦ g m • Function.update f m₀ v m)
      (Finset.mem_univ m₀)
    rw [Function.update_self, hg, Finset.sum_congr rfl fun m hm ↦ by
      rw [Function.update_of_ne (Finset.mem_erase.mp hm).1]] at h1
    refine hv ((show v = ∑ m ∈ Finset.univ.erase m₀, (-(g m₀)⁻¹ * g m) • f m by
      rw [show v = (g m₀)⁻¹ • (-(∑ m ∈ Finset.univ.erase m₀, g m • f m)) by
          rw [← eq_neg_of_add_eq_zero_left h1, inv_smul_smul₀ h0],
        smul_neg, ← neg_smul, Finset.smul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [smul_smul]) ▸ Submodule.sum_mem _ fun m hm ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, (Finset.mem_erase.mp hm).1, rfl⟩))
  exact Fintype.linearIndependent_iff.mp hf g (by
    rw [← hg]; exact Finset.sum_congr rfl fun m _ ↦ by
      by_cases hm : m = m₀
      · subst hm; simp [hgm0]
      · rw [Function.update_of_ne hm])

/-- **Li–Yeung–Cai Linear Network Coding Multicast Max-Flow Min-Cut Theorem**:
over any finite field `F` with `T.card < Fintype.card F`, an acyclic capacitated network `(V, c)`
admits a linear multicast scheme from `s` to `T` at rate `M` if and only if
`M ≤ multicastMinCut c s T hT`. -/
theorem linearNetworkCoding_multicast_minCut {V F : Type*} [Fintype V] [Field F] [Fintype F]
    {c : V → V → ℕ} {s : V} {M : ℕ} {T : Finset V} (hT : T.Nonempty)
    (hsT : ∀ t ∈ T, s ≠ t) (hc : IsAcyclicCapacity c) (hF : T.card < Fintype.card F) :
    (∃ θ : RLNCVar c s M → F, IsMulticastScheme hc (rlncLocalScheme θ) T) ↔
      M ≤ multicastMinCut c s T hT := by
  classical
  refine ⟨fun ⟨_, hM⟩ ↦ le_multicastMinCut_of_isMulticastScheme hT hsT hc hM, fun hM ↦ ?_⟩
  have hpaths : ∀ t ∈ T, ∃ P : Fin M → TauCeti.ArrowWalk (UnitCapHom c) s t,
      Pairwise fun m₁ m₂ ↦ (P m₁).arrows.Disjoint (P m₂).arrows := fun t ht ↦ by
    obtain ⟨P, _, _, hd, _, _⟩ :=
      exists_unitCapPaths_and_lastWires c (hsT t ht) (hM.trans (multicastMinCut_le c s hT ht))
    exact ⟨P, hd⟩
  let P := fun t (ht : t ∈ T) ↦ (hpaths t ht).choose
  have hP_disj := fun t ht ↦ (hpaths t ht).choose_spec
  let leW : Wire c → Wire c → Bool := fun a b ↦ decide (ancestorDepth c a.1 ≤ ancestorDepth c b.1)
  let L : List (Wire c) := (Finset.univ : Finset (Wire c)).toList.mergeSort leW
  have hL_perm : L.Perm (Finset.univ : Finset (Wire c)).toList := List.mergeSort_perm _ _
  have hL_nodup : L.Nodup := hL_perm.nodup_iff.mpr (Finset.nodup_toList _)
  have hL_mem : ∀ e : Wire c, e ∈ L := fun _ ↦
    hL_perm.mem_iff.mpr (Finset.mem_toList.mpr (Finset.mem_univ _))
  have hL_sorted : L.Pairwise fun e₁ e₂ ↦ ancestorDepth c e₁.1 ≤ ancestorDepth c e₂.1 :=
    (List.pairwise_mergeSort (le := leW)
      (fun _ _ _ h1 h2 ↦ by simp only [leW, decide_eq_true_eq] at *; exact h1.trans h2)
      (fun _ _ ↦ by simp only [leW, Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _)
      _).imp fun h ↦ by simpa only [leW, decide_eq_true_eq] using h
  let cur : ℕ → (t : V) → t ∈ T → Fin M → Option (Wire c) :=
    fun k t ht m ↦ ((P t ht m).arrows.filter fun e ↦ decide (e ∈ L.take k)).getLast?
  let frontVec : (RLNCVar c s M → F) → Fin M → Option (Wire c) → (Fin M → F) :=
    fun θ m o ↦ match o with | none => Pi.single m (1 : F) | some e => wireVec hc θ e
  have hstep : ∀ k ≤ L.length, ∃ θ : RLNCVar c s M → F,
      ∀ t (ht : t ∈ T), LinearIndependent F (fun m : Fin M ↦ frontVec θ m (cur k t ht m)) := by
    intro k; induction k with
    | zero =>
      refine fun _ ↦ ⟨fun _ ↦ 0, fun t ht ↦ ?_⟩
      rw [show (fun m ↦ frontVec (fun _ ↦ 0) m (cur 0 t ht m)) = fun m ↦ Pi.single m (1 : F) from
        funext fun m ↦ by
          dsimp only [cur]; rw [List.take_zero, List.filter_eq_nil_iff.mpr fun _ _ ↦ by simp]; rfl]
      exact Pi.linearIndependent_single_one (Fin M) F
    | succ k ih =>
      intro hk; obtain ⟨θ, hθ⟩ := ih (Nat.le_of_succ_le hk); let e₀ : Wire c := L[k]
      have htake : L.take (k + 1) = L.take k ++ [e₀] := List.take_succ_eq_append_getElem hk
      have htake_le : ∀ e ∈ L.take k, e ≠ e₀ ∧ ancestorDepth c e.1 ≤ ancestorDepth c e₀.1 :=
        fun e he ↦ by
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
          have hjk : j < k := by rwa [List.length_take_of_le (by omega)] at hj
          rw [List.getElem_take]
          exact ⟨fun h ↦ absurd ((List.Nodup.getElem_inj_iff hL_nodup).mp h) (by omega),
            List.pairwise_iff_getElem.mp hL_sorted j k (by omega) hk hjk⟩
      have hlt_take : ∀ e : Wire c, ancestorDepth c e.1 < ancestorDepth c e₀.1 → e ∈ L.take k :=
        fun e hlt ↦ by
          obtain ⟨j, hj, hje⟩ := List.getElem_of_mem (hL_mem e)
          have hjk : j < k := by
            by_contra hge; push Not at hge; dsimp only [e₀] at hlt
            rcases eq_or_lt_of_le hge with rfl | hkj
            · rw [hje] at hlt; exact lt_irrefl _ hlt
            · have := List.pairwise_iff_getElem.mp hL_sorted k j hk hj hkj; rw [hje] at this; omega
          rw [← hje]; exact List.mem_take_iff_getElem.mpr ⟨j, by omega, rfl⟩
      have hcur_not : ∀ t (ht : t ∈ T) (m : Fin M), e₀ ∉ (P t ht m).arrows →
          cur (k + 1) t ht m = cur k t ht m := fun t ht m hnot ↦ by
        dsimp only [cur]; congr 1
        exact List.filter_congr fun e he ↦ by simp [htake, show e ≠ e₀ from fun h ↦ hnot (h ▸ he)]
      have hcur_mem : ∀ t (ht : t ∈ T) (m : Fin M), e₀ ∈ (P t ht m).arrows →
          cur (k + 1) t ht m = some e₀ ∧
            (e₀.1 ≠ s → ∃ e' : Wire c, cur k t ht m = some e' ∧ e'.2.1 = e₀.1) := fun t ht m hm ↦ by
        obtain ⟨pre, post, hsp, hpre, hpost, hpred⟩ := arrows_split_of_mem hc (P t ht m) e₀ hm
        have hpost0 : ∀ b ∈ post, b ∉ L.take k := fun b hb h ↦ by
          have := (htake_le b h).2; have := hpost b hb; omega
        dsimp only [cur]; rw [hsp, List.filter_append, List.filter_append, List.filter_cons,
          List.filter_cons,
          List.filter_eq_self.mpr fun b hb ↦
            decide_eq_true (htake ▸ List.mem_append_left _ (hlt_take b (hpre b hb))),
          List.filter_eq_self.mpr fun b hb ↦ decide_eq_true (hlt_take b (hpre b hb)),
          List.filter_eq_nil_iff.mpr fun b hb ↦ by
            have := hpost b hb
            simp only [decide_eq_true_eq, htake, List.mem_append, List.mem_singleton]
            rintro (h | rfl)
            · exact hpost0 b hb h
            · omega,
          List.filter_eq_nil_iff.mpr fun b hb ↦ by simp [hpost0 b hb],
          decide_eq_false fun h ↦ (htake_le e₀ h).1 rfl,
          decide_eq_true (show e₀ ∈ L.take (k + 1) by rw [htake]; simp)]
        exact ⟨by simp, fun hne ↦ by simpa using hpred hne⟩
      let Tact : Finset V := T.filter fun t ↦ ∃ (ht : t ∈ T) (m : Fin M), e₀ ∈ (P t ht m).arrows
      by_cases hTact : Tact.Nonempty
      · let htT : ∀ {t}, t ∈ Tact → t ∈ T := fun ht ↦ (Finset.mem_filter.mp ht).1
        let mAct : ∀ t ∈ Tact, Fin M := fun t ht ↦ (Finset.mem_filter.mp ht).2.choose_spec.choose
        have hmAct : ∀ t (ht : t ∈ Tact), e₀ ∈ (P t (htT ht) (mAct t ht)).arrows :=
          fun t ht ↦ (Finset.mem_filter.mp ht).2.choose_spec.choose_spec
        let S : Submodule F (Fin M → F) := if e₀.1 = s then ⊤ else
          Submodule.span F (Set.range fun e' : {e' : Wire c // e'.2.1 = e₀.1} ↦ wireVec hc θ e'.1)
        have hcur_S : ∀ t (ht : t ∈ Tact),
            frontVec θ (mAct t ht) (cur k t (htT ht) (mAct t ht)) ∈ S := fun t ht ↦ by
          dsimp only [S]; split_ifs with hs
          · trivial
          · obtain ⟨e', he', he't⟩ := (hcur_mem t (htT ht) (mAct t ht) (hmAct t ht)).2 hs
            rw [he']; exact Submodule.subset_span ⟨⟨e', he't⟩, rfl⟩
        let H : V → Submodule F (Fin M → F) := fun t ↦ if ht : t ∈ Tact then
          Submodule.span F ((fun m ↦ frontVec θ m (cur k t (htT ht) m)) '' {mAct t ht}ᶜ) else ⊥
        obtain ⟨t₀, ht₀⟩ := hTact
        have hS_ne : S ≠ ⊥ := fun hbot ↦ (hθ t₀ (htT ht₀)).ne_zero (mAct t₀ ht₀)
          (by have := hcur_S t₀ ht₀; rw [hbot] at this; exact this)
        have hnot_le : ∀ t ∈ Tact, ¬ S ≤ H t := fun t ht hle ↦ by
          have hm := hle (hcur_S t ht); simp only [H, ht, dite_true] at hm
          exact (hθ t (htT ht)).notMem_span (mAct t ht) hm
        obtain ⟨v, hvS, hvH⟩ := exists_mem_notMem_of_card_le hS_ne hnot_le
          ((Finset.card_le_card (Finset.filter_subset _ _)).trans hF.le)
        obtain ⟨θ', hθ'_agree, hθ'_e0⟩ := exists_rlnc_update_wire hc θ e₀ v (by
          by_cases hs : e₀.1 = s
          · exact Or.inl hs
          · right; dsimp only [S] at hvS; simpa [hs] using hvS)
        have hfeq : ∀ t (ht : t ∈ T) (m : Fin M),
            frontVec θ' m (cur k t ht m) = frontVec θ m (cur k t ht m) := fun t ht m ↦ by
          cases hco : cur k t ht m with
          | none => rfl
          | some e =>
            have he := of_decide_eq_true (List.mem_filter.mp (List.mem_of_getLast? hco)).2
            exact wireVec_congr_of_depth_le hc hθ'_agree _ e rfl (htake_le e he).1 (htake_le e he).2
        refine ⟨θ', fun t ht ↦ ?_⟩
        by_cases hta : t ∈ Tact
        · rw [show (fun m ↦ frontVec θ' m (cur (k + 1) t ht m)) =
              Function.update (fun m ↦ frontVec θ m (cur k t ht m)) (mAct t hta) v from
            funext fun m ↦ by
              by_cases hm : m = mAct t hta
              · subst hm; rw [Function.update_self, (hcur_mem t ht _ (hmAct t hta)).1]; exact hθ'_e0
              · rw [Function.update_of_ne hm, hcur_not t ht m fun hmem ↦
                  hP_disj t ht hm hmem (hmAct t hta)]; exact hfeq t ht m]
          exact linearIndependent_update_of_notMem_span (hθ t ht) (mAct t hta)
            (by simpa only [H, hta, dite_true] using hvH t hta)
        · rw [show (fun m ↦ frontVec θ' m (cur (k + 1) t ht m)) =
              fun m ↦ frontVec θ m (cur k t ht m) from funext fun m ↦ by
            rw [hcur_not t ht m fun hmem ↦ hta (Finset.mem_filter.mpr ⟨ht, ht, m, hmem⟩)]
            exact hfeq t ht m]; exact hθ t ht
      · exact ⟨θ, fun t ht ↦ by
          rw [show (fun m ↦ frontVec θ m (cur (k + 1) t ht m)) =
              fun m ↦ frontVec θ m (cur k t ht m) from funext fun m ↦
            congrArg (frontVec θ m) (hcur_not t ht m fun hmem ↦
              hTact ⟨t, Finset.mem_filter.mpr ⟨ht, ht, m, hmem⟩⟩)]; exact hθ t ht⟩
  obtain ⟨θ, hθ⟩ := hstep L.length le_rfl; refine ⟨θ, isMulticastScheme_iff.mpr fun t ht ↦ ?_⟩
  have hcur_end : ∀ m : Fin M, ∃ (w : V) (j : Fin (c w t)),
      cur L.length t ht m = some ⟨w, t, j⟩ := fun m ↦ by
    obtain ⟨w₀, j₀, _, hp⟩ := exists_init_and_last_unitCapArrow (hsT t ht) (P t ht m)
    exact ⟨w₀, j₀, by
      dsimp only [cur]; rw [List.filter_eq_self.mpr fun e _ ↦
        decide_eq_true (by rw [List.take_length]; exact hL_mem e), hp,
        TauCeti.ArrowWalk.arrows_cons]; simp⟩
  let wires : Fin M → Σ w : V, Fin (c w t) :=
    fun m ↦ ⟨(hcur_end m).choose, (hcur_end m).choose_spec.choose⟩
  let A : Matrix (Fin M) (Fin M) F :=
    Matrix.of fun m k ↦ rlncTransfer hc θ (wires k).1 t m (wires k).2
  exact decodesAt_rlncLocalScheme_of_isUnit_det hc θ wires ((Matrix.isUnit_iff_isUnit_det A).mp
    ((Matrix.linearIndependent_col_iff_isUnit (A := A)).mp
      ((show A.col = fun k ↦ frontVec θ k (cur L.length t ht k) from
        funext fun k ↦ funext fun _ ↦ by
          rw [(hcur_end k).choose_spec.choose_spec]; rfl) ▸ hθ t ht)))

/-- Concrete non-vacuity and sharpness witness for `linearNetworkCoding_multicast_minCut` on the
butterfly network over `ZMod 3` (`|T| = 2 < 3 = |ZMod 3|`): rate `2` works and `3` does not. -/
theorem exists_butterfly_linearMulticast_zmod3 :
    (∃ θ : RLNCVar butterflyCap 0 2 → ZMod 3,
      IsMulticastScheme isAcyclicCapacity_butterflyCap (rlncLocalScheme θ)
        ({5, 6} : Finset (Fin 7))) ∧
    ¬ ∃ θ : RLNCVar butterflyCap 0 3 → ZMod 3,
      IsMulticastScheme isAcyclicCapacity_butterflyCap (rlncLocalScheme θ)
        ({5, 6} : Finset (Fin 7)) := by
  have hT : ({5, 6} : Finset (Fin 7)).Nonempty := by decide
  have hsT : ∀ t ∈ ({5, 6} : Finset (Fin 7)), (0 : Fin 7) ≠ t := by decide
  have hF : ({5, 6} : Finset (Fin 7)).card < Fintype.card (ZMod 3) := by decide
  rw [linearNetworkCoding_multicast_minCut hT hsT isAcyclicCapacity_butterflyCap hF,
    linearNetworkCoding_multicast_minCut hT hsT isAcyclicCapacity_butterflyCap hF,
    multicastMinCut_butterflyCap_eq_two]; decide

end PaperLib.InformationTheory.NetworkInformation
