module

public import PaperLib.Probability.StatisticalMechanics.KacWard.CycleSign

import Mathlib.Analysis.Complex.Convex
import TauCeti.Analysis.Complex.PlaneSeparation.Inside

/-!
# Even-Subgraph Kac–Ward Sign Identity via Jordan Separation

Extends the simple-cycle Kac–Ward sign identity `SimpleGraph.kacWardSign_cycle_eq_one` to every
even subgraph `ω ∈ G.evenSubgraphs` of a finite straight-line planar graph `G`.

For a disjoint union `C ∪ ω'` of a simple cycle `C` and an even subgraph `ω'`, the reordering sign
factorizes as `kacWardSign (C ∪ ω') = kacWardSign C * kacWardSign ω' * (-1) ^ R`, where `R` counts
darts of `ω'` at vertices of `C` whose `dartAngle` falls strictly between the two cycle dart angles
at that vertex. By Jordan separation
(`Polygon.IsPositivelyOriented.inOpenCCWSector_of_openSegment_subset`,
`Polygon.IsPositivelyOriented.eventually_add_smul_mem_interiorRegion`), connectedness of open
segments, and the handshaking lemma on the edges of `ω'` inside `poly.interiorRegion`, the parity
of `R` is always even. Strong induction with Eulerian cycle extraction
(`SimpleGraph.exists_isCycle_of_isEvenDegreeEdgeSet`) therefore proves `kacWardSign G hz hω = 1`
for every `ω ∈ G.evenSubgraphs`.

## Main declarations

* `SimpleGraph.kacWardSign_evenSubgraph_eq_one`: in any straight-line planar embedding `z` of a
  finite simple graph `G`, every even subgraph `ω ∈ G.evenSubgraphs` satisfies
  `kacWardSign G hz hω = 1`.
-/

@[expose] public section

open scoped Real

namespace SimpleGraph

section EvenSubgraphSign

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma finRotate_val_mod {n : ℕ} (i : Fin n) :
    (finRotate n i).1 = (i.1 + 1) % n := by
  by_cases h : i.1 + 1 < n
  · rw [Fin.coe_finRotate_of_add_one_lt h, Nat.mod_eq_of_lt h]
  · cases n with
    | zero => exact Fin.elim0 i
    | succ m =>
      have hi : i = Fin.last m := Fin.ext (by have := i.2; simp; omega)
      rw [hi, finRotate_last]; simp

omit [Fintype V] [DecidableEq V] in
private lemma finRotate_getVert {G : SimpleGraph V} {u : V} {c : G.Walk u u}
    (i : Fin c.length) :
    c.getVert (finRotate c.length i).1 = c.getVert (i.1 + 1) := by
  rw [finRotate_val_mod]
  by_cases h : i.1 + 1 < c.length
  · rw [Nat.mod_eq_of_lt h]
  · have hi : i.1 + 1 = c.length := by omega
    rw [hi, Nat.mod_self, Walk.getVert_zero, Walk.getVert_length]

private lemma sign_prodCongr_left_fin2 {m : ℕ} (τ : Equiv.Perm (Fin m)) :
    Equiv.Perm.sign (Equiv.prodCongr τ (Equiv.refl (Fin 2))) = 1 := by
  change Equiv.Perm.sign (Equiv.prodCongrLeft fun _ : Fin 2 ↦ τ) = 1
  rw [Equiv.Perm.sign_prodCongrLeft, Fin.prod_univ_two, ← sq, Int.units_sq]

private lemma sign_eq_neg_one_pow_inversions {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Equiv.Perm.sign σ =
      (-1 : ℤˣ) ^ ((Finset.univ : Finset (Fin n × Fin n)).filter
        fun p ↦ p.1 < p.2 ∧ σ p.2 < σ p.1).card := by
  have haux : Equiv.Perm.sign σ = Equiv.Perm.signAux σ := by
    induction σ using Equiv.Perm.swap_induction_on with
    | one => simp
    | swap_mul τ x y hxy ih =>
      rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hxy, ih, Equiv.Perm.signAux_mul,
        Equiv.Perm.signAux_swap hxy]
  rw [haux, Equiv.Perm.signAux]
  have hprod :
      (∏ x ∈ Equiv.Perm.finPairsLT n, if σ x.1 ≤ σ x.2 then (-1 : ℤˣ) else 1) =
        ∏ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 < p.2),
          if σ p.2 < σ p.1 then (-1 : ℤˣ) else 1 := by
    refine Finset.prod_bij (fun x _ ↦ (x.2, x.1)) ?_ ?_ ?_ ?_
    · intro x hx; rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, Equiv.Perm.mem_finPairsLT.mp hx⟩
    · intro _ _ _ _ h
      exact Sigma.ext (congrArg Prod.snd h) (heq_of_eq (congrArg Prod.fst h))
    · intro ⟨a, b⟩ hab; rw [Finset.mem_filter] at hab
      exact ⟨⟨b, a⟩, Equiv.Perm.mem_finPairsLT.mpr hab.2, rfl⟩
    · intro ⟨a, b⟩ hab
      have hlt : b < a := Equiv.Perm.mem_finPairsLT.mp hab
      have hne : σ a ≠ σ b := fun h ↦ hlt.ne' (σ.injective h)
      exact if_congr ⟨fun h ↦ lt_of_le_of_ne h hne, le_of_lt⟩ rfl rfl
  rw [hprod, ← Finset.prod_filter_mul_prod_filter_not _ (fun p : Fin n × Fin n ↦ σ p.2 < σ p.1)]
  have h1 : (∏ p ∈ ((Finset.univ : Finset (Fin n × Fin n)).filter fun p ↦ p.1 < p.2).filter
      (fun p ↦ σ p.2 < σ p.1), if σ p.2 < σ p.1 then (-1 : ℤˣ) else 1) =
      (-1 : ℤˣ) ^ ((Finset.univ : Finset (Fin n × Fin n)).filter
        fun p ↦ p.1 < p.2 ∧ σ p.2 < σ p.1).card := by
    rw [Finset.filter_filter]
    calc
      _ = ∏ _p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 < p.2 ∧ σ p.2 < σ p.1),
            (-1 : ℤˣ) := Finset.prod_congr rfl fun p hp ↦ ite_eq_left (Finset.mem_filter.mp hp).2.2
      _ = _ := by rw [Finset.prod_const]
  have h2 : (∏ p ∈ ((Finset.univ : Finset (Fin n × Fin n)).filter fun p ↦ p.1 < p.2).filter
      (fun p ↦ ¬ σ p.2 < σ p.1), if σ p.2 < σ p.1 then (-1 : ℤˣ) else 1) = 1 :=
    Finset.prod_eq_one fun p hp ↦ ite_eq_right (Finset.mem_filter.mp hp).2
  rw [h1, h2, mul_one]

private lemma finProdFinEquiv_symm_pair {m : ℕ} (k : Fin m) (b : Fin 2) :
    finProdFinEquiv.symm (finCongr (Nat.mul_comm 2 m) ⟨2 * k.1 + b.1, by omega⟩) = (k, b) := by
  apply finProdFinEquiv.injective
  rw [Equiv.apply_symm_apply]
  apply Fin.ext
  have h1 : (finProdFinEquiv (k, b)).1 = 2 * k.1 + b.1 := by
    simp only [finProdFinEquiv, Equiv.coe_fn_mk]; omega
  exact h1.symm

/-- Comparing `kacWardSign` on a disjoint union `C ∪ ω'` of a simple cycle `C` and an even
subgraph `ω'`. -/
private lemma kacWardSign_union_cycle_eq (G : SimpleGraph V) [DecidableRel G.Adj] {z : V → ℂ}
    (hz : G.IsStraightLinePlanarEmbedding z) {u : V} {c : G.Walk u u} (hc : c.IsCycle)
    {ω' : Finset (Sym2 V)} (hω'_even : ω' ∈ G.evenSubgraphs)
    (hdisj : Disjoint c.edges.toFinset ω') :
    let C := c.edges.toFinset
    have hC : C ⊆ G.edgeFinset := fun _ he ↦
      G.mem_edgeFinset.mpr (c.edges_subset_edgeSet (List.mem_toFinset.mp he))
    have hω' : ω' ⊆ G.edgeFinset := ((mem_evenSubgraphs_iff G).mp hω'_even).1
    kacWardSign G hz (Finset.union_subset hC hω') =
      kacWardSign G hz hC * kacWardSign G hz hω' *
        (-1 : ℤˣ) ^
          (∑ k : Fin c.length,
            ((Finset.univ : Finset (SubgraphDart G ω')).filter fun d ↦
              d.1.fst = c.getVert k.1 ∧
              min (dartAngle z (hc.dartAt k))
                  (dartAngle z (hc.dartAt ((finRotate c.length).symm k)).symm) <
                dartAngle z d.1 ∧
              dartAngle z d.1 <
                max (dartAngle z (hc.dartAt k))
                    (dartAngle z (hc.dartAt ((finRotate c.length).symm k)).symm)).card) := by
  intro C hC hω'
  set ω := C ∪ ω'
  have hω : ω ⊆ G.edgeFinset := Finset.union_subset hC hω'
  have hcard_union : ω.card = C.card + ω'.card := Finset.card_union_of_disjoint hdisj
  have hC_card : C.card = c.length := by
    rw [List.toFinset_card_of_nodup hc.edges_nodup, Walk.length_edges]
  let eSum : SubgraphDart G C ⊕ SubgraphDart G ω' ≃ SubgraphDart G ω :=
    { toFun := Sum.elim (fun d ↦ ⟨d.1, Finset.mem_union_left ω' d.2⟩)
        (fun d ↦ ⟨d.1, Finset.mem_union_right C d.2⟩)
      invFun := fun d ↦
        if hd : d.1.edge ∈ C then Sum.inl ⟨d.1, hd⟩
        else Sum.inr ⟨d.1, (Finset.mem_union.mp d.2).resolve_left hd⟩
      left_inv := fun x ↦ by
        rcases x with ⟨d, hd⟩ | ⟨d, hd⟩
        · simp [hd]
        · have hnot : d.edge ∉ C := Finset.disjoint_right.mp hdisj hd
          simp [hnot]
      right_inv := fun ⟨d, hd⟩ ↦ by dsimp only; split_ifs <;> rfl }
  let eFin : Fin (2 * C.card) ⊕ Fin (2 * ω'.card) ≃ Fin (2 * ω.card) :=
    finSumFinEquiv.trans (finCongr (by rw [hcard_union, Nat.mul_add]))
  let eEdgeSum : Fin (2 * ω.card) ≃ SubgraphDart G ω :=
    eFin.symm.trans ((Equiv.sumCongr (kacWardEdgeEquiv G hz hC)
      (kacWardEdgeEquiv G hz hω')).trans eSum)
  let eVtxSum : Fin (2 * ω.card) ≃ SubgraphDart G ω :=
    eFin.symm.trans ((Equiv.sumCongr (kacWardVertexEquiv G hz hC)
      (kacWardVertexEquiv G hz hω')).trans eSum)
  let πE : Equiv.Perm (Fin (2 * ω.card)) := eEdgeSum.trans (kacWardEdgeEquiv G hz hω).symm
  let πV : Equiv.Perm (Fin (2 * ω.card)) := (kacWardVertexEquiv G hz hω).trans eVtxSum.symm
  let σSum : Equiv.Perm (Fin (2 * ω.card)) := eVtxSum.trans eEdgeSum.symm
  have hfac : kacWardReorderPerm G hz hω = (πV.trans σSum).trans πE := by
    apply Equiv.ext; intro i; simp [kacWardReorderPerm_def, πV, σSum, πE]
  have hσSum_sign : Equiv.Perm.sign σSum =
      Equiv.Perm.sign (kacWardReorderPerm G hz hC) *
        Equiv.Perm.sign (kacWardReorderPerm G hz hω') := by
    have hconj : σSum =
        (eFin.symm.trans (Equiv.sumCongr (kacWardReorderPerm G hz hC)
          (kacWardReorderPerm G hz hω'))).trans eFin := by
      apply Equiv.ext; intro i
      simp only [σSum, eVtxSum, eEdgeSum, Equiv.trans_apply, Equiv.symm_trans_apply,
        Equiv.symm_symm, Equiv.symm_apply_apply, Equiv.sumCongr_symm, Equiv.sumCongr_apply,
        kacWardReorderPerm_def]
      cases eFin.symm i <;> simp
    rw [hconj, Equiv.Perm.sign_symm_trans_trans, Equiv.Perm.sign_sumCongr]
  have hπE_sign : Equiv.Perm.sign πE = 1 := by
    let ψ : Fin (2 * ω.card) ≃ Fin ω.card × Fin 2 :=
      (finCongr (Nat.mul_comm 2 ω.card)).trans finProdFinEquiv.symm
    let ψC : Fin (2 * C.card) ≃ Fin C.card × Fin 2 :=
      (finCongr (Nat.mul_comm 2 C.card)).trans finProdFinEquiv.symm
    let ψ' : Fin (2 * ω'.card) ≃ Fin ω'.card × Fin 2 :=
      (finCongr (Nat.mul_comm 2 ω'.card)).trans finProdFinEquiv.symm
    let eEdge : Fin ω.card ≃ {e : Sym2 V // e ∈ ω} :=
      (Fintype.equivFinOfCardEq (Fintype.card_coe ω)).symm
    let eEdgeC : Fin C.card ≃ {e : Sym2 V // e ∈ C} :=
      (Fintype.equivFinOfCardEq (Fintype.card_coe C)).symm
    let eEdge' : Fin ω'.card ≃ {e : Sym2 V // e ∈ ω'} :=
      (Fintype.equivFinOfCardEq (Fintype.card_coe ω')).symm
    let eFinE : Fin C.card ⊕ Fin ω'.card ≃ Fin ω.card :=
      finSumFinEquiv.trans (finCongr hcard_union.symm)
    let eEdgeSumEquiv : {e : Sym2 V // e ∈ C} ⊕ {e : Sym2 V // e ∈ ω'} ≃ {e : Sym2 V // e ∈ ω} :=
      { toFun := Sum.elim (fun e ↦ ⟨e.1, Finset.mem_union_left ω' e.2⟩)
          (fun e ↦ ⟨e.1, Finset.mem_union_right C e.2⟩)
        invFun := fun e ↦ if he : e.1 ∈ C then Sum.inl ⟨e.1, he⟩
          else Sum.inr ⟨e.1, (Finset.mem_union.mp e.2).resolve_left he⟩
        left_inv := fun x ↦ by
          rcases x with ⟨e, he⟩ | ⟨e, he⟩
          · simp [he]
          · have hnot : e ∉ C := Finset.disjoint_right.mp hdisj he
            simp [hnot]
        right_inv := fun ⟨e, he⟩ ↦ by dsimp only; split_ifs <;> rfl }
    let τ : Equiv.Perm (Fin ω.card) :=
      eFinE.symm.trans (((Equiv.sumCongr eEdgeC eEdge').trans eEdgeSumEquiv).trans eEdge.symm)
    have hπE_eq : πE = (ψ.trans (Equiv.prodCongr τ (Equiv.refl (Fin 2)))).trans ψ.symm := by
      apply Equiv.ext; intro i
      apply (kacWardEdgeEquiv G hz hω).injective
      apply Subtype.ext
      have hL : (kacWardEdgeEquiv G hz hω (πE i)).1 = (eEdgeSum i).1 := by simp [πE]
      rw [hL]
      have hpair_eq : ∃ (k : Fin ω.card) (b : Fin 2), ψ i = (k, b) := ⟨(ψ i).1, (ψ i).2, rfl⟩
      obtain ⟨k, b, hψi⟩ := hpair_eq
      have hi_eq : i.1 = 2 * k.1 + b.1 := by
        have h1 : i = ψ.symm (k, b) := by rw [← hψi, Equiv.symm_apply_apply]
        have h2 : (ψ.symm (k, b)).1 = 2 * k.1 + b.1 := by
          simp only [ψ, Equiv.symm_trans_apply, Equiv.symm_symm, finCongr_symm, finCongr_apply,
            Fin.val_cast, finProdFinEquiv, Equiv.coe_fn_mk]
          have := b.2; omega
        rw [h1, h2]
      have hR : (kacWardEdgeEquiv G hz hω
          (((ψ.trans (Equiv.prodCongr τ (Equiv.refl (Fin 2)))).trans ψ.symm) i)).1 =
          (subgraphDartProdEquiv G hz hω (τ k, b)).1 := by
        have hstep : (((ψ.trans (Equiv.prodCongr τ (Equiv.refl (Fin 2)))).trans ψ.symm) i) =
            ψ.symm (τ k, b) := by simp [hψi]
        rw [hstep, kacWardEdgeEquiv_def]
        change (subgraphDartProdEquiv G hz hω (ψ (ψ.symm (τ k, b)))).1 = _
        rw [ψ.apply_symm_apply]
      rw [hR]
      have hnhd_eq : ∀ {e₁ e₂ : Sym2 V} (h₁ : e₁ ∈ G.edgeSet) (h₂ : e₂ ∈ G.edgeSet), e₁ = e₂ →
          (if b = 0 then negHalfDart z h₁ else (negHalfDart z h₁).symm) =
          (if b = 0 then negHalfDart z h₂ else (negHalfDart z h₂).symm) := by
        rintro e₁ _ h₁ h₂ rfl; rfl
      by_cases hlt : k.1 < C.card
      · have hi_lt : i.1 < 2 * C.card := by have := b.2; omega
        have heFin_i : eFin.symm i = Sum.inl ⟨i.1, hi_lt⟩ := by
          apply eFin.injective; rw [Equiv.apply_symm_apply]
          exact Fin.ext (by simp [eFin])
        have heFinE_k : eFinE.symm k = Sum.inl ⟨k.1, hlt⟩ := by
          apply eFinE.injective; rw [Equiv.apply_symm_apply]
          exact Fin.ext (by simp [eFinE])
        have hψC : ψC ⟨i.1, hi_lt⟩ = (⟨k.1, hlt⟩, b) := by
          have heq' : (⟨i.1, hi_lt⟩ : Fin (2 * C.card)) = ⟨2 * k.1 + b.1, by omega⟩ :=
            Fin.ext hi_eq
          rw [heq']; exact finProdFinEquiv_symm_pair (⟨k.1, hlt⟩ : Fin C.card) b
        have hval_e : (eEdge (τ k)).1 = (eEdgeC ⟨k.1, hlt⟩).1 := by
          simp [τ, heFinE_k, eEdgeSumEquiv]
        simp only [eEdgeSum, Equiv.trans_apply, heFin_i, Equiv.sumCongr_apply, Sum.map_inl,
          eSum, Equiv.coe_fn_mk, Sum.elim_inl, kacWardEdgeEquiv_def]
        change (subgraphDartProdEquiv G hz hC (ψC ⟨i.1, hi_lt⟩)).1 =
          (subgraphDartProdEquiv G hz hω (τ k, b)).1
        rw [hψC, subgraphDartProdEquiv_apply_val, subgraphDartProdEquiv_apply_val]
        exact hnhd_eq _ _ hval_e.symm
      · have hi_ge : 2 * C.card ≤ i.1 := by have := b.2; omega
        have heFin_i : eFin.symm i = Sum.inr ⟨i.1 - 2 * C.card, by omega⟩ := by
          apply eFin.injective; rw [Equiv.apply_symm_apply]
          exact Fin.ext (by simp [eFin]; omega)
        have heFinE_k : eFinE.symm k = Sum.inr ⟨k.1 - C.card, by omega⟩ := by
          apply eFinE.injective; rw [Equiv.apply_symm_apply]
          exact Fin.ext (by simp [eFinE]; omega)
        have hψ' : ψ' ⟨i.1 - 2 * C.card, by omega⟩ = (⟨k.1 - C.card, by omega⟩, b) := by
          have heq' : (⟨i.1 - 2 * C.card, by omega⟩ : Fin (2 * ω'.card)) =
              ⟨2 * (k.1 - C.card) + b.1, by omega⟩ :=
            Fin.ext (show i.1 - 2 * C.card = 2 * (k.1 - C.card) + b.1 by omega)
          rw [heq']; exact finProdFinEquiv_symm_pair (⟨k.1 - C.card, by omega⟩ : Fin ω'.card) b
        have hval_e : (eEdge (τ k)).1 = (eEdge' ⟨k.1 - C.card, by omega⟩).1 := by
          simp [τ, heFinE_k, eEdgeSumEquiv]
        simp only [eEdgeSum, Equiv.trans_apply, heFin_i, Equiv.sumCongr_apply, Sum.map_inr,
          eSum, Equiv.coe_fn_mk, Sum.elim_inr, kacWardEdgeEquiv_def]
        change (subgraphDartProdEquiv G hz hω' (ψ' ⟨i.1 - 2 * C.card, by omega⟩)).1 =
          (subgraphDartProdEquiv G hz hω (τ k, b)).1
        rw [hψ', subgraphDartProdEquiv_apply_val, subgraphDartProdEquiv_apply_val]
        exact hnhd_eq _ _ hval_e.symm
    rw [hπE_eq, Equiv.Perm.sign_trans_trans_symm, sign_prodCongr_left_fin2]
  have hπV_sign : Equiv.Perm.sign πV =
      (-1 : ℤˣ) ^
        (∑ k : Fin c.length,
          ((Finset.univ : Finset (SubgraphDart G ω')).filter fun d ↦
            d.1.fst = c.getVert k.1 ∧
            min (dartAngle z (hc.dartAt k))
                (dartAngle z (hc.dartAt ((finRotate c.length).symm k)).symm) <
              dartAngle z d.1 ∧
            dartAngle z d.1 <
              max (dartAngle z (hc.dartAt k))
                  (dartAngle z (hc.dartAt ((finRotate c.length).symm k)).symm)).card) := by
    rw [sign_eq_neg_one_pow_inversions]
    let invSet := (Finset.univ : Finset (Fin (2 * ω.card) × Fin (2 * ω.card))).filter
      fun p ↦ p.1 < p.2 ∧ πV p.2 < πV p.1
    let pairSet := (Finset.univ : Finset (SubgraphDart G ω' × SubgraphDart G C)).filter
      fun p ↦ kacWardDartKey G z p.1.1 < kacWardDartKey G z p.2.1
    have hinv_card : invSet.card = pairSet.card := by
      symm
      refine Finset.card_bij
        (fun p _ ↦
          ((kacWardVertexEquiv G hz hω).symm (eSum (Sum.inr p.1)),
           (kacWardVertexEquiv G hz hω).symm (eSum (Sum.inl p.2)))) ?_ ?_ ?_
      · intro ⟨d', dC⟩ hp
        have hlt_key : kacWardDartKey G z d'.1 < kacWardDartKey G z dC.1 :=
          (Finset.mem_filter.mp hp).2
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_, ?_⟩
        · rw [← (kacWardVertexEquiv_strictMono G hz hω).lt_iff_lt,
            Equiv.apply_symm_apply, Equiv.apply_symm_apply]
          exact hlt_key
        · have h1 : πV ((kacWardVertexEquiv G hz hω).symm (eSum (Sum.inr d'))) =
              eFin (Sum.inr ((kacWardVertexEquiv G hz hω').symm d')) := by simp [πV, eVtxSum]
          have h2 : πV ((kacWardVertexEquiv G hz hω).symm (eSum (Sum.inl dC))) =
              eFin (Sum.inl ((kacWardVertexEquiv G hz hC).symm dC)) := by simp [πV, eVtxSum]
          rw [h1, h2, Fin.lt_def]
          simp only [eFin, Equiv.trans_apply, finCongr_apply, Fin.val_cast,
            finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.val_castAdd, Fin.val_natAdd]
          omega
      · intro ⟨d'₁, dC₁⟩ _ ⟨d'₂, dC₂⟩ _ h
        have h1 := eSum.injective
          ((kacWardVertexEquiv G hz hω).symm.injective (congrArg Prod.fst h))
        have h2 := eSum.injective
          ((kacWardVertexEquiv G hz hω).symm.injective (congrArg Prod.snd h))
        exact Prod.ext (Sum.inr.inj h1) (Sum.inl.inj h2)
      · intro ⟨i, j⟩ hij
        obtain ⟨hij_lt, hπ_lt⟩ := (Finset.mem_filter.mp hij).2
        have hkey_lt : kacWardDartKey G z (kacWardVertexEquiv G hz hω i).1 <
            kacWardDartKey G z (kacWardVertexEquiv G hz hω j).1 :=
          kacWardVertexEquiv_strictMono G hz hω hij_lt
        have hi_eq : kacWardVertexEquiv G hz hω i = eVtxSum (πV i) := by simp [πV]
        have hj_eq : kacWardVertexEquiv G hz hω j = eVtxSum (πV j) := by simp [πV]
        rcases hpi : eFin.symm (πV i) with iC | i'
        · rcases hpj : eFin.symm (πV j) with jC | j'
          · exfalso
            have h1 : (πV i).1 = iC.1 := by
              have h' := congrArg (fun x ↦ (eFin x).1) hpi
              rw [Equiv.apply_symm_apply] at h'; simpa [eFin] using h'
            have h2 : (πV j).1 = jC.1 := by
              have h' := congrArg (fun x ↦ (eFin x).1) hpj
              rw [Equiv.apply_symm_apply] at h'; simpa [eFin] using h'
            have hlt_C : jC < iC := Fin.lt_def.mpr (by rw [← h1, ← h2]; exact hπ_lt)
            have hkey_j : kacWardDartKey G z (kacWardVertexEquiv G hz hω j).1 =
                kacWardDartKey G z (kacWardVertexEquiv G hz hC jC).1 := by
              rw [hj_eq]; simp [eVtxSum, hpj, eSum]
            have hkey_i : kacWardDartKey G z (kacWardVertexEquiv G hz hω i).1 =
                kacWardDartKey G z (kacWardVertexEquiv G hz hC iC).1 := by
              rw [hi_eq]; simp [eVtxSum, hpi, eSum]
            rw [hkey_i, hkey_j] at hkey_lt
            exact (kacWardVertexEquiv_strictMono G hz hC hlt_C).asymm hkey_lt
          · exfalso
            have h1 : (πV i).1 < 2 * C.card := by
              have h' := congrArg (fun x ↦ (eFin x).1) hpi
              rw [Equiv.apply_symm_apply] at h'; simp [eFin] at h'; omega
            have h2 : 2 * C.card ≤ (πV j).1 := by
              have h' := congrArg (fun x ↦ (eFin x).1) hpj
              rw [Equiv.apply_symm_apply] at h'; simp [eFin] at h'; omega
            have : (πV j).1 < (πV i).1 := hπ_lt; omega
        · rcases hpj : eFin.symm (πV j) with jC | j'
          · refine ⟨(kacWardVertexEquiv G hz hω' i', kacWardVertexEquiv G hz hC jC), ?_, ?_⟩
            · rw [Finset.mem_filter]
              refine ⟨Finset.mem_univ _, ?_⟩
              have hkey_i : kacWardDartKey G z (kacWardVertexEquiv G hz hω i).1 =
                  kacWardDartKey G z (kacWardVertexEquiv G hz hω' i').1 := by
                rw [hi_eq]; simp [eVtxSum, hpi, eSum]
              have hkey_j : kacWardDartKey G z (kacWardVertexEquiv G hz hω j).1 =
                  kacWardDartKey G z (kacWardVertexEquiv G hz hC jC).1 := by
                rw [hj_eq]; simp [eVtxSum, hpj, eSum]
              rwa [← hkey_i, ← hkey_j]
            · apply Prod.ext
              · apply (kacWardVertexEquiv G hz hω).injective
                rw [Equiv.apply_symm_apply, hi_eq]; simp [eVtxSum, hpi]
              · apply (kacWardVertexEquiv G hz hω).injective
                rw [Equiv.apply_symm_apply, hj_eq]; simp [eVtxSum, hpj]
          · exfalso
            have h1 : (πV i).1 = 2 * C.card + i'.1 := by
              have h' := congrArg (fun x ↦ (eFin x).1) hpi
              rw [Equiv.apply_symm_apply] at h'; simpa [eFin] using h'
            have h2 : (πV j).1 = 2 * C.card + j'.1 := by
              have h' := congrArg (fun x ↦ (eFin x).1) hpj
              rw [Equiv.apply_symm_apply] at h'; simpa [eFin] using h'
            have hlt' : j' < i' := Fin.lt_def.mpr (by have : (πV j).1 < (πV i).1 := hπ_lt; omega)
            have hkey_j : kacWardDartKey G z (kacWardVertexEquiv G hz hω j).1 =
                kacWardDartKey G z (kacWardVertexEquiv G hz hω' j').1 := by
              rw [hj_eq]; simp [eVtxSum, hpj, eSum]
            have hkey_i : kacWardDartKey G z (kacWardVertexEquiv G hz hω i).1 =
                kacWardDartKey G z (kacWardVertexEquiv G hz hω' i').1 := by
              rw [hi_eq]; simp [eVtxSum, hpi, eSum]
            rw [hkey_i, hkey_j] at hkey_lt
            exact (kacWardVertexEquiv_strictMono G hz hω' hlt').asymm hkey_lt
    have hmem_dart : ∀ k : Fin c.length, (hc.dartAt k).edge ∈ C := fun k ↦
      List.mem_toFinset.mpr (hc.dartAt_edge_mem_edges k)
    let d1 : Fin c.length → SubgraphDart G C := fun k ↦ ⟨hc.dartAt k, hmem_dart k⟩
    let d2 : Fin c.length → SubgraphDart G C := fun k ↦
      ⟨(hc.dartAt ((finRotate c.length).symm k)).symm, by simpa using hmem_dart _⟩
    have hd1_ne_d2 : ∀ k : Fin c.length, d1 k ≠ d2 k := fun k h ↦ by
      have hval := congrArg (fun d : SubgraphDart G C ↦ d.1.edge) h
      simp only [d1, d2, Dart.edge_symm] at hval
      have hk : k ≠ (finRotate c.length).symm k := fun heq ↦
        (hc.dartAt k).fst_ne_snd (by
          rw [hc.dartAt_fst, hc.dartAt_snd, ((finRotate c.length).symm_apply_eq.mp heq.symm).symm])
      exact hc.dartAt_edge_ne hk hval
    let eVtxC_fun : Fin c.length × Fin 2 → SubgraphDart G C := fun p ↦
      if p.2 = 0 then d1 p.1 else d2 p.1
    have heVtxC_inj : Function.Injective eVtxC_fun := by
      rintro ⟨k₁, b₁⟩ ⟨k₂, b₂⟩ h
      have hfst : c.getVert k₁.1 = c.getVert k₂.1 := by
        have h1 : (eVtxC_fun (k₁, b₁)).1.fst = c.getVert k₁.1 := by
          fin_cases b₁
          · rfl
          · change c.getVert (finRotate c.length ((finRotate c.length).symm k₁)).1 = c.getVert k₁.1
            rw [Equiv.apply_symm_apply]
        have h2 : (eVtxC_fun (k₂, b₂)).1.fst = c.getVert k₂.1 := by
          fin_cases b₂
          · rfl
          · change c.getVert (finRotate c.length ((finRotate c.length).symm k₂)).1 = c.getVert k₂.1
            rw [Equiv.apply_symm_apply]
        rw [← h1, ← h2, h]
      have hk : k₁ = k₂ := hc.getVert_fin_injective hfst
      subst hk
      fin_cases b₁ <;> fin_cases b₂
      · rfl
      · exact absurd h (hd1_ne_d2 k₁)
      · exact absurd h.symm (hd1_ne_d2 k₁)
      · rfl
    let eVtxC : Fin c.length × Fin 2 ≃ SubgraphDart G C :=
      Equiv.ofBijective eVtxC_fun
        ((Fintype.bijective_iff_injective_and_card eVtxC_fun).mpr
          ⟨heVtxC_inj, by
            rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
              card_subgraphDart G hz hC, hC_card]; ring⟩)
    have hpair_eq :
        pairSet.card =
          ∑ k : Fin c.length, ∑ d' : SubgraphDart G ω',
            ((if kacWardDartKey G z d'.1 < kacWardDartKey G z (d1 k).1 then 1 else 0) +
             (if kacWardDartKey G z d'.1 < kacWardDartKey G z (d2 k).1 then 1 else 0)) := by
      have h1 : pairSet.card =
          ∑ dC : SubgraphDart G C, ∑ d' : SubgraphDart G ω',
            if kacWardDartKey G z d'.1 < kacWardDartKey G z dC.1 then 1 else 0 := by
        rw [Finset.card_filter, Fintype.sum_prod_type_right]
      rw [h1, ← Equiv.sum_comp eVtxC, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Fin.sum_univ_two, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d' _ ↦ ?_
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp [eVtxC, eVtxC_fun, h10]
    have hmod_term : ∀ (k : Fin c.length) (d' : SubgraphDart G ω'),
        ((if kacWardDartKey G z d'.1 < kacWardDartKey G z (d1 k).1 then 1 else 0) +
         (if kacWardDartKey G z d'.1 < kacWardDartKey G z (d2 k).1 then 1 else 0)) % 2 =
        (if d'.1.fst = c.getVert k.1 ∧
            min (dartAngle z (hc.dartAt k))
                (dartAngle z (hc.dartAt ((finRotate c.length).symm k)).symm) <
              dartAngle z d'.1 ∧
            dartAngle z d'.1 <
              max (dartAngle z (hc.dartAt k))
                  (dartAngle z (hc.dartAt ((finRotate c.length).symm k)).symm)
          then 1 else 0) % 2 := by
      intro k d'
      have hfst1 : (d1 k).1.fst = c.getVert k.1 := rfl
      have hfst2 : (d2 k).1.fst = c.getVert k.1 := by
        change c.getVert (finRotate c.length ((finRotate c.length).symm k)).1 = c.getVert k.1
        rw [Equiv.apply_symm_apply]
      by_cases hfv : d'.1.fst = c.getVert k.1
      · have hne1 : d'.1 ≠ (d1 k).1 := fun h ↦
          Finset.disjoint_left.mp hdisj (d1 k).2 (h ▸ d'.2)
        have hne2 : d'.1 ≠ (d2 k).1 := fun h ↦
          Finset.disjoint_left.mp hdisj (d2 k).2 (h ▸ d'.2)
        have hang1 : dartAngle z d'.1 ≠ dartAngle z (d1 k).1 :=
          hz.dartAngle_ne (hfv.trans hfst1.symm) hne1
        have hang2 : dartAngle z d'.1 ≠ dartAngle z (d2 k).1 :=
          hz.dartAngle_ne (hfv.trans hfst2.symm) hne2
        have hlt1 : kacWardDartKey G z d'.1 < kacWardDartKey G z (d1 k).1 ↔
            dartAngle z d'.1 < dartAngle z (d1 k).1 := by
          rw [kacWardDartKey_lt_iff, hfv, hfst1]; simp
        have hlt2 : kacWardDartKey G z d'.1 < kacWardDartKey G z (d2 k).1 ↔
            dartAngle z d'.1 < dartAngle z (d2 k).1 := by
          rw [kacWardDartKey_lt_iff, hfv, hfst2]; simp
        rw [if_congr hlt1 rfl rfl, if_congr hlt2 rfl rfl]
        dsimp only [d1, d2] at hang1 hang2 ⊢
        rcases lt_or_gt_of_ne hang1 with h1 | h1 <;> rcases lt_or_gt_of_ne hang2 with h2 | h2
        · have hnot : ¬ (min (dartAngle z (hc.dartAt k))
              (dartAngle z (hc.dartAt ((finRotate c.length).symm k)).symm) < dartAngle z d'.1) :=
            not_lt.mpr (le_min h1.le h2.le)
          rw [ite_eq_left h1, ite_eq_left h2, ite_eq_right (fun h ↦ hnot h.2.1)]
        · have hmin : min (dartAngle z (hc.dartAt k))
              (dartAngle z (hc.dartAt ((finRotate c.length).symm k)).symm) < dartAngle z d'.1 :=
            min_lt_iff.mpr (Or.inr h2)
          have hmax : dartAngle z d'.1 < max (dartAngle z (hc.dartAt k))
              (dartAngle z (hc.dartAt ((finRotate c.length).symm k)).symm) :=
            lt_max_iff.mpr (Or.inl h1)
          rw [ite_eq_left h1, ite_eq_right h2.not_gt, ite_eq_left ⟨hfv, hmin, hmax⟩]
        · have hmin : min (dartAngle z (hc.dartAt k))
              (dartAngle z (hc.dartAt ((finRotate c.length).symm k)).symm) < dartAngle z d'.1 :=
            min_lt_iff.mpr (Or.inl h1)
          have hmax : dartAngle z d'.1 < max (dartAngle z (hc.dartAt k))
              (dartAngle z (hc.dartAt ((finRotate c.length).symm k)).symm) :=
            lt_max_iff.mpr (Or.inr h2)
          rw [ite_eq_right h1.not_gt, ite_eq_left h2, ite_eq_left ⟨hfv, hmin, hmax⟩]
        · have hnot : ¬ (dartAngle z d'.1 < max (dartAngle z (hc.dartAt k))
              (dartAngle z (hc.dartAt ((finRotate c.length).symm k)).symm)) :=
            not_lt.mpr (max_le h1.le h2.le)
          rw [ite_eq_right h1.not_gt, ite_eq_right h2.not_gt, ite_eq_right (fun h ↦ hnot h.2.2)]
      · have hlt1 : kacWardDartKey G z d'.1 < kacWardDartKey G z (d1 k).1 ↔
            Fintype.equivFin V d'.1.fst < Fintype.equivFin V (c.getVert k.1) := by
          rw [kacWardDartKey_lt_iff, hfst1]; simp [hfv]
        have hlt2 : kacWardDartKey G z d'.1 < kacWardDartKey G z (d2 k).1 ↔
            Fintype.equivFin V d'.1.fst < Fintype.equivFin V (c.getVert k.1) := by
          rw [kacWardDartKey_lt_iff, hfst2]; simp [hfv]
        rw [if_congr hlt1 rfl rfl, if_congr hlt2 rfl rfl]
        have hrhs : (if d'.1.fst = c.getVert k.1 ∧
            min (dartAngle z (hc.dartAt k))
                (dartAngle z (hc.dartAt ((finRotate c.length).symm k)).symm) <
              dartAngle z d'.1 ∧
            dartAngle z d'.1 <
              max (dartAngle z (hc.dartAt k))
                  (dartAngle z (hc.dartAt ((finRotate c.length).symm k)).symm)
          then 1 else 0) = 0 := ite_eq_right (fun h ↦ hfv h.1)
        rw [hrhs]
        by_cases hlt : Fintype.equivFin V d'.1.fst < Fintype.equivFin V (c.getVert k.1)
        · rw [ite_eq_left hlt]
        · rw [ite_eq_right hlt]
    have hpow_mod : ∀ a b : ℕ, a % 2 = b % 2 → (-1 : ℤˣ) ^ a = (-1 : ℤˣ) ^ b := fun a b h ↦ by
      rcases Nat.even_or_odd a with ha | ha
      · have hb : Even b := Nat.even_iff.mpr (h ▸ Nat.even_iff.mp ha)
        rw [ha.neg_one_pow, hb.neg_one_pow]
      · have hb : Odd b := Nat.odd_iff.mpr (h ▸ Nat.odd_iff.mp ha)
        rw [ha.neg_one_pow, hb.neg_one_pow]
    have hsum_mod : pairSet.card % 2 =
        (∑ k : Fin c.length,
          ((Finset.univ : Finset (SubgraphDart G ω')).filter fun d ↦
            d.1.fst = c.getVert k.1 ∧
            min (dartAngle z (hc.dartAt k))
                (dartAngle z (hc.dartAt ((finRotate c.length).symm k)).symm) <
              dartAngle z d.1 ∧
            dartAngle z d.1 <
              max (dartAngle z (hc.dartAt k))
                  (dartAngle z (hc.dartAt ((finRotate c.length).symm k)).symm)).card) % 2 := by
      rw [hpair_eq]
      simp_rw [Finset.card_filter]
      rw [Finset.sum_nat_mod]
      conv_rhs => rw [Finset.sum_nat_mod]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_nat_mod]
      conv_rhs => rw [Finset.sum_nat_mod]
      congr 1
      exact Finset.sum_congr rfl fun d' _ ↦ hmod_term k d'
    change (-1 : ℤˣ) ^ invSet.card = _
    rw [hinv_card]
    exact hpow_mod _ _ hsum_mod
  rw [kacWardSign_def, kacWardSign_def, kacWardSign_def, hfac, Equiv.Perm.sign_trans,
    Equiv.Perm.sign_trans, hπE_sign, hσSum_sign, hπV_sign, hcard_union, pow_add, one_mul]
  ac_rfl

private lemma inOpenCCWSector_iff_arg_between {u v w : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (huv : u.arg ≠ v.arg) (huw : u.arg ≠ w.arg) (hvw : v.arg ≠ w.arg) :
    Polygon.InOpenCCWSector u v w ↔
      if u.arg < v.arg then u.arg < w.arg ∧ w.arg < v.arg
      else ¬ (v.arg < w.arg ∧ w.arg < u.arg) := by
  have hccw : ∀ a b : ℂ, a ≠ 0 → b ≠ 0 → a.arg ≠ b.arg →
      Polygon.ccwAngle a b = if a.arg < b.arg then b.arg - a.arg else b.arg - a.arg + 2 * π := by
    intro a b ha hb hab
    have hcoe : (Complex.arg (b / a) : Real.Angle) = ((b.arg - a.arg : ℝ) : Real.Angle) := by
      rw [Complex.arg_div_coe_angle hb ha, Real.Angle.coe_sub]
    have h1 := Complex.neg_pi_lt_arg a; have h2 := Complex.arg_le_pi a
    have h3 := Complex.neg_pi_lt_arg b; have h4 := Complex.arg_le_pi b
    rw [Polygon.ccwAngle_def]
    have htoReal : (Complex.arg (b / a) : Real.Angle).toReal = Complex.arg (b / a) :=
      Complex.arg_coe_angle_toReal_eq_arg _
    by_cases hlt : a.arg < b.arg
    · rw [ite_eq_left hlt]
      by_cases hle : b.arg - a.arg ≤ π
      · have harg : (b / a).arg = b.arg - a.arg := by
          rw [← htoReal, hcoe]
          exact Real.Angle.toReal_coe_eq_self_iff.mpr ⟨by linarith, hle⟩
        rw [harg, ite_eq_left (by linarith)]
      · have harg : (b / a).arg = b.arg - a.arg - 2 * π := by
          rw [← htoReal, hcoe]
          have hsh : ((b.arg - a.arg : ℝ) : Real.Angle) =
              ((b.arg - a.arg - 2 * π : ℝ) : Real.Angle) := by
            rw [Real.Angle.coe_sub (b.arg - a.arg) (2 * π), Real.Angle.coe_two_pi, sub_zero]
          rw [hsh]
          exact Real.Angle.toReal_coe_eq_self_iff.mpr ⟨by linarith, by linarith⟩
        rw [harg, ite_eq_right (by linarith)]; ring
    · have hgt : b.arg < a.arg := lt_of_le_of_ne (not_lt.mp hlt) hab.symm
      rw [ite_eq_right hlt]
      by_cases hlt' : -π < b.arg - a.arg
      · have harg : (b / a).arg = b.arg - a.arg := by
          rw [← htoReal, hcoe]
          exact Real.Angle.toReal_coe_eq_self_iff.mpr ⟨hlt', by linarith⟩
        rw [harg, ite_eq_right (by linarith)]
      · have harg : (b / a).arg = b.arg - a.arg + 2 * π := by
          rw [← htoReal, hcoe]
          have hsh : ((b.arg - a.arg : ℝ) : Real.Angle) =
              ((b.arg - a.arg + 2 * π : ℝ) : Real.Angle) := by
            rw [Real.Angle.coe_add (b.arg - a.arg) (2 * π), Real.Angle.coe_two_pi, add_zero]
          rw [hsh]
          exact Real.Angle.toReal_coe_eq_self_iff.mpr ⟨by linarith, by linarith⟩
        rw [harg, ite_eq_left (by linarith)]
  rw [Polygon.inOpenCCWSector_iff, hccw u w hu hw huw, hccw u v hu hv huv]
  have hpi := Real.pi_pos
  have hu1 := Complex.neg_pi_lt_arg u; have hu2 := Complex.arg_le_pi u
  have hv1 := Complex.neg_pi_lt_arg v; have hv2 := Complex.arg_le_pi v
  have hw1 := Complex.neg_pi_lt_arg w; have hw2 := Complex.arg_le_pi w
  rcases lt_or_gt_of_ne huv with h1 | h1 <;> rcases lt_or_gt_of_ne huw with h2 | h2 <;>
    rcases lt_or_gt_of_ne hvw with h3 | h3
  · rw [ite_eq_left h2, ite_eq_left h1, ite_eq_left h1]
    exact ⟨fun ⟨_, _, h⟩ ↦ by linarith, fun ⟨_, h⟩ ↦ by linarith⟩
  · rw [ite_eq_left h2, ite_eq_left h1, ite_eq_left h1]
    exact ⟨fun _ ↦ ⟨h2, h3⟩, fun _ ↦ ⟨hw, by linarith, by linarith⟩⟩
  · rw [ite_eq_right h2.not_gt, ite_eq_left h1, ite_eq_left h1]
    exact ⟨fun ⟨_, _, h⟩ ↦ by linarith, fun ⟨h, _⟩ ↦ by linarith⟩
  · rw [ite_eq_right h2.not_gt, ite_eq_left h1, ite_eq_left h1]
    exact ⟨fun ⟨_, _, h⟩ ↦ by linarith, fun ⟨h, _⟩ ↦ by linarith⟩
  · rw [ite_eq_left h2, ite_eq_right h1.not_gt, ite_eq_right h1.not_gt]
    exact ⟨fun _ ⟨_, h⟩ ↦ by linarith, fun _ ↦ ⟨hw, by linarith, by linarith⟩⟩
  · rw [ite_eq_left h2, ite_eq_right h1.not_gt, ite_eq_right h1.not_gt]
    exact ⟨fun _ ⟨_, h⟩ ↦ by linarith, fun _ ↦ ⟨hw, by linarith, by linarith⟩⟩
  · rw [ite_eq_right h2.not_gt, ite_eq_right h1.not_gt, ite_eq_right h1.not_gt]
    exact ⟨fun ⟨_, _, h⟩ _ ↦ by linarith, fun h ↦ absurd ⟨h3, h2⟩ h⟩
  · rw [ite_eq_right h2.not_gt, ite_eq_right h1.not_gt, ite_eq_right h1.not_gt]
    exact ⟨fun _ ⟨h, _⟩ ↦ by linarith, fun _ ↦ ⟨hw, by linarith, by linarith⟩⟩

/-- **Jordan-curve parity for even subgraphs**: for any simple cycle `c` in `G` and any
edge-disjoint even subgraph `ω' ∈ G.evenSubgraphs`, the total number of darts of `ω'` at vertices
of `c` whose `dartAngle` lies strictly between the two cycle `dartAngle`s at that vertex is even. -/
private lemma even_sum_between_dartAngles_of_isCycle (G : SimpleGraph V) [DecidableRel G.Adj]
    {z : V → ℂ} (hz : G.IsStraightLinePlanarEmbedding z) {u : V} {c : G.Walk u u} (hc : c.IsCycle)
    {ω' : Finset (Sym2 V)} (hω'_even : ω' ∈ G.evenSubgraphs)
    (hdisj : Disjoint c.edges.toFinset ω') :
    Even (∑ k : Fin c.length,
      ((Finset.univ : Finset (SubgraphDart G ω')).filter fun d ↦
        d.1.fst = c.getVert k.1 ∧
        min (dartAngle z (hc.dartAt k))
            (dartAngle z (hc.dartAt ((finRotate c.length).symm k)).symm) <
          dartAngle z d.1 ∧
        dartAngle z d.1 <
          max (dartAngle z (hc.dartAt k))
              (dartAngle z (hc.dartAt ((finRotate c.length).symm k)).symm)).card) := by
  have hlen3 : 3 ≤ c.length := hc.three_le_length
  have : NeZero c.length := ⟨by omega⟩
  have hsim := hc.isSimple_toPolygon hz
  obtain ⟨hω'_sub, hω'_deg⟩ := (mem_evenSubgraphs_iff G).mp hω'_even
  set poly₀ := c.toPolygon z
  have hdisj_seg : ∀ {a b : V}, s(a, b) ∈ ω' →
      Disjoint (openSegment ℝ (z a) (z b)) (poly₀.boundary ℝ) := by
    intro a b hab
    have hadj : G.Adj a b := G.mem_edgeFinset.mp (hω'_sub hab)
    rw [Set.disjoint_left]
    intro p hp hpb
    obtain ⟨k, s, hs, hpk⟩ := Polygon.mem_boundary_iff.mp hpb
    have hpk_seg : p ∈ segment ℝ (z (hc.dartAt k).fst) (z (hc.dartAt k).snd) := by
      rw [← hc.edgeSet_toPolygon_eq_segment z k, Polygon.edgeSet_eq_image_edgePath]
      exact ⟨s, hs, hpk⟩
    have hmem_c : (hc.dartAt k).edge ∈ c.edges.toFinset :=
      List.mem_toFinset.mpr (hc.dartAt_edge_mem_edges k)
    have hne_e : s(a, b) ≠ s((hc.dartAt k).fst, (hc.dartAt k).snd) := fun h ↦ by
      have h' : (hc.dartAt k).edge ∈ ω' := by rw [← Dart.sym2Mk_fst_snd, ← h]; exact hab
      exact Finset.disjoint_left.mp hdisj hmem_c h'
    have hseg : p ∈ openSegment ℝ (z (hc.dartAt k).fst) (z (hc.dartAt k).snd) ∨
        p = z (hc.dartAt k).fst ∨ p = z (hc.dartAt k).snd := by
      obtain ⟨s', t', hs', ht', hst', rfl⟩ := hpk_seg
      rcases hs'.eq_or_lt with rfl | hs''
      · exact Or.inr (Or.inr (by simp [show t' = 1 by linarith]))
      · rcases ht'.eq_or_lt with rfl | ht''
        · exact Or.inr (Or.inl (by simp [show s' = 1 by linarith]))
        · exact Or.inl ⟨s', t', hs'', ht'', hst', rfl⟩
    have hnot_end : ∀ (x y : ℂ), x ≠ y → x ∉ openSegment ℝ x y ∧ y ∉ openSegment ℝ x y := by
      intro x y hxy
      refine ⟨?_, ?_⟩
      · rintro ⟨s', t', _, ht', hst', heq⟩
        have : (t' : ℂ) * (y - x) = 0 := by
          have hs' : s' = 1 - t' := by linarith
          subst hs'; simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one] at heq
          linear_combination heq
        exact (mul_eq_zero.mp this).elim
          (Complex.ofReal_ne_zero.mpr ht'.ne') (sub_ne_zero.mpr hxy.symm)
      · rintro ⟨s', t', hs', _, hst', heq⟩
        have : (s' : ℂ) * (x - y) = 0 := by
          have ht' : t' = 1 - s' := by linarith
          subst ht'; simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one] at heq
          linear_combination heq
        exact (mul_eq_zero.mp this).elim
          (Complex.ofReal_ne_zero.mpr hs'.ne') (sub_ne_zero.mpr hxy)
    have hne_ab : z a ≠ z b := fun h ↦ hadj.ne (hz.1 h)
    rcases hseg with hpo | rfl | rfl
    · exact Set.disjoint_left.mp (hz.2.1 hadj (hc.dartAt k).adj hne_e) hp hpo
    · by_cases ha : (hc.dartAt k).fst = a
      · exact (hnot_end _ _ hne_ab).1 (ha ▸ hp)
      · by_cases hb : (hc.dartAt k).fst = b
        · exact (hnot_end _ _ hne_ab).2 (hb ▸ hp)
        · exact hz.2.2 hadj ha hb hp
    · by_cases ha : (hc.dartAt k).snd = a
      · exact (hnot_end _ _ hne_ab).1 (ha ▸ hp)
      · by_cases hb : (hc.dartAt k).snd = b
        · exact (hnot_end _ _ hne_ab).2 (hb ▸ hp)
        · exact hz.2.2 hadj ha hb hp
  have hvert_not_bdry : ∀ v : V, (∀ k : Fin c.length, c.getVert k.1 ≠ v) →
      z v ∉ poly₀.boundary ℝ := by
    intro v hv hvb
    obtain ⟨k, s, hs, hpk⟩ := Polygon.mem_boundary_iff.mp hvb
    have hpk_seg : z v ∈ segment ℝ (z (hc.dartAt k).fst) (z (hc.dartAt k).snd) := by
      rw [← hc.edgeSet_toPolygon_eq_segment z k, Polygon.edgeSet_eq_image_edgePath]
      exact ⟨s, hs, hpk⟩
    obtain ⟨s', t', hs', ht', hst', heq⟩ := hpk_seg
    rcases hs'.eq_or_lt with rfl | hs''
    · have : z v = z (hc.dartAt k).snd := by simpa [show t' = 1 by linarith] using heq.symm
      exact hv (finRotate c.length k) (hz.1 this.symm)
    · rcases ht'.eq_or_lt with rfl | ht''
      · have : z v = z (hc.dartAt k).fst := by simpa [show s' = 1 by linarith] using heq.symm
        exact hv k (hz.1 this.symm)
      · exact hz.2.2 (hc.dartAt k).adj (hv k).symm (hv (finRotate c.length k)).symm
          ⟨s', t', hs'', ht'', hst', heq⟩
  have hseg_dichotomy : ∀ {a b : V}, s(a, b) ∈ ω' →
      openSegment ℝ (z a) (z b) ⊆ poly₀.interiorRegion ∨
      Disjoint (openSegment ℝ (z a) (z b)) poly₀.interiorRegion := by
    intro a b hab
    by_cases hne : (openSegment ℝ (z a) (z b) ∩ poly₀.interiorRegion).Nonempty
    · left
      obtain ⟨p, hp_seg, hp_in⟩ := hne
      have hpre : IsPreconnected (openSegment ℝ (z a) (z b)) :=
        (convex_openSegment (z a) (z b)).isPreconnected
      have hp_fh : p ∈ TauCeti.filledHull (poly₀.boundary ℝ) :=
        (Polygon.mem_interiorRegion_iff.mp hp_in).1
      have hfh : openSegment ℝ (z a) (z b) ⊆ TauCeti.filledHull (poly₀.boundary ℝ) :=
        hpre.subset_filledHull (hdisj_seg hab) ⟨p, hp_seg, hp_fh⟩
      exact fun q hq ↦
        Polygon.mem_interiorRegion_iff.mpr ⟨hfh hq, Set.disjoint_left.mp (hdisj_seg hab) hq⟩
    · right
      exact Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hne)
  have hcl_bdry : IsClosed (poly₀.boundary ℝ) := by
    rw [Polygon.boundary]
    refine isClosed_iUnion_of_finite fun k ↦ ?_
    rw [Polygon.edgeSet_eq_image_edgePath]
    exact (isCompact_Icc.image (AffineMap.lineMap_continuous)).isClosed
  have hopen_int : IsOpen poly₀.interiorRegion := by
    rw [Polygon.interiorRegion_def]; exact hcl_bdry.isOpen_filledHull_sdiff
  have hvert_in_edge_in : ∀ {a b : V}, s(a, b) ∈ ω' → z a ∈ poly₀.interiorRegion →
      openSegment ℝ (z a) (z b) ⊆ poly₀.interiorRegion := by
    intro a b hab ha_in
    refine (hseg_dichotomy hab).resolve_right fun hdisj_in ↦ ?_
    have hcont : Continuous (fun t : ℝ ↦ (1 - t) • z a + t • z b) := by fun_prop
    have h0 : ((1 - (0 : ℝ)) • z a + (0 : ℝ) • z b) ∈ poly₀.interiorRegion := by simpa using ha_in
    have hev : ∀ᶠ t : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        (1 - t) • z a + t • z b ∈ poly₀.interiorRegion :=
      nhdsWithin_le_nhds (hcont.continuousAt.preimage_mem_nhds (hopen_int.mem_nhds h0))
    obtain ⟨t, ht_in, ht_ioo⟩ := (hev.and (Ioo_mem_nhdsGT zero_lt_one)).exists
    exact Set.disjoint_left.mp hdisj_in
      ⟨1 - t, t, sub_pos.mpr ht_ioo.2, ht_ioo.1, sub_add_cancel 1 t, rfl⟩ ht_in
  have hvert_out_edge_out : ∀ {a b : V}, s(a, b) ∈ ω' →
      z a ∉ TauCeti.filledHull (poly₀.boundary ℝ) →
      Disjoint (openSegment ℝ (z a) (z b)) poly₀.interiorRegion := by
    intro a b hab ha_out
    have hopen_out : IsOpen (TauCeti.filledHull (poly₀.boundary ℝ))ᶜ :=
      hcl_bdry.isClosed_filledHull.isOpen_compl
    refine (hseg_dichotomy hab).resolve_left fun hsub_in ↦ ?_
    have hcont : Continuous (fun t : ℝ ↦ (1 - t) • z a + t • z b) := by fun_prop
    have h0 : ((1 - (0 : ℝ)) • z a + (0 : ℝ) • z b) ∈
        (TauCeti.filledHull (poly₀.boundary ℝ))ᶜ := by simpa using ha_out
    have hev : ∀ᶠ t : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        (1 - t) • z a + t • z b ∉ TauCeti.filledHull (poly₀.boundary ℝ) :=
      nhdsWithin_le_nhds (hcont.continuousAt.preimage_mem_nhds (hopen_out.mem_nhds h0))
    obtain ⟨t, ht_out, ht_ioo⟩ := (hev.and (Ioo_mem_nhdsGT zero_lt_one)).exists
    exact ht_out (Polygon.mem_interiorRegion_iff.mp
      (hsub_in ⟨1 - t, t, sub_pos.mpr ht_ioo.2, ht_ioo.1, sub_add_cancel 1 t, rfl⟩)).1
  classical
  let ωIn : Finset (Sym2 V) := ω'.filter fun e ↦
    Sym2.lift ⟨fun a b ↦ openSegment ℝ (z a) (z b) ⊆ poly₀.interiorRegion,
      fun a b ↦ by simp [openSegment_symm]⟩ e
  have hmem_ωIn : ∀ {a b : V}, s(a, b) ∈ ωIn ↔
      s(a, b) ∈ ω' ∧ openSegment ℝ (z a) (z b) ⊆ poly₀.interiorRegion := by
    intro a b; simp [ωIn]
  have hhand : Even (∑ v : V, (ωIn.filter (v ∈ ·)).card) := by
    have hsum : (∑ v : V, (ωIn.filter (v ∈ ·)).card) = 2 * ωIn.card := by
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
      have h2 : ∀ e ∈ ωIn, (∑ v : V, if v ∈ e then 1 else 0) = 2 := by
        intro e he
        have heG : e ∈ G.edgeSet := G.mem_edgeFinset.mp (hω'_sub (Finset.mem_filter.mp he).1)
        induction e using Sym2.ind with | _ a b =>
        have hab : a ≠ b := heG.ne
        rw [← Finset.card_filter]
        have hpair : (Finset.univ : Finset V).filter (· ∈ s(a, b)) = {a, b} := by
          ext v; simp [Sym2.mem_iff]
        rw [hpair, Finset.card_pair hab]
      rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
    rw [hsum]; exact even_two_mul _
  let cycleVerts : Finset V := Finset.univ.image fun k : Fin c.length ↦ c.getVert k.1
  have hnoncycle_even : ∀ v ∈ cycleVertsᶜ, Even (ωIn.filter (v ∈ ·)).card := by
    intro v hv
    have hv_not : ∀ k : Fin c.length, c.getVert k.1 ≠ v := fun k hk ↦
      (Finset.mem_compl.mp hv) (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk⟩)
    by_cases hvin : z v ∈ poly₀.interiorRegion
    · have heq : ωIn.filter (v ∈ ·) = ω'.filter (v ∈ ·) := by
        ext e; simp only [Finset.mem_filter]
        refine ⟨fun h ↦ ⟨(Finset.mem_filter.mp h.1).1, h.2⟩, fun ⟨heω, hve⟩ ↦ ⟨?_, hve⟩⟩
        obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hve
        exact hmem_ωIn.mpr ⟨heω, hvert_in_edge_in heω hvin⟩
      rw [heq]; exact hω'_deg v
    · have hv_out : z v ∉ TauCeti.filledHull (poly₀.boundary ℝ) :=
        fun hfh ↦ hvin (Polygon.mem_interiorRegion_iff.mpr ⟨hfh, hvert_not_bdry v hv_not⟩)
      have hemp : ωIn.filter (v ∈ ·) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro e he
        obtain ⟨heIn, hve⟩ := Finset.mem_filter.mp he
        obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hve
        obtain ⟨heω, hsub⟩ := hmem_ωIn.mp heIn
        have hdisj_in := hvert_out_edge_out heω hv_out
        have hmid : (1 / 2 : ℝ) • z v + (1 / 2 : ℝ) • z w ∈ openSegment ℝ (z v) (z w) :=
          ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
        exact Set.disjoint_left.mp hdisj_in hmid (hsub hmid)
      rw [hemp, Finset.card_empty]; exact Even.zero
  have hcycle_in_even : Even (∑ k : Fin c.length, (ωIn.filter (c.getVert k.1 ∈ ·)).card) := by
    have hsplit : (∑ v : V, (ωIn.filter (v ∈ ·)).card) =
        (∑ v ∈ cycleVerts, (ωIn.filter (v ∈ ·)).card) +
        (∑ v ∈ cycleVertsᶜ, (ωIn.filter (v ∈ ·)).card) := by
      rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
    have h2 : Even (∑ v ∈ cycleVertsᶜ, (ωIn.filter (v ∈ ·)).card) :=
      Finset.even_sum _ hnoncycle_even
    have h1 : Even (∑ v ∈ cycleVerts, (ωIn.filter (v ∈ ·)).card) := by
      rw [hsplit] at hhand; exact (Nat.even_add.mp hhand).mpr h2
    have himg : (∑ v ∈ cycleVerts, (ωIn.filter (v ∈ ·)).card) =
        ∑ k : Fin c.length, (ωIn.filter (c.getVert k.1 ∈ ·)).card :=
      Finset.sum_image fun a _ b _ h ↦ hc.getVert_fin_injective h
    rwa [← himg]
  have hdart_in_iff : ∀ (k : Fin c.length) (d : SubgraphDart G ω'), d.1.fst = c.getVert k.1 →
      (openSegment ℝ (z d.1.fst) (z d.1.snd) ⊆ poly₀.interiorRegion ↔
        if poly₀.IsPositivelyOriented then
          Polygon.InOpenCCWSector (poly₀.outVec k) (poly₀.inVec k) (z d.1.snd - z d.1.fst)
        else
          Polygon.InOpenCCWSector (poly₀.inVec k) (poly₀.outVec k) (z d.1.snd - z d.1.fst)) := by
    intro k d hfst
    have hdk_eq : z d.1.fst = poly₀ k := congrArg z hfst
    have hne_pt : z d.1.snd ≠ poly₀ k := hdk_eq ▸ hz.dart_snd_ne_fst d.1
    split_ifs with hpos
    · constructor
      · intro hseg; rw [hdk_eq] at hseg ⊢
        exact hpos.inOpenCCWSector_of_openSegment_subset k hne_pt hseg
      · intro hsec
        refine (hseg_dichotomy d.2).resolve_right fun hdisj_in ↦ ?_
        have hev := hpos.eventually_add_smul_mem_interiorRegion k (hdk_eq ▸ hsec)
        obtain ⟨t, ht_in, ht_ioo⟩ := (hev.and (Ioo_mem_nhdsGT zero_lt_one)).exists
        have hmem_seg : poly₀ k + t • (z d.1.snd - poly₀ k) ∈
            openSegment ℝ (z d.1.fst) (z d.1.snd) := by
          refine ⟨1 - t, t, sub_pos.mpr ht_ioo.2, ht_ioo.1, sub_add_cancel 1 t, ?_⟩
          rw [hdk_eq]; simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]; ring
        exact Set.disjoint_left.mp hdisj_in hmem_seg ht_in
    · have hrev : poly₀.reverse.IsPositivelyOriented :=
        hsim.isPositivelyOriented_or_reverse.resolve_left hpos
      have hpt_rev : poly₀.reverse (-k) = poly₀ k := by simp
      have hout_rev : poly₀.reverse.outVec (-k) = poly₀.inVec k := by simp
      have hin_rev : poly₀.reverse.inVec (-k) = poly₀.outVec k := by simp
      have hint_rev : poly₀.reverse.interiorRegion = poly₀.interiorRegion := by simp
      rw [← hint_rev, ← hout_rev, ← hin_rev]
      constructor
      · intro hseg; rw [hdk_eq, ← hpt_rev] at hseg ⊢
        exact hrev.inOpenCCWSector_of_openSegment_subset (-k) (hpt_rev.symm ▸ hne_pt) hseg
      · intro hsec
        rw [hint_rev]
        refine (hseg_dichotomy d.2).resolve_right fun hdisj_in ↦ ?_
        have hev := hrev.eventually_add_smul_mem_interiorRegion (-k)
          ((hdk_eq.trans hpt_rev.symm) ▸ hsec)
        obtain ⟨t, ht_in, ht_ioo⟩ := (hev.and (Ioo_mem_nhdsGT zero_lt_one)).exists
        rw [hint_rev] at ht_in
        have hmem_seg : poly₀.reverse (-k) + t • (z d.1.snd - poly₀.reverse (-k)) ∈
            openSegment ℝ (z d.1.fst) (z d.1.snd) := by
          refine ⟨1 - t, t, sub_pos.mpr ht_ioo.2, ht_ioo.1, sub_add_cancel 1 t, ?_⟩
          rw [hdk_eq, ← hpt_rev]
          simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]; ring
        exact Set.disjoint_left.mp hdisj_in hmem_seg ht_in
  have hparity_at_k : ∀ k : Fin c.length,
      (ωIn.filter (c.getVert k.1 ∈ ·)).card % 2 =
        ((Finset.univ : Finset (SubgraphDart G ω')).filter fun d ↦
          d.1.fst = c.getVert k.1 ∧
          min (dartAngle z (hc.dartAt k))
              (dartAngle z (hc.dartAt ((finRotate c.length).symm k)).symm) <
            dartAngle z d.1 ∧
          dartAngle z d.1 <
            max (dartAngle z (hc.dartAt k))
                (dartAngle z (hc.dartAt ((finRotate c.length).symm k)).symm)).card % 2 := by
    intro k
    set v := c.getVert k.1
    set dA := hc.dartAt k
    set dB := (hc.dartAt ((finRotate c.length).symm k)).symm
    let allV := (Finset.univ : Finset (SubgraphDart G ω')).filter fun d ↦ d.1.fst = v
    let inV := allV.filter fun d ↦ openSegment ℝ (z d.1.fst) (z d.1.snd) ⊆ poly₀.interiorRegion
    let betV := allV.filter fun d ↦
      min (dartAngle z dA) (dartAngle z dB) < dartAngle z d.1 ∧
      dartAngle z d.1 < max (dartAngle z dA) (dartAngle z dB)
    have hallV_card : allV.card = (ω'.filter (v ∈ ·)).card := by
      refine Finset.card_bij (fun d _ ↦ d.1.edge) ?_ ?_ ?_
      · intro d hd
        exact Finset.mem_filter.mpr ⟨d.2, (Finset.mem_filter.mp hd).2 ▸ Sym2.mem_mk_left _ _⟩
      · intro d₁ hd₁ d₂ hd₂ heq
        have hf₁ : d₁.1.fst = v := (Finset.mem_filter.mp hd₁).2
        have hf₂ : d₂.1.fst = v := (Finset.mem_filter.mp hd₂).2
        apply Subtype.ext
        rcases (dart_edge_eq_iff d₁.1 d₂.1).mp heq with h | h
        · exact h
        · exact absurd (by rw [← Dart.fst_symm, ← h, hf₁, hf₂]) d₂.1.snd_ne_fst
      · intro e he
        obtain ⟨heω, hve⟩ := Finset.mem_filter.mp he
        obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hve
        exact ⟨⟨⟨(v, w), G.mem_edgeFinset.mp (hω'_sub heω)⟩, heω⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
    have hinV_card : inV.card = (ωIn.filter (v ∈ ·)).card := by
      refine Finset.card_bij (fun d _ ↦ d.1.edge) ?_ ?_ ?_
      · intro d hd
        obtain ⟨hdA, hseg⟩ := Finset.mem_filter.mp hd
        exact Finset.mem_filter.mpr
          ⟨hmem_ωIn.mpr ⟨d.2, hseg⟩, (Finset.mem_filter.mp hdA).2 ▸ Sym2.mem_mk_left _ _⟩
      · intro d₁ hd₁ d₂ hd₂ heq
        have hf₁ : d₁.1.fst = v := (Finset.mem_filter.mp (Finset.mem_filter.mp hd₁).1).2
        have hf₂ : d₂.1.fst = v := (Finset.mem_filter.mp (Finset.mem_filter.mp hd₂).1).2
        apply Subtype.ext
        rcases (dart_edge_eq_iff d₁.1 d₂.1).mp heq with h | h
        · exact h
        · exact absurd (by rw [← Dart.fst_symm, ← h, hf₁, hf₂]) d₂.1.snd_ne_fst
      · intro e he
        obtain ⟨heIn, hve⟩ := Finset.mem_filter.mp he
        obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hve
        obtain ⟨heω, hseg⟩ := hmem_ωIn.mp heIn
        exact ⟨⟨⟨(v, w), G.mem_edgeFinset.mp (hω'_sub heω)⟩, heω⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, hseg⟩, rfl⟩
    have hbet_eq : betV = (Finset.univ : Finset (SubgraphDart G ω')).filter fun d ↦
        d.1.fst = v ∧
        min (dartAngle z dA) (dartAngle z dB) < dartAngle z d.1 ∧
        dartAngle z d.1 < max (dartAngle z dA) (dartAngle z dB) := by
      ext d; simp [betV, allV]
    rw [← hinV_card, ← hbet_eq]
    have hout_eq : poly₀.outVec k = z dA.snd - z dA.fst := by rw [Polygon.outVec_def]; rfl
    have hin_eq : poly₀.inVec k = z dB.snd - z dB.fst := by
      rw [Polygon.inVec_def]; simp [dB, poly₀]
    have hdA_fst : dA.fst = v := rfl
    have hdB_fst : dB.fst = v := by simp [dB, v]
    have hdA_ne_dB : dA ≠ dB := fun h ↦ by
      have hedge := congrArg Dart.edge h
      simp only [dA, dB, Dart.edge_symm] at hedge
      have hk : k ≠ (finRotate c.length).symm k := fun heq ↦
        dA.fst_ne_snd (by
          rw [hc.dartAt_fst, hc.dartAt_snd, ((finRotate c.length).symm_apply_eq.mp heq.symm).symm])
      exact hc.dartAt_edge_ne hk hedge
    have hAB_arg : dartAngle z dA ≠ dartAngle z dB :=
      hz.dartAngle_ne (hdA_fst.trans hdB_fst.symm) hdA_ne_dB
    have hmem_dA : dA.edge ∈ c.edges.toFinset :=
      List.mem_toFinset.mpr (hc.dartAt_edge_mem_edges k)
    have hmem_dB : dB.edge ∈ c.edges.toFinset := by
      rw [Dart.edge_symm]; exact List.mem_toFinset.mpr (hc.dartAt_edge_mem_edges _)
    have harg_mem : ∀ d ∈ allV,
        dartAngle z dA ≠ dartAngle z d.1 ∧ dartAngle z dB ≠ dartAngle z d.1 := fun d hd ↦ by
      have hfv : d.1.fst = v := (Finset.mem_filter.mp hd).2
      have hneA : dA ≠ d.1 := fun h ↦ Finset.disjoint_left.mp hdisj hmem_dA (h ▸ d.2)
      have hneB : dB ≠ d.1 := fun h ↦ Finset.disjoint_left.mp hdisj hmem_dB (h ▸ d.2)
      exact ⟨hz.dartAngle_ne (hdA_fst.trans hfv.symm) hneA,
        hz.dartAngle_ne (hdB_fst.trans hfv.symm) hneB⟩
    -- Helper: for any two darts e₁, e₂ ∈ {dA, dB} with e₁ ≠ e₂, the open CCW sector (e₁, e₂)
    -- matches either `min < arg d < max` (if arg e₁ < arg e₂) or its negation (otherwise)!
    have hsec_bridge : ∀ (d : SubgraphDart G ω'), d ∈ allV →
        (Polygon.InOpenCCWSector (z dA.snd - z dA.fst) (z dB.snd - z dB.fst)
            (z d.1.snd - z d.1.fst) ↔
          if dartAngle z dA < dartAngle z dB then
            min (dartAngle z dA) (dartAngle z dB) < dartAngle z d.1 ∧
            dartAngle z d.1 < max (dartAngle z dA) (dartAngle z dB)
          else
            ¬ (min (dartAngle z dA) (dartAngle z dB) < dartAngle z d.1 ∧
               dartAngle z d.1 < max (dartAngle z dA) (dartAngle z dB))) ∧
        (Polygon.InOpenCCWSector (z dB.snd - z dB.fst) (z dA.snd - z dA.fst)
            (z d.1.snd - z d.1.fst) ↔
          if dartAngle z dB < dartAngle z dA then
            min (dartAngle z dA) (dartAngle z dB) < dartAngle z d.1 ∧
            dartAngle z d.1 < max (dartAngle z dA) (dartAngle z dB)
          else
            ¬ (min (dartAngle z dA) (dartAngle z dB) < dartAngle z d.1 ∧
               dartAngle z d.1 < max (dartAngle z dA) (dartAngle z dB))) := by
      intro d hd
      have h1 := inOpenCCWSector_iff_arg_between (sub_ne_zero.mpr (hz.dart_snd_ne_fst dA))
        (sub_ne_zero.mpr (hz.dart_snd_ne_fst dB)) (sub_ne_zero.mpr (hz.dart_snd_ne_fst d.1))
        hAB_arg (harg_mem d hd).1 (harg_mem d hd).2
      have h2 := inOpenCCWSector_iff_arg_between (sub_ne_zero.mpr (hz.dart_snd_ne_fst dB))
        (sub_ne_zero.mpr (hz.dart_snd_ne_fst dA)) (sub_ne_zero.mpr (hz.dart_snd_ne_fst d.1))
        hAB_arg.symm (harg_mem d hd).2 (harg_mem d hd).1
      simp only [← dartAngle_def] at h1 h2
      rcases lt_or_gt_of_ne hAB_arg with hlt | hgt
      · simp only [hlt, hlt.not_gt, ↓reduceIte] at h1 h2
        rw [ite_eq_left hlt, ite_eq_right hlt.not_gt, min_eq_left hlt.le, max_eq_right hlt.le]
        exact ⟨h1, h2⟩
      · simp only [hgt, hgt.not_gt, ↓reduceIte] at h1 h2
        rw [ite_eq_right hgt.not_gt, ite_eq_left hgt, min_eq_right hgt.le, max_eq_left hgt.le]
        exact ⟨h1, h2⟩
    have hor : inV = betV ∨ inV = allV \ betV := by
      by_cases hpos : poly₀.IsPositivelyOriented
      · by_cases hlt : dartAngle z dA < dartAngle z dB
        · left; ext d
          simp only [inV, betV, Finset.mem_filter]
          refine ⟨fun ⟨hd, hseg⟩ ↦ ⟨hd, ?_⟩, fun ⟨hd, hbet⟩ ↦ ⟨hd, ?_⟩⟩
          · have hs := (hdart_in_iff k d (Finset.mem_filter.mp hd).2).mp hseg
            rw [ite_eq_left hpos, hout_eq, hin_eq] at hs
            have hb := (hsec_bridge d hd).1.mp hs
            rwa [ite_eq_left hlt] at hb
          · refine (hdart_in_iff k d (Finset.mem_filter.mp hd).2).mpr ?_
            rw [ite_eq_left hpos, hout_eq, hin_eq]
            exact (hsec_bridge d hd).1.mpr (by rwa [ite_eq_left hlt])
        · right; ext d
          simp only [inV, betV, Finset.mem_sdiff, Finset.mem_filter, not_and]
          refine ⟨fun ⟨hd, hseg⟩ ↦ ⟨hd, fun _ ↦ ?_⟩, fun ⟨hd, hnot⟩ ↦ ⟨hd, ?_⟩⟩
          · have hs := (hdart_in_iff k d (Finset.mem_filter.mp hd).2).mp hseg
            rw [ite_eq_left hpos, hout_eq, hin_eq] at hs
            have hb := (hsec_bridge d hd).1.mp hs
            rw [ite_eq_right hlt] at hb
            exact fun h1 h2 ↦ hb ⟨h1, h2⟩
          · refine (hdart_in_iff k d (Finset.mem_filter.mp hd).2).mpr ?_
            rw [ite_eq_left hpos, hout_eq, hin_eq]
            exact (hsec_bridge d hd).1.mpr
              (by rw [ite_eq_right hlt]; rintro ⟨h1, h2⟩; exact hnot hd h1 h2)
      · by_cases hlt : dartAngle z dB < dartAngle z dA
        · left; ext d
          simp only [inV, betV, Finset.mem_filter]
          refine ⟨fun ⟨hd, hseg⟩ ↦ ⟨hd, ?_⟩, fun ⟨hd, hbet⟩ ↦ ⟨hd, ?_⟩⟩
          · have hs := (hdart_in_iff k d (Finset.mem_filter.mp hd).2).mp hseg
            rw [ite_eq_right hpos, hout_eq, hin_eq] at hs
            have hb := (hsec_bridge d hd).2.mp hs
            rwa [ite_eq_left hlt] at hb
          · refine (hdart_in_iff k d (Finset.mem_filter.mp hd).2).mpr ?_
            rw [ite_eq_right hpos, hout_eq, hin_eq]
            exact (hsec_bridge d hd).2.mpr (by rwa [ite_eq_left hlt])
        · right; ext d
          simp only [inV, betV, Finset.mem_sdiff, Finset.mem_filter, not_and]
          refine ⟨fun ⟨hd, hseg⟩ ↦ ⟨hd, fun _ ↦ ?_⟩, fun ⟨hd, hnot⟩ ↦ ⟨hd, ?_⟩⟩
          · have hs := (hdart_in_iff k d (Finset.mem_filter.mp hd).2).mp hseg
            rw [ite_eq_right hpos, hout_eq, hin_eq] at hs
            have hb := (hsec_bridge d hd).2.mp hs
            rw [ite_eq_right hlt] at hb
            exact fun h1 h2 ↦ hb ⟨h1, h2⟩
          · refine (hdart_in_iff k d (Finset.mem_filter.mp hd).2).mpr ?_
            rw [ite_eq_right hpos, hout_eq, hin_eq]
            exact (hsec_bridge d hd).2.mpr
              (by rw [ite_eq_right hlt]; rintro ⟨h1, h2⟩; exact hnot hd h1 h2)
    rcases hor with heq | hcompl
    · rw [heq]
    · have hsub : betV ⊆ allV := Finset.filter_subset _ _
      have hcard_sd : inV.card + betV.card = allV.card := by
        rw [hcompl, Finset.card_sdiff_add_card_eq_card hsub]
      obtain ⟨m, hm⟩ : Even allV.card := hallV_card ▸ hω'_deg v
      omega
  rw [Nat.even_iff, Finset.sum_nat_mod]
  have hmod_eq :
      (∑ k : Fin c.length,
        ((Finset.univ : Finset (SubgraphDart G ω')).filter fun d ↦
          d.1.fst = c.getVert k.1 ∧
          min (dartAngle z (hc.dartAt k))
              (dartAngle z (hc.dartAt ((finRotate c.length).symm k)).symm) <
            dartAngle z d.1 ∧
          dartAngle z d.1 <
            max (dartAngle z (hc.dartAt k))
                (dartAngle z (hc.dartAt ((finRotate c.length).symm k)).symm)).card % 2) =
      ∑ k : Fin c.length, (ωIn.filter (c.getVert k.1 ∈ ·)).card % 2 :=
    Finset.sum_congr rfl fun k _ ↦ (hparity_at_k k).symm
  rw [hmod_eq, ← Finset.sum_nat_mod]
  exact Nat.even_iff.mp hcycle_in_even

/-- **Kac–Ward sign identity for all even subgraphs**: in any straight-line planar embedding `z` of
a finite simple graph `G`, every even subgraph `ω ∈ G.evenSubgraphs` satisfies
`kacWardSign G hz hω = 1`, i.e., `sign (kacWardReorderPerm G hz hω) * (-1) ^ ω.card = 1`. -/
theorem kacWardSign_evenSubgraph_eq_one (G : SimpleGraph V) [DecidableRel G.Adj] {z : V → ℂ}
    (hz : G.IsStraightLinePlanarEmbedding z) {ω : Finset (Sym2 V)}
    (hω : ω ∈ G.evenSubgraphs) :
    kacWardSign G hz ((mem_evenSubgraphs_iff G).mp hω).1 = 1 := by
  generalize hn : ω.card = n
  induction n using Nat.strong_induction_on generalizing ω with
  | ind n ih =>
    rcases Finset.eq_empty_or_nonempty ω with rfl | hne
    · exact kacWardSign_empty G hz
    · have hEvenSet : G.IsEvenDegreeEdgeSet (ω : Set (Sym2 V)) :=
        (mem_evenSubgraphs_iff_isEvenDegreeEdgeSet G).mp hω
      obtain ⟨u, c, hc, _, hc_sub⟩ :=
        exists_isCycle_of_isEvenDegreeEdgeSet hEvenSet (Finset.coe_nonempty.mpr hne)
      set C : Finset (Sym2 V) := c.edges.toFinset
      have hC_sub_ω : C ⊆ ω := fun e he ↦
        Finset.mem_coe.mp (hc_sub (List.mem_toFinset.mp he))
      have hC_sub_G : C ⊆ G.edgeFinset := hC_sub_ω.trans ((mem_evenSubgraphs_iff G).mp hω).1
      set ω' : Finset (Sym2 V) := ω \ C
      have hω'_even : ω' ∈ G.evenSubgraphs := by
        rw [mem_evenSubgraphs_iff_isEvenDegreeEdgeSet]
        have hcoe : (ω' : Set (Sym2 V)) = (ω : Set (Sym2 V)) \ c.edgeSet := by
          ext e; simp [ω', C, Walk.edgeSet]
        rw [hcoe]
        exact hEvenSet.sdiff_of_subset hc.isEvenDegreeEdgeSet hc_sub
      have hdisj : Disjoint C ω' := Finset.disjoint_sdiff
      have hunion : C ∪ ω' = ω := Finset.union_sdiff_of_subset hC_sub_ω
      have hC_pos : 0 < C.card := by
        rw [List.toFinset_card_of_nodup hc.edges_nodup, Walk.length_edges]
        have := hc.three_le_length; omega
      have hω'_lt : ω'.card < n := by
        have := Finset.card_union_of_disjoint hdisj
        rw [hunion, hn] at this; omega
      have hIH := ih ω'.card hω'_lt hω'_even rfl
      have hC_one := kacWardSign_cycle_eq_one G hz hc
      have hEq := kacWardSign_union_cycle_eq G hz hc hω'_even hdisj
      have hEven := even_sum_between_dartAngles_of_isCycle G hz hc hω'_even hdisj
      have hStep :
          kacWardSign G hz
            (Finset.union_subset hC_sub_G ((mem_evenSubgraphs_iff G).mp hω'_even).1) = 1 := by
        rw [hEq, hC_one, hIH, hEven.neg_one_pow]; simp
      have htrans : ∀ {ω₁ ω₂ : Finset (Sym2 V)} (_heq : ω₁ = ω₂) (h₁ : ω₁ ⊆ G.edgeFinset)
          (h₂ : ω₂ ⊆ G.edgeFinset), kacWardSign G hz h₁ = kacWardSign G hz h₂ := by
        rintro ω₁ _ rfl h₁ h₂; rfl
      exact (htrans hunion _ _).symm.trans hStep

end EvenSubgraphSign

end SimpleGraph
