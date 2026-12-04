/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.SpanCapacity.Capacity
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.CutVertex
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import Mathlib.Combinatorics.SimpleGraph.Star
import PaperLib.Combinatorics.SlidingPuzzle.Walk
import PaperLib.Combinatorics.SimpleGraph.SpanCapacity.Dual

/-!
# Cut Vertices and Extremal Cartesian 1-Capacity (`|V| - 1`)

Characterization of connected finite graphs attaining the extremal Cartesian `1`-capacity
`|V| - 1`: for every connected finite simple graph `G : SimpleGraph V` on at least `3` vertices,
`cartesianCapacity G 1 = |V| - 1` if and only if `G` has no cut vertex.

## Main results

- `PaperLib.SimpleGraph.not_isPatientTour_of_isCutVertex`,
  `PaperLib.SimpleGraph.cartesianCapacity_lt_card_sub_one_of_isCutVertex`.
- `PaperLib.SimpleGraph.exists_patientTour_of_not_isCutVertex`,
  `PaperLib.SimpleGraph.cartesianCapacity_one_eq_card_sub_one_of_not_isCutVertex`,
  `PaperLib.SimpleGraph.cartesianCapacity_one_eq_card_sub_one_iff_not_isCutVertex`.
- `PaperLib.SimpleGraph.two_le_cartesianCapacity_one_of_isVertexConnected_two`.

## References

- R. Diestel, *Graph Theory*, Graduate Texts in Mathematics 173, Springer, 2025,
  DOI `10.1007/978-3-662-70107-2`.
- B. Bollobás, *Modern Graph Theory*, Graduate Texts in Mathematics 184, Springer, 1998,
  DOI `10.1007/978-1-4612-0619-4`.
- I. Banič and A. Taranenko, *Span of a graph: keeping the safety distance*, Discrete Math.
  Theor. Comput. Sci. 25 (2023), DOI `10.46298/dmtcs.9859`.
- A. Šubašić and T. Vojković, *Vertex spans of multilayered cycle and path graphs*, Axioms
  13 (2024), 236, DOI `10.3390/axioms13040236`.
- D. Kornhauser, G. L. Miller, and P. G. Spirakis, *Coordinating pebble motion on graphs, the
  diameter of permutation groups, and applications*, Proc. 25th FOCS (1984), 241–250,
  DOI `10.1109/sfcs.1984.715921`.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

section CutVertexCapacity

variable {V : Type*}

private lemma three_le_card_of_isCutVertex [Fintype V] {G : SimpleGraph V} {v : V}
    (hv : G.IsCutVertex v) : 3 ≤ Fintype.card V := by
  classical
  obtain ⟨u, w, huv, hwv, -, hall⟩ := isCutVertex_iff_exists_forall_walk_mem_support.mp hv
  have huw : u ≠ w := by
    rintro rfl
    have hmem := hall Walk.nil
    simp only [Walk.support_nil, List.mem_singleton] at hmem
    exact huv hmem.symm
  have h3 : ({u, w, v} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [huw, huv]),
      Finset.card_insert_of_notMem (by simp [hwv]), Finset.card_singleton]
  exact h3 ▸ Finset.card_le_univ _

/-- No `(Fintype.card V - 1)`-agent patient collision-free march on a graph with a cut vertex can
be a tour (some agent is trapped outside one component of `G - v`). -/
theorem not_isPatientTour_of_isCutVertex [Fintype V] {G : SimpleGraph V} {v : V}
    (hv : G.IsCutVertex v) {ℓ : ℕ} {F : Fin (Fintype.card V - 1) → Fin (ℓ + 1) → V}
    (hpat : IsPatientMarch G F) (hcf : IsCollisionFreeMarch G F) :
    ¬ IsPatientTour G F := by
  classical
  intro htour
  have h3 := three_le_card_of_isCutVertex hv
  obtain ⟨u, w, huv, hwv, -, hall⟩ := isCutVertex_iff_exists_forall_walk_mem_support.mp hv
  let H := G.induce ({v}ᶜ : Set V)
  let C₀ : H.ConnectedComponent := H.connectedComponentMk ⟨u, huv⟩
  let A : Set V := {x : V | ∃ hx : x ≠ v, H.connectedComponentMk ⟨x, hx⟩ = C₀}
  have huA : u ∈ A := ⟨huv, rfl⟩
  have hvA : v ∉ A := fun ⟨h, _⟩ ↦ h rfl
  have hwA : w ∉ A := by
    rintro ⟨hw', hEq⟩
    have hreach : H.Reachable ⟨u, huv⟩ ⟨w, hw'⟩ :=
      ConnectedComponent.eq.mp hEq.symm
    obtain ⟨p⟩ := hreach
    have hp := hall (p.map (Embedding.induce ({v}ᶜ : Set V)).toHom)
    have hnotv : ∀ {a b : ↑({v}ᶜ : Set V)} (q : H.Walk a b),
        v ∉ (q.map (Embedding.induce ({v}ᶜ : Set V)).toHom).support := by
      intro a b q
      induction q with
      | @nil u' => simpa using Ne.symm u'.2
      | @cons x y _ _ q' ih =>
        simp only [Walk.map_cons, Walk.support_cons, List.mem_cons, not_or]
        exact ⟨Ne.symm x.2, ih⟩
    exact hnotv p hp
  have hAdjA : ∀ {x y : V}, G.Adj x y → x ∈ A → y ∈ A ∨ y = v := by
    intro x y hxy ⟨hx, hxC⟩
    by_cases hy : y = v
    · exact Or.inr hy
    · refine Or.inl ⟨hy, ?_⟩
      have hadjH : H.Adj ⟨x, hx⟩ ⟨y, hy⟩ := hxy
      exact (ConnectedComponent.eq.mpr hadjH.symm.reachable).trans hxC
  let D := dualMarch F hpat hcf
  have hD := dualMarch_isDualMarch F hpat hcf
  let r₀ : Fin (Fintype.card V - (Fintype.card V - 1)) := ⟨0, by omega⟩
  have hr₀_uniq : ∀ r : Fin (Fintype.card V - (Fintype.card V - 1)), r = r₀ := fun r ↦
    Fin.ext (by have := r.isLt; simp only [r₀]; omega)
  let vac : Fin (ℓ + 1) → V := fun t ↦ D r₀ t
  have hvac_notMem : ∀ t, vac t ∉ marchStage F t := fun t hm ↦
    (mem_marchStage_dualMarch hpat hcf t (vac t)).mp (mem_marchStage.mpr ⟨r₀, rfl⟩) hm
  have hcov : ∀ t (x : V), x ∈ marchStage F t ∨ x = vac t := fun t x ↦ by
    by_cases hx : x ∈ marchStage F t
    · exact Or.inl hx
    · obtain ⟨r, hr⟩ := mem_marchStage.mp ((mem_marchStage_dualMarch hpat hcf t x).mpr hx)
      rw [hr₀_uniq r] at hr
      exact Or.inr hr.symm
  let onA : Fin (ℓ + 1) → Fin (Fintype.card V - 1) → Prop := fun t j ↦
    F j t ∈ A ∨ (F j t = v ∧ vac t ∈ A)
  have honA_step : ∀ (t : Fin ℓ) (j : Fin (Fintype.card V - 1)),
      onA t.castSucc j ↔ onA t.succ j := by
    intro t j
    obtain ⟨k, hadj, hstay⟩ := hpat t
    obtain ⟨r, hrcast, hrsucc, _⟩ := hD.mover_swap hpat hadj.ne
    rw [hr₀_uniq r] at hrcast hrsucc
    change vac t.castSucc = F k t.succ at hrcast
    change vac t.succ = F k t.castSucc at hrsucc
    by_cases hjk : j = k
    · subst hjk
      dsimp only [onA]
      rw [hrcast, hrsucc]
      constructor
      · rintro (hxA | ⟨_, hyA⟩)
        · rcases hAdjA hadj hxA with hyA | hyv
          · exact Or.inl hyA
          · exact Or.inr ⟨hyv, hxA⟩
        · exact Or.inl hyA
      · rintro (hyA | ⟨_, hxA⟩)
        · rcases hAdjA hadj.symm hyA with hxA | hxv
          · exact Or.inl hxA
          · exact Or.inr ⟨hxv, hyA⟩
        · exact Or.inl hxA
    · have hFj : F j t.succ = F j t.castSucc := (hstay j hjk).symm
      dsimp only [onA]
      rw [hFj]
      by_cases hjv : F j t.castSucc = v
      · have hvac_adj : G.Adj (vac t.succ) (vac t.castSucc) := by
          rw [hrsucc, hrcast]; exact hadj
        have hvc : vac t.castSucc ≠ v := fun h ↦
          hvac_notMem t.castSucc (h ▸ hjv ▸ mem_marchStage.mpr ⟨j, rfl⟩)
        have hvs : vac t.succ ≠ v := fun h ↦ by
          have hinj := (isCollisionFreeMarch_iff_injective G F).mp hcf |>.2 t.castSucc
          exact hjk (hinj (hjv.trans (hrsucc ▸ h).symm))
        have hiff : vac t.castSucc ∈ A ↔ vac t.succ ∈ A :=
          ⟨fun h ↦ (hAdjA hvac_adj.symm h).resolve_right hvs,
            fun h ↦ (hAdjA hvac_adj h).resolve_right hvc⟩
        simp only [hjv, true_and, hiff]
      · simp only [hjv, false_and, or_false]
  have honA_const : ∀ t j, onA t j ↔ onA 0 j := by
    intro ⟨m, hm⟩ j
    induction m with
    | zero => rfl
    | succ m ih =>
      have hm' : m < ℓ + 1 := Nat.lt_of_succ_lt hm
      exact (honA_step ⟨m, Nat.lt_of_succ_lt_succ hm⟩ j).symm.trans (ih hm')
  have hex_jB : ∃ j : Fin (Fintype.card V - 1), ¬ onA 0 j := by
    rcases hcov 0 w with hwF | hwvac
    · obtain ⟨j, hj⟩ := mem_marchStage.mp hwF
      refine ⟨j, fun h ↦ ?_⟩
      rcases h with hA | ⟨hv', _⟩
      · exact hwA (hj ▸ hA)
      · exact hwv (hj.symm.trans hv')
    · have hv_ne : v ≠ vac 0 := fun h ↦ hwv (h.trans hwvac.symm).symm
      obtain ⟨j, hj⟩ := mem_marchStage.mp ((hcov 0 v).resolve_right hv_ne)
      refine ⟨j, fun h ↦ ?_⟩
      rcases h with hA | ⟨_, hvacA⟩
      · exact hvA (hj ▸ hA)
      · exact hwA (hwvac ▸ hvacA)
  obtain ⟨jB, hjB⟩ := hex_jB
  obtain ⟨t, ht⟩ := htour.2 jB u
  have hon : onA t jB := Or.inl (ht ▸ huA)
  exact hjB ((honA_const t jB).mp hon)

/-- If a nontrivial finite graph has a cut vertex, its Cartesian `d`-capacity (`1 ≤ d`) is strictly
less than `|V| - 1`. -/
theorem cartesianCapacity_lt_card_sub_one_of_isCutVertex [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} {v : V} (hv : G.IsCutVertex v) {d : ℕ} (hd : 1 ≤ d) :
    cartesianCapacity G d < Fintype.card V - 1 := by
  have hle := cartesianCapacity_le_card_sub_one (G := G) hd
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have h3 := three_le_card_of_isCutVertex hv
  let S : Set ℕ := {c : ℕ | ∃ (ℓ : ℕ) (F : Fin c → Fin (ℓ + 1) → V),
    IsPatientTour G F ∧ marchEDistMin G F = (d : ℕ∞)}
  have hS_ne : S.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have h0 : cartesianCapacity G d = 0 := by
      rw [cartesianCapacity_def]; change sSup S = 0; rw [hempty, csSup_empty]; rfl
    omega
  have hbdd : BddAbove S := ⟨Fintype.card V, by
    rintro c ⟨ℓ, F, htour, hdist⟩
    exact IsCollisionFreeMarch.card_le
      ⟨htour.1.isWeakMarch, hdist ▸ Nat.cast_le.mpr hd⟩⟩
  rw [cartesianCapacity_def] at heq
  have hmem : Fintype.card V - 1 ∈ S := heq ▸ Nat.sSup_mem hS_ne hbdd
  obtain ⟨ℓ, F, htour, hdist⟩ := hmem
  exact not_isPatientTour_of_isCutVertex hv htour.1
    ⟨htour.1.isWeakMarch, hdist ▸ Nat.cast_le.mpr hd⟩ htour

private lemma slide_walk_to_patientMarch {G : SimpleGraph V} {n : ℕ}
    [DecidableEq V] {b₀ b₁ : V} (w : G.Walk b₀ b₁) (C : V ≃ Fin (n + 1))
    (hC : C b₀ = Fin.last n) :
    ∃ F : Fin n → Fin (w.length + 1) → V,
      IsPatientMarch G F ∧ IsCollisionFreeMarch G F ∧
      (∀ i : Fin n, F i 0 = C.symm i.castSucc) ∧
      (∀ i : Fin n, F i (Fin.last w.length) = (w.slideEquiv C).symm i.castSucc) := by
  induction w generalizing C with
  | nil =>
    refine ⟨fun i _ ↦ C.symm i.castSucc, fun t ↦ t.elim0, ?_, fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [isCollisionFreeMarch_iff_injective]
    refine ⟨(isWeakMarch_def G _).mpr fun _ t ↦ t.elim0, fun _ a b hab ↦ ?_⟩
    exact Fin.castSucc_injective n (C.symm.injective hab)
  | @cons u x v hadj p ih =>
    let C' : V ≃ Fin (n + 1) := (Equiv.swap u x).trans C
    have hx_ne : C x ≠ Fin.last n := fun h ↦
      hadj.ne (C.injective (hC.trans h.symm))
    have hx_lt : (C x).val < n := by
      have hlt := (C x).isLt
      have hne : (C x).val ≠ n := fun h ↦ hx_ne (Fin.ext h)
      omega
    let k : Fin n := ⟨(C x).val, hx_lt⟩
    have hk_eq : k.castSucc = C x := Fin.ext rfl
    have hC'_blank : C' x = Fin.last n := by simpa [C'] using hC
    obtain ⟨F', hF'pat, hF'cf, hF'0, hF'last⟩ := ih C' hC'_blank
    let F : Fin n → Fin (p.length + 1 + 1) → V := fun i t ↦
      if t.val = 0 then C.symm i.castSucc
      else F' i ⟨t.val - 1, by omega⟩
    have hF0 : ∀ i, F i 0 = C.symm i.castSucc := fun i ↦ by simp [F]
    have hFsucc : ∀ i (t : Fin (p.length + 1)), F i t.succ = F' i t := fun i t ↦ by
      simp [F]
    have hFC' : ∀ i : Fin n, C'.symm i.castSucc =
        if i = k then u else C.symm i.castSucc := fun i ↦ by
      apply C'.injective
      rw [C'.apply_symm_apply]
      split_ifs with hik
      · subst hik
        simp [C', hk_eq]
      · have hne_u : C.symm i.castSucc ≠ u := fun h ↦
          Fin.castSucc_ne_last i (C.symm_apply_eq.mp h |>.symm ▸ hC |>.symm ▸ rfl)
        have hne_x : C.symm i.castSucc ≠ x := fun h ↦
          hik (Fin.ext (by
            have := congrArg (fun z : Fin (n + 1) ↦ z.val) (C.symm_apply_eq.mp h)
            simpa [k] using this))
        simp [C', Equiv.swap_apply_of_ne_of_ne hne_u hne_x]
    have hFpat : IsPatientMarch G F := by
      intro t
      by_cases ht0 : t.val = 0
      · have htcast : t.castSucc = 0 := Fin.ext ht0
        have htsucc : t.succ = (0 : Fin (p.length + 1)).succ := Fin.ext (by simp [ht0])
        refine ⟨k, ?_, fun j hj ↦ ?_⟩
        · rw [htcast, htsucc, hF0, hFsucc, hF'0, hFC']
          simp only [↓reduceIte]
          have hxk : C.symm k.castSucc = x := C.symm_apply_eq.mpr hk_eq
          rw [hxk]
          exact hadj.symm
        · rw [htcast, htsucc, hF0, hFsucc, hF'0, hFC']
          simp only [hj, ↓reduceIte]
      · have ht_pos : 0 < t.val := Nat.pos_of_ne_zero ht0
        let t' : Fin p.length := ⟨t.val - 1, by omega⟩
        obtain ⟨i, hadj', hstay'⟩ := hF'pat t'
        have htcast : t.castSucc = t'.castSucc.succ := Fin.ext (by simp [t']; omega)
        have htsucc : t.succ = t'.succ.succ := Fin.ext (by simp [t']; omega)
        refine ⟨i, ?_, fun j hj ↦ ?_⟩
        · rw [htcast, htsucc, hFsucc, hFsucc]; exact hadj'
        · rw [htcast, htsucc, hFsucc, hFsucc]; exact hstay' j hj
    have hFcf : IsCollisionFreeMarch G F := by
      rw [isCollisionFreeMarch_iff_injective]
      refine ⟨hFpat.isWeakMarch, fun t a b hab ↦ ?_⟩
      dsimp only at hab
      by_cases ht0 : t.val = 0
      · have ht_eq : t = 0 := Fin.ext ht0
        rw [ht_eq, hF0, hF0] at hab
        exact Fin.castSucc_injective n (C.symm.injective hab)
      · obtain ⟨t', rfl⟩ : ∃ t' : Fin (p.length + 1), t = t'.succ :=
          ⟨⟨t.val - 1, by omega⟩, Fin.ext (by simp; omega)⟩
        rw [hFsucc, hFsucc] at hab
        exact (isCollisionFreeMarch_iff_injective G F').mp hF'cf |>.2 t' hab
    have hFlast : ∀ i, F i (Fin.last (Walk.cons hadj p).length) =
        ((Walk.cons hadj p).slideEquiv C).symm i.castSucc := fun i ↦ by
      have hlast_eq : Fin.last (Walk.cons hadj p).length = (Fin.last p.length).succ :=
        Fin.ext (by simp)
      rw [hlast_eq, hFsucc, hF'last, Walk.slideEquiv_cons]
    exact ⟨F, hFpat, hFcf, hF0, hFlast⟩

private lemma exists_walk_move_pebble_adj {G : SimpleGraph V} [DecidableEq V]
    (hcut : ∀ v : V, ¬ G.IsCutVertex v) {n : ℕ} (C : V ≃ Fin (n + 1)) (hreach : G.Preconnected)
    (i : Fin n) {y : V} (hadj : G.Adj (C.symm i.castSucc) y) :
    ∃ (b : V) (w : G.Walk (C.symm (Fin.last n)) b),
      (w.slideEquiv C).symm i.castSucc = y := by
  let r := C.symm i.castSucc
  let b := C.symm (Fin.last n)
  have hbr : b ≠ r := fun h ↦ Fin.castSucc_ne_last i (C.symm.injective h.symm)
  have hyr : y ≠ r := hadj.ne.symm
  obtain ⟨p, hp⟩ : ∃ p : G.Walk b y, r ∉ p.support := by
    by_cases hby : b = y
    · subst hby; exact ⟨.nil, by simpa using hbr.symm⟩
    · exact (hreach b y).exists_walk_notMem_support_of_not_isCutVertex (hcut r) hbr hyr
  let w : G.Walk b r := p.append (Walk.cons hadj.symm Walk.nil)
  refine ⟨r, w, ?_⟩
  apply (w.slideEquiv C).injective
  rw [(w.slideEquiv C).apply_symm_apply]
  symm
  change C (w.slidePerm y) = i.castSucc
  have hw_perm : w.slidePerm y = r := by
    simp only [w, Walk.slidePerm_append, Walk.slidePerm_cons, Walk.slidePerm_nil, mul_one,
      Equiv.Perm.mul_apply, Equiv.swap_apply_left]
    exact p.slidePerm_apply_of_notMem_support hp
  rw [hw_perm]
  exact C.apply_symm_apply i.castSucc

private lemma exists_walk_move_pebble_aux {G : SimpleGraph V} [DecidableEq V]
    (hcut : ∀ v : V, ¬ G.IsCutVertex v) (hreach : G.Preconnected) {n : ℕ}
    {u target : V} (q : G.Walk u target) (D : V ≃ Fin (n + 1)) (i : Fin n)
    (hDu : D.symm i.castSucc = u) :
    ∃ (b : V) (w : G.Walk (D.symm (Fin.last n)) b),
      (w.slideEquiv D).symm i.castSucc = target := by
  induction q generalizing D with
  | nil => exact ⟨D.symm (Fin.last n), Walk.nil, by simpa using hDu⟩
  | @cons u x v hadj _ ih =>
    have hadj' : G.Adj (D.symm i.castSucc) x := hDu ▸ hadj
    obtain ⟨b₁, w₁, hw₁⟩ := exists_walk_move_pebble_adj hcut D hreach i hadj'
    let D₁ := w₁.slideEquiv D
    have hb₁ : D₁.symm (Fin.last n) = b₁ := D₁.symm_apply_eq.mpr
      (w₁.slideEquiv_blank_terminal (D.apply_symm_apply (Fin.last n))).symm
    obtain ⟨b₂, w₂, hw₂⟩ := ih D₁ hw₁
    refine ⟨b₂, w₁.append (w₂.copy hb₁ rfl), ?_⟩
    simpa [D₁, Walk.slideEquiv_append] using hw₂

private lemma exists_walk_move_pebble {G : SimpleGraph V} [DecidableEq V]
    (hG : G.Connected) (hcut : ∀ v : V, ¬ G.IsCutVertex v) {n : ℕ}
    (C : V ≃ Fin (n + 1)) (i : Fin n) (target : V) :
    ∃ (b : V) (w : G.Walk (C.symm (Fin.last n)) b),
      (w.slideEquiv C).symm i.castSucc = target := by
  obtain ⟨q⟩ := hG (C.symm i.castSucc) target
  exact exists_walk_move_pebble_aux hcut hG.preconnected q C i rfl

private lemma concat_return_marches {G : SimpleGraph V} {c : ℕ} (init : Fin c → V)
    (hinj : Function.Injective init)
    (L : List (Fin c × V))
    (hL : ∀ p ∈ L, ∃ (ℓ : ℕ) (R : Fin c → Fin (ℓ + 1) → V),
      IsPatientMarch G R ∧ IsCollisionFreeMarch G R ∧
      (∀ s, R s 0 = init s) ∧ (∀ s, R s (Fin.last ℓ) = init s) ∧
      ∃ t, R p.1 t = p.2) :
    ∃ (ℓ : ℕ) (F : Fin c → Fin (ℓ + 1) → V),
      IsPatientMarch G F ∧ IsCollisionFreeMarch G F ∧
      (∀ s, F s 0 = init s) ∧ (∀ s, F s (Fin.last ℓ) = init s) ∧
      ∀ p ∈ L, ∃ t, F p.1 t = p.2 := by
  induction L with
  | nil =>
    refine ⟨0, fun s _ ↦ init s, fun t ↦ t.elim0, ?_, fun _ ↦ rfl, fun _ ↦ rfl, ?_⟩
    · rw [isCollisionFreeMarch_iff_injective]
      exact ⟨(isWeakMarch_def G _).mpr fun _ t ↦ t.elim0, fun _ ↦ hinj⟩
    · intro p hp; simp at hp
  | cons p L ih =>
    obtain ⟨ℓ₁, F₁, hpat₁, hcf₁, h0₁, hlast₁, hcov₁⟩ :=
      ih (fun q hq ↦ hL q (List.mem_cons_of_mem p hq))
    obtain ⟨ℓ₂, F₂, hpat₂, hcf₂, h0₂, hlast₂, ⟨t₂, ht₂⟩⟩ :=
      hL p List.mem_cons_self
    have heq : marchStage F₁ (Fin.last ℓ₁) = marchStage F₂ 0 := by
      ext v; simp only [mem_marchStage, hlast₁, h0₂]
    let F := marchExtend F₁ F₂ heq
    have hMinj : Function.Injective (fun s ↦ F₁ s (Fin.last ℓ₁)) :=
      (isCollisionFreeMarch_iff_injective G F₁).mp hcf₁ |>.2 (Fin.last ℓ₁)
    have hmatch : ∀ s, marchMatch F₁ F₂ heq s = s := fun s ↦ by
      apply hinj
      simpa [h0₂, hlast₁] using marchMatch_spec F₁ F₂ heq s
    refine ⟨ℓ₁ + ℓ₂, F, hpat₁.marchExtend heq hpat₂ hMinj, hcf₁.marchExtend heq hcf₂,
      ?_, ?_, ?_⟩
    · intro s
      dsimp only [F]
      rw [marchExtend_apply_le _ _ _ _ (Nat.zero_le ℓ₁)]
      exact h0₁ s
    · intro s
      dsimp only [F]
      rw [marchExtend_apply_ge _ _ _ _ (by simp), hmatch]
      simpa [Fin.last] using hlast₂ s
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hqL
      · refine ⟨⟨ℓ₁ + t₂.val, by omega⟩, ?_⟩
        dsimp only [F]
        rw [marchExtend_apply_ge _ _ _ _ (by dsimp; omega), hmatch]
        simpa using ht₂
      · obtain ⟨t₁, ht₁⟩ := hcov₁ q hqL
        refine ⟨⟨t₁.val, by omega⟩, ?_⟩
        dsimp only [F]
        rw [marchExtend_apply_le _ _ _ _ (Nat.le_of_lt_succ t₁.isLt)]
        simpa using ht₁

/-- Every connected finite graph on `3 ≤ |V|` vertices without cut vertices admits a
`(Fintype.card V - 1)`-agent patient collision-free tour. -/
theorem exists_patientTour_of_not_isCutVertex [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (hcard : 3 ≤ Fintype.card V) (hcut : ∀ v : V, ¬ G.IsCutVertex v) :
    ∃ (ℓ : ℕ) (F : Fin (Fintype.card V - 1) → Fin (ℓ + 1) → V),
      IsPatientTour G F ∧ IsCollisionFreeMarch G F := by
  classical
  let n := Fintype.card V - 1
  have hcard_eq : Fintype.card V = n + 1 := by omega
  let C₀ : V ≃ Fin (n + 1) := (Fintype.equivFinOfCardEq hcard_eq)
  let init : Fin n → V := fun i ↦ C₀.symm i.castSucc
  have hinit_inj : Function.Injective init := fun a b hab ↦
    Fin.castSucc_injective n (C₀.symm.injective hab)
  have hpair : ∀ p : Fin n × V, ∃ (ℓ : ℕ) (R : Fin n → Fin (ℓ + 1) → V),
      IsPatientMarch G R ∧ IsCollisionFreeMarch G R ∧
      (∀ s, R s 0 = init s) ∧ (∀ s, R s (Fin.last ℓ) = init s) ∧
      ∃ t, R p.1 t = p.2 := by
    rintro ⟨i, target⟩
    obtain ⟨b, w, hw⟩ := exists_walk_move_pebble hG hcut C₀ i target
    obtain ⟨M, hMpat, hMcf, hM0, hMlast⟩ :=
      slide_walk_to_patientMarch w C₀ (C₀.apply_symm_apply (Fin.last n))
    have heq : marchStage M (Fin.last w.length) = marchStage (marchReverse M) 0 := by
      rw [marchStage_marchReverse, Fin.rev_zero]
    let R := marchExtend M (marchReverse M) heq
    have hMinj := (isCollisionFreeMarch_iff_injective G M).mp hMcf |>.2 (Fin.last w.length)
    refine ⟨w.length + w.length, R, hMpat.marchExtend heq hMpat.marchReverse hMinj,
      hMcf.marchExtend heq hMcf.marchReverse, ?_, ?_, ?_⟩
    · intro s
      dsimp only [R]
      rw [marchExtend_apply_le _ _ _ _ (Nat.zero_le _)]
      exact hM0 s
    · intro s
      dsimp only [R]
      rw [marchExtend_marchReverse_end hMcf]
      exact hM0 s
    · refine ⟨⟨w.length, by omega⟩, ?_⟩
      dsimp only [R]
      rw [marchExtend_apply_le _ _ _ _ le_rfl]
      simpa [Fin.last] using (hMlast i).trans hw
  let L : List (Fin n × V) := (Finset.univ : Finset (Fin n × V)).toList
  obtain ⟨ℓ, F, hpat, hcf, _, _, hcov⟩ := concat_return_marches init hinit_inj L (fun p _ ↦ hpair p)
  refine ⟨ℓ, F, ⟨hpat, fun i v ↦ ?_⟩, hcf⟩
  exact hcov (i, v) (Finset.mem_toList.mpr (Finset.mem_univ _))

/-- If a connected finite graph on `3 ≤ |V|` vertices has no cut vertex, then
`cartesianCapacity G 1 = Fintype.card V - 1`. -/
theorem cartesianCapacity_one_eq_card_sub_one_of_not_isCutVertex [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (hcard : 3 ≤ Fintype.card V) (hcut : ∀ v : V, ¬ G.IsCutVertex v) :
    cartesianCapacity G 1 = Fintype.card V - 1 := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  refine le_antisymm (cartesianCapacity_le_card_sub_one le_rfl) ?_
  obtain ⟨ℓ, F, htour, hcf⟩ := exists_patientTour_of_not_isCutVertex hG hcard hcut
  obtain ⟨ℓ', F', htour', hdist'⟩ :=
    exists_patientTour_marchEDistMin_eq_one_of_collisionFree hG (by omega) htour hcf
  exact le_cartesianCapacity_of_isPatientTour le_rfl htour' hdist'

/-- Characterization of extremal Cartesian `1`-capacity: for every connected finite graph on at
least `3` vertices (and in particular `4 ≤ Fintype.card V`),
`cartesianCapacity G 1 = Fintype.card V - 1` if and only if `G` has no cut vertices. -/
theorem cartesianCapacity_one_eq_card_sub_one_iff_not_isCutVertex [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (hcard : 3 ≤ Fintype.card V) :
    cartesianCapacity G 1 = Fintype.card V - 1 ↔ ∀ v : V, ¬ G.IsCutVertex v := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  refine ⟨fun heq v hv ↦ ?_, cartesianCapacity_one_eq_card_sub_one_of_not_isCutVertex hG hcard⟩
  have hlt := cartesianCapacity_lt_card_sub_one_of_isCutVertex (G := G) hv le_rfl
  omega

/-- Every `2`-vertex-connected finite simple graph has Cartesian `1`-capacity at least `2`. -/
theorem two_le_cartesianCapacity_one_of_isVertexConnected_two [Finite V] {G : SimpleGraph V}
    (h2 : G.IsVertexConnected 2) :
    2 ≤ cartesianCapacity G 1 := by
  have := Fintype.ofFinite V
  obtain ⟨hcard3, hconn, hcut⟩ := isVertexConnected_two_iff.mp h2
  rw [ENat.card_eq_coe_fintype_card] at hcard3
  have h3 : 3 ≤ Fintype.card V := Nat.cast_le.mp hcard3
  rw [cartesianCapacity_one_eq_card_sub_one_of_not_isCutVertex hconn h3 hcut]
  omega

end CutVertexCapacity

/-! ### Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Concrete `[Nontrivial]` witness on `cycleGraph 4`: `cycleGraph 4` is connected on `4` vertices
with no cut vertex, so `cartesianCapacity (cycleGraph 4) 1 = 3`. -/
private theorem cartesianCapacity_cycleGraph_four_witness :
    (cycleGraph 4).Connected ∧ (∀ v : Fin 4, ¬ (cycleGraph 4).IsCutVertex v) ∧
      cartesianCapacity (cycleGraph 4) 1 = 3 := by
  have hconn : (cycleGraph 4).Connected := connected_cycleGraph_add_one
  have hnocut : ∀ v : Fin 4, ¬ (cycleGraph 4).IsCutVertex v := by
    intro v hv
    rw [isCutVertex_iff_exists_forall_walk_mem_support] at hv
    obtain ⟨u, w, huv, hwv, -, hall⟩ := hv
    have hreach : ∀ a : Fin 4, a ≠ v →
        ∃ p : (cycleGraph 4).Walk (v + 1) a, v ∉ p.support := by
      intro a hav
      have h1 : (cycleGraph 4).Adj (v + 1) (v + 2) := by
        fin_cases v <;> exact cycleGraph_adj.mpr (by decide)
      have h2 : (cycleGraph 4).Adj (v + 2) (v + 3) := by
        fin_cases v <;> exact cycleGraph_adj.mpr (by decide)
      have hv1 : v ≠ v + 1 := by fin_cases v <;> decide
      have hv2 : v ≠ v + 2 := by fin_cases v <;> decide
      have hv3 : v ≠ v + 3 := by fin_cases v <;> decide
      have ha : a = v + 1 ∨ a = v + 2 ∨ a = v + 3 := by
        revert hav; fin_cases v <;> fin_cases a <;> decide
      rcases ha with rfl | rfl | rfl
      · exact ⟨Walk.nil, by simp [hv1]⟩
      · exact ⟨h1.toWalk, by simp [hv1, hv2]⟩
      · exact ⟨h1.toWalk.append h2.toWalk, by simp [hv1, hv2, hv3]⟩
    obtain ⟨pu, hpu⟩ := hreach u huv
    obtain ⟨pw, hpw⟩ := hreach w hwv
    have hmem := hall (pu.reverse.append pw)
    rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hmem
    exact hmem.elim hpu hpw
  refine ⟨hconn, hnocut, ?_⟩
  rw [cartesianCapacity_one_eq_card_sub_one_iff_not_isCutVertex hconn (by decide) |>.mpr hnocut]
  decide

/-- Concrete negative sharpness witness on `starGraph (0 : Fin 4)`: `0` is a cut vertex, so the
Cartesian `1`-capacity is strictly below `|V| - 1 = 3`. -/
private theorem cartesianCapacity_starGraph_four_lt_witness :
    (starGraph (0 : Fin 4)).Connected ∧ (starGraph (0 : Fin 4)).IsCutVertex 0 ∧
      cartesianCapacity (starGraph (0 : Fin 4)) 1 < 3 := by
  have hcut : (starGraph (0 : Fin 4)).IsCutVertex 0 := by
    rw [isCutVertex_iff_exists_forall_walk_mem_support]
    refine ⟨1, 2, by decide, by decide, (connected_starGraph 0) 1 2, fun p ↦ ?_⟩
    cases p with
    | @cons _ y _ hadj _ =>
      have hy : y = 0 := by
        rcases starGraph_adj.mp hadj with ⟨_, h1 | h2⟩
        · exact absurd h1 (by decide)
        · exact h2
      subst hy
      simp
  exact ⟨connected_starGraph 0, hcut, by
    simpa using cartesianCapacity_lt_card_sub_one_of_isCutVertex hcut le_rfl⟩

end Witnesses

end PaperLib.SimpleGraph
