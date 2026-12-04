module

public import PaperLib.Analysis.CStarModelTheory.ContinuousSyntax
public import PaperLib.Analysis.CStarModelTheory.ReducedGroupAlgebra
public import PaperLib.Analysis.VonNeumannAlgebra.BasicConstruction
public import TauCeti.Analysis.CStarAlgebra.GNS.Basic

import Mathlib.Analysis.CStarAlgebra.Unitary.Span
import Mathlib.Basic.Real.Basic
import TauCeti.Analysis.CStarAlgebra.State.Space
import TauCeti.GroupTheory.FreeGroup.StartsWith

/-!
# Rank-Two Free Subgroups, Canonical Trace, and Powers' Averaging

This module extracts a rank-two free subgroup `FreeGroup (Fin 2) →* FreeGroup S` whenever
`2 ≤ ENat.card S`, defines the canonical tracial vector state `canonicalReducedGroupTrace` on
`ReducedGroupCStarAlgebra Γ`, proves uniform and quantitative **Powers' unitary averaging** on
`ReducedGroupCStarAlgebra (FreeGroup S)` (`2 ≤ ENat.card S`), and packages Powers' averaging as a
continuous first-order formula (`powersDistFormula`, `powersReFormula`, `powersImFormula`)
ready for model-theoretic transfer across elementary equivalence.

## Main declarations

- `CStarAlgebra.exists_freeGenerators_of_two_le_card`: extraction of two distinct generators
  `s₁ ≠ s₂` in `S` (`2 ≤ ENat.card S`) and a faithful group embedding
  `FreeGroup (Fin 2) →* FreeGroup S` onto `Subgroup.closure {FreeGroup.of s₁, FreeGroup.of s₂}`.
- `CStarAlgebra.canonicalReducedGroupTrace`, `CStarAlgebra.canonicalReducedGroupTrace_apply`,
  `CStarAlgebra.canonicalReducedGroupTrace_one`,
  `CStarAlgebra.canonicalReducedGroupTrace_ofGroup_one`,
  `CStarAlgebra.canonicalReducedGroupTrace_ofGroup_of_ne_one`,
  `CStarAlgebra.canonicalReducedGroupTrace_conj_ofGroup`,
  `CStarAlgebra.isTracialState_canonicalReducedGroupTrace`,
  `CStarAlgebra.norm_toGNS_canonicalReducedGroupTrace`: the canonical vector tracial state on
  `ReducedGroupCStarAlgebra Γ` and its basic API.
- `CStarAlgebra.powers_averaging_uniform_reducedGroupCStarAlgebra_freeGroup`,
  `CStarAlgebra.powers_averaging_reducedGroupCStarAlgebra_freeGroup`: uniform and quantitative
  Powers' unitary averaging contraction for trace-zero elements of
  `ReducedGroupCStarAlgebra (FreeGroup S)` (`2 ≤ ENat.card S`).
- `CStarAlgebra.powersDistFormula`, `CStarAlgebra.powersReFormula`,
  `CStarAlgebra.powersImFormula`, `CStarAlgebra.powersReOf`, `CStarAlgebra.powersImOf`:
  continuous first-order formulas for Powers' averaging distance and trace real/imaginary part
  evaluation on the closed unit ball.
- `CStarAlgebra.powersDist_eval_freeGroup_abs`, `CStarAlgebra.powersReIm_eval_freeGroup_abs`,
  `CStarAlgebra.norm_trace_le_powersDist`, `CStarAlgebra.norm_toGNS_sq_eq_re`: uniform
  approximation bounds for continuous-logic trace formulas in
  `ReducedGroupCStarAlgebra (FreeGroup S)` and general tracial $C^*$-algebras.
-/

@[expose] public section

open Filter Function Topology
open scoped ComplexOrder CStarAlgebra ENNReal InnerProductSpace

namespace CStarAlgebra

universe u

/-! ### 1. Free generators and ping-pong words in `FreeGroup S` -/

section FreeGroupCombinatorics

private def freePairHom {S : Type u} (s₁ s₂ : S) : FreeGroup (Fin 2) →* FreeGroup S :=
  FreeGroup.lift fun i : Fin 2 ↦ if i = 0 then FreeGroup.of s₁ else FreeGroup.of s₂

private lemma isReduced_map_pair {S : Type u} {s₁ s₂ : S} (hne : s₁ ≠ s₂) :
    ∀ {w : List (Fin 2 × Bool)}, FreeGroup.IsReduced w →
      FreeGroup.IsReduced (w.map fun p ↦ (if p.1 = 0 then s₁ else s₂, p.2))
  | [], _ => .nil
  | [_], _ => .singleton
  | a :: b :: l, h => by
    rw [List.map_cons, List.map_cons, FreeGroup.isReduced_cons_cons]
    rw [FreeGroup.isReduced_cons_cons] at h
    exact ⟨fun h1 ↦ h.1 (by fin_cases a <;> fin_cases b <;> simp_all),
      isReduced_map_pair hne h.2⟩

private lemma freePairHom_mk {S : Type u} (s₁ s₂ : S) :
    ∀ w : List (Fin 2 × Bool), freePairHom s₁ s₂ (FreeGroup.mk w) =
      FreeGroup.mk (w.map fun p ↦ (if p.1 = 0 then s₁ else s₂, p.2))
  | [] => by simp [← FreeGroup.one_eq_mk]
  | (i, b) :: w => by
    rw [List.map_cons, ← List.singleton_append, ← List.singleton_append (l := List.map _ w),
      ← FreeGroup.mul_mk, ← FreeGroup.mul_mk, map_mul, freePairHom_mk s₁ s₂ w]
    congr 1; cases b <;> fin_cases i <;> simp [freePairHom, FreeGroup.of, FreeGroup.invRev]

/-- Whenever `2 ≤ ENat.card S`, `S` admits two distinct elements `s₁ ≠ s₂` whose images
`FreeGroup.of s₁` and `FreeGroup.of s₂` freely generate a rank-two free subgroup of `FreeGroup S`.
-/
theorem exists_freeGenerators_of_two_le_card {S : Type u} (hS : 2 ≤ ENat.card S) :
    ∃ (s₁ s₂ : S) (φ : FreeGroup (Fin 2) →* FreeGroup S),
      s₁ ≠ s₂ ∧ Function.Injective φ ∧
      φ (FreeGroup.of 0) = FreeGroup.of s₁ ∧ φ (FreeGroup.of 1) = FreeGroup.of s₂ ∧
      φ.range = Subgroup.closure {FreeGroup.of s₁, FreeGroup.of s₂} := by
  have : Nontrivial S :=
    (ENat.one_lt_card_iff_nontrivial S).mp (lt_of_lt_of_le (by decide : (1 : ℕ∞) < 2) hS)
  obtain ⟨s₁, s₂, hne⟩ := exists_pair_ne S
  refine ⟨s₁, s₂, freePairHom s₁ s₂, hne, fun x y hxy ↦ ?_,
    by simp [freePairHom], by simp [freePairHom], le_antisymm ?_ ?_⟩
  · rw [← FreeGroup.mk_toWord (x := x), ← FreeGroup.mk_toWord (x := y)] at hxy ⊢
    rw [freePairHom_mk, freePairHom_mk] at hxy
    have hw := (isReduced_map_pair hne FreeGroup.isReduced_toWord).eq_of_mk_eq
      (isReduced_map_pair hne FreeGroup.isReduced_toWord) hxy
    congr 1; refine List.map_injective_iff.mpr (fun ⟨ia, ba⟩ ⟨ib, bb⟩ hab ↦ ?_) hw
    rcases Prod.mk.inj hab with ⟨_, rfl⟩; fin_cases ia <;> fin_cases ib <;> simp_all
  · rintro _ ⟨x, rfl⟩; rw [← FreeGroup.mk_toWord (x := x)]
    induction x.toWord with
    | nil => simp [← FreeGroup.one_eq_mk]
    | cons a w ih =>
      rw [← List.singleton_append, ← FreeGroup.mul_mk, map_mul]
      refine Subgroup.mul_mem _ ?_ ih
      rw [freePairHom_mk, List.map_singleton]; obtain ⟨i, b⟩ := a
      fin_cases i <;> cases b <;> dsimp only
      · change (FreeGroup.of s₁)⁻¹ ∈ _
        exact Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))
      · exact Subgroup.subset_closure (by simp [FreeGroup.of])
      · change (FreeGroup.of s₂)⁻¹ ∈ _
        exact Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))
      · exact Subgroup.subset_closure (by simp [FreeGroup.of])
  · rw [Subgroup.closure_le]; rintro y (rfl | rfl)
    · exact ⟨FreeGroup.of 0, by simp [freePairHom]⟩
    · exact ⟨FreeGroup.of 1, by simp [freePairHom]⟩

private def pingPongPrefix {S : Type*} (s₁ s₂ : S) (N j : ℕ) : List (S × Bool) :=
  List.replicate N (s₂, true) ++ List.replicate (j + 1) (s₁, true) ++ List.replicate N (s₂, false)

private lemma pingPongPrefix_length {S : Type*} (s₁ s₂ : S) (N j : ℕ) :
    (pingPongPrefix s₁ s₂ N j).length = 2 * N + j + 1 := by simp [pingPongPrefix]; omega

private lemma isReduced_replicate {S : Type*} (p : S × Bool) :
    ∀ n : ℕ, FreeGroup.IsReduced (List.replicate n p)
  | 0 => .nil | 1 => .singleton
  | n + 2 => FreeGroup.isReduced_cons_cons.mpr ⟨by simp, isReduced_replicate p (n + 1)⟩

private lemma isReduced_pingPongWordList {S : Type*} {s₁ s₂ : S} (hne : s₁ ≠ s₂)
    {N : ℕ} (hN : 1 ≤ N) (j : ℕ) :
    FreeGroup.IsReduced
      (pingPongPrefix s₁ s₂ N j ++ [(s₁, true)] ++
        FreeGroup.invRev (pingPongPrefix s₁ s₂ N j)) := by
  have h12 : FreeGroup.IsReduced
      (List.replicate N (s₂, true) ++ List.replicate (j + 1) (s₁, true)) :=
    List.isChain_append.mpr ⟨isReduced_replicate _ N, isReduced_replicate _ (j + 1),
      fun x hx y hy hxy ↦ absurd (by
        rw [List.eq_of_mem_replicate (List.mem_of_getLast? hx),
          List.eq_of_mem_replicate (List.mem_of_head? hy)] at hxy; exact hxy) hne.symm⟩
  have hp : FreeGroup.IsReduced (pingPongPrefix s₁ s₂ N j) :=
    List.isChain_append.mpr ⟨h12, isReduced_replicate _ N, fun x hx y hy hxy ↦ absurd (by
      rw [List.getLast?_append_of_ne_nil _ (by simp)] at hx
      rw [List.eq_of_mem_replicate (List.mem_of_getLast? hx),
        List.eq_of_mem_replicate (List.mem_of_head? hy)] at hxy; exact hxy) hne⟩
  have hlast_p : ∀ a ∈ (pingPongPrefix s₁ s₂ N j).getLast?, a = (s₂, false) := fun a ha ↦ by
    rw [pingPongPrefix, List.getLast?_append_of_ne_nil _ (by cases N <;> [omega; simp])] at ha
    exact List.eq_of_mem_replicate (List.mem_of_getLast? ha)
  exact hp.append_append_invRev .singleton (by simp)
    (fun a ha ↦ by rw [hlast_p a ha]; simp [hne])
    (fun a ha ↦ by rw [hlast_p a ha]; simp [hne])

private def pingPongElem {S : Type*} (s₁ s₂ : S) (N j : ℕ) : FreeGroup S :=
  FreeGroup.mk
    (pingPongPrefix s₁ s₂ N j ++ [(s₁, true)] ++ FreeGroup.invRev (pingPongPrefix s₁ s₂ N j))

private lemma pingPongPrefix_getElem? {S : Type*} (s₁ s₂ : S) (N j k : ℕ)
    (hk : k < 2 * N + j + 1) :
    (pingPongPrefix s₁ s₂ N j)[k]? =
      some (if k < N then (s₂, true) else if k < N + j + 1 then (s₁, true) else (s₂, false)) := by
  dsimp [pingPongPrefix]; split_ifs with h1 h2
  · rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp; omega),
      List.getElem?_replicate]; simp [h1]
  · rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by simp; omega),
      List.length_replicate, List.getElem?_replicate]; simp [show k - N < j + 1 by omega]
  · rw [List.getElem?_append_right (by simp; omega), List.length_append, List.length_replicate,
      List.length_replicate, List.getElem?_replicate]
    simp [show k - (N + (j + 1)) < N by omega]

private lemma pairwise_disjoint_pingPongSet {S : Type*} [DecidableEq S] {s₁ s₂ : S}
    (hne : s₁ ≠ s₂) {N : ℕ} (_ : 1 ≤ N) :
    Pairwise
      (Disjoint on fun j : ℕ ↦ {h : FreeGroup S | pingPongPrefix s₁ s₂ N j <+: h.toWord}) := by
  have hnot : ∀ {j₁ j₂ : ℕ}, j₁ ≠ j₂ →
      ¬ pingPongPrefix s₁ s₂ N j₁ <+: pingPongPrefix s₁ s₂ N j₂ := fun {j₁ j₂} hjne hp ↦ by
    have hlen := hp.length_le; rw [pingPongPrefix_length, pingPongPrefix_length] at hlen
    obtain ⟨t, ht⟩ := hp
    have hidx := congrArg (fun l : List (S × Bool) ↦ l[N + j₁ + 1]?) ht
    rw [List.getElem?_append_left (by rw [pingPongPrefix_length]; omega),
      pingPongPrefix_getElem? s₁ s₂ N j₁ (N + j₁ + 1) (by omega),
      pingPongPrefix_getElem? s₁ s₂ N j₂ (N + j₁ + 1) (by omega)] at hidx
    simp only [show ¬ (N + j₁ + 1 < N) by omega, ↓reduceIte, lt_irrefl,
      show N + j₁ + 1 < N + j₂ + 1 by omega, Option.some.injEq, Prod.mk.injEq] at hidx
    exact hne hidx.1.symm
  intro j₁ j₂ hjne; rw [Function.onFun, Set.disjoint_left]; intro h hj₁ hj₂
  exact (List.prefix_or_prefix_of_prefix hj₁ hj₂).elim (hnot hjne) (hnot hjne.symm)

private lemma toWord_mul_suffix_of_length_lt {S : Type*} [DecidableEq S]
    {g x : FreeGroup S} :
    ∃ k ≤ g.toWord.length, (g * x).toWord.drop (g.toWord.length - k) = x.toWord.drop k := by
  suffices ∀ (w : List (S × Bool)), FreeGroup.IsReduced w →
      ∃ k ≤ w.length, (FreeGroup.mk w * x).toWord.drop (w.length - k) = x.toWord.drop k by
    simpa [FreeGroup.mk_toWord] using this g.toWord FreeGroup.isReduced_toWord
  intro w; induction w with
  | nil => intro _; exact ⟨0, le_rfl, by simp [← FreeGroup.one_eq_mk]⟩
  | cons a l ih =>
    intro hred
    have hl_red : FreeGroup.IsReduced l := hred.infix ⟨[a], [], by simp⟩
    obtain ⟨k, hk_le, hdrop⟩ := ih hl_red
    have hmul : FreeGroup.mk (a :: l) * x = FreeGroup.mk [a] * (FreeGroup.mk l * x) := by
      rw [← List.singleton_append, ← FreeGroup.mul_mk, mul_assoc]
    rw [hmul]
    by_cases hhead : (FreeGroup.mk l * x).toWord.head? = some (a.1, !a.2)
    · by_cases hkl : k = l.length
      · subst hkl
        refine ⟨l.length + 1, by simp, ?_⟩
        rw [FreeGroup.toWord_mk_singleton_mul_of_mem_startsWith
          (FreeGroup.mem_startsWith_iff_head?_eq.mpr hhead), show (FreeGroup.mk l * x).toWord =
          x.toWord.drop l.length by simpa using hdrop, List.length_cons, Nat.sub_self,
          List.drop_zero, ← List.drop_one, List.drop_drop, add_comm]
      · exfalso
        have hlt : k < l.length := lt_of_le_of_ne hk_le hkl
        have hnot : ¬ FreeGroup.invRev l <+: x.toWord := fun hpre ↦ by
          rw [FreeGroup.toWord_mk_mul_of_invRev_prefix hpre] at hdrop
          have hl1 := congrArg List.length hdrop; simp only [List.length_drop] at hl1
          have hl2 := hpre.length_le; rw [FreeGroup.invRev_length] at hl2; omega
        rw [FreeGroup.head?_toWord_mk_mul hl_red hnot] at hhead
        cases l with
        | nil => simp at hlt
        | cons b l' => exact FreeGroup.ne_inv_of_isReduced_cons_cons hred (Option.some.inj hhead)
    · exact ⟨k, Nat.le_succ_of_le hk_le, by
        rw [FreeGroup.toWord_mk_singleton_mul_of_head?_ne hhead, List.length_cons,
          show l.length + 1 - k = (l.length - k) + 1 by omega, List.drop_succ_cons, hdrop]⟩

private lemma pingPongElem_conj_mul_mem {S : Type*} [DecidableEq S] {s₁ s₂ : S}
    (hne : s₁ ≠ s₂) {N : ℕ} {g : FreeGroup S} (hg_ne : g ≠ 1) (hgN : g.toWord.length < N) (j : ℕ)
    {h : FreeGroup S} (hh : ¬ pingPongPrefix s₁ s₂ N j <+: h.toWord) :
    pingPongPrefix s₁ s₂ N j <+:
      ((pingPongElem s₁ s₂ N j * g * (pingPongElem s₁ s₂ N j)⁻¹) * h).toWord := by
  have hN : 1 ≤ N := by omega
  let p := pingPongPrefix s₁ s₂ N j
  have hp_len : p.length = 2 * N + j + 1 := pingPongPrefix_length s₁ s₂ N j
  have hred := isReduced_pingPongWordList hne hN j
  have hinv_word : p ++ [(s₁, false)] ++ FreeGroup.invRev p =
      FreeGroup.invRev (p ++ [(s₁, true)] ++ FreeGroup.invRev p) := by
    rw [FreeGroup.invRev_append, FreeGroup.invRev_append, FreeGroup.invRev_invRev]
    simp [FreeGroup.invRev, List.append_assoc]
  have hinv_eq : (pingPongElem s₁ s₂ N j)⁻¹ =
      FreeGroup.mk (p ++ [(s₁, false)] ++ FreeGroup.invRev p) := by
    change (FreeGroup.mk (p ++ [(s₁, true)] ++ FreeGroup.invRev p))⁻¹ = _
    rw [FreeGroup.inv_mk, hinv_word]
  have hstep1 : p ++ [(s₁, false)] <+: ((pingPongElem s₁ s₂ N j)⁻¹ * h).toWord := by
    rw [hinv_eq]
    exact FreeGroup.prefix_toWord_mk_append_mul (hinv_word ▸ FreeGroup.isReduced_invRev.mpr hred)
      (by rwa [FreeGroup.invRev_invRev])
  have hnot2 : ¬ FreeGroup.invRev (FreeGroup.invRev p) <+:
      (g * ((pingPongElem s₁ s₂ N j)⁻¹ * h)).toWord := by
    rw [FreeGroup.invRev_invRev]; intro hpre
    let y := (pingPongElem s₁ s₂ N j)⁻¹ * h; let z := g * y
    obtain ⟨k, hk_le, hdrop⟩ := toWord_mul_suffix_of_length_lt (g := g) (x := y)
    have hy_get : ∀ i < 2 * N + j + 1, y.toWord[i]? = p[i]? := fun i hi ↦ by
      obtain ⟨r, hr⟩ := hstep1
      have h1 := congrArg (fun l : List (S × Bool) ↦ l[i]?) hr
      rw [List.getElem?_append_left (by simp [hp_len]; omega),
        List.getElem?_append_left (by rw [hp_len]; omega)] at h1; exact h1.symm
    have hz_get : ∀ i < 2 * N + j + 1, z.toWord[i]? = p[i]? := fun i hi ↦ by
      obtain ⟨r, hr⟩ := hpre
      have h1 := congrArg (fun l : List (S × Bool) ↦ l[i]?) hr
      rw [List.getElem?_append_left (by rw [hp_len]; omega)] at h1; exact h1.symm
    have hshift : ∀ t : ℕ, z.toWord[(g.toWord.length - k) + t]? = y.toWord[k + t]? := fun t ↦ by
      simpa only [List.getElem?_drop] using congrArg (fun l : List (S × Bool) ↦ l[t]?) hdrop
    by_cases hdiff : g.toWord.length - k = k
    · have htake : z.toWord.take k = y.toWord.take k := List.ext_getElem? fun i ↦ by
        rw [List.getElem?_take, List.getElem?_take]; split_ifs with hi
        · rw [hz_get i (by omega), hy_get i (by omega)]
        · rfl
      have hzy : z = y := by
        rw [← FreeGroup.mk_toWord (x := z), ← FreeGroup.mk_toWord (x := y),
          ← List.take_append_drop k z.toWord, ← List.take_append_drop k y.toWord,
          htake, show z.toWord.drop k = y.toWord.drop k by simpa [hdiff] using hdrop]
      exact hg_ne (mul_right_cancel (by simpa [z] using hzy : g * y = 1 * y))
    · by_cases hlt : g.toWord.length - k < k
      · have h1 := hshift (N + j + 1 - k)
        have ha : (g.toWord.length - k) + (N + j + 1 - k) < N + j + 1 := by omega
        rw [show k + (N + j + 1 - k) = N + j + 1 by omega, hz_get _ (by omega),
          hy_get _ (by omega), pingPongPrefix_getElem? s₁ s₂ N j _ (by omega),
          pingPongPrefix_getElem? s₁ s₂ N j (N + j + 1) (by omega)] at h1
        simp only [show ¬ (N + j + 1 < N) by omega, ↓reduceIte, lt_irrefl, ha] at h1
        split_ifs at h1
        · exact absurd (Prod.mk.inj (Option.some.inj h1)).2 (by decide)
        · exact hne (Prod.mk.inj (Option.some.inj h1)).1
      · have h1 := hshift (N + j - k)
        rw [show k + (N + j - k) = N + j by omega, hz_get _ (by omega), hy_get _ (by omega),
          pingPongPrefix_getElem? s₁ s₂ N j _ (by omega),
          pingPongPrefix_getElem? s₁ s₂ N j (N + j) (by omega)] at h1
        simp only [show ¬ (N + j < N) by omega, ↓reduceIte, show N + j < N + j + 1 by omega,
          show ¬ ((g.toWord.length - k) + (N + j - k) < N) by omega,
          show ¬ ((g.toWord.length - k) + (N + j - k) < N + j + 1) by omega] at h1
        exact hne (Prod.mk.inj (Option.some.inj h1)).1.symm
  have hmain := FreeGroup.prefix_toWord_mk_append_mul hred hnot2
  rw [← mul_assoc, ← mul_assoc] at hmain
  exact (List.prefix_append p [(s₁, true)]).trans hmain

private def maxWordLength {S : Type*} [DecidableEq S] (G₀ : Finset (FreeGroup S)) : ℕ :=
  G₀.sup fun g ↦ g.toWord.length

end FreeGroupCombinatorics

/-! ### 2. Canonical tracial state and Powers' averaging on `ReducedGroupCStarAlgebra` -/

section CanonicalTraceAndPowersAveraging

/-- The canonical tracial vector state
$\tau_{\mathrm{can}}(x) = \langle \delta_1, x \delta_1 \rangle$ on the reduced group
$C^*$-algebra `ReducedGroupCStarAlgebra Γ`. -/
noncomputable def canonicalReducedGroupTrace (Γ : Type*) [Group Γ] :
    ReducedGroupCStarAlgebra Γ →ₚ[ℂ] ℂ :=
  let _ : DecidableEq Γ := Classical.decEq Γ
  PositiveLinearMap.mk₀
    { toFun := fun x ↦
        ⟪lp.single 2 (1 : Γ) (1 : ℂ),
          ReducedGroupCStarAlgebra.subtype Γ x (lp.single 2 (1 : Γ) (1 : ℂ))⟫_ℂ
      map_add' := fun x y ↦ by rw [map_add, add_apply, inner_add_right]
      map_smul' := fun c x ↦ by
        rw [map_smul, smul_apply, inner_smul_right, RingHom.id_apply, smul_eq_mul] }
    fun x hx ↦ by
      obtain ⟨y, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hx
      change 0 ≤ ⟪lp.single 2 (1 : Γ) (1 : ℂ),
        ReducedGroupCStarAlgebra.subtype Γ (star y * y) (lp.single 2 (1 : Γ) (1 : ℂ))⟫_ℂ
      rw [map_mul, map_star, mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
      positivity

/-- Pointwise evaluation formula for `canonicalReducedGroupTrace Γ`. -/
theorem canonicalReducedGroupTrace_apply {Γ : Type*} [Group Γ] [DecidableEq Γ]
    (x : ReducedGroupCStarAlgebra Γ) :
    canonicalReducedGroupTrace Γ x =
      ⟪lp.single 2 (1 : Γ) (1 : ℂ),
        ReducedGroupCStarAlgebra.subtype Γ x (lp.single 2 (1 : Γ) (1 : ℂ))⟫_ℂ := by
  let δ₀ : L2Group Γ := by let _ : DecidableEq Γ := Classical.decEq Γ; exact lp.single 2 (1 : Γ) 1
  have hsing : (lp.single 2 (1 : Γ) (1 : ℂ) : L2Group Γ) = δ₀ := by
    ext h; dsimp [δ₀]; by_cases hh : h = 1 <;> simp [hh]
  change ⟪δ₀, ReducedGroupCStarAlgebra.subtype Γ x δ₀⟫_ℂ = _; rw [hsing]

@[simp]
theorem canonicalReducedGroupTrace_one (Γ : Type*) [Group Γ] :
    canonicalReducedGroupTrace Γ 1 = 1 := by
  classical
  rw [canonicalReducedGroupTrace_apply, map_one, one_apply_eq_self, lp.inner_single_left]; simp

/-- The canonical tracial state equals `1` on the identity group unitary $\lambda_1$. -/
theorem canonicalReducedGroupTrace_ofGroup_one (Γ : Type*) [Group Γ] :
    canonicalReducedGroupTrace Γ (ReducedGroupCStarAlgebra.ofGroup Γ 1) = 1 := by simp

/-- The canonical tracial state vanishes on every nontrivial group unitary $\lambda_g$
($g \neq 1$). -/
theorem canonicalReducedGroupTrace_ofGroup_of_ne_one {Γ : Type*} [Group Γ] {g : Γ} (hg : g ≠ 1) :
    canonicalReducedGroupTrace Γ (ReducedGroupCStarAlgebra.ofGroup Γ g) = 0 := by
  classical
  rw [canonicalReducedGroupTrace_apply, ReducedGroupCStarAlgebra.subtype_ofGroup,
    leftRegularUnitary_apply_single, mul_one, lp.inner_single_left]; simp [hg]

lemma unitary_coe_star_eq_inv {A : Type*} [CStarAlgebra A] (u : unitary A) :
    star (u : A) = ((u⁻¹ : unitary A) : A) := by
  have h : (u : A) * ((u⁻¹ : unitary A) : A) = 1 := by
    rw [← Submonoid.coe_mul, mul_inv_cancel, Submonoid.coe_one]
  calc star (u : A) = star (u : A) * ((u : A) * ((u⁻¹ : unitary A) : A)) := by rw [h, mul_one]
    _ = (star (u : A) * (u : A)) * ((u⁻¹ : unitary A) : A) := (mul_assoc _ _ _).symm
    _ = ((u⁻¹ : unitary A) : A) := by rw [u.2.1, one_mul]

/-- Conjugation by any left regular unitary $\lambda_g$ preserves `canonicalReducedGroupTrace Γ`.
-/
theorem canonicalReducedGroupTrace_conj_ofGroup {Γ : Type*} [Group Γ] (g : Γ)
    (x : ReducedGroupCStarAlgebra Γ) :
    canonicalReducedGroupTrace Γ
        ((ReducedGroupCStarAlgebra.ofGroup Γ g : ReducedGroupCStarAlgebra Γ) * x *
          star (ReducedGroupCStarAlgebra.ofGroup Γ g : ReducedGroupCStarAlgebra Γ)) =
      canonicalReducedGroupTrace Γ x := by
  classical
  rw [canonicalReducedGroupTrace_apply, canonicalReducedGroupTrace_apply, map_mul, map_mul,
    map_star, ReducedGroupCStarAlgebra.subtype_ofGroup]
  let δ₁ : L2Group Γ := lp.single 2 (1 : Γ) (1 : ℂ)
  have hstar : star (leftRegularUnitary Γ g : L2Group Γ →L[ℂ] L2Group Γ) δ₁ =
      rightRegularEquiv g δ₁ := by
    rw [unitary_coe_star_eq_inv, ← map_inv, coe_leftRegularUnitary]
    simpa [inv_inv] using leftRegularEquiv_single_one g⁻¹
  calc ⟪δ₁, ((leftRegularUnitary Γ g : L2Group Γ →L[ℂ] L2Group Γ) *
        ReducedGroupCStarAlgebra.subtype Γ x *
        star (leftRegularUnitary Γ g : L2Group Γ →L[ℂ] L2Group Γ)) δ₁⟫_ℂ
      = ⟪star (leftRegularUnitary Γ g : L2Group Γ →L[ℂ] L2Group Γ) δ₁,
          ReducedGroupCStarAlgebra.subtype Γ x
            (star (leftRegularUnitary Γ g : L2Group Γ →L[ℂ] L2Group Γ) δ₁)⟫_ℂ := by
        simp only [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
          ContinuousLinearMap.adjoint_inner_left]
    _ = ⟪rightRegularEquiv g δ₁,
          rightRegularEquiv g (ReducedGroupCStarAlgebra.subtype Γ x δ₁)⟫_ℂ := by
        rw [hstar, commute_rightRegular_apply]
    _ = ⟪δ₁, ReducedGroupCStarAlgebra.subtype Γ x δ₁⟫_ℂ :=
        (rightRegularEquiv g).inner_map_map _ _

/-- The canonical vector state `canonicalReducedGroupTrace Γ` is a tracial state on
`ReducedGroupCStarAlgebra Γ`. -/
theorem isTracialState_canonicalReducedGroupTrace (Γ : Type*) [Group Γ] :
    (canonicalReducedGroupTrace Γ).IsTracialState := by
  refine ⟨canonicalReducedGroupTrace_one Γ, fun x y ↦ ?_⟩
  have hpos : Continuous (canonicalReducedGroupTrace Γ) :=
    (PositiveContinuousLinearMap.ofClass (canonicalReducedGroupTrace Γ) :
      ReducedGroupCStarAlgebra Γ →L[ℂ] ℂ).continuous
  have hdense := (surjective_canonicalQuotient Γ).denseRange.comp
    GroupCStarAlgebra.denseRange_ofGroupAlgebra
    (NonUnitalStarAlgHom.instContinuousLinearMapClassComplex.map_continuous (canonicalQuotient Γ))
  refine hdense.induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) fun f ↦ ?_
  induction f using GroupAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb =>
    change canonicalReducedGroupTrace Γ
        ((canonicalQuotient Γ (GroupCStarAlgebra.ofGroupAlgebra Γ (a + b))) * y) =
      canonicalReducedGroupTrace Γ
        (y * (canonicalQuotient Γ (GroupCStarAlgebra.ofGroupAlgebra Γ (a + b))))
    rw [map_add, map_add, add_mul, mul_add, map_add, map_add]; exact congrArg₂ (· + ·) ha hb
  | single_case g c =>
    have hq : (⇑(canonicalQuotient Γ) ∘ ⇑(GroupCStarAlgebra.ofGroupAlgebra Γ))
        (GroupAlgebra.single g c) =
        c • (ReducedGroupCStarAlgebra.ofGroup Γ g : ReducedGroupCStarAlgebra Γ) := by
      change canonicalQuotient Γ
        (GroupCStarAlgebra.ofGroupAlgebra Γ (GroupAlgebra.single g c)) = _
      rw [show GroupAlgebra.single g c = c • GroupAlgebra.single g 1 by simp, map_smul, map_smul,
        ← GroupCStarAlgebra.coe_ofGroup, ← ReducedGroupCStarAlgebra.coe_ofGroup]
    rw [hq, smul_mul_assoc, mul_smul_comm, map_smul, map_smul]
    congr 1
    have h := canonicalReducedGroupTrace_conj_ofGroup g
      (y * (ReducedGroupCStarAlgebra.ofGroup Γ g : ReducedGroupCStarAlgebra Γ))
    rwa [mul_assoc, mul_assoc, (ReducedGroupCStarAlgebra.ofGroup Γ g).2.2, mul_one] at h

/-- The GNS norm of `x` under `canonicalReducedGroupTrace Γ` equals `‖x δ₁‖` in $\ell^2(\Gamma)$.
-/
theorem norm_toGNS_canonicalReducedGroupTrace {Γ : Type*} [Group Γ] [DecidableEq Γ]
    (x : ReducedGroupCStarAlgebra Γ) :
    ‖(canonicalReducedGroupTrace Γ).toGNS x‖ =
      ‖ReducedGroupCStarAlgebra.subtype Γ x (lp.single 2 (1 : Γ) (1 : ℂ))‖ := by
  have hsq : ‖(canonicalReducedGroupTrace Γ).toGNS x‖ ^ 2 =
      ‖ReducedGroupCStarAlgebra.subtype Γ x (lp.single 2 (1 : Γ) (1 : ℂ))‖ ^ 2 := by
    have h1 : ((‖(canonicalReducedGroupTrace Γ).toGNS x‖ ^ 2 : ℝ) : ℂ) =
        canonicalReducedGroupTrace Γ (star x * x) := by
      simp [PositiveLinearMap.toGNS_apply, PositiveLinearMap.preGNS_norm_sq]
    rw [canonicalReducedGroupTrace_apply, map_mul, map_star, mul_apply_eq_comp,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
      inner_self_eq_norm_sq_to_K] at h1
    exact Complex.ofReal_injective (by simpa [Complex.ofReal_pow] using h1)
  nlinarith [norm_nonneg ((canonicalReducedGroupTrace Γ).toGNS x),
    norm_nonneg (ReducedGroupCStarAlgebra.subtype Γ x (lp.single 2 (1 : Γ) (1 : ℂ)))]

private noncomputable def restrictL2 {Γ : Type*} (E : Set Γ) (ξ : L2Group Γ) : L2Group Γ :=
  let _ : DecidablePred (· ∈ E) := Classical.decPred (· ∈ E)
  ⟨fun h ↦ if h ∈ E then ξ h else 0, by
    have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
    exact (memℓp_gen_iff hp).mpr <| ((lp.memℓp ξ).summable hp).of_nonneg_of_le
      (fun _ ↦ by positivity) fun h ↦ by by_cases hh : h ∈ E <;> simp [hh]⟩

private lemma restrictL2_apply {Γ : Type*} (E : Set Γ) [DecidablePred (· ∈ E)]
    (ξ : L2Group Γ) (h : Γ) : restrictL2 E ξ h = if h ∈ E then ξ h else 0 := by
  dsimp [restrictL2]; by_cases hh : h ∈ E <;> simp [hh]

private lemma restrictL2_add_compl {Γ : Type*} (E : Set Γ) (ξ : L2Group Γ) :
    restrictL2 E ξ + restrictL2 Eᶜ ξ = ξ := by
  classical
  ext h; simp only [lp.coeFn_add, Pi.add_apply, restrictL2_apply, Set.mem_compl_iff]
  split_ifs <;> simp

private lemma norm_restrictL2_le {Γ : Type*} (E : Set Γ) (ξ : L2Group Γ) :
    ‖restrictL2 E ξ‖ ≤ ‖ξ‖ := by
  classical
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  refine (Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) hp).mp ?_
  rw [lp.norm_rpow_eq_tsum hp, lp.norm_rpow_eq_tsum hp]
  refine Summable.tsum_le_tsum (fun h ↦ ?_) ((lp.memℓp _).summable hp) ((lp.memℓp _).summable hp)
  by_cases hh : h ∈ E <;> simp [restrictL2_apply, hh]

private lemma norm_sum_sq_of_disjoint_support {Γ : Type*} {m : ℕ} (E : Fin m → Set Γ)
    (hE : Pairwise (Disjoint on E)) (ζ : Fin m → L2Group Γ)
    (hsupp : ∀ j h, h ∉ E j → ζ j h = 0) :
    ‖∑ j : Fin m, ζ j‖ ^ 2 = ∑ j : Fin m, ‖ζ j‖ ^ 2 := by
  have horth : ∀ i j : Fin m, i ≠ j → ⟪ζ i, ζ j⟫_ℂ = 0 := fun i j hij ↦ by
    rw [lp.inner_eq_tsum, show (fun h : Γ ↦ ⟪ζ i h, ζ j h⟫_ℂ) = fun _ ↦ 0 from funext fun h ↦ by
      by_cases hi : h ∈ E i <;>
        [simp [hsupp j h (Set.disjoint_left.mp (hE hij) hi)]; simp [hsupp i h hi]], tsum_zero]
  induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have horth_sum : ⟪ζ a, ∑ x ∈ s, ζ x⟫_ℂ = 0 := by
      rw [inner_sum]; exact Finset.sum_eq_zero fun j hj ↦ horth a j (fun h ↦ ha (h ▸ hj))
    rw [Finset.sum_insert ha, Finset.sum_insert ha, @norm_add_sq ℂ, ih, horth_sum]; simp

private lemma finset_sum_lp_apply {ι Γ : Type*} (s : Finset ι) (f : ι → L2Group Γ) (h : Γ) :
    (∑ i ∈ s, f i) h = ∑ i ∈ s, f i h := by
  classical
  induction s using Finset.induction_on <;> simp_all

private lemma sum_norm_restrictL2_sq_le {Γ : Type*} {m : ℕ} (E : Fin m → Set Γ)
    (hE : Pairwise (Disjoint on E)) (ξ : L2Group Γ) :
    ∑ j : Fin m, ‖restrictL2 (E j) ξ‖ ^ 2 ≤ ‖ξ‖ ^ 2 := by
  classical
  rw [← norm_sum_sq_of_disjoint_support E hE (fun j ↦ restrictL2 (E j) ξ)
    (fun j h hh ↦ by simp [restrictL2_apply, hh])]
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have hnorm_le : ‖∑ j : Fin m, restrictL2 (E j) ξ‖ ≤ ‖ξ‖ := by
    refine (Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) hp).mp ?_
    rw [lp.norm_rpow_eq_tsum hp, lp.norm_rpow_eq_tsum hp, show (2 : ℝ≥0∞).toReal = 2 by norm_num]
    refine Summable.tsum_le_tsum (fun h ↦ ?_)
      ((lp.memℓp _).summable hp) ((lp.memℓp _).summable hp)
    rw [finset_sum_lp_apply]; simp only [restrictL2_apply]
    by_cases hex : ∃ j : Fin m, h ∈ E j
    · obtain ⟨j₀, hj₀⟩ := hex
      rw [Finset.sum_eq_single j₀ (fun j _ hjj₀ ↦ by simp [Set.disjoint_right.mp (hE hjj₀) hj₀])
        (fun hmem ↦ absurd (Finset.mem_univ j₀) hmem)]; simp [hj₀]
    · push Not at hex
      rw [Finset.sum_eq_zero (fun j _ ↦ by simp [hex j]), norm_zero, Real.zero_rpow (by norm_num),
        Real.rpow_two]; exact sq_nonneg _
  nlinarith [norm_nonneg (∑ j : Fin m, restrictL2 (E j) ξ), norm_nonneg ξ]

private lemma pingPong_opNorm_le {Γ : Type*} {m : ℕ} (E : Fin m → Set Γ)
    (hE : Pairwise (Disjoint on E)) (T : Fin m → (L2Group Γ →L[ℂ] L2Group Γ))
    {C : ℝ} (hC : 0 ≤ C) (hTnorm : ∀ j, ‖T j‖ ≤ C)
    (hTmap : ∀ j (η : L2Group Γ), (∀ h ∈ E j, η h = 0) → ∀ h ∉ E j, T j η h = 0) :
    ‖∑ j : Fin m, T j‖ ≤ 2 * Real.sqrt m * C := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ξ ↦ ?_
  have hsplit : (∑ j : Fin m, T j) ξ =
      (∑ j : Fin m, T j (restrictL2 (E j) ξ)) + (∑ j : Fin m, T j (restrictL2 (E j)ᶜ ξ)) := by
    rw [sum_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← map_add, restrictL2_add_compl]
  have hcs' : ∑ j : Fin m, ‖restrictL2 (E j) ξ‖ ≤ Real.sqrt m * ‖ξ‖ := by
    have hcs : (∑ j : Fin m, ‖restrictL2 (E j) ξ‖) ^ 2 ≤ (Real.sqrt m * ‖ξ‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
      have h1 : (∑ j : Fin m, ‖restrictL2 (E j) ξ‖) ^ 2 ≤
          m * ∑ j : Fin m, ‖restrictL2 (E j) ξ‖ ^ 2 := by
        simpa using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
          (fun _ ↦ (1 : ℝ)) (fun j ↦ ‖restrictL2 (E j) ξ‖)
      exact h1.trans
        (mul_le_mul_of_nonneg_left (sum_norm_restrictL2_sq_le E hE ξ) (Nat.cast_nonneg m))
    nlinarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ norm_nonneg (restrictL2 (E j) ξ),
      show 0 ≤ Real.sqrt m * ‖ξ‖ by positivity]
  have hpart1 : ‖∑ j : Fin m, T j (restrictL2 (E j) ξ)‖ ≤ Real.sqrt m * C * ‖ξ‖ := by
    refine (norm_sum_le _ _).trans ((?_ : _ ≤ C * ∑ j : Fin m, ‖restrictL2 (E j) ξ‖).trans
      ((mul_le_mul_of_nonneg_left hcs' hC).trans_eq (by ring)))
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ ↦
      ((T j).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hTnorm j) (norm_nonneg _))
  have hpart2 : ‖∑ j : Fin m, T j (restrictL2 (E j)ᶜ ξ)‖ ≤ Real.sqrt m * C * ‖ξ‖ := by
    have hpyth := norm_sum_sq_of_disjoint_support E hE (fun j ↦ T j (restrictL2 (E j)ᶜ ξ))
      (fun j h hh ↦ hTmap j (restrictL2 (E j)ᶜ ξ)
        (fun k hk ↦ by classical simp [restrictL2_apply, hk]) h hh)
    have hsq : ‖∑ j : Fin m, T j (restrictL2 (E j)ᶜ ξ)‖ ^ 2 ≤ (Real.sqrt m * C * ‖ξ‖) ^ 2 := by
      rw [hpyth, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
      simpa [mul_pow, mul_assoc] using (Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦
        pow_le_pow_left₀ (norm_nonneg _) (((T j).le_opNorm _).trans
          (mul_le_mul (hTnorm j) (norm_restrictL2_le (E j)ᶜ ξ) (norm_nonneg _) hC)) 2)
    nlinarith [norm_nonneg (∑ j : Fin m, T j (restrictL2 (E j)ᶜ ξ)),
      show 0 ≤ Real.sqrt m * C * ‖ξ‖ by positivity]
  rw [hsplit]; exact (norm_add_le _ _).trans (by linarith)

lemma norm_one_le_one {A : Type*} [CStarAlgebra A] : ‖(1 : A)‖ ≤ 1 := by
  rcases subsingleton_or_nontrivial A with h | h
  · rw [Subsingleton.elim (1 : A) 0, norm_zero]; exact zero_le_one
  · rw [norm_one]

lemma norm_unitary_le_one {A : Type*} [CStarAlgebra A] (u : unitary A) :
    ‖(u : A)‖ ≤ 1 := by
  have h1 : ‖(u : A)‖ ^ 2 ≤ 1 := by
    rw [sq, ← CStarRing.norm_star_mul_self, u.2.1]; exact norm_one_le_one
  nlinarith [norm_nonneg (u : A)]

private lemma norm_unitary_conj_le {A : Type*} [CStarAlgebra A] (u : unitary A) (z : A) :
    ‖(u : A) * z * star (u : A)‖ ≤ ‖z‖ := by
  have hu := norm_unitary_le_one u
  have h1 : ‖(u : A) * z * star (u : A)‖ ≤ ‖(u : A) * z‖ * ‖(u : A)‖ := by
    simpa only [norm_star] using norm_mul_le ((u : A) * z) (star (u : A))
  have h2 : ‖(u : A) * z‖ * ‖(u : A)‖ ≤ (‖(u : A)‖ * ‖z‖) * ‖(u : A)‖ :=
    mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
  have h3 : (‖(u : A)‖ * ‖z‖) * ‖(u : A)‖ ≤ (1 * ‖z‖) * 1 :=
    mul_le_mul (mul_le_mul_of_nonneg_right hu (norm_nonneg z)) hu (norm_nonneg (u : A))
      (mul_nonneg zero_le_one (norm_nonneg z))
  linarith

private lemma norm_avg_unitary_conj_triangle {A : Type*} [CStarAlgebra A] {m : ℕ} (hm : 1 ≤ m)
    (u : Fin m → unitary A) (x y : A) :
    ‖(m : ℂ)⁻¹ • ∑ j : Fin m, (u j : A) * x * star (u j : A)‖ ≤
      ‖(m : ℂ)⁻¹ • ∑ j : Fin m, (u j : A) * y * star (u j : A)‖ + ‖x - y‖ := by
  have hsplit : (m : ℂ)⁻¹ • ∑ j : Fin m, (u j : A) * x * star (u j : A) =
      ((m : ℂ)⁻¹ • ∑ j : Fin m, (u j : A) * y * star (u j : A)) +
      ((m : ℂ)⁻¹ • ∑ j : Fin m, (u j : A) * (x - y) * star (u j : A)) := by
    rw [← smul_add, ← Finset.sum_add_distrib]
    exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ by rw [← add_mul, ← mul_add, add_sub_cancel])
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hle : ‖(m : ℂ)⁻¹ • ∑ j : Fin m, (u j : A) * (x - y) * star (u j : A)‖ ≤ ‖x - y‖ := by
    rw [norm_smul, norm_inv, Complex.norm_natCast]
    exact ((mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
      (Finset.sum_le_sum fun j _ ↦ norm_unitary_conj_le (u j) _))
      (inv_nonneg.mpr (Nat.cast_nonneg m))).trans_eq (by simp [hm_pos.ne']))
  rw [hsplit]; exact (norm_add_le _ _).trans (add_le_add_right hle _)

private lemma exists_traceZero_finset_approx {Γ : Type*} [Group Γ]
    (x : ReducedGroupCStarAlgebra Γ) (hx : canonicalReducedGroupTrace Γ x = 0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (G₀ : Finset Γ) (c : Γ → ℂ),
      (∀ g ∈ G₀, g ≠ 1) ∧
      ‖x - ∑ g ∈ G₀, c g • (ReducedGroupCStarAlgebra.ofGroup Γ g : ReducedGroupCStarAlgebra Γ)‖ ≤
        2 * δ := by
  classical
  obtain ⟨z, hz⟩ := Metric.mem_closure_range_iff.mp
    (denseRange_canonicalQuotient Γ x) (δ / 2) (by linarith)
  obtain ⟨f, hf⟩ := Metric.mem_closure_range_iff.mp
    (GroupCStarAlgebra.denseRange_ofGroupAlgebra z) (δ / 2) (by linarith)
  let y₀ : ReducedGroupCStarAlgebra Γ :=
    canonicalQuotient Γ (GroupCStarAlgebra.ofGroupAlgebra Γ f)
  have hxy₀ : ‖x - y₀‖ < δ := by
    have h1 := NonUnitalStarAlgHom.norm_apply_le (canonicalQuotient Γ).toNonUnitalStarAlgHom
      (z - GroupCStarAlgebra.ofGroupAlgebra Γ f)
    rw [map_sub] at h1; rw [dist_eq_norm] at hz hf
    have h2 : ‖canonicalQuotient Γ z - y₀‖ ≤ ‖z - GroupCStarAlgebra.ofGroupAlgebra Γ f‖ := h1
    exact (norm_sub_le_norm_sub_add_norm_sub x (canonicalQuotient Γ z) y₀).trans_lt (by linarith)
  let G₀ : Finset Γ := f.support.erase 1
  let y : ReducedGroupCStarAlgebra Γ :=
    ∑ g ∈ G₀, f.coeff g • (ReducedGroupCStarAlgebra.ofGroup Γ g : ReducedGroupCStarAlgebra Γ)
  have hy₀_sum : y₀ = ∑ g ∈ f.support,
      f.coeff g • (ReducedGroupCStarAlgebra.ofGroup Γ g : ReducedGroupCStarAlgebra Γ) := by
    dsimp [y₀]; conv_lhs => rw [f.eq_sum_support_smul_single_one]
    simp only [map_sum, map_smul]; exact Finset.sum_congr rfl fun g _ ↦ by
      rw [← GroupCStarAlgebra.coe_ofGroup, ← ReducedGroupCStarAlgebra.coe_ofGroup]
  have hy₀_sub : y₀ - y = f.coeff 1 • (1 : ReducedGroupCStarAlgebra Γ) := by
    rw [hy₀_sum]; dsimp [y, G₀]
    by_cases h1 : (1 : Γ) ∈ f.support
    · rw [← Finset.add_sum_erase f.support _ h1]; simp
    · have hc1 : f.coeff 1 = 0 := by
        have hfe := congrArg (fun u : GroupAlgebra Γ ↦ u.coeff 1) f.eq_sum_support_smul_single_one
        have hsum0 : ∀ s : Finset Γ, (1 : Γ) ∉ s →
            (∑ g ∈ s, f.coeff g • GroupAlgebra.single g (1 : ℂ)).coeff 1 = 0 := by
          intro s hs; induction s using Finset.induction_on with
          | empty => simp
          | @insert g t hg ih =>
            have hg1 : g ≠ 1 := fun heq ↦ hs (heq ▸ Finset.mem_insert_self g t)
            rw [Finset.sum_insert hg, GroupAlgebra.coeff_add, GroupAlgebra.coeff_smul,
              GroupAlgebra.coeff_single_ne hg1, ih fun m ↦ hs (Finset.mem_insert_of_mem m),
              mul_zero, add_zero]
        rwa [hsum0 f.support h1] at hfe
      rw [Finset.erase_eq_of_notMem h1, hc1, zero_smul, sub_self]
  have hτ_y₀ : canonicalReducedGroupTrace Γ y₀ = f.coeff 1 := by
    have hτy : canonicalReducedGroupTrace Γ y = 0 := by
      simp only [y, map_sum, map_smul, smul_eq_mul]
      exact Finset.sum_eq_zero fun g hg ↦ by
        rw [canonicalReducedGroupTrace_ofGroup_of_ne_one (Finset.ne_of_mem_erase hg), mul_zero]
    simpa [map_sub, hτy] using congrArg (canonicalReducedGroupTrace Γ) hy₀_sub
  have hc1_le : ‖f.coeff 1‖ ≤ δ := by
    rw [← hτ_y₀, show canonicalReducedGroupTrace Γ y₀ = canonicalReducedGroupTrace Γ (y₀ - x) by
      rw [map_sub, hx, sub_zero], canonicalReducedGroupTrace_apply]
    let δ₁ : L2Group Γ := lp.single 2 (1 : Γ) (1 : ℂ)
    have hδ₁ : ‖δ₁‖ = 1 := by simp [δ₁, lp.norm_single]
    have hop : ‖ReducedGroupCStarAlgebra.subtype Γ (y₀ - x) δ₁‖ ≤
        ‖ReducedGroupCStarAlgebra.subtype Γ (y₀ - x)‖ := by
      simpa [hδ₁] using (ReducedGroupCStarAlgebra.subtype Γ (y₀ - x)).le_opNorm δ₁
    have hsub : ‖ReducedGroupCStarAlgebra.subtype Γ (y₀ - x)‖ ≤ δ := by
      rw [ReducedGroupCStarAlgebra.norm_subtype, norm_sub_rev]; exact hxy₀.le
    exact ((norm_inner_le_norm _ _).trans_eq (by rw [hδ₁, one_mul])).trans (hop.trans hsub)
  refine ⟨G₀, f.coeff, fun g hg ↦ Finset.ne_of_mem_erase hg, ?_⟩
  change ‖x - y‖ ≤ 2 * δ; rw [show x - y = (x - y₀) + (y₀ - y) by abel, hy₀_sub]
  exact (norm_add_le _ _).trans (by
    have := mul_le_mul_of_nonneg_left (norm_one_le_one (A := ReducedGroupCStarAlgebra Γ))
      (norm_nonneg (f.coeff 1))
    rw [norm_smul]; linarith)

private lemma exists_pingPong_finset_sum_avg {S : Type*} {s₁ s₂ : S}
    (hne : s₁ ≠ s₂) (G₀ : Finset (FreeGroup S)) (hG₀ : ∀ g ∈ G₀, g ≠ 1)
    (c : FreeGroup S → ℂ) {m : ℕ} (hm : 1 ≤ m) :
    ∃ (y : ReducedGroupCStarAlgebra (FreeGroup S))
      (u : Fin m → unitary (ReducedGroupCStarAlgebra (FreeGroup S))),
      y = ∑ g ∈ G₀, c g •
        (ReducedGroupCStarAlgebra.ofGroup (FreeGroup S) g :
          ReducedGroupCStarAlgebra (FreeGroup S)) ∧
      ‖(m : ℂ)⁻¹ • ∑ j : Fin m,
        (u j : ReducedGroupCStarAlgebra (FreeGroup S)) * y *
          star (u j : ReducedGroupCStarAlgebra (FreeGroup S))‖ ≤
        (2 / Real.sqrt m) * ‖y‖ := by
  classical
  let y : ReducedGroupCStarAlgebra (FreeGroup S) :=
    ∑ g ∈ G₀, c g •
      (ReducedGroupCStarAlgebra.ofGroup (FreeGroup S) g : ReducedGroupCStarAlgebra (FreeGroup S))
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hsqrt_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm_pos
  let N := maxWordLength G₀ + 1
  let u : Fin m → unitary (ReducedGroupCStarAlgebra (FreeGroup S)) :=
    fun j ↦ ReducedGroupCStarAlgebra.ofGroup (FreeGroup S) (pingPongElem s₁ s₂ N j.1)
  refine ⟨y, u, rfl, ?_⟩
  let E : Fin m → Set (FreeGroup S) :=
    fun j ↦ {h : FreeGroup S | pingPongPrefix s₁ s₂ N j.1 <+: h.toWord}
  have hE_disj : Pairwise (Disjoint on E) := fun i j hij ↦
    pairwise_disjoint_pingPongSet hne (by omega) (Fin.val_ne_of_ne hij)
  let T : Fin m → (L2Group (FreeGroup S) →L[ℂ] L2Group (FreeGroup S)) :=
    fun j ↦ ReducedGroupCStarAlgebra.subtype (FreeGroup S)
      ((u j : ReducedGroupCStarAlgebra (FreeGroup S)) * y *
        star (u j : ReducedGroupCStarAlgebra (FreeGroup S)))
  have hTnorm : ∀ j, ‖T j‖ ≤ ‖y‖ := fun j ↦ by
    dsimp [T]; rw [ReducedGroupCStarAlgebra.norm_subtype]; exact norm_unitary_conj_le (u j) y
  have hTmap : ∀ j (η : L2Group (FreeGroup S)),
      (∀ h ∈ E j, η h = 0) → ∀ h ∉ E j, T j η h = 0 := fun j η hη h hh ↦ by
    have hconj_y : (u j : ReducedGroupCStarAlgebra (FreeGroup S)) * y *
        star (u j : ReducedGroupCStarAlgebra (FreeGroup S)) =
        ∑ g ∈ G₀, c g • (ReducedGroupCStarAlgebra.ofGroup (FreeGroup S)
          (pingPongElem s₁ s₂ N j.1 * g * (pingPongElem s₁ s₂ N j.1)⁻¹) :
          ReducedGroupCStarAlgebra (FreeGroup S)) := by
      simp only [y, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
      refine Finset.sum_congr rfl fun g _ ↦ ?_; congr 1; dsimp [u]
      rw [unitary_coe_star_eq_inv, ← map_inv, ← Submonoid.coe_mul, ← Submonoid.coe_mul,
        ← map_mul, ← map_mul]
    have hTy : T j η = ∑ g ∈ G₀, c g •
        (leftRegularEquiv (pingPongElem s₁ s₂ N j.1 * g * (pingPongElem s₁ s₂ N j.1)⁻¹) η) := by
      dsimp [T]; rw [hconj_y, map_sum, sum_apply]; refine Finset.sum_congr rfl fun g _ ↦ ?_
      rw [map_smul, smul_apply, ReducedGroupCStarAlgebra.subtype_ofGroup,
        coe_leftRegularUnitary]; rfl
    rw [hTy, finset_sum_lp_apply]; refine Finset.sum_eq_zero fun g hg ↦ ?_
    have hgN : g.toWord.length < N :=
      Nat.lt_succ_of_le (Finset.le_sup (f := fun k : FreeGroup S ↦ k.toWord.length) hg)
    rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, leftRegularEquiv_apply]
    have hmem : (pingPongElem s₁ s₂ N j.1 * g * (pingPongElem s₁ s₂ N j.1)⁻¹)⁻¹ * h ∈ E j := by
      by_contra hnot
      have hm1 := pingPongElem_conj_mul_mem hne (hG₀ g hg) hgN j.1 hnot
      rw [mul_inv_cancel_left] at hm1; exact hh hm1
    rw [hη _ hmem, mul_zero]
  rw [norm_smul, norm_inv, Complex.norm_natCast, ← ReducedGroupCStarAlgebra.norm_subtype, map_sum]
  exact ((mul_le_mul_of_nonneg_left (pingPong_opNorm_le E hE_disj T (norm_nonneg y) hTnorm hTmap)
    (inv_nonneg.mpr (Nat.cast_nonneg m))).trans_eq
    (by field_simp [hsqrt_pos.ne', hm_pos.ne']; rw [Real.sq_sqrt (Nat.cast_nonneg m)]))

/-- Uniform Powers' averaging bound on `ReducedGroupCStarAlgebra (FreeGroup S)`
(`2 ≤ ENat.card S`): for every `m ≥ 1` and every trace-zero element `x`, there exist `m` unitaries
whose conjugation average shrinks `‖x‖` by at most `5 / Real.sqrt m`. -/
theorem powers_averaging_uniform_reducedGroupCStarAlgebra_freeGroup
    {S : Type u} (hS : 2 ≤ ENat.card S) {m : ℕ} (hm : 1 ≤ m)
    (x : ReducedGroupCStarAlgebra (FreeGroup S))
    (hx : canonicalReducedGroupTrace (FreeGroup S) x = 0) :
    ∃ u : Fin m → unitary (ReducedGroupCStarAlgebra (FreeGroup S)),
      ‖(m : ℂ)⁻¹ • ∑ j : Fin m,
        (u j : ReducedGroupCStarAlgebra (FreeGroup S)) * x *
          star (u j : ReducedGroupCStarAlgebra (FreeGroup S))‖ ≤
        (5 / Real.sqrt m) * ‖x‖ := by
  classical
  by_cases hx0 : x = 0
  · subst hx0; exact ⟨fun _ ↦ 1, by simp⟩
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  obtain ⟨s₁, s₂, _, hne, _, _, _, _⟩ := exists_freeGenerators_of_two_le_card hS
  let δ : ℝ := ‖x‖ / (4 * Real.sqrt m)
  obtain ⟨G₀, c, hG₀, hxy_raw⟩ := exists_traceZero_finset_approx x hx (by positivity : 0 < δ)
  obtain ⟨y, u, hy_eq, hy_avg⟩ := exists_pingPong_finset_sum_avg hne G₀ hG₀ c hm
  have hxy : ‖x - y‖ ≤ 2 * δ := hy_eq ▸ hxy_raw
  have hy_norm : ‖y‖ ≤ 2 * ‖x‖ := by
    have h1 : (1 : ℝ) ≤ Real.sqrt m := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hm)
    have h2 := div_le_div_of_nonneg_left hx_pos.le (by norm_num : (0 : ℝ) < 4)
      (by linarith : 4 ≤ 4 * Real.sqrt m)
    have hny : ‖y‖ ≤ ‖x‖ + ‖x - y‖ := by have h := norm_sub_le x (x - y); rwa [sub_sub_self] at h
    dsimp [δ] at hxy; linarith
  refine ⟨u, (norm_avg_unitary_conj_triangle hm u x y).trans ?_⟩
  have h1 := mul_le_mul_of_nonneg_left hy_norm (show 0 ≤ 2 / Real.sqrt m by positivity)
  have h2 : (2 / Real.sqrt m) * (2 * ‖x‖) + 2 * δ = (4.5 / Real.sqrt m) * ‖x‖ := by
    dsimp [δ]; ring
  have h3 : (4.5 / Real.sqrt m) * ‖x‖ ≤ (5 / Real.sqrt m) * ‖x‖ := by gcongr; norm_num
  linarith

/-- **Powers' averaging property**: in the reduced group $C^*$-algebra
`ReducedGroupCStarAlgebra (FreeGroup S)` of any nonabelian free group (`2 ≤ ENat.card S`), every
trace-zero element `x` can be averaged into an arbitrarily small norm ball around `0` by
conjugating with finitely many unitaries. -/
theorem powers_averaging_reducedGroupCStarAlgebra_freeGroup
    {S : Type u} (hS : 2 ≤ ENat.card S)
    (x : ReducedGroupCStarAlgebra (FreeGroup S))
    (hx : canonicalReducedGroupTrace (FreeGroup S) x = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (k : ℕ) (_ : 1 ≤ k) (u : Fin k → unitary (ReducedGroupCStarAlgebra (FreeGroup S))),
      ‖(k : ℂ)⁻¹ • ∑ j : Fin k,
        (u j : ReducedGroupCStarAlgebra (FreeGroup S)) * x *
          star (u j : ReducedGroupCStarAlgebra (FreeGroup S))‖ < ε := by
  let k : ℕ := Nat.ceil ((6 * (‖x‖ + 1) / ε) ^ 2) + 1
  have hk : 1 ≤ k := Nat.le_add_left 1 _
  have hsqrt : 6 * (‖x‖ + 1) / ε ≤ Real.sqrt k := by
    rw [Real.le_sqrt (by positivity) (Nat.cast_nonneg k)]
    exact (Nat.le_ceil _).trans (by dsimp [k]; push_cast; linarith)
  have hsqrt_pos : 0 < Real.sqrt k := lt_of_lt_of_le (by positivity) hsqrt
  obtain ⟨u, hu⟩ := powers_averaging_uniform_reducedGroupCStarAlgebra_freeGroup hS hk x hx
  refine ⟨k, hk, u, hu.trans_lt ?_⟩
  have h1 : (5 / Real.sqrt k) * ‖x‖ ≤ (5 / (6 * (‖x‖ + 1) / ε)) * ‖x‖ := by gcongr
  have h2 : (5 / (6 * (‖x‖ + 1) / ε)) * ‖x‖ < ε := by
    have hdenom : 0 < 6 * (‖x‖ + 1) := by positivity
    rw [div_div_eq_mul_div, div_mul_eq_mul_div, div_lt_iff₀ hdenom]; nlinarith [norm_nonneg x]
  exact h1.trans_lt h2

end CanonicalTraceAndPowersAveraging

/-! ### 3. Continuous-logic Powers averaging formulas and bounds -/

section ContinuousLogicPowersFormulas

namespace FreeGroupLogic

lemma fin_cons_snoc {α : Type*} {k : ℕ} (a : α) (u : Fin k → α) (x : α) :
    Fin.cons a (Fin.snoc u x) = @Fin.snoc _ (fun _ ↦ α) (Fin.cons a u) x := by
  ext i; refine Fin.cases (by simp [Fin.snoc]) (fun j ↦ ?_) i
  simp only [Fin.cons_succ, Fin.snoc, Fin.val_succ]; split_ifs <;> [rfl; omega; omega; rfl]

/-- Infimum quantification over `k` unit-ball variables producing a `CStarSentence`. -/
def sInfMany₀ : ∀ (k : ℕ), CStarFormula k → CStarSentence
  | 0, φ => φ | k + 1, φ => sInfMany₀ k (CStarFormula.sInf φ)

/-- Infimum quantification over the first `k` unit-ball variables leaving `1` free variable. -/
def sInfMany₁ : ∀ (k : ℕ), CStarFormula (k + 1) → CStarFormula 1
  | 0, φ => φ | k + 1, φ => sInfMany₁ k (CStarFormula.sInf φ)

/-- Supremum quantification over all `n` unit-ball variables producing a `CStarSentence`. -/
def sSupMany₀ : ∀ {n : ℕ}, CStarFormula n → CStarSentence
  | 0, φ => φ | _ + 1, φ => sSupMany₀ (CStarFormula.sSup φ)

lemma sSupMany₀_eval_le {A : Type*} [CStarAlgebra A] :
    ∀ {n : ℕ} (φ : CStarFormula n) {C : ℝ},
      (∀ ρ : Fin n → A, (∀ i, ‖ρ i‖ ≤ 1) → φ.eval A ρ ≤ C) → (sSupMany₀ φ).eval A ≤ C
  | 0, φ, _, h => by rw [sSupMany₀, CStarSentence.eval_def]; exact h Fin.elim0 fun i ↦ i.elim0
  | _ + 1, φ, _, h => sSupMany₀_eval_le (CStarFormula.sSup φ) fun ρ hρ ↦
      csSup_le (CStarFormula.image_unitBall_nonempty A _) fun _ ⟨a, ha, hr⟩ ↦
        hr ▸ h (Fin.cons a ρ) (Fin.cases ha hρ)

lemma le_sSupMany₀_eval {A : Type*} [CStarAlgebra A] :
    ∀ {n : ℕ} (φ : CStarFormula n) (ρ : Fin n → A) (_ : ∀ i, ‖ρ i‖ ≤ 1),
      φ.eval A ρ ≤ (sSupMany₀ φ).eval A
  | 0, φ, ρ, _ => by
    rw [sSupMany₀, CStarSentence.eval_def, show ρ = Fin.elim0 by ext i; exact i.elim0]
  | n + 1, φ, ρ, hρ =>
    (le_csSup (φ.bddAbove_image_unitBall A fun i ↦ hρ i.succ)
      ⟨ρ 0, hρ 0, by dsimp only; rw [show Fin.cons (ρ 0) (fun i : Fin n ↦ ρ i.succ) = ρ from
        Fin.cons_self_tail ρ]⟩).trans
      (le_sSupMany₀_eval (CStarFormula.sSup φ) (fun i ↦ ρ i.succ) fun i ↦ hρ i.succ)

lemma sInfMany₀_eval_le {A : Type*} [CStarAlgebra A] :
    ∀ {k : ℕ} (φ : CStarFormula k) {u : Fin k → A} (_ : ∀ r, ‖u r‖ ≤ 1) {C : ℝ},
      φ.eval A u ≤ C → (sInfMany₀ k φ).eval A ≤ C
  | 0, φ, u, _, _, hC => by
    rw [sInfMany₀, CStarSentence.eval_def]; rwa [← (show u = Fin.elim0 by ext i; exact i.elim0)]
  | k + 1, φ, u, hu, _, hC => sInfMany₀_eval_le (CStarFormula.sInf φ) (fun r ↦ hu r.succ) <| by
    rw [CStarFormula.eval_sInf]
    refine (csInf_le (φ.bddBelow_image_unitBall A fun r ↦ hu r.succ) ⟨u 0, hu 0, rfl⟩).trans ?_
    dsimp only; rwa [show Fin.cons (u 0) (fun r : Fin k ↦ u r.succ) = u from Fin.cons_self_tail u]

lemma exists_of_sInfMany₀_eval_lt {A : Type*} [CStarAlgebra A] :
    ∀ {k : ℕ} (φ : CStarFormula k) {C : ℝ},
      (sInfMany₀ k φ).eval A < C → ∃ u : Fin k → A, (∀ r, ‖u r‖ ≤ 1) ∧ φ.eval A u < C
  | 0, φ, _, hC => ⟨Fin.elim0, fun r ↦ r.elim0, by rwa [← CStarSentence.eval_def]⟩
  | k + 1, φ, _, hC => by
    obtain ⟨u', hu', hlt⟩ := exists_of_sInfMany₀_eval_lt (CStarFormula.sInf φ) hC
    obtain ⟨_, ⟨a, ha, rfl⟩, hlt'⟩ :=
      exists_lt_of_csInf_lt (CStarFormula.image_unitBall_nonempty A _) hlt
    exact ⟨Fin.cons a u', Fin.cases ha hu', hlt'⟩

lemma sInfMany₁_eval_le {A : Type*} [CStarAlgebra A] :
    ∀ {k : ℕ} (φ : CStarFormula (k + 1)) {X : A} (_ : ‖X‖ ≤ 1)
      {u : Fin k → A} (_ : ∀ r, ‖u r‖ ≤ 1) {C : ℝ},
      φ.eval A (Fin.snoc u X) ≤ C → (sInfMany₁ k φ).eval A ![X] ≤ C
  | 0, φ, X, _, u, _, _, hC => by
    rwa [sInfMany₁, ← (show Fin.snoc u X = ![X] by ext i; fin_cases i; rfl)]
  | k + 1, φ, X, hX, u, hu, _, hC => by
    refine sInfMany₁_eval_le (CStarFormula.sInf φ) hX (fun r ↦ hu r.succ) ?_
    rw [CStarFormula.eval_sInf]
    have hsn : ∀ i : Fin (k + 1),
        ‖(@Fin.snoc _ (fun _ ↦ A) (fun r : Fin k ↦ u r.succ) X) i‖ ≤ 1 := fun i ↦
      Fin.lastCases (by simpa only [Fin.snoc_last] using hX)
        (fun j ↦ by simpa only [Fin.snoc_castSucc] using hu j.succ) i
    refine (csInf_le (φ.bddBelow_image_unitBall A hsn) ⟨u 0, hu 0, rfl⟩).trans ?_
    dsimp only; rwa [fin_cons_snoc,
      show Fin.cons (u 0) (fun r : Fin k ↦ u r.succ) = u from Fin.cons_self_tail u]

lemma le_sInfMany₁_eval {A : Type*} [CStarAlgebra A] :
    ∀ {k : ℕ} (φ : CStarFormula (k + 1)) {X : A} {C : ℝ},
      (∀ u : Fin k → A, (∀ r, ‖u r‖ ≤ 1) → C ≤ φ.eval A (Fin.snoc u X)) →
      C ≤ (sInfMany₁ k φ).eval A ![X]
  | 0, φ, X, _, hC => by
    rw [sInfMany₁, ← (show Fin.snoc (Fin.elim0 : Fin 0 → A) X = ![X] by ext i; fin_cases i; rfl)]
    exact hC Fin.elim0 fun r ↦ r.elim0
  | k + 1, φ, X, _, hC => le_sInfMany₁_eval (CStarFormula.sInf φ) fun u' hu' ↦ by
    rw [CStarFormula.eval_sInf]
    refine le_csInf (CStarFormula.image_unitBall_nonempty A _) fun _ ⟨a, ha, hr⟩ ↦ ?_
    rw [← hr]; dsimp only; rw [fin_cons_snoc]; exact hC (Fin.cons a u') (Fin.cases ha hu')

end FreeGroupLogic

open FreeGroupLogic

/-- Finite sum of `CStarTerm n` expressions indexed by `Fin k`. -/
def CStarTerm.sumFin {n : ℕ} : ∀ {k : ℕ}, (Fin k → CStarTerm n) → CStarTerm n
  | 0, _ => .zero | k + 1, f => .add (f 0) (CStarTerm.sumFin fun j : Fin k ↦ f j.succ)

lemma CStarTerm.eval_sumFin {A : Type*} [CStarAlgebra A] {n : ℕ} :
    ∀ {k : ℕ} (f : Fin k → CStarTerm n) (ρ : Fin n → A),
      (CStarTerm.sumFin f).eval A ρ = ∑ j : Fin k, (f j).eval A ρ
  | 0, _, _ => by simp [CStarTerm.sumFin]
  | _ + 1, f, ρ => by
    rw [CStarTerm.sumFin, CStarTerm.eval_add, Fin.sum_univ_succ, CStarTerm.eval_sumFin]

/-- Lift a single-variable `CStarTerm 1` to the last coordinate `Fin.last m` of
`CStarTerm (m + 1)`. -/
def CStarTerm.liftLast {m : ℕ} : CStarTerm 1 → CStarTerm (m + 1)
  | .var _ => .var (Fin.last m) | .zero => .zero | .one => .one
  | .add t₁ t₂ => .add t₁.liftLast t₂.liftLast | .neg t => .neg t.liftLast
  | .mul t₁ t₂ => .mul t₁.liftLast t₂.liftLast | .star t => .star t.liftLast
  | .smul c t => .smul c t.liftLast

lemma CStarTerm.eval_liftLast {A : Type*} [CStarAlgebra A] {m : ℕ}
    (u : Fin m → A) (X : A) (t : CStarTerm 1) :
    t.liftLast.eval A (Fin.snoc u X) = t.eval A ![X] := by
  induction t with
  | var k => fin_cases k; simp [CStarTerm.liftLast]
  | zero | one => rfl
  | add _ _ ih₁ ih₂ | mul _ _ ih₁ ih₂ => simp [CStarTerm.liftLast, ih₁, ih₂]
  | neg _ ih | star _ ih | smul _ _ ih => simp [CStarTerm.liftLast, ih]

/-- Body formula inside `powersDistFormula m t` before taking the infimum over `u : Fin m → A`. -/
noncomputable def powersDistBody (m : ℕ) (t : CStarTerm 1) : CStarFormula (m + 1) :=
  let u (j : Fin m) : CStarTerm (m + 1) := .var j.castSucc
  let avg : CStarTerm (m + 1) := .smul ((m : ℂ)⁻¹)
    (CStarTerm.sumFin fun j : Fin m ↦ .mul (.mul (u j) t.liftLast) (.star (u j)))
  CStarFormula.connective (fun v : Fin (m + 1) → ℝ ↦ v 0 + 3 * ∑ j : Fin m, v j.succ)
    (by fun_prop) (Fin.cases (.norm avg)
      (fun j ↦ .norm (.add (.mul (.star (u j)) (u j)) (.neg .one))))

/-- Continuous `1`-variable formula computing the `m`-unitary Powers averaging distance
$\inf_{\|u_j\|\le 1}(\|\frac{1}{m}\sum_j u_j t(x) u_j^*\| + 3\sum_j \|u_j^* u_j - 1\|)$. -/
@[irreducible]
noncomputable def powersDistFormula (m : ℕ) (t : CStarTerm 1) : CStarFormula 1 :=
  sInfMany₁ m (powersDistBody m t)

lemma powersDistBody_eval {A : Type*} [CStarAlgebra A] (m : ℕ) (t : CStarTerm 1)
    (u : Fin m → A) (X : A) :
    (powersDistBody m t).eval A (Fin.snoc u X) =
      ‖(m : ℂ)⁻¹ • ∑ j : Fin m, u j * t.eval A ![X] * star (u j)‖ +
        3 * ∑ j : Fin m, ‖star (u j) * u j - 1‖ := by
  rw [powersDistBody, CStarFormula.eval_connective]
  simp [Fin.cases_zero, Fin.cases_succ, CStarTerm.eval_sumFin, CStarTerm.eval_liftLast,
    sub_eq_add_neg]

lemma star_mul_self_le_norm_sq {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (a : A) : star a * a ≤ (‖a‖ ^ 2 : ℝ) • (1 : A) := by
  have h := (IsSelfAdjoint.star_mul_self a).le_algebraMap_norm_self
  rwa [Algebra.algebraMap_eq_smul_one, CStarRing.norm_star_mul_self, ← sq] at h

/-- Squared GNS norm identity `‖φ.toGNS a‖ ^ 2 = (φ (star a * a)).re`. -/
lemma norm_toGNS_sq_eq_re {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (φ : A →ₚ[ℂ] ℂ) (a : A) :
    ‖φ.toGNS a‖ ^ 2 = (φ (star a * a)).re := by
  have h : ((‖φ.toGNS a‖ ^ 2 : ℝ) : ℂ) = φ (star a * a) := by
    rw [PositiveLinearMap.toGNS_apply, UniformSpace.Completion.norm_coe, Complex.ofReal_pow,
      PositiveLinearMap.preGNS_norm_sq]; rfl
  have hre := congrArg Complex.re h; rwa [Complex.ofReal_re] at hre

namespace FreeGroupLogic

/-- Every tracial state `φ` on a unital $C^*$-algebra is contractive (`‖φ a‖ ≤ ‖a‖`). -/
lemma norm_apply_le_of_isTracialState {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {φ : A →ₚ[ℂ] ℂ} (hφ : φ.IsTracialState) (a : A) : ‖φ a‖ ≤ ‖a‖ := by
  have hcs : ‖φ a‖ ≤ ‖φ.toGNS a‖ := by
    rw [show φ a = inner ℂ φ.gnsVector (φ.toGNS a) by
      rw [PositiveLinearMap.toGNS_apply, φ.inner_gnsVector_coe]]
    exact (norm_inner_le_norm _ _).trans_eq (by rw [φ.norm_gnsVector hφ.map_one, one_mul])
  have hre := (Complex.le_def.mp (OrderHomClass.mono φ (star_mul_self_le_norm_sq a))).1
  rw [← Complex.coe_smul, map_smul, hφ.map_one, smul_eq_mul, mul_one, Complex.ofReal_re,
    ← norm_toGNS_sq_eq_re φ a] at hre
  exact le_of_sq_le_sq ((pow_le_pow_left₀ (norm_nonneg _) hcs 2).trans hre) (norm_nonneg a)

end FreeGroupLogic

/-- Any tracial state `φ` satisfies `‖φ (t.eval A ![X])‖ ≤ (powersDistFormula m t).eval A ![X]`
whenever `‖t.eval A ![X]‖ ≤ 3`. -/
lemma norm_trace_le_powersDist {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {φ : A →ₚ[ℂ] ℂ} (hφ : φ.IsTracialState)
    {m : ℕ} (hm : 1 ≤ m) (t : CStarTerm 1) (X : A) (ht : ‖t.eval A ![X]‖ ≤ 3) :
    ‖φ (t.eval A ![X])‖ ≤ (powersDistFormula m t).eval A ![X] := by
  rw [powersDistFormula]; refine le_sInfMany₁_eval _ fun u _ ↦ ?_
  rw [powersDistBody_eval]
  let Y : A := t.eval A ![X]
  let S : A := (m : ℂ)⁻¹ • ∑ j : Fin m, u j * Y * star (u j)
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdiff : φ S - φ Y = (m : ℂ)⁻¹ * ∑ j : Fin m, φ ((star (u j) * u j - 1) * Y) := by
    rw [show φ S = (m : ℂ)⁻¹ * ∑ j : Fin m, φ (u j * Y * star (u j)) by
      simp [S, map_smul, map_sum, smul_eq_mul], Finset.sum_congr rfl fun j _ ↦ by
      rw [hφ.map_mul_comm (u j * Y) (star (u j)), ← mul_assoc],
      show φ Y = (m : ℂ)⁻¹ * ∑ _j : Fin m, φ Y by simp [Finset.sum_const, hm0],
      ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [← map_sub, sub_mul, one_mul]
  have hnorm_diff : ‖φ S - φ Y‖ ≤ 3 * ∑ j : Fin m, ‖star (u j) * u j - 1‖ := by
    rw [hdiff, norm_mul, norm_inv, Complex.norm_natCast]
    refine (mul_le_mul (inv_le_one_of_one_le₀ (by exact_mod_cast hm))
      ((norm_sum_le _ _).trans ?_) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ (norm_apply_le_of_isTracialState hφ
      _).trans ((norm_mul_le _ _).trans ?_)
    have := mul_le_mul_of_nonneg_left ht (norm_nonneg (star (u j) * u j - 1)); linarith
  have htri : ‖φ Y‖ ≤ ‖φ S‖ + ‖φ S - φ Y‖ := by
    have h := norm_sub_le (φ S) (φ S - φ Y); rwa [sub_sub_self] at h
  linarith [norm_apply_le_of_isTracialState hφ S]

/-- On `ReducedGroupCStarAlgebra (FreeGroup S)` (`2 ≤ ENat.card S`), `powersDistFormula m t`
approximates `‖canonicalReducedGroupTrace (FreeGroup S) (t.eval _ ![X])‖` within `30 / √m`. -/
lemma powersDist_eval_freeGroup_abs {S : Type u} (hS : 2 ≤ ENat.card S)
    {m : ℕ} (hm : 1 ≤ m) (t : CStarTerm 1) (X : ReducedGroupCStarAlgebra (FreeGroup S))
    (hX : ‖X‖ ≤ 1) (ht : ‖t.eval (ReducedGroupCStarAlgebra (FreeGroup S)) ![X]‖ ≤ 3) :
    |(powersDistFormula m t).eval (ReducedGroupCStarAlgebra (FreeGroup S)) ![X] -
      ‖canonicalReducedGroupTrace (FreeGroup S)
        (t.eval (ReducedGroupCStarAlgebra (FreeGroup S)) ![X])‖| ≤ 30 / Real.sqrt m := by
  let A := ReducedGroupCStarAlgebra (FreeGroup S)
  let τ := canonicalReducedGroupTrace (FreeGroup S)
  let Y : A := t.eval A ![X]; let Z : A := Y - τ Y • (1 : A)
  have hlo := norm_trace_le_powersDist (isTracialState_canonicalReducedGroupTrace _) hm t X ht
  have hZ_tr : τ Z = 0 := by
    change canonicalReducedGroupTrace (FreeGroup S) (Y - τ Y • 1) = 0
    rw [map_sub, map_smul, canonicalReducedGroupTrace_one, smul_eq_mul, mul_one, sub_self]
  have hτ_le : ‖τ Y‖ ≤ 3 :=
    (norm_apply_le_of_isTracialState (isTracialState_canonicalReducedGroupTrace _) Y).trans ht
  have hZ_norm : ‖Z‖ ≤ 6 := (norm_sub_le _ _).trans (by
    have := mul_le_mul_of_nonneg_left (norm_one_le_one (A := A)) (norm_nonneg (τ Y))
    rw [norm_smul]; linarith)
  obtain ⟨u, hu⟩ := powers_averaging_uniform_reducedGroupCStarAlgebra_freeGroup hS hm Z hZ_tr
  have hhi : (powersDistFormula m t).eval A ![X] ≤ ‖τ Y‖ + 30 / Real.sqrt m := by
    rw [powersDistFormula]
    refine sInfMany₁_eval_le (A := A) _ hX (fun j ↦ norm_unitary_le_one (u j)) ?_
    rw [powersDistBody_eval]
    have hsum0 : ∑ j : Fin m, ‖star (u j : A) * (u j : A) - 1‖ = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        rw [show star (u j : A) * (u j : A) - 1 = 0 by rw [(u j).2.1, sub_self], norm_zero]
    rw [hsum0, mul_zero, add_zero]
    have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsum_eq : (m : ℂ)⁻¹ • ∑ j : Fin m,
        (u j : A) * t.eval (ReducedGroupCStarAlgebra (FreeGroup S)) ![X] * star (u j : A) =
        τ Y • (1 : A) + (m : ℂ)⁻¹ • ∑ j : Fin m, (u j : A) * Z * star (u j : A) := by
      have hterm : ∀ j : Fin m,
          (u j : A) * t.eval (ReducedGroupCStarAlgebra (FreeGroup S)) ![X] * star (u j : A) =
          τ Y • (1 : A) + (u j : A) * Z * star (u j : A) := fun j ↦ by
        rw [show t.eval (ReducedGroupCStarAlgebra (FreeGroup S)) ![X] = τ Y • (1 : A) + Z by
          change Y = _; simp [Z], mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one,
          (u j).2.2]
      rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_add_distrib, smul_add,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ,
        smul_smul, inv_mul_cancel₀ hm0, one_smul]
    rw [hsum_eq]; refine (norm_add_le _ _).trans ?_
    have h1 := mul_le_mul_of_nonneg_left (norm_one_le_one (A := A)) (norm_nonneg (τ Y))
    rw [norm_smul]
    have hbnd := (mul_le_mul_of_nonneg_left hZ_norm
      (show 0 ≤ 5 / Real.sqrt m by positivity)).trans_eq
      (by ring : (5 / Real.sqrt m) * 6 = 30 / Real.sqrt m)
    linarith
  rw [abs_le]; constructor <;> linarith

/-- Polarized combination `(‖τ(x + c)‖² - ‖τ(x - c)‖²) / 4` of `powersDistFormula`. -/
noncomputable def powersPolarFormula (m : ℕ) (c : ℂ) : CStarFormula 1 :=
  CStarFormula.connective (fun v : Fin 2 → ℝ ↦ (v 0 ^ 2 - v 1 ^ 2) / 4) (by fun_prop)
    (fun | 0 => powersDistFormula m (.add (.var 0) (.smul c .one))
         | 1 => powersDistFormula m (.add (.var 0) (.neg (.smul c .one))))

private lemma powersPolar_eval_freeGroup_abs {S : Type u} (hS : 2 ≤ ENat.card S)
    {m : ℕ} (hm : 1 ≤ m) {c : ℂ} (hc : ‖c‖ = 1) (X : ReducedGroupCStarAlgebra (FreeGroup S))
    (hX : ‖X‖ ≤ 1) :
    |(powersPolarFormula m c).eval (ReducedGroupCStarAlgebra (FreeGroup S)) ![X] -
      (‖canonicalReducedGroupTrace (FreeGroup S) X + c‖ ^ 2 -
       ‖canonicalReducedGroupTrace (FreeGroup S) X - c‖ ^ 2) / 4| ≤ 510 / Real.sqrt m := by
  let A := ReducedGroupCStarAlgebra (FreeGroup S)
  let τ := canonicalReducedGroupTrace (FreeGroup S)
  have hτ : ‖τ X‖ ≤ 1 :=
    (norm_apply_le_of_isTracialState (isTracialState_canonicalReducedGroupTrace _) X).trans hX
  have h1 : ‖(CStarTerm.add (.var 0) (.smul c .one)).eval A ![X]‖ ≤ 3 := by
    simpa only [CStarTerm.eval_add, CStarTerm.eval_var, Matrix.cons_val_zero,
      CStarTerm.eval_smul, CStarTerm.eval_one] using (norm_add_le X (c • (1 : A))).trans
        (by rw [norm_smul, hc, one_mul]; linarith [norm_one_le_one (A := A)])
  have h2 : ‖(CStarTerm.add (.var 0) (.neg (.smul c .one))).eval A ![X]‖ ≤ 3 := by
    simpa only [CStarTerm.eval_add, CStarTerm.eval_var, Matrix.cons_val_zero, CStarTerm.eval_neg,
      CStarTerm.eval_smul, CStarTerm.eval_one] using
      (norm_add_le X (-(c • (1 : A)))).trans
        (by rw [norm_neg, norm_smul, hc, one_mul]; linarith [norm_one_le_one (A := A)])
  have ha := powersDist_eval_freeGroup_abs hS hm (.add (.var 0) (.smul c .one)) X hX h1
  have hb := powersDist_eval_freeGroup_abs hS hm (.add (.var 0) (.neg (.smul c .one))) X hX h2
  simp only [CStarTerm.eval_add, CStarTerm.eval_var, Matrix.cons_val_zero, CStarTerm.eval_neg,
    CStarTerm.eval_smul, CStarTerm.eval_one, ← sub_eq_add_neg, map_add, map_sub, map_smul,
    canonicalReducedGroupTrace_one, smul_eq_mul, mul_one] at ha hb
  let ε := 30 / Real.sqrt m
  have hε : ε ≤ 30 := div_le_self (by norm_num)
    (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hm))
  rw [powersPolarFormula, CStarFormula.eval_connective]; dsimp only
  set a := (powersDistFormula m (.add (.var 0) (.smul c .one))).eval A ![X]
  set b := (powersDistFormula m (.add (.var 0) (.neg (.smul c .one)))).eval A ![X]
  set d₁ := ‖τ X + c‖; set d₂ := ‖τ X - c‖
  have ha0 : 0 ≤ a := (norm_nonneg _).trans
    (norm_trace_le_powersDist (isTracialState_canonicalReducedGroupTrace _) hm _ X h1)
  have hb0 : 0 ≤ b := (norm_nonneg _).trans
    (norm_trace_le_powersDist (isTracialState_canonicalReducedGroupTrace _) hm _ X h2)
  have hd₁ : d₁ ≤ 2 := (norm_add_le (τ X) c).trans (by rw [hc]; linarith)
  have hd₂ : d₂ ≤ 2 := (norm_sub_le (τ X) c).trans (by rw [hc]; linarith)
  have hsq₁ : |a ^ 2 - d₁ ^ 2| ≤ 34 * ε := by
    rw [show a ^ 2 - d₁ ^ 2 = (a + d₁) * (a - d₁) by ring, abs_mul,
      abs_of_nonneg (by positivity)]
    exact mul_le_mul (by linarith [(abs_le.mp ha).2]) ha (abs_nonneg _) (by norm_num)
  have hsq₂ : |b ^ 2 - d₂ ^ 2| ≤ 34 * ε := by
    rw [show b ^ 2 - d₂ ^ 2 = (b + d₂) * (b - d₂) by ring, abs_mul,
      abs_of_nonneg (by positivity)]
    exact mul_le_mul (by linarith [(abs_le.mp hb).2]) hb (abs_nonneg _) (by norm_num)
  have htri : |(a ^ 2 - b ^ 2) / 4 - (d₁ ^ 2 - d₂ ^ 2) / 4| ≤
      (|a ^ 2 - d₁ ^ 2| + |b ^ 2 - d₂ ^ 2|) / 4 := by
    rw [show (a ^ 2 - b ^ 2) / 4 - (d₁ ^ 2 - d₂ ^ 2) / 4 =
      ((a ^ 2 - d₁ ^ 2) - (b ^ 2 - d₂ ^ 2)) / 4 by ring,
      abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    exact div_le_div_of_nonneg_right (abs_sub _ _) (by norm_num)
  have h510 : 17 * ε = 510 / Real.sqrt m := by dsimp [ε]; ring
  linarith

/-- Continuous `1`-variable formula approximating `(τ X).re` via polarized Powers averaging. -/
@[irreducible]
noncomputable def powersReFormula (m : ℕ) : CStarFormula 1 := powersPolarFormula m 1

/-- Continuous `1`-variable formula approximating `(τ X).im` via polarized Powers averaging. -/
@[irreducible]
noncomputable def powersImFormula (m : ℕ) : CStarFormula 1 :=
  powersPolarFormula m Complex.I

/-- On `ReducedGroupCStarAlgebra (FreeGroup S)` (`2 ≤ ENat.card S`), `powersReFormula m` and
`powersImFormula m` approximate `(canonicalReducedGroupTrace (FreeGroup S) X).re` and `.im` within
`510 / √m` on the unit ball. -/
lemma powersReIm_eval_freeGroup_abs {S : Type u} (hS : 2 ≤ ENat.card S)
    {m : ℕ} (hm : 1 ≤ m) (X : ReducedGroupCStarAlgebra (FreeGroup S)) (hX : ‖X‖ ≤ 1) :
    |(powersReFormula m).eval (ReducedGroupCStarAlgebra (FreeGroup S)) ![X] -
        (canonicalReducedGroupTrace (FreeGroup S) X).re| ≤ 510 / Real.sqrt m ∧
      |(powersImFormula m).eval (ReducedGroupCStarAlgebra (FreeGroup S)) ![X] -
        (canonicalReducedGroupTrace (FreeGroup S) X).im| ≤ 510 / Real.sqrt m := by
  let τ := canonicalReducedGroupTrace (FreeGroup S)
  refine ⟨?_, ?_⟩
  · have h := powersPolar_eval_freeGroup_abs hS hm (by norm_num : ‖(1 : ℂ)‖ = 1) X hX
    rw [powersReFormula]
    rwa [show (‖τ X + 1‖ ^ 2 - ‖τ X - 1‖ ^ 2) / 4 = (τ X).re by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      simp [Complex.normSq_apply]; ring] at h
  · have h := powersPolar_eval_freeGroup_abs hS hm Complex.norm_I X hX
    rw [powersImFormula]
    rwa [show (‖τ X + Complex.I‖ ^ 2 - ‖τ X - Complex.I‖ ^ 2) / 4 = (τ X).im by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      simp [Complex.normSq_apply]; ring] at h

namespace FreeGroupLogic

/-- Shift all variable indices of a `CStarTerm m` up by one slot. -/
def CStarTerm.liftOne {m : ℕ} : CStarTerm m → CStarTerm (m + 1)
  | .var k => .var k.succ | .zero => .zero | .one => .one
  | .add t₁ t₂ => .add (CStarTerm.liftOne t₁) (CStarTerm.liftOne t₂)
  | .neg t => .neg (CStarTerm.liftOne t)
  | .mul t₁ t₂ => .mul (CStarTerm.liftOne t₁) (CStarTerm.liftOne t₂)
  | .star t => .star (CStarTerm.liftOne t) | .smul c t => .smul c (CStarTerm.liftOne t)

/-- Simultaneous substitution of `Fin n → CStarTerm m` into a `CStarTerm n`. -/
def CStarTerm.subst {n m : ℕ} (σ : Fin n → CStarTerm m) : CStarTerm n → CStarTerm m
  | .var k => σ k | .zero => .zero | .one => .one
  | .add t₁ t₂ => .add (CStarTerm.subst σ t₁) (CStarTerm.subst σ t₂)
  | .neg t => .neg (CStarTerm.subst σ t)
  | .mul t₁ t₂ => .mul (CStarTerm.subst σ t₁) (CStarTerm.subst σ t₂)
  | .star t => .star (CStarTerm.subst σ t) | .smul c t => .smul c (CStarTerm.subst σ t)

/-- Simultaneous substitution of `Fin n → CStarTerm m` into a `CStarFormula n`. -/
def CStarFormula.subst :
    ∀ {n m : ℕ}, (Fin n → CStarTerm m) → CStarFormula n → CStarFormula m
  | _, _, σ, .norm t => .norm (CStarTerm.subst σ t)
  | _, _, σ, .connective f hf φ => .connective f hf (fun i ↦ CStarFormula.subst σ (φ i))
  | _, _, σ, .sSup φ =>
    .sSup (CStarFormula.subst (Fin.cons (.var 0) fun k ↦ CStarTerm.liftOne (σ k)) φ)
  | _, _, σ, .sInf φ =>
    .sInf (CStarFormula.subst (Fin.cons (.var 0) fun k ↦ CStarTerm.liftOne (σ k)) φ)

lemma CStarFormula.eval_subst (A : Type*) [CStarAlgebra A] :
    ∀ {n m : ℕ} (σ : Fin n → CStarTerm m) (ρ : Fin m → A) (φ : CStarFormula n),
      (CStarFormula.subst σ φ).eval A ρ = φ.eval A (fun k ↦ (σ k).eval A ρ) := by
  have hlo : ∀ {m : ℕ} (a : A) (ρ : Fin m → A) (t : CStarTerm m),
      (CStarTerm.liftOne t).eval A (Fin.cons a ρ) = t.eval A ρ := fun a ρ t ↦ by
    induction t <;> simp_all [CStarTerm.liftOne]
  have hts : ∀ {n m : ℕ} (σ : Fin n → CStarTerm m) (ρ : Fin m → A) (t : CStarTerm n),
      (CStarTerm.subst σ t).eval A ρ = t.eval A (fun k ↦ (σ k).eval A ρ) := fun σ ρ t ↦ by
    induction t <;> simp_all [CStarTerm.subst]
  intro n m σ ρ φ; induction φ generalizing m with
  | norm t => simp [CStarFormula.subst, hts]
  | connective _ _ φ ih => simp [CStarFormula.subst, ih]
  | sSup φ ih =>
    rw [CStarFormula.subst, CStarFormula.eval_sSup, CStarFormula.eval_sSup]; congr 1; ext r
    simp only [Set.mem_image]; constructor <;> rintro ⟨a, ha, rfl⟩ <;> refine ⟨a, ha, ?_⟩ <;>
      · rw [ih]; congr 1; ext k; exact Fin.cases rfl (fun j ↦ by simp [hlo]) k
  | sInf φ ih =>
    rw [CStarFormula.subst, CStarFormula.eval_sInf, CStarFormula.eval_sInf]; congr 1; ext r
    simp only [Set.mem_image]; constructor <;> rintro ⟨a, ha, rfl⟩ <;> refine ⟨a, ha, ?_⟩ <;>
      · rw [ih]; congr 1; ext k; exact Fin.cases rfl (fun j ↦ by simp [hlo]) k

end FreeGroupLogic

/-- Substitution of an `n`-variable $*$-term `s` into `powersReFormula m`. -/
@[irreducible]
noncomputable def powersReOf (m : ℕ) {n : ℕ} (s : CStarTerm n) : CStarFormula n :=
  FreeGroupLogic.CStarFormula.subst ![s] (powersReFormula m)

/-- Substitution of an `n`-variable $*$-term `s` into `powersImFormula m`. -/
@[irreducible]
noncomputable def powersImOf (m : ℕ) {n : ℕ} (s : CStarTerm n) : CStarFormula n :=
  FreeGroupLogic.CStarFormula.subst ![s] (powersImFormula m)

/-- Evaluation identity for `powersReOf` and `powersImOf`. -/
lemma powersReImOf_eval_eq (A : Type*) [CStarAlgebra A] (m : ℕ) {n : ℕ}
    (s : CStarTerm n) (ρ : Fin n → A) :
    (powersReOf m s).eval A ρ = (powersReFormula m).eval A ![s.eval A ρ] ∧
      (powersImOf m s).eval A ρ = (powersImFormula m).eval A ![s.eval A ρ] := by
  have heq : (fun k : Fin 1 ↦ (![s] k).eval A ρ) = ![s.eval A ρ] := by ext k; fin_cases k; rfl
  exact ⟨by rw [powersReOf, FreeGroupLogic.CStarFormula.eval_subst, heq],
         by rw [powersImOf, FreeGroupLogic.CStarFormula.eval_subst, heq]⟩

end ContinuousLogicPowersFormulas

end CStarAlgebra
