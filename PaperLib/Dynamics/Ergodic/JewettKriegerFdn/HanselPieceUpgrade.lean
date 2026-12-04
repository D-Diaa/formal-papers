module

public import PaperLib.Dynamics.Ergodic.JewettKriegerFdn.HanselCutReplacement

import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hansel Good-Piece Tower Upgrade (`upgrade_good_piece`)

This module implements the core inductive upgrade on a positive-measure quantized/anchor-synced
two-sided invariant piece `D ⊆ S.cell c` of a level-`n` `HTowerStage`, building a single
level-`(n + 1)` `HTowerCell` cell whose coding agrees with the candidate coding `π₀` outside
a set of measure `< δ_piece`, while preserving uniform subword frequencies, concatenation-stable
positive frequency lower bounds, and stage-`n` column concatenation structure.

## Mathematical Strategy
1. Construct boundary-synced Frobenius blocks `W_long` and `W_long ++ loop_r` (`r ∈ P₀`) from
   actual `U₀`-return excursions inside `D`, using `abs_subwordFreq_rep_append_sub_le` and
   `exists_frobenius_word_of_gcd_good_blocks`.
2. Choose truncation threshold `N_cut` (via dominated convergence on `∫⁻_{U₀} R_U ∂μ ≤ 1`),
   convergence time `M ≥ H_cut` (via continuity from above on `D \ G_M`), and height bound
   `H_good ≥ 2 * H_cut` (via continuity from above on `U₀ ∩ {H_good < retSum (M + 1)}`).
3. Lift via `exists_alpern_lifted_cell_of_induced` on `(D, U₀, R_U, M, Bad, N_cut)` to obtain
   `(E_new, B_new, ret_new)` with `∫⁻_{B_new ∩ Bad} ret_new ∂μ < δ_piece`.
4. Chop every bad column (`b ∈ B_new ∩ Bad`) into sub-columns of lengths in `[H_cut, 2 * H_cut)`
   divisible by `d = P₀.gcd id`, paint good columns with `π₀` unchanged and chopped bad sub-columns
   with Frobenius words via `exists_base_tower_painting`, and verify `concat_pos_targetFreq` via
   `subword_allowed_of_isConcatOf_boundarySynced` and `isConcatOf_trans`.

## References
* G. Hansel, *Strict uniformity in ergodic theory*, Mathematische Zeitschrift 135 (1974),
  221–248. DOI: `10.1007/BF01215027`.
-/

public section

namespace PaperLib.Dynamics.Ergodic.JewettKriegerFdn.HanselPieceUpgrade

open Filter Function MeasureTheory Set Finset
open scoped Topology ENNReal
open PaperLib.Dynamics.Ergodic.JewettKriegerFdn.RokhlinTowerUniformPartitions
  (itineraryWord subwordFreq)
open PaperLib.Dynamics.Ergodic.JewettKriegerFdn.BlockConcatenation
  (IsConcatOf)
open PaperLib.Dynamics.Ergodic.JewettKriegerFdn.HanselTowerCore
open PaperLib.Dynamics.Ergodic.JewettKriegerFdn.HanselTowerLift
open PaperLib.Dynamics.Ergodic.JewettKriegerFdn.HanselCutReplacement

/-! ### 1. Elementary Helpers -/

section Helpers

variable {X : Type*} [MeasurableSpace X]

private lemma measurable_iterate_eqv (e : X ≃ᵐ X) : ∀ k : ℕ, Measurable (e^[k])
  | 0 => measurable_id
  | k + 1 => by rw [Function.iterate_succ]; exact (measurable_iterate_eqv e k).comp e.measurable

omit [MeasurableSpace X] in
private lemma mapsTo_iterate {f : X → X} {s : Set X} (hf : MapsTo f s s) :
    ∀ k : ℕ, MapsTo (f^[k]) s s
  | 0 => mapsTo_id s
  | k + 1 => by rw [Function.iterate_succ]; exact (mapsTo_iterate hf k).comp hf

private lemma iterate_symm_cancel (e : X ≃ᵐ X) :
    ∀ (k : ℕ) (x : X), (e : X → X)^[k] ((e.symm : X → X)^[k] x) = x
  | 0, _ => rfl
  | k + 1, x => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply, iterate_symm_cancel e k,
      e.apply_symm_apply]

private lemma iterate_retSum_mem {e : X ≃ᵐ X} {B : Set X} {R : X → ℕ}
    (hstep : ∀ b ∈ B, e^[R b] b ∈ B) :
    ∀ (m : ℕ) (b : X), b ∈ B → e^[retSum e R m b] b ∈ B
  | 0, b, hb => by simpa [retSum_zero] using hb
  | m + 1, b, hb => by
    rw [retSum_succ, add_comm, Function.iterate_add_apply]
    exact iterate_retSum_mem hstep m (e^[R b] b) (hstep b hb)

private lemma retSum_ge_mul {e : X ≃ᵐ X} {B : Set X} {R : X → ℕ} {K : ℕ}
    (hstep : ∀ b ∈ B, e^[R b] b ∈ B) (hmin : ∀ b ∈ B, K ≤ R b) :
    ∀ (m : ℕ) (b : X), b ∈ B → m * K ≤ retSum e R m b
  | 0, _, _ => by simp [retSum_zero]
  | m + 1, b, hb => by
    rw [retSum_succ, Nat.succ_mul]
    have h1 := hmin b hb
    have h2 := retSum_ge_mul hstep hmin m (e^[R b] b) (hstep b hb)
    omega

/-- Any `π₀`-itinerary between two visits to `S.base c` projects via `Fin.init` into
`IsConcatOf (S.columnSet c)`. -/
theorem itineraryWord_finInit_isConcatOf_of_base_return
    {e : X ≃ᵐ X} {μ : Measure X} {n : ℕ}
    (S : HTowerStage e μ n) (c : Fin S.numCells)
    (π₀ : X → (Fin (n + 2) → Bool))
    (hπ₀_init : ∀ x, Fin.init (π₀ x) = S.part x)
    {r : ℕ} {u : X} (hu : u ∈ S.base c) (hret : e^[r] u ∈ S.base c) :
    IsConcatOf (S.columnSet c)
      (fun t : Fin r => Fin.init (itineraryWord e π₀ r u t)) := by
  induction r using Nat.strong_induction_on generalizing u with
  | ind r ih =>
    rcases Nat.eq_zero_or_pos r with rfl | hr_pos
    · exact ⟨[], fun _ h => False.elim (List.not_mem_nil h), rfl, fun i => Fin.elim0 i⟩
    · have hspec := S.ret_spec c u hu
      have hrb : S.hMin ≤ S.ret c u := (S.ret_bounds c u hu).1
      have hret_pos : 0 < S.ret c u := lt_of_lt_of_le S.hMin_pos hrb
      have hle : S.ret c u ≤ r := by
        by_contra hlt
        exact hspec.2 r hr_pos (not_le.mp hlt) hret
      let r' : ℕ := r - S.ret c u
      have hr'_lt : r' < r := by omega
      have hu' : e^[S.ret c u] u ∈ S.base c := hspec.1
      have hret' : e^[r'] (e^[S.ret c u] u) ∈ S.base c := by
        rwa [← Function.iterate_add_apply, Nat.sub_add_cancel hle]
      have htail := ih r' hr'_lt hu' hret'
      have hhead : IsConcatOf (S.columnSet c) (itineraryWord e S.part (S.ret c u) u) :=
        IsConcatOf.single ⟨u, hu, rfl⟩
      have happ := hhead.append htail
      rcases happ with ⟨ws, hws_mem, hlen, hEq⟩
      have hr_eq : S.ret c u + r' = r := by omega
      refine ⟨ws, hws_mem, hlen.trans hr_eq, fun t => ?_⟩
      have ht_lt : t.1 < S.ret c u + r' := by omega
      rw [← hEq ⟨t.1, ht_lt⟩]
      change Fin.init (π₀ (e^[t.1] u)) =
        if hlt : t.1 < S.ret c u then S.part (e^[t.1] u)
        else Fin.init (π₀ (e^[t.1 - S.ret c u] (e^[S.ret c u] u)))
      split_ifs with hlt
      · exact hπ₀_init (e^[t.1] u)
      · rw [← Function.iterate_add_apply, Nat.sub_add_cancel (not_lt.mp hlt)]

private lemma startsWith_endsWith_itineraryWord_retSum
    {α : Type*} {e : X ≃ᵐ X} {K : ℕ} {U₀ : Set X} {R_U : X → ℕ}
    {π₀ : X → α} {suff pref : Fin K → α}
    (hstep : ∀ u ∈ U₀, e^[R_U u] u ∈ U₀)
    (hmin : ∀ u ∈ U₀, K ≤ R_U u)
    (hanc : ∀ u ∈ U₀, itineraryWord e π₀ (2 * K) ((e.symm : X → X)^[K] u) = concatPair suff pref)
    {m : ℕ} (hm : 1 ≤ m) {u : X} (hu : u ∈ U₀) :
    StartsWith pref (itineraryWord e π₀ (retSum e R_U m u) u) ∧
    EndsWith suff (itineraryWord e π₀ (retSum e R_U m u) u) := by
  have hK_le : K ≤ retSum e R_U m u := by
    obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
    rw [retSum_succ]
    exact le_trans (hmin u hu) (Nat.le_add_right _ _)
  constructor
  · refine ⟨hK_le, fun i => ?_⟩
    have h := congrFun (hanc u hu) ⟨K + i.1, by omega⟩
    rw [concatPair_ge _ _ _ (Nat.le_add_right K i.1)] at h
    have hsub : (⟨K + i.1 - K, by omega⟩ : Fin K) = i := Fin.ext (Nat.add_sub_cancel_left K i.1)
    rw [hsub] at h
    change π₀ (e^[K + i.1] ((e.symm : X → X)^[K] u)) = pref i at h
    change π₀ (e^[i.1] u) = pref i
    rw [← h, add_comm, Function.iterate_add_apply, iterate_symm_cancel e K u]
  · refine ⟨hK_le, fun i => ?_⟩
    let u' : X := e^[retSum e R_U m u] u
    have hu' : u' ∈ U₀ := iterate_retSum_mem hstep m u hu
    have h := congrFun (hanc u' hu') ⟨i.1, by omega⟩
    rw [concatPair_lt _ _ _ i.2] at h
    change π₀ (e^[i.1] ((e.symm : X → X)^[K] u')) = suff i at h
    change π₀ (e^[retSum e R_U m u - K + i.1] u) = suff i
    rw [← h]
    have hshift : (e.symm : X → X)^[K] u' = e^[retSum e R_U m u - K] u := by
      apply (e.toEquiv.bijective.iterate K).1
      change (e : X → X)^[K] ((e.symm : X → X)^[K] u') =
        (e : X → X)^[K] ((e : X → X)^[retSum e R_U m u - K] u)
      rw [iterate_symm_cancel e K u', ← Function.iterate_add_apply, add_comm,
        Nat.sub_add_cancel hK_le]
    rw [hshift, ← Function.iterate_add_apply, add_comm]

private def appendWord {α : Type*} {L₁ L₂ : ℕ} (w₁ : Fin L₁ → α) (w₂ : Fin L₂ → α) :
    Fin (L₁ + L₂) → α :=
  fun i => if h : i.1 < L₁ then w₁ ⟨i.1, h⟩ else w₂ ⟨i.1 - L₁, by omega⟩

private lemma appendWord_isConcatOf {α : Type*} {𝒲 : Set (Σ d : ℕ, Fin d → α)}
    {L₁ L₂ : ℕ} {w₁ : Fin L₁ → α} {w₂ : Fin L₂ → α}
    (h₁ : IsConcatOf 𝒲 w₁) (h₂ : IsConcatOf 𝒲 w₂) :
    IsConcatOf 𝒲 (appendWord w₁ w₂) := by
  rcases h₁.append h₂ with ⟨ws, hws_mem, hlen, hEq⟩
  refine ⟨ws, hws_mem, hlen, fun i => ?_⟩
  rw [← hEq i]; rfl

private lemma measurable_itineraryWord {α : Type*} [MeasurableSpace α]
    (e : X ≃ᵐ X) {π : X → α} (hπ : Measurable π) (W : ℕ) :
    Measurable (fun x => itineraryWord e π W x) :=
  measurable_pi_iff.mpr fun i => hπ.comp (measurable_iterate_eqv e i.1)

/-- Recursive measurable helper for assigning `H_cut + m` on pairwise disjoint sets `L_rem m`. -/
private noncomputable def retLastAux (H_cut : ℕ) (L_rem : ℕ → Set X) : ℕ → X → ℕ
  | 0, _ => H_cut
  | m + 1, x => by
    classical
    exact if x ∈ L_rem m then H_cut + m else retLastAux H_cut L_rem m x

private lemma measurable_retLastAux (H_cut : ℕ) {L_rem : ℕ → Set X}
    (hL_m : ∀ m, MeasurableSet (L_rem m)) :
    ∀ k : ℕ, Measurable (retLastAux H_cut L_rem k)
  | 0 => measurable_const
  | m + 1 => by
    classical
    exact Measurable.ite (hL_m m) measurable_const (measurable_retLastAux H_cut hL_m m)

omit [MeasurableSpace X] in
private lemma retLastAux_eq_of_mem (H_cut : ℕ) {L_rem : ℕ → Set X}
    (hdisj : ∀ m₁ m₂, m₁ ≠ m₂ → Disjoint (L_rem m₁) (L_rem m₂)) :
    ∀ (k m : ℕ) (x : X), m < k → x ∈ L_rem m → retLastAux H_cut L_rem k x = H_cut + m
  | 0, _, _, hm, _ => absurd hm (Nat.not_lt_zero _)
  | k + 1, m, x, hm, hx => by
    classical
    dsimp only [retLastAux]
    by_cases heq : m = k
    · subst heq; simp only [hx, ↓reduceIte]
    · have hnot : x ∉ L_rem k := Set.disjoint_left.mp (hdisj m k heq) hx
      simp only [hnot, ↓reduceIte]
      exact retLastAux_eq_of_mem H_cut hdisj k m x (by omega) hx

private lemma chop_bad_columns
    (e : X ≃ᵐ X) (μ : Measure X)
    (hmp : MeasurePreserving e μ μ)
    {E_new B_new Bad : Set X} {ret_new : X → ℕ} {H_cut H_good d : ℕ}
    (hH_cut_pos : 0 < H_cut) (hH_good_ge : 2 * H_cut ≤ H_good) (hH_cut_dvd : d ∣ H_cut)
    (hE_new_fwd : MapsTo e E_new E_new) (hE_new_pos : 0 < μ E_new)
    (hB_new_m : MeasurableSet B_new) (hB_new_sub : B_new ⊆ E_new)
    (hBad_m : MeasurableSet Bad) (hret_new_m : Measurable ret_new)
    (hret_new_ge_H : ∀ b ∈ B_new, H_cut ≤ ret_new b)
    (hret_new_dvd : ∀ b ∈ B_new, d ∣ ret_new b)
    (hret_new_good_le : ∀ b ∈ B_new \ Bad, ret_new b ≤ H_good)
    (hret_new_spec : ∀ b ∈ B_new,
      e^[ret_new b] b ∈ B_new ∧ ∀ k, 0 < k → k < ret_new b → e^[k] b ∉ B_new)
    (hE_new_cov : ∀ x ∈ E_new, ∃ b ∈ B_new, ∃ k < ret_new b, e^[k] b = x) :
    ∃ (B_fin : Set X) (ret_fin : X → ℕ),
      MeasurableSet B_fin ∧ B_new \ Bad ⊆ B_fin ∧ B_fin ⊆ E_new ∧ 0 < μ B_fin ∧
      Measurable ret_fin ∧
      (∀ b ∈ B_new \ Bad, ret_fin b = ret_new b) ∧
      (∀ x ∈ B_fin, H_cut ≤ ret_fin x ∧ ret_fin x ≤ H_good) ∧
      (∀ x ∈ B_fin, d ∣ ret_fin x) ∧
      (∀ x ∈ B_fin,
        e^[ret_fin x] x ∈ B_fin ∧ ∀ k, 0 < k → k < ret_fin x → e^[k] x ∉ B_fin) ∧
      (∀ x ∈ E_new, ∃ b ∈ B_fin, ∃ k < ret_fin b, e^[k] b = x) := by
  classical
  let B_good : Set X := B_new \ Bad
  let B_bad : Set X := B_new ∩ Bad
  have hB_good_m : MeasurableSet B_good := hB_new_m.diff hBad_m
  have hB_bad_m : MeasurableSet B_bad := hB_new_m.inter hBad_m
  let S_chop : ℕ → ℕ → Set X := fun r j =>
    (e : X → X)^[j * H_cut] '' (B_bad ∩ ret_new ⁻¹' {r})
  have hS_chop_m : ∀ r j, MeasurableSet (S_chop r j) := fun r j => by
    have heq : S_chop r j = (e.symm : X → X)^[j * H_cut] ⁻¹' (B_bad ∩ ret_new ⁻¹' {r}) := by
      ext x
      simp only [S_chop, Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨b, hb, rfl⟩
        have hcancel : (e.symm : X → X)^[j * H_cut] ((e : X → X)^[j * H_cut] b) = b :=
          iterate_symm_cancel e.symm (j * H_cut) b
        simpa [hcancel] using hb
      · intro hx
        exact ⟨(e.symm : X → X)^[j * H_cut] x, hx, iterate_symm_cancel e (j * H_cut) x⟩
    rw [heq]
    exact (measurable_iterate_eqv e.symm (j * H_cut))
      (hB_bad_m.inter (hret_new_m (measurableSet_singleton r)))
  let B_bad_mid : Set X := ⋃ (r : ℕ), ⋃ (j ∈ Finset.range (r / H_cut - 1)), S_chop r j
  have hB_bad_mid_m : MeasurableSet B_bad_mid :=
    MeasurableSet.iUnion fun r => MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ =>
      hS_chop_m r j
  let L_rem : ℕ → Set X := fun m =>
    ⋃ (r : ℕ), ⋃ (_ : H_cut ≤ r ∧ r % H_cut = m), S_chop r (r / H_cut - 1)
  have hL_rem_m : ∀ m, MeasurableSet (L_rem m) := fun m =>
    MeasurableSet.iUnion fun r => MeasurableSet.iUnion fun _ => hS_chop_m r (r / H_cut - 1)
  let B_bad_last : Set X := ⋃ m : Fin H_cut, L_rem m.1
  have hB_bad_last_m : MeasurableSet B_bad_last := MeasurableSet.iUnion fun m => hL_rem_m m.1
  let B_bad_sub : Set X := B_bad_mid ∪ B_bad_last
  have hB_bad_sub_m : MeasurableSet B_bad_sub := hB_bad_mid_m.union hB_bad_last_m
  let B_fin : Set X := B_good ∪ B_bad_sub
  have hB_fin_m : MeasurableSet B_fin := hB_good_m.union hB_bad_sub_m
  have hB_bad_sub_iff : ∀ x, x ∈ B_bad_sub ↔
      ∃ b ∈ B_bad, ∃ j < ret_new b / H_cut, e^[j * H_cut] b = x := by
    intro x
    constructor
    · rintro (hmid | hlast)
      · simp only [B_bad_mid, S_chop, mem_iUnion, Finset.mem_range, Set.mem_image] at hmid
        rcases hmid with ⟨r, j, hj, b, ⟨hb, hr⟩, rfl⟩
        have hr' : ret_new b = r := hr
        exact ⟨b, hb, j, by rw [hr']; omega, rfl⟩
      · simp only [B_bad_last, L_rem, S_chop, mem_iUnion, Set.mem_image] at hlast
        rcases hlast with ⟨m, r, ⟨hrH, _⟩, b, ⟨hb, hr⟩, rfl⟩
        have hr' : ret_new b = r := hr
        have hq : 1 ≤ r / H_cut := Nat.div_pos hrH hH_cut_pos
        exact ⟨b, hb, r / H_cut - 1, by rw [hr']; omega, rfl⟩
    · rintro ⟨b, hb, j, hj, rfl⟩
      have hrH : H_cut ≤ ret_new b := hret_new_ge_H b hb.1
      have hq : 1 ≤ ret_new b / H_cut := Nat.div_pos hrH hH_cut_pos
      by_cases hlt : j < ret_new b / H_cut - 1
      · left
        refine mem_iUnion.mpr ⟨ret_new b, mem_iUnion.mpr ⟨j,
          mem_iUnion.mpr ⟨Finset.mem_range.mpr hlt, ⟨b, ⟨hb, rfl⟩, rfl⟩⟩⟩⟩
      · right
        have hj_eq : j = ret_new b / H_cut - 1 := by omega
        refine mem_iUnion.mpr ⟨⟨ret_new b % H_cut, Nat.mod_lt _ hH_cut_pos⟩,
          mem_iUnion.mpr ⟨ret_new b, mem_iUnion.mpr ⟨⟨hrH, rfl⟩, ⟨b, ⟨hb, rfl⟩, by rw [hj_eq]⟩⟩⟩⟩
  have hchop_lt_ret : ∀ {b : X}, b ∈ B_bad → ∀ {j : ℕ}, j < ret_new b / H_cut →
      j * H_cut < ret_new b := fun {b} _ {j} hj => by
    have h1 : (j + 1) * H_cut ≤ (ret_new b / H_cut) * H_cut := Nat.mul_le_mul_right H_cut hj
    have h2 : (ret_new b / H_cut) * H_cut ≤ ret_new b := Nat.div_mul_le_self _ _
    nlinarith
  have hB_good_disj_bad_sub : Disjoint B_good B_bad_sub := by
    rw [Set.disjoint_left]
    intro x hxg hxb
    rcases (hB_bad_sub_iff x).mp hxb with ⟨b, hb, j, hj, hbx⟩
    have h0 : 0 < ret_new x := lt_of_lt_of_le hH_cut_pos (hret_new_ge_H x hxg.1)
    have huniq := tower_coord_unique e hret_new_spec hxg.1 hb.1 h0 (hchop_lt_ret hb hj)
      (by simpa using hbx.symm)
    exact hxg.2 (huniq.1 ▸ hb.2)
  have hB_bad_mid_disj_last : Disjoint B_bad_mid B_bad_last := by
    rw [Set.disjoint_left]
    intro x hmid hlast
    simp only [B_bad_mid, S_chop, mem_iUnion, Finset.mem_range, Set.mem_image] at hmid
    simp only [B_bad_last, L_rem, S_chop, mem_iUnion, Set.mem_image] at hlast
    rcases hmid with ⟨r₁, j₁, hj₁, b₁, ⟨hb₁, hr₁⟩, h₁⟩
    rcases hlast with ⟨m, r₂, ⟨hr₂H, _⟩, b₂, ⟨hb₂, hr₂⟩, h₂⟩
    have hr₁' : ret_new b₁ = r₁ := hr₁
    have hr₂' : ret_new b₂ = r₂ := hr₂
    have hq₂ : 1 ≤ r₂ / H_cut := Nat.div_pos hr₂H hH_cut_pos
    have huniq := tower_coord_unique e hret_new_spec hb₁.1 hb₂.1
      (hchop_lt_ret hb₁ (by rw [hr₁']; omega)) (hchop_lt_ret hb₂ (by rw [hr₂']; omega))
      (h₁.trans h₂.symm)
    rcases huniq with ⟨rfl, hj_mul⟩
    have hj_eq : j₁ = r₂ / H_cut - 1 := Nat.eq_of_mul_eq_mul_right hH_cut_pos hj_mul
    have hr_eq : r₁ = r₂ := hr₁'.symm.trans hr₂'
    subst hr_eq; omega
  have hL_rem_disj : ∀ m₁ m₂, m₁ ≠ m₂ → Disjoint (L_rem m₁) (L_rem m₂) := by
    intro m₁ m₂ hne
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    simp only [L_rem, S_chop, mem_iUnion, Set.mem_image] at hx₁ hx₂
    rcases hx₁ with ⟨r₁, ⟨hr₁H, hm₁⟩, b₁, ⟨hb₁, hr₁⟩, h₁⟩
    rcases hx₂ with ⟨r₂, ⟨hr₂H, hm₂⟩, b₂, ⟨hb₂, hr₂⟩, h₂⟩
    have hr₁' : ret_new b₁ = r₁ := hr₁
    have hr₂' : ret_new b₂ = r₂ := hr₂
    have hq₁ : 1 ≤ r₁ / H_cut := Nat.div_pos hr₁H hH_cut_pos
    have hq₂ : 1 ≤ r₂ / H_cut := Nat.div_pos hr₂H hH_cut_pos
    have huniq := tower_coord_unique e hret_new_spec hb₁.1 hb₂.1
      (hchop_lt_ret hb₁ (by rw [hr₁']; omega)) (hchop_lt_ret hb₂ (by rw [hr₂']; omega))
      (h₁.trans h₂.symm)
    rcases huniq with ⟨rfl, _⟩
    have hr_eq : r₁ = r₂ := hr₁'.symm.trans hr₂'
    exact hne (hm₁.symm.trans (by rw [hr_eq, hm₂]))
  let ret_fin : X → ℕ := fun x =>
    if x ∈ B_good then ret_new x
    else if x ∈ B_bad_mid then H_cut
    else retLastAux H_cut L_rem H_cut x
  have hret_fin_m : Measurable ret_fin :=
    Measurable.ite hB_good_m hret_new_m
      (Measurable.ite hB_bad_mid_m measurable_const
        (measurable_retLastAux H_cut hL_rem_m H_cut))
  have hret_fin_good : ∀ b ∈ B_good, ret_fin b = ret_new b := fun b hb => by
    simp only [ret_fin, hb, ↓reduceIte]
  have hret_fin_bad_mid : ∀ b ∈ B_bad, ∀ j < ret_new b / H_cut - 1,
      ret_fin (e^[j * H_cut] b) = H_cut := fun b hb j hj => by
    have hmem_mid : e^[j * H_cut] b ∈ B_bad_mid :=
      mem_iUnion.mpr ⟨ret_new b, mem_iUnion.mpr ⟨j,
        mem_iUnion.mpr ⟨Finset.mem_range.mpr hj, ⟨b, ⟨hb, rfl⟩, rfl⟩⟩⟩⟩
    have hnot_good : e^[j * H_cut] b ∉ B_good :=
      Set.disjoint_right.mp hB_good_disj_bad_sub (Or.inl hmem_mid)
    simp only [ret_fin, hnot_good, hmem_mid, ↓reduceIte]
  have hret_fin_bad_last : ∀ b ∈ B_bad,
      ret_fin (e^[(ret_new b / H_cut - 1) * H_cut] b) = H_cut + ret_new b % H_cut := fun b hb => by
    have hrH : H_cut ≤ ret_new b := hret_new_ge_H b hb.1
    have hmod_lt : ret_new b % H_cut < H_cut := Nat.mod_lt _ hH_cut_pos
    have hmem_L : e^[(ret_new b / H_cut - 1) * H_cut] b ∈ L_rem (ret_new b % H_cut) :=
      mem_iUnion.mpr ⟨ret_new b, mem_iUnion.mpr ⟨⟨hrH, rfl⟩, ⟨b, ⟨hb, rfl⟩, rfl⟩⟩⟩
    have hmem_last : e^[(ret_new b / H_cut - 1) * H_cut] b ∈ B_bad_last :=
      mem_iUnion.mpr ⟨⟨ret_new b % H_cut, hmod_lt⟩, hmem_L⟩
    have hnot_good : e^[(ret_new b / H_cut - 1) * H_cut] b ∉ B_good :=
      Set.disjoint_right.mp hB_good_disj_bad_sub (Or.inr hmem_last)
    have hnot_mid : e^[(ret_new b / H_cut - 1) * H_cut] b ∉ B_bad_mid :=
      Set.disjoint_right.mp hB_bad_mid_disj_last hmem_last
    simp only [ret_fin, hnot_good, hnot_mid, ↓reduceIte]
    exact retLastAux_eq_of_mem H_cut hL_rem_disj H_cut (ret_new b % H_cut) _ hmod_lt hmem_L
  have hB_new_sub_B_fin : B_new ⊆ B_fin := fun b hb => by
    by_cases hbad : b ∈ Bad
    · right
      rw [hB_bad_sub_iff]
      have hq : 0 < ret_new b / H_cut := Nat.div_pos (hret_new_ge_H b hb) hH_cut_pos
      exact ⟨b, ⟨hb, hbad⟩, 0, hq, by simp⟩
    · exact Or.inl ⟨hb, hbad⟩
  have hB_fin_sub_E : B_fin ⊆ E_new := by
    rintro x (hxg | hxb)
    · exact hB_new_sub hxg.1
    · rcases (hB_bad_sub_iff x).mp hxb with ⟨b, hb, j, _, rfl⟩
      exact mapsTo_iterate hE_new_fwd (j * H_cut) (hB_new_sub hb.1)
  have hret_fin_bounds : ∀ x ∈ B_fin, H_cut ≤ ret_fin x ∧ ret_fin x ≤ H_good := by
    rintro x (hxg | hxb)
    · rw [hret_fin_good x hxg]
      exact ⟨hret_new_ge_H x hxg.1, hret_new_good_le x hxg⟩
    · rcases (hB_bad_sub_iff x).mp hxb with ⟨b, hb, j, hj, rfl⟩
      have hrH : H_cut ≤ ret_new b := hret_new_ge_H b hb.1
      have hq : 1 ≤ ret_new b / H_cut := Nat.div_pos hrH hH_cut_pos
      by_cases hlt : j < ret_new b / H_cut - 1
      · rw [hret_fin_bad_mid b hb j hlt]; omega
      · have hj_eq : j = ret_new b / H_cut - 1 := by omega
        rw [hj_eq, hret_fin_bad_last b hb]
        have hmod : ret_new b % H_cut < H_cut := Nat.mod_lt _ hH_cut_pos
        omega
  have hret_fin_dvd : ∀ x ∈ B_fin, d ∣ ret_fin x := by
    rintro x (hxg | hxb)
    · rw [hret_fin_good x hxg]; exact hret_new_dvd x hxg.1
    · rcases (hB_bad_sub_iff x).mp hxb with ⟨b, hb, j, hj, rfl⟩
      have hrH : H_cut ≤ ret_new b := hret_new_ge_H b hb.1
      have hq : 1 ≤ ret_new b / H_cut := Nat.div_pos hrH hH_cut_pos
      by_cases hlt : j < ret_new b / H_cut - 1
      · rw [hret_fin_bad_mid b hb j hlt]; exact hH_cut_dvd
      · have hj_eq : j = ret_new b / H_cut - 1 := by omega
        rw [hj_eq, hret_fin_bad_last b hb]
        have hd_mod : d ∣ ret_new b % H_cut := by
          have heq : ret_new b = H_cut * (ret_new b / H_cut) + ret_new b % H_cut :=
            (Nat.div_add_mod (ret_new b) H_cut).symm
          have h1 : d ∣ H_cut * (ret_new b / H_cut) := dvd_mul_of_dvd_left hH_cut_dvd _
          have h2 : d ∣ ret_new b := hret_new_dvd b hb.1
          rw [heq] at h2
          exact (Nat.dvd_add_right h1).mp h2
        exact dvd_add hH_cut_dvd hd_mod
  have hret_fin_spec : ∀ x ∈ B_fin,
      e^[ret_fin x] x ∈ B_fin ∧ ∀ k, 0 < k → k < ret_fin x → e^[k] x ∉ B_fin := by
    rintro x (hxg | hxb)
    · rw [hret_fin_good x hxg]
      refine ⟨hB_new_sub_B_fin (hret_new_spec x hxg.1).1, fun k hk1 hk2 hmem => ?_⟩
      rcases hmem with hmg | hmb
      · exact (hret_new_spec x hxg.1).2 k hk1 hk2 hmg.1
      · rcases (hB_bad_sub_iff (e^[k] x)).mp hmb with ⟨b, hb, j, hj, hbx⟩
        have huniq := tower_coord_unique e hret_new_spec hxg.1 hb.1 hk2
          (hchop_lt_ret hb hj) hbx.symm
        exact hxg.2 (huniq.1 ▸ hb.2)
    · rcases (hB_bad_sub_iff x).mp hxb with ⟨b, hb, j, hj, rfl⟩
      have hrH : H_cut ≤ ret_new b := hret_new_ge_H b hb.1
      have hq : 1 ≤ ret_new b / H_cut := Nat.div_pos hrH hH_cut_pos
      by_cases hlt : j < ret_new b / H_cut - 1
      · rw [hret_fin_bad_mid b hb j hlt]
        constructor
        · right; rw [hB_bad_sub_iff]
          refine ⟨b, hb, j + 1, by omega, ?_⟩
          rw [← Function.iterate_add_apply, add_mul, one_mul, add_comm]
        · intro k hk1 hk2 hmem
          rw [← Function.iterate_add_apply] at hmem
          have hk_lt : k + j * H_cut < ret_new b := by
            have h1 : (j + 1) * H_cut ≤ (ret_new b / H_cut) * H_cut :=
              Nat.mul_le_mul_right H_cut (by omega)
            have h2 : (ret_new b / H_cut) * H_cut ≤ ret_new b := Nat.div_mul_le_self _ _
            nlinarith
          rcases hmem with hmg | hmb
          · exact (hret_new_spec b hb.1).2 (k + j * H_cut) (by omega) hk_lt hmg.1
          · rcases (hB_bad_sub_iff _).mp hmb with ⟨b', hb', j', hj', hbx⟩
            have huniq := tower_coord_unique e hret_new_spec hb.1 hb'.1 hk_lt
              (hchop_lt_ret hb' hj') hbx.symm
            have hmod : (k + j * H_cut) % H_cut = (j' * H_cut) % H_cut :=
              congrArg (· % H_cut) huniq.2
            rw [Nat.add_mul_mod_self_right, Nat.mul_mod_left, Nat.mod_eq_of_lt hk2] at hmod
            omega
      · have hj_eq : j = ret_new b / H_cut - 1 := by omega
        rw [hj_eq, hret_fin_bad_last b hb]
        have htot : (H_cut + ret_new b % H_cut) + (ret_new b / H_cut - 1) * H_cut = ret_new b := by
          have hdiv := Nat.div_add_mod (ret_new b) H_cut
          have h1 : (ret_new b / H_cut - 1) * H_cut + H_cut = (ret_new b / H_cut) * H_cut := by
            cases hq' : ret_new b / H_cut with
            | zero => omega
            | succ q'' => simp [Nat.add_mul]
          linarith [mul_comm H_cut (ret_new b / H_cut)]
        constructor
        · rw [← Function.iterate_add_apply, htot]
          exact hB_new_sub_B_fin (hret_new_spec b hb.1).1
        · intro k hk1 hk2 hmem
          rw [← Function.iterate_add_apply] at hmem
          have hk_lt : k + (ret_new b / H_cut - 1) * H_cut < ret_new b := by omega
          rcases hmem with hmg | hmb
          · exact (hret_new_spec b hb.1).2 _ (by omega) hk_lt hmg.1
          · rcases (hB_bad_sub_iff _).mp hmb with ⟨b', hb', j', hj', hbx⟩
            have huniq := tower_coord_unique e hret_new_spec hb.1 hb'.1 hk_lt
              (hchop_lt_ret hb' hj') hbx.symm
            rcases huniq with ⟨rfl, hmul⟩
            have hj'_gt : ret_new b / H_cut - 1 < j' := by nlinarith
            omega
  have hE_fin_cov : ∀ x ∈ E_new, ∃ b ∈ B_fin, ∃ k < ret_fin b, e^[k] b = x := by
    intro x hx
    rcases hE_new_cov x hx with ⟨b, hb, k, hk, rfl⟩
    by_cases hbad : b ∈ Bad
    · have hbb : b ∈ B_bad := ⟨hb, hbad⟩
      have hrH : H_cut ≤ ret_new b := hret_new_ge_H b hb
      have hq : 1 ≤ ret_new b / H_cut := Nat.div_pos hrH hH_cut_pos
      by_cases hlt : k < (ret_new b / H_cut - 1) * H_cut
      · let j : ℕ := k / H_cut
        have hj : j < ret_new b / H_cut - 1 := by
          have hmul_div := Nat.mul_div_cancel (ret_new b / H_cut - 1) hH_cut_pos
          have : k / H_cut < ((ret_new b / H_cut - 1) * H_cut) / H_cut :=
            (Nat.div_lt_iff_lt_mul hH_cut_pos).mpr (by simpa [hmul_div] using hlt)
          simpa [hmul_div] using this
        have hmem_b : e^[j * H_cut] b ∈ B_fin := Or.inr ((hB_bad_sub_iff _).mpr
          ⟨b, hbb, j, by omega, rfl⟩)
        refine ⟨e^[j * H_cut] b, hmem_b, k % H_cut, ?_, ?_⟩
        · rw [hret_fin_bad_mid b hbb j hj]; exact Nat.mod_lt k hH_cut_pos
        · rw [← Function.iterate_add_apply, add_comm, mul_comm, Nat.div_add_mod]
      · let j : ℕ := ret_new b / H_cut - 1
        have hmem_b : e^[j * H_cut] b ∈ B_fin := Or.inr ((hB_bad_sub_iff _).mpr
          ⟨b, hbb, j, by omega, rfl⟩)
        have htot : j * H_cut + (H_cut + ret_new b % H_cut) = ret_new b := by
          have hdiv := Nat.div_add_mod (ret_new b) H_cut
          have h1 : j * H_cut + H_cut = (ret_new b / H_cut) * H_cut := by
            dsimp only [j]
            cases hq' : ret_new b / H_cut with
            | zero => omega
            | succ q'' => simp [Nat.add_mul]
          linarith [mul_comm H_cut (ret_new b / H_cut)]
        refine ⟨e^[j * H_cut] b, hmem_b, k - j * H_cut, ?_, ?_⟩
        · rw [hret_fin_bad_last b hbb]; omega
        · rw [← Function.iterate_add_apply, Nat.sub_add_cancel (not_lt.mp hlt)]
    · have hbg : b ∈ B_good := ⟨hb, hbad⟩
      refine ⟨b, Or.inl hbg, k, ?_, rfl⟩
      rw [hret_fin_good b hbg]; exact hk
  have hB_fin_pos : 0 < μ B_fin := by
    by_contra hnot
    have h0 : μ B_fin = 0 := le_antisymm (not_lt.mp hnot) bot_le
    have hE_eq : E_new = ⋃ b ∈ B_fin, ⋃ k ∈ Finset.range (ret_fin b), {(e : X → X)^[k] b} := by
      ext x; simp only [mem_iUnion, mem_singleton_iff, Finset.mem_range]
      constructor
      · intro hx; rcases hE_fin_cov x hx with ⟨b, hb, k, hk, rfl⟩; exact ⟨b, hb, k, hk, rfl⟩
      · rintro ⟨b, hb, k, _, rfl⟩; exact mapsTo_iterate hE_new_fwd k (hB_fin_sub_E hb)
    have hE0 : μ E_new = 0 := by
      rw [hE_eq, (measure_columns_eq_lintegral e μ hmp hB_fin_m Subset.rfl hret_fin_m
        hret_fin_spec).2, Measure.restrict_eq_zero.mpr h0, lintegral_zero_measure]
    exact hE_new_pos.ne' hE0
  exact ⟨B_fin, ret_fin, hB_fin_m, fun b hb => Or.inl hb, hB_fin_sub_E, hB_fin_pos,
    hret_fin_m, hret_fin_good, hret_fin_bounds, hret_fin_dvd, hret_fin_spec, hE_fin_cov⟩

end Helpers

/-! ### 2. Good-Piece Upgrade Theorem -/

section GoodPieceUpgrade

variable {X : Type*} [MeasurableSpace X]

/-- **Good-Piece Tower Upgrade**: upgrades a positive-measure quantized/anchor-synced invariant
piece `D ⊆ S.cell c` of a level-`n` `HTowerStage` into a single level-`(n + 1)` `HTowerCell`
cell covering `D` up to a `μ`-null set, modifying `π₀` on a set of measure `< δ_piece`, while
achieving minimum height `≥ hMin'`, uniform column error `≤ err'`, concatenation-stable positive
frequency bound `≥ minF`, and `Fin.init` projection into `IsConcatOf (S.columnSet c)`. -/
theorem upgrade_good_piece [MeasurableSpace.CountablySeparated X]
    (e : X ≃ᵐ X) (μ : Measure X) [IsProbabilityMeasure μ]
    (hmp : MeasurePreserving e μ μ)
    (haper : ∀ x : X, ∀ k : ℕ, 1 ≤ k → e^[k] x ≠ x)
    {n : ℕ} (S : HTowerStage e μ n) (c : Fin S.numCells)
    (π₀ : X → (Fin (n + 2) → Bool))
    (hπ₀_m : Measurable π₀)
    (hπ₀_init : ∀ x, Fin.init (π₀ x) = S.part x)
    (D : Set X) (_hD_sub : D ⊆ S.cell c) (hD_m : MeasurableSet D)
    (hD_fwd : MapsTo e D D) (hD_bwd : MapsTo e.symm D D) (hD_pos : 0 < μ D)
    (suff pref : Fin (n + 2) → (Fin (n + 2) → Bool))
    (U₀ : Set X) (hU₀_m : MeasurableSet U₀) (hU₀_sub : U₀ ⊆ S.base c ∩ D)
    (R_U : X → ℕ) (hR_U_m : Measurable R_U)
    (hR_U_min : ∀ u ∈ U₀, n + 2 ≤ R_U u)
    (hR_U_spec : ∀ u ∈ U₀,
      e^[R_U u] u ∈ U₀ ∧ ∀ k, 0 < k → k < R_U u → e^[k] u ∉ U₀)
    (hU₀_cov : μ (D \ ⋃ u ∈ U₀, ⋃ k ∈ Finset.range (R_U u), {(e : X → X)^[k] u}) = 0)
    (hU₀_anc : ∀ u ∈ U₀,
      itineraryWord e π₀ (2 * (n + 2)) ((e.symm : X → X)^[n + 2] u) = concatPair suff pref)
    (target : ∀ L : ℕ, (Fin L → (Fin (n + 2) → Bool)) → ℝ)
    (htarget_b : ∀ L w, 0 ≤ target L w ∧ target L w ≤ 1)
    (minF : ℝ) (hminF : 0 < minF)
    (err' : ℝ) (herr' : 0 < err')
    (hD_unif : ∀ x ∈ D, ∀ L ≤ n + 2, ∀ w : Fin L → (Fin (n + 2) → Bool),
      ∃ W₀ : ℕ, ∀ W ≥ W₀, |subwordFreq (itineraryWord e π₀ W x) w - target L w| ≤ err' / 4)
    (hD_allowed : ∀ x ∈ D, ∀ L ≤ n + 2, ∀ w : Fin L → (Fin (n + 2) → Bool),
      itineraryWord e π₀ L x = w → minF ≤ target L w)
    (P₀ : Finset ℕ) (hP₀_ne : P₀.Nonempty)
    (hP₀_min : ∀ r ∈ P₀, n + 2 ≤ r)
    (hP₀_wit : ∀ r ∈ P₀, ∃ u ∈ U₀, R_U u = r)
    (hP₀_dvd : ∀ u ∈ U₀, P₀.gcd id ∣ R_U u)
    (hMin' : ℕ) (hhMin' : n + 2 ≤ hMin')
    (δ_piece : ℝ≥0∞) (hδ_piece : 0 < δ_piece) :
    ∃ C : HTowerCell e μ (n + 1),
      C.cell ⊆ D ∧
      μ (D \ C.cell) = 0 ∧
      hMin' ≤ C.hMin ∧
      C.errBound ≤ err' ∧
      minF ≤ C.minFreq ∧
      μ {x ∈ C.cell | C.part x ≠ π₀ x} < δ_piece ∧
      ∀ b ∈ C.base,
        IsConcatOf (S.columnSet c)
          (fun t : Fin (C.ret b) => Fin.init (itineraryWord e C.part (C.ret b) b t)) := by
  classical
  let K : ℕ := n + 2
  have hK_pos : 0 < K := by omega
  let d : ℕ := P₀.gcd id
  have hd_pos : 0 < d := by
    rcases hP₀_ne with ⟨r₀, hr₀⟩
    have hr₀_pos : 0 < r₀ := by have := hP₀_min r₀ hr₀; omega
    exact Nat.pos_of_ne_zero fun hd0 => by
      have hdvd : d ∣ r₀ := Finset.gcd_dvd (f := id) hr₀
      rw [hd0, zero_dvd_iff] at hdvd
      exact hr₀_pos.ne' hdvd
  -- 1. Build the base word family `𝒲_good` of `U₀`-return excursions
  let 𝒲_good : Set (Σ len : ℕ, Fin len → (Fin K → Bool)) :=
    {p | ∃ u ∈ U₀, ∃ m : ℕ, 1 ≤ m ∧
      p = ⟨retSum e R_U m u, itineraryWord e π₀ (retSum e R_U m u) u⟩}
  have h𝒲_bd : ∀ p ∈ 𝒲_good, StartsWith pref p.2 ∧ EndsWith suff p.2 := by
    rintro p ⟨u, hu, m, hm, rfl⟩
    exact startsWith_endsWith_itineraryWord_retSum (fun x hx => (hR_U_spec x hx).1)
      hR_U_min hU₀_anc hm hu
  have h𝒲_ok : ∀ p ∈ 𝒲_good, ∀ L ≤ K, ∀ w : Fin L → (Fin K → Bool),
      (∃ (i : ℕ) (_ : i + L ≤ p.1), ∀ j : Fin L, p.2 ⟨i + j.1, by omega⟩ = w j) →
      minF ≤ target L w := by
    rintro p ⟨u, hu, m, _, rfl⟩ L hL w ⟨i, hi, hw⟩
    refine hD_allowed (e^[i] u) (mapsTo_iterate hD_fwd i (hU₀_sub hu).2) L hL w ?_
    funext j
    rw [← hw j]
    change π₀ (e^[j.1] (e^[i] u)) = π₀ (e^[i + j.1] u)
    congr 1
    rw [← Function.iterate_add_apply, Nat.add_comm]
  have h𝒲_init : ∀ p ∈ 𝒲_good,
      IsConcatOf (S.columnSet c) (fun t : Fin p.1 => Fin.init (p.2 t)) := by
    rintro p ⟨u, hu, m, _, rfl⟩
    have hu_base : u ∈ S.base c := (hU₀_sub hu).1
    have hret_base : e^[retSum e R_U m u] u ∈ S.base c :=
      (hU₀_sub (iterate_retSum_mem (fun x hx => (hR_U_spec x hx).1) m u hu)).1
    exact itineraryWord_finInit_isConcatOf_of_base_return S c π₀ hπ₀_init hu_base hret_base
  -- Witness `u₀ ∈ U₀` and seam allowance
  rcases hP₀_ne with ⟨r₀, hr₀⟩
  rcases hP₀_wit r₀ hr₀ with ⟨u₀, hu₀, _⟩
  have hseam_ok : ∀ L ≤ K, ∀ w : Fin L → (Fin K → Bool),
      (∃ (i : ℕ) (_ : i + L ≤ 2 * K),
        ∀ j : Fin L, concatPair suff pref ⟨i + j.1, by omega⟩ = w j) →
      minF ≤ target L w := by
    intro L hL w ⟨i, hi, hw⟩
    have hbaseD : (e.symm : X → X)^[K] u₀ ∈ D := mapsTo_iterate hD_bwd K (hU₀_sub hu₀).2
    refine hD_allowed (e^[i] ((e.symm : X → X)^[K] u₀)) (mapsTo_iterate hD_fwd i hbaseD) L hL w ?_
    funext j
    have hanc0 := congrFun (hU₀_anc u₀ hu₀) ⟨i + j.1, by omega⟩
    rw [← hw j, ← hanc0]
    change π₀ (e^[j.1] (e^[i] ((e.symm : X → X)^[K] u₀))) =
      π₀ (e^[i + j.1] ((e.symm : X → X)^[K] u₀))
    congr 1
    rw [← Function.iterate_add_apply, Nat.add_comm]
  -- 2. Construct `W_long` and Frobenius blocks `u_blk`
  let allW : Finset (Σ L : Fin (K + 1), Fin L.1 → (Fin K → Bool)) := Finset.univ
  have hW₀_ex : ∀ q : Σ L : Fin (K + 1), Fin L.1 → (Fin K → Bool),
      ∃ W₀ : ℕ, ∀ W ≥ W₀,
        |subwordFreq (itineraryWord e π₀ W u₀) q.2 - target q.1.1 q.2| ≤ err' / 4 := fun q =>
    hD_unif u₀ (hU₀_sub hu₀).2 q.1.1 (Nat.lt_succ_iff.mp q.1.2) q.2
  choose W₀Of hW₀Of using hW₀_ex
  let W_unif : ℕ := allW.sup W₀Of
  let rMax : ℕ := P₀.sup id
  obtain ⟨M_err, hM_err⟩ := exists_nat_gt (((K + rMax : ℕ) : ℝ) / (err' / 8))
  let M_long : ℕ := max (max 1 W_unif) M_err
  have hM_long_pos : 1 ≤ M_long := le_trans (le_max_left 1 W_unif) (le_max_left _ _)
  let L_long : ℕ := retSum e R_U M_long u₀
  have hL_long_ge_MK : M_long * K ≤ L_long :=
    retSum_ge_mul (fun x hx => (hR_U_spec x hx).1) hR_U_min M_long u₀ hu₀
  have hL_long_pos : 0 < L_long := by nlinarith
  have hL_long_unif : W_unif ≤ L_long := by
    have h1 : W_unif ≤ M_long := le_trans (le_max_right 1 W_unif) (le_max_left _ _)
    nlinarith
  have hL_long_err : ((K + rMax : ℕ) : ℝ) / (L_long : ℝ) ≤ err' / 8 := by
    have hL_posR : (0 : ℝ) < (L_long : ℝ) := Nat.cast_pos.mpr hL_long_pos
    have h1 : (M_err : ℝ) ≤ (L_long : ℝ) := by
      have : M_err ≤ M_long := le_max_right _ _
      exact_mod_cast (show M_err ≤ L_long by nlinarith)
    have herr8 : (0 : ℝ) < err' / 8 := by linarith
    rw [div_le_iff₀ hL_posR]
    have h2 : ((K + rMax : ℕ) : ℝ) < (M_err : ℝ) * (err' / 8) := (div_lt_iff₀ herr8).mp hM_err
    nlinarith
  have hL_long_dvd : d ∣ L_long :=
    dvd_retSum e (fun x hx => (hR_U_spec x hx).1) hP₀_dvd M_long u₀ hu₀
  let W_long : Fin L_long → (Fin K → Bool) := itineraryWord e π₀ L_long u₀
  have hW_long_unif : ∀ L ≤ K, ∀ w : Fin L → (Fin K → Bool),
      |subwordFreq W_long w - target L w| ≤ err' / 4 := by
    intro L hL w
    let q : Σ L' : Fin (K + 1), Fin L'.1 → (Fin K → Bool) := ⟨⟨L, Nat.lt_succ_of_le hL⟩, w⟩
    have hWq : W₀Of q ≤ W_unif := Finset.le_sup (f := W₀Of) (Finset.mem_univ q)
    exact hW₀Of q L_long (le_trans hWq hL_long_unif)
  have hW_long_mem : (⟨L_long, W_long⟩ : Σ len : ℕ, Fin len → (Fin K → Bool)) ∈ 𝒲_good :=
    ⟨u₀, hu₀, M_long, hM_long_pos, rfl⟩
  -- Pick one `u_r ∈ U₀` with `R_U u_r = r` for each `r ∈ P₀`
  let s_frob : Finset (Option ℕ) := insert none (P₀.image some)
  let u_of_r : ℕ → X := fun r => if h : r ∈ P₀ then (hP₀_wit r h).choose else u₀
  have hu_of_r_mem : ∀ r ∈ P₀, u_of_r r ∈ U₀ := fun r hr => by
    simp only [u_of_r, hr, ↓reduceDIte]; exact (hP₀_wit r hr).choose_spec.1
  have hu_of_r_ret : ∀ r ∈ P₀, R_U (u_of_r r) = r := fun r hr => by
    simp only [u_of_r, hr, ↓reduceDIte]; exact (hP₀_wit r hr).choose_spec.2
  let u_blk : Option ℕ → Σ len : ℕ, Fin len → (Fin K → Bool) := fun o =>
    match o with
    | none => ⟨L_long, W_long⟩
    | some r => ⟨L_long + r, appendWord W_long (itineraryWord e π₀ r (u_of_r r))⟩
  have hu_blk_concat : ∀ o ∈ s_frob, IsConcatOf 𝒲_good (u_blk o).2 := by
    intro o ho
    rcases Finset.mem_insert.mp ho with rfl | ho'
    · exact IsConcatOf.single hW_long_mem
    · rcases Finset.mem_image.mp ho' with ⟨r, hr, rfl⟩
      have hloop_mem : (⟨r, itineraryWord e π₀ r (u_of_r r)⟩ :
          Σ len : ℕ, Fin len → (Fin K → Bool)) ∈ 𝒲_good := by
        have hret1 : retSum e R_U 1 (u_of_r r) = r := by
          rw [retSum_succ, retSum_zero, add_zero, hu_of_r_ret r hr]
        refine ⟨u_of_r r, hu_of_r_mem r hr, 1, le_rfl, ?_⟩
        generalize retSum e R_U 1 (u_of_r r) = r' at hret1 ⊢
        subst hret1; rfl
      exact appendWord_isConcatOf (IsConcatOf.single hW_long_mem) (IsConcatOf.single hloop_mem)
  have hu_blk_len : ∀ o ∈ s_frob, L_long ≤ (u_blk o).1 := by
    intro o ho
    rcases Finset.mem_insert.mp ho with rfl | ho'
    · exact le_rfl
    · rcases Finset.mem_image.mp ho' with ⟨r, _, rfl⟩; dsimp [u_blk]; omega
  have hu_blk_dvd : ∀ o ∈ s_frob, d ∣ (u_blk o).1 := by
    intro o ho
    rcases Finset.mem_insert.mp ho with rfl | ho'
    · exact hL_long_dvd
    · rcases Finset.mem_image.mp ho' with ⟨r, hr, rfl⟩
      exact dvd_add hL_long_dvd (Finset.gcd_dvd (f := id) hr)
  have hu_blk_gcd : s_frob.gcd (fun o => (u_blk o).1) = d := by
    refine Nat.dvd_antisymm ?_ (Finset.dvd_gcd hu_blk_dvd)
    refine Finset.dvd_gcd fun r hr => ?_
    have h1 : s_frob.gcd (fun o => (u_blk o).1) ∣ L_long :=
      Finset.gcd_dvd (f := fun o => (u_blk o).1) (Finset.mem_insert_self none _)
    have h2 : s_frob.gcd (fun o => (u_blk o).1) ∣ L_long + r :=
      Finset.gcd_dvd (f := fun o => (u_blk o).1)
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem some hr))
    exact (Nat.dvd_add_right h1).mp h2
  have hu_blk_good : ∀ o ∈ s_frob, ∀ L ≤ K, ∀ w : Fin L → (Fin K → Bool),
      |subwordFreq (u_blk o).2 w - target L w| ≤ err' / 2 := by
    intro o ho L hL w
    rcases Finset.mem_insert.mp ho with rfl | ho'
    · linarith [hW_long_unif L hL w]
    · rcases Finset.mem_image.mp ho' with ⟨r, hr, rfl⟩
      have hrep := abs_subwordFreq_rep_append_sub_le hL_long_pos Nat.one_pos
        (show L_long + r = 1 * L_long + r by omega) W_long
        (appendWord W_long (itineraryWord e π₀ r (u_of_r r)))
        (fun q hq t => by
          have hq0 : q = 0 := by omega
          subst hq0
          simp only [appendWord, zero_mul, zero_add, t.2, ↓reduceDIte]) w
      have hr_le : r ≤ rMax := Finset.le_sup (f := id) hr
      have hL_posR : (0 : ℝ) < (L_long : ℝ) := Nat.cast_pos.mpr hL_long_pos
      have h1 : (L : ℝ) / (L_long : ℝ) ≤ (K : ℝ) / (L_long : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hL) hL_posR.le
      have h2 : (r : ℝ) / ((L_long + r : ℕ) : ℝ) ≤ (rMax : ℝ) / (L_long : ℝ) := by
        calc (r : ℝ) / ((L_long + r : ℕ) : ℝ)
            ≤ (r : ℝ) / (L_long : ℝ) := by
              refine div_le_div_of_nonneg_left (Nat.cast_nonneg r) hL_posR ?_
              exact_mod_cast Nat.le_add_right L_long r
          _ ≤ (rMax : ℝ) / (L_long : ℝ) :=
              div_le_div_of_nonneg_right (by exact_mod_cast hr_le) hL_posR.le
      have h3 : (K : ℝ) / (L_long : ℝ) + (rMax : ℝ) / (L_long : ℝ) ≤ err' / 8 := by
        rw [← add_div, ← Nat.cast_add]; exact hL_long_err
      have h4 := hW_long_unif L hL w
      have htri : |subwordFreq (u_blk (some r)).2 w - target L w| ≤
          |subwordFreq (u_blk (some r)).2 w - subwordFreq W_long w| +
          |subwordFreq W_long w - target L w| := abs_sub_le _ _ _
      dsimp only [u_blk] at htri ⊢
      linarith
  obtain ⟨F, hF_pos, hF_frob⟩ := exists_frobenius_word_of_gcd_good_blocks
    s_frob u_blk d K L_long target (err' / 2) hd_pos hL_long_pos (by linarith)
    (fun L _ w => htarget_b L w) hu_blk_len hu_blk_dvd hu_blk_gcd hu_blk_good
  have hK_over_L : (K : ℝ) / (L_long : ℝ) ≤ err' / 8 := by
    have hL_posR : (0 : ℝ) < (L_long : ℝ) := Nat.cast_pos.mpr hL_long_pos
    calc (K : ℝ) / (L_long : ℝ)
        ≤ ((K + rMax : ℕ) : ℝ) / (L_long : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_add_right K rMax) hL_posR.le
      _ ≤ err' / 8 := hL_long_err
  -- 3. Choose `H_cut`, `N_cut`, `M`, `H_good`
  let δ' : ℝ≥0∞ := min δ_piece 1
  have hδ'_pos : 0 < δ' := lt_min hδ_piece one_pos
  have hδ'_ne_top : δ' ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  have hδ'_le : δ' ≤ δ_piece := min_le_left _ _
  let H_cut : ℕ := (max (max (F * d) hMin') K / d + 1) * d
  have hH_cut_dvd : d ∣ H_cut := dvd_mul_left d _
  have hH_cut_ge_max : max (max (F * d) hMin') K ≤ H_cut := by
    have hdiv := Nat.lt_mul_div_succ (max (max (F * d) hMin') K) hd_pos
    have : (max (max (F * d) hMin') K / d + 1) * d = d * (max (max (F * d) hMin') K / d + 1) :=
      mul_comm _ _
    omega
  have hH_cut_ge_Fd : F * d ≤ H_cut :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hH_cut_ge_max
  have hH_cut_ge_hMin' : hMin' ≤ H_cut :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hH_cut_ge_max
  have hH_cut_ge_K : K ≤ H_cut := le_trans (le_max_right _ _) hH_cut_ge_max
  have hH_cut_pos : 0 < H_cut := lt_of_lt_of_le hK_pos hH_cut_ge_K
  -- Tail truncation `N_cut ≥ 1` via dominated convergence on `∫⁻_{U₀} R_U ∂μ ≤ 1`
  have hR_U_int_ne_top : ∫⁻ u in U₀, (R_U u : ℝ≥0∞) ∂μ ≠ ⊤ := by
    have hcol := (measure_columns_eq_lintegral e μ hmp hU₀_m Subset.rfl hR_U_m hR_U_spec).2
    rw [← hcol]
    exact measure_ne_top μ _
  have hN_cut_ex : ∃ N_cut : ℕ, 1 ≤ N_cut ∧
      ∫⁻ u in U₀ ∩ {u : X | N_cut < R_U u}, (R_U u : ℝ≥0∞) ∂μ ≤ δ' / 6 := by
    let F_tail : ℕ → X → ℝ≥0∞ := fun N =>
      ({u : X | N < R_U u}).indicator (fun u => (R_U u : ℝ≥0∞))
    have hF_meas : ∀ N, Measurable (F_tail N) := fun N =>
      (measurable_from_top.comp hR_U_m).indicator (measurableSet_lt measurable_const hR_U_m)
    have hF_le : ∀ N, F_tail N ≤ᵐ[μ.restrict U₀] fun u => (R_U u : ℝ≥0∞) := fun N =>
      ae_of_all _ fun u => Set.indicator_le_self _ _ u
    have hF_lim : ∀ᵐ u ∂(μ.restrict U₀), Tendsto (fun N => F_tail N u) atTop (𝓝 0) :=
      ae_of_all _ fun u => tendsto_atTop_of_eventually_const (i₀ := R_U u) fun N hN => by
        have hnot : u ∉ {x : X | N < R_U x} := by simp only [mem_ofPred_eq]; omega
        simp only [F_tail, Set.indicator_of_notMem hnot]
    have htend := tendsto_lintegral_of_dominated_convergence (fun u => (R_U u : ℝ≥0∞))
      hF_meas hF_le hR_U_int_ne_top hF_lim
    rw [lintegral_zero] at htend
    have hδ6 : (0 : ℝ≥0∞) < δ' / 6 :=
      ENNReal.div_pos hδ'_pos.ne' (by norm_num)
    rcases ENNReal.tendsto_atTop_zero.mp htend (δ' / 6) hδ6 with ⟨N₀, hN₀⟩
    refine ⟨max N₀ 1, le_max_right _ _, ?_⟩
    have hspec := hN₀ (max N₀ 1) (le_max_left _ _)
    have heq_int : ∫⁻ u in U₀ ∩ {u : X | max N₀ 1 < R_U u}, (R_U u : ℝ≥0∞) ∂μ =
        ∫⁻ u in U₀, F_tail (max N₀ 1) u ∂μ := by
      have hset : MeasurableSet {u : X | max N₀ 1 < R_U u} :=
        measurableSet_lt measurable_const hR_U_m
      rw [Set.inter_comm, ← Measure.restrict_restrict hset, ← lintegral_indicator hset]
    rw [heq_int]
    exact hspec
  rcases hN_cut_ex with ⟨N_cut, hN_cut_pos, hN_cut_bound⟩
  -- Uniform convergence set `G_M`
  let G_set : ℕ → Set X := fun M =>
    D ∩ ⋂ (W : ℕ) (_ : M ≤ W), ⋂ (L : Fin (K + 1)), ⋂ (w : Fin L.1 → (Fin K → Bool)),
      {x : X | |subwordFreq (itineraryWord e π₀ W x) w - target L.1 w| ≤ err'}
  have hG_m : ∀ M, MeasurableSet (G_set M) := fun M => by
    refine hD_m.inter (MeasurableSet.iInter fun W => MeasurableSet.iInter fun _ =>
      MeasurableSet.iInter fun L => MeasurableSet.iInter fun w => ?_)
    have h_it : Measurable (fun x => itineraryWord e π₀ W x) :=
      measurable_itineraryWord e hπ₀_m W
    have h_fn : Measurable (fun x => |subwordFreq (itineraryWord e π₀ W x) w - target L.1 w|) :=
      (Measurable.of_discrete (f := fun u : Fin W → (Fin K → Bool) =>
        |subwordFreq u w - target L.1 w|)).comp h_it
    exact measurableSet_le h_fn measurable_const
  have hG_mono : Monotone G_set := fun M₁ M₂ hle x hx => by
    refine ⟨hx.1, ?_⟩
    simp only [G_set, mem_inter_iff, mem_iInter, mem_ofPred_eq] at hx ⊢
    intro W hW L w
    exact hx.2 W (le_trans hle hW) L w
  have hG_iUnion : ⋃ M : ℕ, G_set M = D := by
    ext x
    simp only [mem_iUnion]
    constructor
    · rintro ⟨_, hx⟩; exact hx.1
    · intro hxD
      have hWx : ∀ q : Σ L : Fin (K + 1), Fin L.1 → (Fin K → Bool),
          ∃ W₀ : ℕ, ∀ W ≥ W₀,
            |subwordFreq (itineraryWord e π₀ W x) q.2 - target q.1.1 q.2| ≤ err' / 4 := fun q =>
        hD_unif x hxD q.1.1 (Nat.lt_succ_iff.mp q.1.2) q.2
      choose Wx hWx using hWx
      refine ⟨allW.sup Wx, hxD, ?_⟩
      simp only [mem_iInter, mem_ofPred_eq]
      intro W hW L w
      let q : Σ L : Fin (K + 1), Fin L.1 → (Fin K → Bool) := ⟨L, w⟩
      have h1 := hWx q W (le_trans (Finset.le_sup (f := Wx) (Finset.mem_univ q)) hW)
      linarith
  have hM_ex : ∃ M : ℕ, H_cut ≤ M ∧ (N_cut : ℝ≥0∞) * μ (D \ G_set M) ≤ δ' / 12 := by
    have hanti : Antitone (fun M => D \ G_set M) := fun M₁ M₂ hle =>
      Set.sdiff_subset_sdiff_right (hG_mono hle)
    have hinter_emp : ⋂ M : ℕ, (D \ G_set M) = ∅ := by
      ext x; simp only [mem_iInter, Set.mem_sdiff, mem_empty_iff_false, iff_false]
      intro h
      by_cases hxD : x ∈ D
      · rw [← hG_iUnion] at hxD
        rcases mem_iUnion.mp hxD with ⟨M, hM⟩
        exact (h M).2 hM
      · exact hxD (h 0).1
    have htend : Tendsto (fun M => μ (D \ G_set M)) atTop (𝓝 0) := by
      have h := tendsto_measure_iInter_atTop (fun M => (hD_m.diff (hG_m M)).nullMeasurableSet)
        hanti ⟨0, measure_ne_top μ _⟩
      rwa [hinter_emp, measure_empty] at h
    have hmul : Tendsto (fun M => (N_cut : ℝ≥0∞) * μ (D \ G_set M)) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul htend (Or.inr (ENNReal.natCast_ne_top N_cut))
    have hδ12 : (0 : ℝ≥0∞) < δ' / 12 := ENNReal.div_pos hδ'_pos.ne' (by norm_num)
    rcases ENNReal.tendsto_atTop_zero.mp hmul (δ' / 12) hδ12 with ⟨M₀, hM₀⟩
    exact ⟨max M₀ H_cut, le_max_right _ _, hM₀ (max M₀ H_cut) (le_max_left _ _)⟩
  rcases hM_ex with ⟨M, hM_ge_H, hM_bound⟩
  have hM_pos : 1 ≤ M := le_trans hH_cut_pos hM_ge_H
  -- Choose `H_good ≥ 2 * H_cut` controlling `retSum e R_U (M + 1)`
  have hH_good_ex : ∃ H_good : ℕ, 2 * H_cut ≤ H_good ∧
      (N_cut : ℝ≥0∞) * μ (U₀ ∩ {u : X | H_good < retSum e R_U (M + 1) u}) ≤ δ' / 12 := by
    let Tall : ℕ → Set X := fun H => U₀ ∩ {u : X | H < retSum e R_U (M + 1) u}
    have hTall_m : ∀ H, MeasurableSet (Tall H) := fun H =>
      hU₀_m.inter (measurableSet_lt measurable_const (measurable_retSum e hR_U_m (M + 1)))
    have hTall_anti : Antitone Tall := fun H₁ H₂ hle u ⟨hu, hlt⟩ =>
      ⟨hu, lt_of_le_of_lt hle hlt⟩
    have hTall_emp : ⋂ H : ℕ, Tall H = ∅ := by
      ext u; simp only [Tall, mem_iInter, mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false,
        iff_false]
      intro h; exact lt_irrefl _ (h (retSum e R_U (M + 1) u)).2
    have htend : Tendsto (fun H => μ (Tall H)) atTop (𝓝 0) := by
      have h := tendsto_measure_iInter_atTop (fun H => (hTall_m H).nullMeasurableSet)
        hTall_anti ⟨0, measure_ne_top μ _⟩
      rwa [hTall_emp, measure_empty] at h
    have hmul : Tendsto (fun H => (N_cut : ℝ≥0∞) * μ (Tall H)) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul htend (Or.inr (ENNReal.natCast_ne_top N_cut))
    have hδ12 : (0 : ℝ≥0∞) < δ' / 12 := ENNReal.div_pos hδ'_pos.ne' (by norm_num)
    rcases ENNReal.tendsto_atTop_zero.mp hmul (δ' / 12) hδ12 with ⟨H₀, hH₀⟩
    exact ⟨max H₀ (2 * H_cut), le_max_right _ _, hH₀ (max H₀ (2 * H_cut)) (le_max_left _ _)⟩
  rcases hH_good_ex with ⟨H_good, hH_good_ge, hH_good_bound⟩
  -- 4. Alpern `(M, M + 1)` lift on `(D, U₀, R_U)`
  let Bad : Set X := (G_set M)ᶜ ∪ {u : X | H_good < retSum e R_U (M + 1) u}
  have hBad_m : MeasurableSet Bad :=
    (hG_m M).compl.union (measurableSet_lt measurable_const (measurable_retSum e hR_U_m (M + 1)))
  obtain ⟨E_new, B_new, hStep, ret_new,
      hE_new_sub, hE_new_m, hE_new_fwd, hE_new_bwd, hE_diff0, hE_new_pos,
      hB_new_sub, hB_new_m, _, hhStep_m, hret_new_m, hstep_ret,
      hret_new_spec, hE_new_cov, hpigeon⟩ :=
    exists_alpern_lifted_cell_of_induced e μ hmp haper hD_m hD_fwd hD_bwd hD_pos
      hU₀_m (fun x hx => (hU₀_sub hx).2) hR_U_m (fun u hu => le_trans hK_pos (hR_U_min u hu))
      hR_U_spec hU₀_cov M hM_pos Bad hBad_m N_cut
  have hhStep_val : ∀ b ∈ B_new, hStep b = M ∨ hStep b = M + 1 := fun b hb => (hstep_ret b hb).1
  have hret_new_eq : ∀ b ∈ B_new, ret_new b = retSum e R_U (hStep b) b :=
    fun b hb => (hstep_ret b hb).2
  -- Derive strict bad-column measure bound `∫⁻_{B_new ∩ Bad} ret_new ∂μ < δ_piece`
  have hbad_int_lt : ∫⁻ b in B_new ∩ Bad, (ret_new b : ℝ≥0∞) ∂μ < δ_piece := by
    have hBad_split : U₀ ∩ Bad ⊆
        (D \ G_set M) ∪ (U₀ ∩ {u : X | H_good < retSum e R_U (M + 1) u}) := by
      intro u ⟨hu, hbu⟩
      rcases hbu with hnotG | htall
      · exact Or.inl ⟨(hU₀_sub hu).2, hnotG⟩
      · exact Or.inr ⟨hu, htall⟩
    have hN_Bad : (N_cut : ℝ≥0∞) * μ (U₀ ∩ Bad) ≤ δ' / 6 := by
      have h1 : μ (U₀ ∩ Bad) ≤ μ (D \ G_set M) +
          μ (U₀ ∩ {u : X | H_good < retSum e R_U (M + 1) u}) :=
        (measure_mono hBad_split).trans (measure_union_le _ _)
      calc (N_cut : ℝ≥0∞) * μ (U₀ ∩ Bad)
          ≤ (N_cut : ℝ≥0∞) * (μ (D \ G_set M) +
              μ (U₀ ∩ {u : X | H_good < retSum e R_U (M + 1) u})) := by gcongr
        _ = (N_cut : ℝ≥0∞) * μ (D \ G_set M) +
            (N_cut : ℝ≥0∞) * μ (U₀ ∩ {u : X | H_good < retSum e R_U (M + 1) u}) := mul_add _ _ _
        _ ≤ δ' / 12 + δ' / 12 := add_le_add hM_bound hH_good_bound
        _ = δ' / 6 := by
              rw [← ENNReal.add_div, ← two_mul]
              have h12 : (12 : ℝ≥0∞) = 2 * 6 := by norm_num
              rw [h12, ENNReal.mul_div_mul_left _ _ (by norm_num) (by norm_num)]
    have hsum_le : (N_cut : ℝ≥0∞) * μ (U₀ ∩ Bad) +
        ∫⁻ u in U₀ ∩ {u : X | N_cut < R_U u}, (R_U u : ℝ≥0∞) ∂μ ≤ δ' / 3 := by
      calc (N_cut : ℝ≥0∞) * μ (U₀ ∩ Bad) +
              ∫⁻ u in U₀ ∩ {u : X | N_cut < R_U u}, (R_U u : ℝ≥0∞) ∂μ
          ≤ δ' / 6 + δ' / 6 := add_le_add hN_Bad hN_cut_bound
        _ = δ' / 3 := by
              rw [← ENNReal.add_div, ← two_mul]
              have h6 : (6 : ℝ≥0∞) = 2 * 3 := by norm_num
              rw [h6, ENNReal.mul_div_mul_left _ _ (by norm_num) (by norm_num)]
    have hM1_le : ((M + 1 : ℕ) : ℝ≥0∞) ≤ (M : ℝ≥0∞) * 2 := by
      have : M + 1 ≤ M * 2 := by omega
      exact_mod_cast this
    have hM_mul_le : (M : ℝ≥0∞) * ∫⁻ b in B_new ∩ Bad, (ret_new b : ℝ≥0∞) ∂μ ≤
        (M : ℝ≥0∞) * (2 * (δ' / 3)) := by
      calc (M : ℝ≥0∞) * ∫⁻ b in B_new ∩ Bad, (ret_new b : ℝ≥0∞) ∂μ
          ≤ ((M + 1 : ℕ) : ℝ≥0∞) * ((N_cut : ℝ≥0∞) * μ (U₀ ∩ Bad) +
              ∫⁻ u in U₀ ∩ {u : X | N_cut < R_U u}, (R_U u : ℝ≥0∞) ∂μ) := hpigeon
        _ ≤ ((M : ℝ≥0∞) * 2) * (δ' / 3) := mul_le_mul' hM1_le hsum_le
        _ = (M : ℝ≥0∞) * (2 * (δ' / 3)) := mul_assoc _ _ _
    have hM0 : (M : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
    have hI_le : ∫⁻ b in B_new ∩ Bad, (ret_new b : ℝ≥0∞) ∂μ ≤ 2 * (δ' / 3) :=
      (ENNReal.mul_le_mul_iff_right hM0 (ENNReal.natCast_ne_top M)).mp hM_mul_le
    have h23_lt : 2 * (δ' / 3) < δ' := by
      have h3 : (3 : ℝ≥0∞) ≠ 0 := by norm_num
      have h3t : (3 : ℝ≥0∞) ≠ ⊤ := by norm_num
      have hδ'3 : δ' / 3 ≠ 0 := (ENNReal.div_pos hδ'_pos.ne' h3t).ne'
      have hδ'3t : δ' / 3 ≠ ⊤ := ENNReal.div_ne_top hδ'_ne_top h3
      calc 2 * (δ' / 3) = (δ' / 3) * 2 := mul_comm _ _
        _ < (δ' / 3) * 3 := ENNReal.mul_lt_mul_right hδ'3 hδ'3t (show (2 : ℝ≥0∞) < 3 by norm_num)
        _ = δ' := ENNReal.div_mul_cancel h3 h3t
    exact lt_of_le_of_lt hI_le (lt_of_lt_of_le h23_lt hδ'_le)
  -- Basic properties of `ret_new` on `B_new`
  have hret_new_ge_H : ∀ b ∈ B_new, H_cut ≤ ret_new b := fun b hb => by
    rw [hret_new_eq b hb]
    have hstep_ge : M ≤ hStep b := by rcases hhStep_val b hb with h | h <;> omega
    have h1 := retSum_ge_mul (fun x hx => (hR_U_spec x hx).1) hR_U_min (hStep b) b (hB_new_sub hb).1
    nlinarith
  have hret_new_ge_M : ∀ b ∈ B_new, M ≤ ret_new b := fun b hb => by
    rw [hret_new_eq b hb]
    have hstep_ge : M ≤ hStep b := by rcases hhStep_val b hb with h | h <;> omega
    have h1 := retSum_ge_mul (fun x hx => (hR_U_spec x hx).1) hR_U_min (hStep b) b (hB_new_sub hb).1
    nlinarith
  have hret_new_dvd : ∀ b ∈ B_new, d ∣ ret_new b := fun b hb => by
    rw [hret_new_eq b hb]
    exact dvd_retSum e (fun x hx => (hR_U_spec x hx).1) hP₀_dvd (hStep b) b (hB_new_sub hb).1
  have hret_new_good_le : ∀ b ∈ B_new \ Bad, ret_new b ≤ H_good := fun b ⟨hb, hnotBad⟩ => by
    have hnotTall : ¬ H_good < retSum e R_U (M + 1) b := fun ht => hnotBad (Or.inr ht)
    rw [hret_new_eq b hb]
    rcases hhStep_val b hb with hM0 | hM1
    · rw [hM0]
      have hle : retSum e R_U M b ≤ retSum e R_U (M + 1) b := by
        rw [retSum_add]; exact Nat.le_add_right _ _
      omega
    · rw [hM1]; omega
  -- 5. Chop bad columns into sub-columns of lengths in `[H_cut, 2 * H_cut)` divisible by `d`
  let B_good : Set X := B_new \ Bad
  let B_bad : Set X := B_new ∩ Bad
  have hB_good_m : MeasurableSet B_good := hB_new_m.diff hBad_m
  have hB_bad_m : MeasurableSet B_bad := hB_new_m.inter hBad_m
  obtain ⟨B_fin, ret_fin, hB_fin_m, hB_good_sub, hB_fin_sub_E, hB_fin_pos,
      hret_fin_m, hret_fin_good, hret_fin_bounds, hret_fin_dvd, hret_fin_spec, hE_fin_cov⟩ :=
    chop_bad_columns e μ hmp hH_cut_pos hH_good_ge hH_cut_dvd hE_new_fwd hE_new_pos
      hB_new_m (fun b hb => (hB_new_sub hb).2) hBad_m hret_new_m hret_new_ge_H hret_new_dvd
      hret_new_good_le hret_new_spec hE_new_cov
  -- 6. Paint good columns with `π₀` and chopped bad sub-columns with Frobenius words
  let frobOfLen : ∀ R : ℕ, Fin R → (Fin K → Bool) := fun R =>
    if h : F * d ≤ R ∧ d ∣ R then (hF_frob R h.1 h.2).choose else fun _ _ => false
  have hfrob_spec : ∀ R : ℕ, F * d ≤ R → d ∣ R →
      IsConcatOf ((fun o => u_blk o) '' (s_frob : Set (Option ℕ))) (frobOfLen R) ∧
      ∀ L ≤ K, ∀ w : Fin L → (Fin K → Bool),
        |subwordFreq (frobOfLen R) w - target L w| ≤ err' / 2 + (K : ℝ) / (L_long : ℝ) := by
    intro R hR hRd
    simp only [frobOfLen, hR, hRd, and_self, ↓reduceDIte]
    exact (hF_frob R hR hRd).choose_spec
  let colWord : ∀ b : X, Fin (ret_fin b) → (Fin K → Bool) := fun b =>
    if b ∈ B_good then itineraryWord e π₀ (ret_fin b) b else frobOfLen (ret_fin b)
  let paint : X → ℕ → (Fin K → Bool) := fun x k =>
    if h : k < ret_fin x then colWord x ⟨k, h⟩ else fun _ => false
  have hcolWord_m : ∀ k : ℕ, Measurable (fun x : X => paint x k) := fun k => by
    let g_frob : ℕ → (Fin K → Bool) := fun r =>
      if h : k < r then frobOfLen r ⟨k, h⟩ else fun _ => false
    have heq : (fun x : X => paint x k) =
        fun x => if x ∈ B_good then
          (if k < ret_fin x then π₀ (e^[k] x) else fun _ => false)
        else g_frob (ret_fin x) := by
      funext x
      by_cases hxg : x ∈ B_good <;> by_cases hlt : k < ret_fin x
      · simp only [paint, colWord, hxg, hlt, ↓reduceIte, ↓reduceDIte]; rfl
      · simp only [paint, hxg, hlt, ↓reduceIte, ↓reduceDIte]; rfl
      · simp only [paint, colWord, g_frob, hxg, hlt, ↓reduceIte, ↓reduceDIte]
      · simp only [paint, g_frob, hxg, hlt, ↓reduceIte, ↓reduceDIte]
    rw [heq]
    refine Measurable.ite hB_good_m
      (Measurable.ite (measurableSet_lt measurable_const hret_fin_m)
        (hπ₀_m.comp (measurable_iterate_eqv e k)) measurable_const)
      ((Measurable.of_discrete (f := g_frob)).comp hret_fin_m)
  obtain ⟨π, hπ_m, hπ_paint, _⟩ := exists_base_tower_painting e hE_new_m hE_new_fwd
    hB_fin_m hB_fin_sub_E hret_fin_m hret_fin_spec hE_fin_cov (fun _ => false) paint hcolWord_m
  have hπ_col : ∀ b ∈ B_fin, ∀ t : Fin (ret_fin b), π (e^[t.1] b) = colWord b t := fun b hb t => by
    rw [hπ_paint b hb t.1 t.2]
    simp only [paint, t.2, ↓reduceDIte]
  -- Every column of `(B_fin, ret_fin, π)` is in `IsConcatOf 𝒲_good`!
  have hcol_in_𝒲 : ∀ b ∈ B_fin, IsConcatOf 𝒲_good (itineraryWord e π (ret_fin b) b) := by
    intro b hb
    have hEq : itineraryWord e π (ret_fin b) b = colWord b := funext fun t => hπ_col b hb t
    rw [hEq]
    by_cases hbg : b ∈ B_good
    · simp only [colWord, hbg, ↓reduceIte]
      have hlen_eq : ret_fin b = retSum e R_U (hStep b) b := by
        rw [hret_fin_good b hbg, hret_new_eq b hbg.1]
      have hstep_pos : 1 ≤ hStep b := by rcases hhStep_val b hbg.1 with h | h <;> omega
      refine IsConcatOf.single ⟨b, (hB_new_sub hbg.1).1, hStep b, hstep_pos, ?_⟩
      generalize retSum e R_U (hStep b) b = r' at hlen_eq ⊢
      subst hlen_eq; rfl
    · simp only [colWord, hbg, ↓reduceIte]
      have hF_le : F * d ≤ ret_fin b := le_trans hH_cut_ge_Fd (hret_fin_bounds b hb).1
      have hcat := (hfrob_spec (ret_fin b) hF_le (hret_fin_dvd b hb)).1
      refine isConcatOf_trans ?_ hcat
      rintro p ⟨o, ho, rfl⟩
      exact hu_blk_concat o ho
  -- Verify `column_uniform` for `(B_fin, ret_fin, π)`
  have hcol_unif : ∀ b ∈ B_fin, ∀ L ≤ K, ∀ w : Fin L → (Fin K → Bool),
      |subwordFreq (itineraryWord e π (ret_fin b) b) w - target L w| ≤ err' := by
    intro b hb L hL w
    have hEq : itineraryWord e π (ret_fin b) b = colWord b := funext fun t => hπ_col b hb t
    rw [hEq]
    by_cases hbg : b ∈ B_good
    · simp only [colWord, hbg, ↓reduceIte]
      have hbG : b ∈ G_set M := not_not.mp fun hnot => hbg.2 (Or.inl hnot)
      have hgeM : M ≤ ret_fin b := by rw [hret_fin_good b hbg]; exact hret_new_ge_M b hbg.1
      have hG_at := (mem_iInter.mp (mem_iInter.mp (mem_iInter.mp
        (mem_iInter.mp hbG.2 (ret_fin b)) hgeM) ⟨L, Nat.lt_succ_of_le hL⟩) w)
      exact hG_at
    · simp only [colWord, hbg, ↓reduceIte]
      have hF_le : F * d ≤ ret_fin b := le_trans hH_cut_ge_Fd (hret_fin_bounds b hb).1
      have h1 := (hfrob_spec (ret_fin b) hF_le (hret_fin_dvd b hb)).2 L hL w
      linarith
  -- Verify `μ {x ∈ E_new | π x ≠ π₀ x} < δ_piece`
  have hdiff_lt : μ {x ∈ E_new | π x ≠ π₀ x} < δ_piece := by
    have hsub : {x ∈ E_new | π x ≠ π₀ x} ⊆
        ⋃ b ∈ B_bad, ⋃ k ∈ Finset.range (ret_new b), {(e : X → X)^[k] b} := by
      intro x ⟨hxE, hne⟩
      rcases hE_new_cov x hxE with ⟨b, hb, k, hk, rfl⟩
      by_cases hbad : b ∈ Bad
      · exact mem_iUnion.mpr ⟨b, mem_iUnion.mpr ⟨⟨hb, hbad⟩,
          mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨Finset.mem_range.mpr hk, rfl⟩⟩⟩⟩
      · exfalso
        have hbg : b ∈ B_good := ⟨hb, hbad⟩
        have hk' : k < ret_fin b := by rwa [hret_fin_good b hbg]
        have heq := hπ_col b (hB_good_sub hbg) ⟨k, hk'⟩
        simp only [colWord, hbg, ↓reduceIte] at heq
        exact hne heq
    have hmeas_bad := (measure_columns_eq_lintegral e μ hmp hB_bad_m
      (fun b hb => hb.1) hret_new_m hret_new_spec).2
    exact lt_of_le_of_lt ((measure_mono hsub).trans hmeas_bad.le) hbad_int_lt
  -- Assemble the `HTowerCell e μ (n + 1)`
  let C : HTowerCell e μ (n + 1) := {
    cell := E_new
    measurableSet_cell := hE_new_m
    mapsTo_cell := hE_new_fwd
    mapsTo_symm_cell := hE_new_bwd
    measure_cell_pos := hE_new_pos
    base := B_fin
    measurableSet_base := hB_fin_m
    base_subset_cell := hB_fin_sub_E
    measure_base_pos := hB_fin_pos
    hMin := H_cut
    hMax := H_good
    hMin_pos := hH_cut_pos
    hMin_le_hMax := by omega
    ret := ret_fin
    measurable_ret := hret_fin_m
    ret_bounds := hret_fin_bounds
    ret_spec := hret_fin_spec
    cell_covered := hE_fin_cov
    part := π
    measurable_part := hπ_m
    targetFreq := target
    targetFreq_bounds := htarget_b
    errBound := err'
    errBound_pos := herr'
    minFreq := minF
    minFreq_pos := hminF
    column_uniform := hcol_unif
    concat_pos_targetFreq := fun {N} v hv L hL w hw => by
      have hv_good : IsConcatOf 𝒲_good v := by
        refine isConcatOf_trans ?_ hv
        rintro p ⟨b, hb, rfl⟩
        exact hcol_in_𝒲 b hb
      exact subword_allowed_of_isConcatOf_boundarySynced pref suff 𝒲_good
        (fun L' w' => minF ≤ target L' w') h𝒲_bd h𝒲_ok hseam_ok v hv_good hL w hw
  }
  refine ⟨C, hE_new_sub, hE_diff0, hH_cut_ge_hMin', le_rfl, le_rfl, hdiff_lt, fun b hb => ?_⟩
  have h1 := isConcatOf_map Fin.init (hcol_in_𝒲 b hb)
  refine isConcatOf_trans ?_ h1
  rintro q ⟨p, hp, rfl⟩
  exact h𝒲_init p hp

end GoodPieceUpgrade

end PaperLib.Dynamics.Ergodic.JewettKriegerFdn.HanselPieceUpgrade
