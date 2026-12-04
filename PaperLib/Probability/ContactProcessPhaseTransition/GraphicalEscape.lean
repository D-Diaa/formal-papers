module

public import PaperLib.Probability.ContactProcessPhaseTransition.BgMarkov
public import PaperLib.Probability.ContactProcessPhaseTransition.PhaseTransition

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Finite-Horizon Escape Tail Bounds on $\mathbb{Z}^d$

This module under standard Lean axioms proves a super-exponential finite-horizon escape
probability bound for the
canonical Harris graphical contact process on `SimpleGraph.intLatticeGraph d`:

1. **Loop erasure for chronological arrow chains**: any open path in `[s, t]` yields a
   vertex-distinct (`List.Nodup`) adjacent chain of active transmission arrows in `[s, t]`.
2. **Factorial bound along simple walks**: for any vertex-distinct walk `xs` of `k` steps
   (`xs.length = k + 1`), the probability of a chronological arrow chain along `xs` in `[0, T]`
   is at most `(rate * T)^k / k!`.
3. **Escape tail and finite-box localization**: starting from `intLInfBall 0 m`, the probability
   of reaching `ℓ_∞`-distance `L` within `[0, T]` is at most
   `|B(0, m)| * (2 d * rate * T)^(L - m) / (L - m)! → 0` as `L → ∞`, and on the complement of
   escaping to distance `L + 1`, all open paths from `B(0, m)` up to time `T` remain inside the
   induced finite box `G[B(0, L)]`.

## Main declarations

* `ProbabilityTheory.contactGraphicalMeasure_real_escape_intLInfBall_le`
* `ProbabilityTheory.tendsto_escape_intLInfBall_zero`
* `ProbabilityTheory.hasOpenPath_induce_intLInfBall_iff_of_not_escape`
-/

@[expose] public section

noncomputable section

open Combinatorics.Grid Filter MeasureTheory SimpleGraph
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

section EscapeBound

/-- Existence of a chronological active-arrow chain along a vertex list `xs` in `[s, t]`. -/
private def HasWalkArrowChain {V : Type*} (ω : ContactGraphicalSample V) (rate : ℝ) :
    List V → ℝ → ℝ → Prop
  | [], s, t => s ≤ t
  | [_], s, t => s ≤ t
  | u :: v :: rest, s, t =>
      ∃ n : ℕ, streamArrival rate n (ω (.inr (u, v))) ∈ Set.Icc s t ∧
        HasWalkArrowChain ω rate (v :: rest) (streamArrival rate n (ω (.inr (u, v)))) t

private lemma measurableSet_hasWalkArrowChain_comp {V α : Type*} [MeasurableSpace α] (rate : ℝ) :
    ∀ (xs : List V) {φ : α → ContactGraphicalSample V} {fs ft : α → ℝ},
      Measurable φ → Measurable fs → Measurable ft →
      MeasurableSet {a | HasWalkArrowChain (φ a) rate xs (fs a) (ft a)}
  | [], _, _, _, _, hfs, hft => measurableSet_le hfs hft
  | [_], _, _, _, _, hfs, hft => measurableSet_le hfs hft
  | u :: v :: rest, φ, fs, ft, hφ, hfs, hft => by
    let m (n : ℕ) (a : α) : ℝ := streamArrival rate n (φ a (.inr (u, v)))
    have hm (n : ℕ) : Measurable (m n) :=
      (measurable_streamArrival rate n).comp ((measurable_pi_apply _).comp hφ)
    rw [show {a | HasWalkArrowChain (φ a) rate (u :: v :: rest) (fs a) (ft a)} =
        ⋃ n : ℕ, ({a | fs a ≤ m n a} ∩ {a | m n a ≤ ft a}) ∩
          {a | HasWalkArrowChain (φ a) rate (v :: rest) (m n a) (ft a)} from by
      ext a; simp [HasWalkArrowChain, m, Set.mem_Icc]]
    exact MeasurableSet.iUnion fun n ↦
      ((measurableSet_le hfs (hm n)).inter (measurableSet_le (hm n) hft)).inter
        (measurableSet_hasWalkArrowChain_comp rate (v :: rest) hφ (hm n) hft)

private lemma hasWalkArrowChain_mono {V : Type*} {ω : ContactGraphicalSample V} {rate : ℝ} :
    ∀ {xs : List V} {s₁ s₂ t₁ t₂ : ℝ}, s₂ ≤ s₁ → t₁ ≤ t₂ →
      HasWalkArrowChain ω rate xs s₁ t₁ → HasWalkArrowChain ω rate xs s₂ t₂
  | [], _, _, _, _, hs, ht, h => hs.trans (h.trans ht)
  | [_], _, _, _, _, hs, ht, h => hs.trans (h.trans ht)
  | _ :: _ :: _, _, _, _, _, hs, ht, ⟨n, ⟨h1, h2⟩, hr⟩ =>
      ⟨n, ⟨hs.trans h1, h2.trans ht⟩, hasWalkArrowChain_mono le_rfl ht hr⟩

private lemma hasWalkArrowChain_le {V : Type*} {ω : ContactGraphicalSample V} {rate : ℝ} :
    ∀ {xs : List V} {s t : ℝ}, HasWalkArrowChain ω rate xs s t → s ≤ t
  | [], _, _, h => h
  | [_], _, _, h => h
  | _ :: _ :: _, _, _, ⟨_, ⟨h1, h2⟩, _⟩ => h1.trans h2

private lemma hasWalkArrowChain_take {V : Type*} {ω : ContactGraphicalSample V} {rate : ℝ} :
    ∀ (k : ℕ) {xs : List V} {s t : ℝ},
      HasWalkArrowChain ω rate xs s t → HasWalkArrowChain ω rate (xs.take k) s t
  | 0, _, _, _, h => hasWalkArrowChain_le h
  | 1, [], _, _, h => h
  | 1, _ :: _, _, _, h => hasWalkArrowChain_le h
  | _ + 2, [], _, _, h => h
  | _ + 2, [_], _, _, h => h
  | k + 2, _ :: _ :: _, _, _, ⟨n, hmem, hrest⟩ =>
      ⟨n, hmem, hasWalkArrowChain_take (k + 1) hrest⟩

private lemma exists_nodup_hasWalkArrowChain_of_hasOpenPath {V : Type*} {G : SimpleGraph V}
    {ω : ContactGraphicalSample V} {rate : ℝ} {s t : ℝ} {u v : V}
    (hp : (canonicalHarrisEnv rate ω).HasOpenPath G rate s u t v) :
    ∃ xs : List V, xs.Nodup ∧ xs.head? = some u ∧ xs.getLast? = some v ∧
      xs.IsChain G.Adj ∧ HasWalkArrowChain ω rate xs s t := by
  classical
  have hraw : ∃ xs : List V, xs.head? = some u ∧ xs.getLast? = some v ∧
      xs.IsChain G.Adj ∧ HasWalkArrowChain ω rate xs s t := by
    induction hp with
    | @residence _ _ u' hst _ =>
      exact ⟨[u'], rfl, rfl, List.isChain_singleton _, hst⟩
    | @arrowStep s m t u w v hsm hmt _ ha _ ih =>
      obtain ⟨hadj, _, n, hn⟩ := (hasActiveArrow_canonicalHarrisEnv_iff G rate ω u w m).mp ha
      obtain ⟨xs, hhd, hlast, hch, hwalk⟩ := ih
      cases xs with
      | nil => simp at hhd
      | cons w' rest =>
        simp only [List.head?_cons, Option.some.injEq] at hhd
        subst hhd
        refine ⟨u :: w' :: rest, rfl, by simpa using hlast,
          List.isChain_cons_cons.mpr ⟨hadj, hch⟩, n, ⟨hn.symm ▸ hsm, hn.symm ▸ hmt⟩,
          by simpa [hn] using hwalk⟩
  obtain ⟨xs, hhd, hlast, hch, hwalk⟩ := hraw
  have herase : ∀ (m : ℕ) (x : V) (l : List V) (s₁ : ℝ), l.length ≤ m →
      l.head? = some x → l.getLast? = some v → l.IsChain G.Adj →
      HasWalkArrowChain ω rate l s₁ t →
      ∃ ys : List V, ys.Nodup ∧ ys.head? = some x ∧ ys.getLast? = some v ∧
        ys.IsChain G.Adj ∧ HasWalkArrowChain ω rate ys s₁ t ∧ (∀ z ∈ ys, z ∈ l) := by
    intro m
    induction m with
    | zero =>
      intro x l _ hl hhd'; cases l <;> simp at hhd' hl
    | succ m ihm =>
      intro x l s₁ hl hhd' hlst' hch' hwk'
      by_cases hnd' : l.Nodup
      · exact ⟨l, hnd', hhd', hlst', hch', hwk', fun _ h ↦ h⟩
      · cases l with
        | nil => simp at hhd'
        | cons y ly =>
          simp only [List.head?_cons, Option.some.injEq] at hhd'
          subst hhd'
          by_cases hy : y ∈ ly
          · have hskip : ∀ (y₀ : V) (l₂ : List V) (s₂ : ℝ), y ∈ l₂ →
                HasWalkArrowChain ω rate (y₀ :: l₂) s₂ t →
                (y₀ :: l₂).IsChain G.Adj → (y₀ :: l₂).getLast? = some v →
                ∃ l' : List V, l'.length ≤ l₂.length ∧ l'.head? = some y ∧
                  l'.getLast? = some v ∧ l'.IsChain G.Adj ∧
                  HasWalkArrowChain ω rate l' s₂ t ∧ (∀ z ∈ l', z ∈ y₀ :: l₂) := by
              intro y₀ l₂
              induction l₂ generalizing y₀ with
              | nil => intro _ h; simp at h
              | cons c cs ih2 =>
                intro s₂ hmc hwk2 hch2 hlst2
                rcases hwk2 with ⟨k', ⟨hk1, _⟩, hwk2'⟩
                rcases List.mem_cons.mp hmc with rfl | hmc'
                · exact ⟨y :: cs, le_rfl, rfl, by simpa using hlst2,
                    (List.isChain_cons_cons.mp hch2).2,
                    hasWalkArrowChain_mono hk1 le_rfl hwk2',
                    fun z hz ↦ List.mem_cons_of_mem _ hz⟩
                · obtain ⟨l', hll', hhd2, hlst2', hch2', hwk2'', hsub2⟩ :=
                    ih2 c _ hmc' hwk2' (List.isChain_cons_cons.mp hch2).2 (by simpa using hlst2)
                  exact ⟨l', Nat.le_succ_of_le hll', hhd2, hlst2', hch2',
                    hasWalkArrowChain_mono hk1 le_rfl hwk2'',
                    fun z hz ↦ List.mem_cons_of_mem _ (hsub2 z hz)⟩
            obtain ⟨l', hll', hhd2, hlst2, hch2, hwk2, hsub2⟩ :=
              hskip y ly s₁ hy hwk' hch' hlst'
            obtain ⟨ys, hys_nd, hys_hd, hys_lst, hys_ch, hys_wk, hys_sub⟩ :=
              ihm y l' s₁ (by simp at hl; omega) hhd2 hlst2 hch2 hwk2
            exact ⟨ys, hys_nd, hys_hd, hys_lst, hys_ch, hys_wk,
              fun z hz ↦ hsub2 z (hys_sub z hz)⟩
          · cases ly with
            | nil => exact absurd (List.nodup_singleton y) hnd'
            | cons z lz =>
              rcases hwk' with ⟨k', ⟨hk1, hk2⟩, hwk2⟩
              have hch2 := List.isChain_cons_cons.mp hch'
              obtain ⟨ys, hys_nd, hys_hd, hys_lst, hys_ch, hys_wk, hys_sub⟩ :=
                ihm z (z :: lz) _ (by simp only [List.length_cons] at hl ⊢; omega) rfl
                  (by simpa using hlst') hch2.2 hwk2
              cases ys with
              | nil => simp at hys_hd
              | cons z' ys' =>
                simp only [List.head?_cons, Option.some.injEq] at hys_hd
                subst hys_hd
                refine ⟨y :: z' :: ys', List.nodup_cons.mpr ⟨fun hmem ↦
                    hy (hys_sub y hmem), hys_nd⟩, rfl, by simpa using hys_lst,
                  List.isChain_cons_cons.mpr ⟨hch2.1, hys_ch⟩,
                  ⟨k', ⟨hk1, hk2⟩, hys_wk⟩, fun w hw ↦ ?_⟩
                rcases List.mem_cons.mp hw with rfl | hw'
                · exact List.mem_cons_self ..
                · exact List.mem_cons_of_mem _ (hys_sub w hw')
  obtain ⟨ys, h1, h2, h3, h4, h5, _⟩ := herase xs.length u xs s le_rfl hhd hlast hch hwalk
  exact ⟨ys, h1, h2, h3, h4, h5⟩

/-- Law of the first arrival `streamArrival rate 0` under `poissonStreamMeasure` is
`expMeasure rate`. -/
private lemma map_streamArrival_zero {rate : ℝ} (hr : 0 < rate) :
    poissonStreamMeasure.map (streamArrival rate 0) = expMeasure rate := by
  have hae : streamArrival rate 0 =ᵐ[poissonStreamMeasure] fun w ↦ rate⁻¹ * w 0 := by
    filter_upwards [TauCeti.Probability.ae_pos_of_hasLaw_expMeasure
      (hasLaw_poissonStreamMeasure_eval 0)] with w hw
    simp [streamArrival_def, hr, streamPartialSum_succ, streamPartialSum_zero,
      max_eq_left hw.le, div_eq_inv_mul]
  rw [Measure.map_congr hae,
    show (fun w : ℕ → ℝ ↦ rate⁻¹ * w 0) = (rate⁻¹ * ·) ∘ (fun w ↦ w 0) from rfl,
    ← Measure.map_map (measurable_const_mul rate⁻¹) (measurable_pi_apply 0),
    (hasLaw_poissonStreamMeasure_eval 0).map_eq,
    TauCeti.Probability.expMeasure_map_const_mul (inv_pos.mpr hr)]
  simp [div_inv_eq_mul]

/-- Probability bound for a chronological active-arrow chain along a vertex-distinct walk of `k`
steps (`xs.length = k + 1`): `ℙ(HasWalkArrowChain xs 0 T) ≤ (rate * T)^k / k!`. -/
private lemma prob_hasWalkArrowChain_le {V : Type*} [Countable V] {rate : ℝ} (hr : 0 < rate) :
    ∀ (k : ℕ) (xs : List V), xs.Nodup → xs.length = k + 1 → ∀ {T : ℝ}, 0 ≤ T →
      (contactGraphicalMeasure V).real {ω | HasWalkArrowChain ω rate xs 0 T} ≤
        (rate * T) ^ k / (k.factorial : ℝ) := by
  classical
  intro k
  induction k with
  | zero =>
    intro xs _ _ T _
    simp
  | succ k ih =>
    intro xs hnd hlen T hT
    cases xs with
    | nil => simp at hlen
    | cons u rest =>
      cases rest with
      | nil => simp at hlen
      | cons v rs =>
        have hnd_tail : (v :: rs).Nodup := (List.nodup_cons.mp hnd).2
        have hlen_tail : (v :: rs).length = k + 1 := by simpa using hlen
        have hu_not_tail : u ∉ v :: rs := (List.nodup_cons.mp hnd).1
        let e₀ : ContactStreamIndex V := Sum.inr (u, v)
        let tailIdx : Set (ContactStreamIndex V) := {i | i ≠ e₀}
        let μ := contactGraphicalMeasure V
        have hsub : {ω | HasWalkArrowChain ω rate (u :: v :: rs) 0 T} ⊆
            {ω | streamArrival rate 0 (ω e₀) ≤ T ∧
              HasWalkArrowChain ω rate (v :: rs) (streamArrival rate 0 (ω e₀)) T} := by
          intro ω ⟨n, ⟨_, h2⟩, hr'⟩
          have h0_le : streamArrival rate 0 (ω e₀) ≤ streamArrival rate n (ω e₀) :=
            monotone_streamArrival rate (ω e₀) (Nat.zero_le n)
          exact ⟨h0_le.trans h2, hasWalkArrowChain_mono h0_le le_rfl hr'⟩
        have hind_e0 : IndepFun (fun ω : ContactGraphicalSample V ↦ streamArrival rate 0 (ω e₀))
            (fun ω (i : tailIdx) ↦ ω i.1) μ := by
          have hcoord : iIndepFun (fun i (ω : ContactGraphicalSample V) ↦ ω i) μ := by
            rw [show μ = Measure.infinitePi (fun _ : ContactStreamIndex V ↦ poissonStreamMeasure)
              from contactGraphicalMeasure_def _]
            exact iIndepFun_infinitePi (X := fun _ w ↦ w) (fun _ ↦ measurable_id)
          have hdisj : Disjoint ({e₀} : Set _) tailIdx :=
            Set.disjoint_singleton_left.mpr fun h ↦ h rfl
          have hset := hcoord.indepFun_set {e₀} tailIdx hdisj fun _ ↦ measurable_pi_apply _
          exact hset.comp
            ((measurable_streamArrival rate 0).comp (measurable_pi_apply ⟨e₀, rfl⟩))
            measurable_id
        let pad (f : tailIdx → ℕ → ℝ) (i : ContactStreamIndex V) : ℕ → ℝ :=
          if h : i ≠ e₀ then f ⟨i, h⟩ else fun _ ↦ 0
        have hpad : Measurable pad := measurable_pi_iff.mpr fun i ↦ by
          by_cases h : i ≠ e₀
          · have heq : (fun f : tailIdx → ℕ → ℝ ↦ pad f i) = fun f ↦ f ⟨i, h⟩ := by
              funext f; simp [pad, h]
            rw [heq]; exact measurable_pi_apply (⟨i, h⟩ : tailIdx)
          · have heq : (fun f : tailIdx → ℕ → ℝ ↦ pad f i) = fun _ ↦ fun _ ↦ 0 := by
              funext f; simp [pad, h]
            rw [heq]; exact measurable_const
        have htail_dep : ∀ (l : List V), u ∉ l → ∀ (ω : ContactGraphicalSample V) (a b : ℝ),
            HasWalkArrowChain (pad (fun i : tailIdx ↦ ω i.1)) rate l a b ↔
              HasWalkArrowChain ω rate l a b := by
          intro l
          induction l with
          | nil => intro _ _ _ _; rfl
          | cons x lx ihl =>
            cases lx with
            | nil => intro _ _ _ _; rfl
            | cons y ly =>
              intro hu_not ω a b
              have hx_ne : x ≠ u := fun h ↦ hu_not (by simp [h])
              have he_ne : (Sum.inr (x, y) : ContactStreamIndex V) ≠ e₀ := fun h ↦
                hx_ne (Prod.mk.inj (Sum.inr.inj h)).1
              have hu_tail : u ∉ y :: ly := fun h ↦ hu_not (List.mem_cons_of_mem _ h)
              have hpad_e : pad (fun i ↦ ω i.1) (Sum.inr (x, y)) = ω (Sum.inr (x, y)) := by
                simp [pad, he_ne]
              dsimp only [HasWalkArrowChain]
              rw [hpad_e]
              exact exists_congr fun n ↦ and_congr_right fun _ ↦ ihl hu_tail ω _ _
        let S_prod : Set (ℝ × (tailIdx → ℕ → ℝ)) :=
          {p | p.1 ≤ T ∧ HasWalkArrowChain (pad p.2) rate (v :: rs) p.1 T}
        have hS_prod_meas : MeasurableSet S_prod :=
          (measurableSet_le measurable_fst measurable_const).inter
            (measurableSet_hasWalkArrowChain_comp rate (v :: rs) (hpad.comp measurable_snd)
              measurable_fst measurable_const)
        have hτ₁_law : μ.map (fun ω ↦ streamArrival rate 0 (ω e₀)) = expMeasure rate := by
          have heval : μ.map (fun ω : ContactGraphicalSample V ↦ ω e₀) = poissonStreamMeasure := by
            rw [show μ = Measure.infinitePi (fun _ : ContactStreamIndex V ↦ poissonStreamMeasure)
              from contactGraphicalMeasure_def _]
            exact Measure.infinitePi_map_eval _ e₀
          have hcomp : μ.map (fun ω ↦ streamArrival rate 0 (ω e₀)) =
              poissonStreamMeasure.map (streamArrival rate 0) := by
            rw [← heval, Measure.map_map (measurable_streamArrival rate 0) (measurable_pi_apply e₀)]
            rfl
          exact hcomp.trans (map_streamArrival_zero hr)
        let ν := μ.map (fun ω (i : tailIdx) ↦ ω i.1)
        have hν_prob : IsProbabilityMeasure ν :=
          ⟨by
            rw [Measure.map_apply (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1)
              MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
        have hjoint : μ.map (fun ω ↦ (streamArrival rate 0 (ω e₀), fun i : tailIdx ↦ ω i.1)) =
            (expMeasure rate).prod ν := by
          rw [← hτ₁_law]
          exact hind_e0.map_prod_eq_prod_map_map
            ((measurable_streamArrival rate 0).comp (measurable_pi_apply e₀)).aemeasurable
            (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1).aemeasurable
        have hpre_eq : {ω | streamArrival rate 0 (ω e₀) ≤ T ∧
              HasWalkArrowChain ω rate (v :: rs) (streamArrival rate 0 (ω e₀)) T} =
            (fun ω ↦ (streamArrival rate 0 (ω e₀), fun i : tailIdx ↦ ω i.1)) ⁻¹' S_prod := by
          ext ω
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, S_prod, htail_dep (v :: rs) hu_not_tail]
        have hslice_le : ∀ s ∈ Set.Icc 0 T,
            ν {f | HasWalkArrowChain (pad f) rate (v :: rs) s T} ≤
              ENNReal.ofReal ((rate * (T - s)) ^ k / (k.factorial : ℝ)) := by
          intro s hs
          have hslice_eq : ν {f | HasWalkArrowChain (pad f) rate (v :: rs) s T} =
              μ {ω | HasWalkArrowChain ω rate (v :: rs) s T} := by
            have hm_f : MeasurableSet {f : tailIdx → ℕ → ℝ |
                HasWalkArrowChain (pad f) rate (v :: rs) s T} :=
              measurableSet_hasWalkArrowChain_comp rate (v :: rs) hpad
                measurable_const measurable_const
            rw [Measure.map_apply (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1) hm_f]
            congr 1; ext ω; simp [htail_dep (v :: rs) hu_not_tail]
          rw [hslice_eq]
          have hshift_ae : {ω | HasWalkArrowChain ω rate (v :: rs) s T} =ᵐ[μ]
              bgmeShiftSample rate s ⁻¹' {ω | HasWalkArrowChain ω rate (v :: rs) 0 (T - s)} := by
            filter_upwards [ae_timeShiftSample_arrowArrival_iff (V := V) hr hs.1] with ω harr
            simp only [Set.mem_preimage, Set.mem_ofPred_eq]
            have hgen : ∀ (l : List V) (a : ℝ), 0 ≤ a →
                (HasWalkArrowChain ω rate l (s + a) T ↔
                  HasWalkArrowChain (bgmeShiftSample rate s ω) rate l a (T - s)) := by
              intro l
              induction l with
              | nil =>
                intro a _; dsimp only [HasWalkArrowChain]; constructor <;> intro h <;> linarith
              | cons x lx ihl =>
                cases lx with
                | nil =>
                  intro a _; dsimp only [HasWalkArrowChain]; constructor <;> intro h <;> linarith
                | cons y ly =>
                  intro a ha
                  constructor
                  · rintro ⟨n, ⟨h1, h2⟩, hrest'⟩
                    have hτ0 : 0 ≤ streamArrival rate n (ω (.inr (x, y))) - s := by linarith
                    obtain ⟨m, hm⟩ := (harr (x, y) hτ0).mpr ⟨n, by linarith⟩
                    refine ⟨m, ⟨by linarith, by linarith⟩, ?_⟩
                    rw [hm]
                    exact (ihl _ hτ0).mp (by simpa [add_sub_cancel] using hrest')
                  · rintro ⟨m, ⟨h1, h2⟩, hrest'⟩
                    have hτ0 : 0 ≤ streamArrival rate m (bgmeShiftSample rate s ω (.inr (x, y))) :=
                      ha.trans h1
                    obtain ⟨n, hn⟩ := (harr (x, y) hτ0).mp ⟨m, rfl⟩
                    refine ⟨n, ⟨by linarith, by linarith⟩, ?_⟩
                    rw [hn]
                    exact (ihl _ hτ0).mpr hrest'
            simpa [add_zero] using hgen (v :: rs) 0 le_rfl
          have hm_tail : MeasurableSet {ω | HasWalkArrowChain ω rate (v :: rs) 0 (T - s)} :=
            measurableSet_hasWalkArrowChain_comp rate (v :: rs) measurable_id
              measurable_const measurable_const
          rw [measure_congr hshift_ae,
            (bgasurePreserving_timeShiftSample rate s).measure_preimage hm_tail.nullMeasurableSet]
          have hih := ih (v :: rs) hnd_tail hlen_tail (sub_nonneg.mpr hs.2)
          rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
          exact ENNReal.ofReal_le_ofReal hih
        have hm_joint : Measurable (fun ω : ContactGraphicalSample V ↦
            (streamArrival rate 0 (ω e₀), fun i : tailIdx ↦ ω i.1)) :=
          ((measurable_streamArrival rate 0).comp (measurable_pi_apply e₀)).prodMk
            (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1)
        have hstep1 : μ {ω | HasWalkArrowChain ω rate (u :: v :: rs) 0 T} ≤
            ∫⁻ s, ν (Prod.mk s ⁻¹' S_prod) ∂(expMeasure rate) := by
          calc μ {ω | HasWalkArrowChain ω rate (u :: v :: rs) 0 T}
              ≤ μ ((fun ω ↦
                  (streamArrival rate 0 (ω e₀), fun i : tailIdx ↦ ω i.1)) ⁻¹' S_prod) := by
                rw [← hpre_eq]; exact measure_mono hsub
            _ = ((expMeasure rate).prod ν) S_prod := by
                rw [← hjoint, Measure.map_apply hm_joint hS_prod_meas]
            _ = ∫⁻ s, ν (Prod.mk s ⁻¹' S_prod) ∂(expMeasure rate) :=
                Measure.prod_apply hS_prod_meas
        have hstep2 : ∫⁻ s, ν (Prod.mk s ⁻¹' S_prod) ∂(expMeasure rate) ≤
            ENNReal.ofReal ((rate * T) ^ (k + 1) / ((k + 1).factorial : ℝ)) := by
          have hmeas_pdf : Measurable (exponentialPDF rate) :=
            (measurable_exponentialPDFReal rate).ennreal_ofReal
          rw [TauCeti.Probability.expMeasure_eq_withDensity,
            lintegral_withDensity_eq_lintegral_mul₀ hmeas_pdf.aemeasurable
              (measurable_measure_prodMk_left hS_prod_meas).aemeasurable]
          have hpw : ∀ s : ℝ, exponentialPDF rate s * ν (Prod.mk s ⁻¹' S_prod) ≤
              Set.indicator (Set.Icc 0 T) (fun s ↦
                ENNReal.ofReal (rate * ((rate * (T - s)) ^ k / (k.factorial : ℝ)))) s := by
            intro s
            by_cases hs : s ∈ Set.Icc 0 T
            · rw [Set.indicator_of_mem hs]
              have hle1 : exponentialPDF rate s ≤ ENNReal.ofReal rate := by
                rw [exponentialPDF_of_nonneg hs.1]
                refine ENNReal.ofReal_le_ofReal ?_
                have hexp : Real.exp (-(rate * s)) ≤ 1 :=
                  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hr.le hs.1))
                nlinarith
              have hle2 : ν (Prod.mk s ⁻¹' S_prod) ≤
                  ENNReal.ofReal ((rate * (T - s)) ^ k / (k.factorial : ℝ)) := by
                have hsec : Prod.mk s ⁻¹' S_prod =
                    {f | HasWalkArrowChain (pad f) rate (v :: rs) s T} := by
                  ext f; simp [S_prod, hs.2]
                rw [hsec]
                exact hslice_le s hs
              rw [ENNReal.ofReal_mul hr.le]
              exact mul_le_mul' hle1 hle2
            · rw [Set.indicator_of_notMem hs]
              by_cases hs0 : 0 ≤ s
              · have hsT : ¬ s ≤ T := fun h ↦ hs ⟨hs0, h⟩
                have hemp : Prod.mk s ⁻¹' S_prod = ∅ := by ext f; simp [S_prod, hsT]
                simp [hemp]
              · rw [exponentialPDF_of_neg (not_le.mp hs0), zero_mul]
          refine (lintegral_mono hpw).trans ?_
          have hnn : ∀ᵐ s ∂(volume.restrict (Set.Icc 0 T)),
              0 ≤ rate * ((rate * (T - s)) ^ k / (k.factorial : ℝ)) :=
            (ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ by
              have hTs : 0 ≤ T - s := sub_nonneg.mpr hs.2
              positivity
          have hint : IntegrableOn
              (fun s ↦ rate * ((rate * (T - s)) ^ k / (k.factorial : ℝ))) (Set.Icc 0 T) volume :=
            ContinuousOn.integrableOn_Icc (by fun_prop)
          rw [lintegral_indicator measurableSet_Icc, ← ofReal_integral_eq_lintegral_ofReal hint hnn]
          refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
          rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT]
          let F (s : ℝ) : ℝ := -((rate * (T - s)) ^ (k + 1) / ((k + 1).factorial : ℝ))
          have hderiv : ∀ s ∈ Set.uIcc 0 T,
              HasDerivAt F (rate * ((rate * (T - s)) ^ k / (k.factorial : ℝ))) s := by
            intro s _
            have h1 : HasDerivAt (fun x ↦ rate * (T - x)) (-rate) s := by
              simpa using ((hasDerivAt_const s T).sub (hasDerivAt_id s)).const_mul rate
            have h3 := ((h1.pow (k + 1)).div_const ((k + 1).factorial : ℝ)).neg
            convert h3 using 1
            rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
            have hfk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
            have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
            rw [Nat.add_sub_cancel]
            field_simp [hfk, hk1]
          have hcont : Continuous (fun x ↦ rate * ((rate * (T - x)) ^ k / (k.factorial : ℝ))) := by
            fun_prop
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 T)]
          simp [F]
        exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hstep1.trans hstep2)).trans_eq
          (ENNReal.toReal_ofReal (by positivity))

/-- Finite set of nearest-neighbor walks in `ℤ^d` of `k` steps (`length = k + 1`) starting at
`u`. -/
private def latticeWalksFrom (d : ℕ) : ℕ → (Fin d → ℤ) → Finset (List (Fin d → ℤ))
  | 0, u => {[u]}
  | k + 1, u =>
    (intLatticeNeighbors u).biUnion fun v ↦
      (latticeWalksFrom d k v).image fun rest ↦ u :: rest

private lemma card_latticeWalksFrom_le (d : ℕ) :
    ∀ (k : ℕ) (u : Fin d → ℤ), (latticeWalksFrom d k u).card ≤ (2 * d) ^ k
  | 0, _ => by simp [latticeWalksFrom]
  | k + 1, u => by
    calc (latticeWalksFrom d (k + 1) u).card
        ≤ ∑ v ∈ intLatticeNeighbors u, ((latticeWalksFrom d k v).image (u :: ·)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _v ∈ intLatticeNeighbors u, (2 * d) ^ k :=
          Finset.sum_le_sum fun v _ ↦ Finset.card_image_le.trans (card_latticeWalksFrom_le d k v)
      _ = (2 * d) ^ (k + 1) := by
          rw [Finset.sum_const, card_intLatticeNeighbors, smul_eq_mul, pow_succ']

private lemma mem_latticeWalksFrom {d : ℕ} :
    ∀ (k : ℕ) (u : Fin d → ℤ) (xs : List (Fin d → ℤ)),
      xs.length = k + 1 → xs.head? = some u → xs.IsChain (intLatticeGraph d).Adj →
      xs ∈ latticeWalksFrom d k u
  | 0, u, xs, hlen, hhd, _ => by
    cases xs with
    | nil => simp at hlen
    | cons a rest =>
      cases rest with
      | nil =>
        simp only [List.head?_cons, Option.some.injEq] at hhd
        subst hhd
        simp [latticeWalksFrom]
      | cons _ _ => simp at hlen
  | k + 1, u, xs, hlen, hhd, hch => by
    cases xs with
    | nil => simp at hlen
    | cons a rest =>
      cases rest with
      | nil => simp at hlen
      | cons b rs =>
        simp only [List.head?_cons, Option.some.injEq] at hhd
        subst hhd
        rcases List.isChain_cons_cons.mp hch with ⟨hadj, hch_r⟩
        rw [latticeWalksFrom, Finset.mem_biUnion]
        refine ⟨b, mem_intLatticeNeighbors.mpr hadj, Finset.mem_image.mpr ⟨b :: rs, ?_, rfl⟩⟩
        exact mem_latticeWalksFrom k b (b :: rs) (by simpa using hlen) rfl hch_r

private lemma intLInfDist_le_one_of_adj {d : ℕ} {x y : Fin d → ℤ}
    (hadj : (intLatticeGraph d).Adj x y) : intLInfDist x y ≤ 1 := by
  refine (intLInfDist_le_intL1Dist x y).trans ?_
  rw [intLatticeGraph_adj_iff_intL1Dist_eq_one.mp hadj]

private lemma intLInfDist_le_length_sub_one_of_isChain {d : ℕ} :
    ∀ (xs : List (Fin d → ℤ)) {u v : Fin d → ℤ},
      xs.head? = some u → xs.getLast? = some v → xs.IsChain (intLatticeGraph d).Adj →
      intLInfDist u v ≤ xs.length - 1
  | [], _, _, hhd, _, _ => by simp at hhd
  | [a], u, v, hhd, hlst, _ => by
    simp only [List.head?_cons, Option.some.injEq] at hhd
    simp only [List.getLast?_singleton, Option.some.injEq] at hlst
    subst hhd; subst hlst; simp
  | a :: b :: rest, u, v, hhd, hlst, hch => by
    simp only [List.head?_cons, Option.some.injEq] at hhd
    subst hhd
    rcases List.isChain_cons_cons.mp hch with ⟨hadj, hch_r⟩
    have h1 : intLInfDist a b ≤ 1 := intLInfDist_le_one_of_adj hadj
    have h2 : intLInfDist b v ≤ (b :: rest).length - 1 :=
      intLInfDist_le_length_sub_one_of_isChain (b :: rest) rfl (by simpa using hlst) hch_r
    have htri := intLInfDist_triangle a b v
    simp only [List.length_cons] at h2 ⊢
    omega

/-- Explicit finite-horizon escape probability bound on `ℤ^d`: starting from `intLInfBall 0 m`,
the probability of reaching `ℓ_∞`-distance `≥ L` (with `m ≤ L`) within time `[0, T]` is at most
`|B(0, m)| * (2 d * rate * T)^(L - m) / (L - m)!`. -/
theorem contactGraphicalMeasure_real_escape_intLInfBall_le {d : ℕ} {rate T : ℝ}
    (hr : 0 < rate) (hT : 0 ≤ T) {m L : ℕ} (hmL : m ≤ L) :
    (contactGraphicalMeasure (Fin d → ℤ)).real
      {ω | ∃ u ∈ intLInfBall (0 : Fin d → ℤ) m, ∃ v : Fin d → ℤ, L ≤ intLInfDist 0 v ∧
        ∃ t ∈ Set.Icc 0 T,
          (canonicalHarrisEnv rate ω).HasOpenPath (intLatticeGraph d) rate 0 u t v} ≤
      ((intLInfBall (0 : Fin d → ℤ) m).card : ℝ) *
        ((2 * (d : ℝ) * rate * T) ^ (L - m) / ((L - m).factorial : ℝ)) := by
  classical
  let k : ℕ := L - m
  let walks : Finset (List (Fin d → ℤ)) :=
    ((intLInfBall (0 : Fin d → ℤ) m).biUnion (latticeWalksFrom d k)).filter List.Nodup
  have hsub : {ω | ∃ u ∈ intLInfBall (0 : Fin d → ℤ) m, ∃ v : Fin d → ℤ, L ≤ intLInfDist 0 v ∧
        ∃ t ∈ Set.Icc 0 T,
          (canonicalHarrisEnv rate ω).HasOpenPath (intLatticeGraph d) rate 0 u t v} ⊆
      ⋃ ys ∈ walks, {ω | HasWalkArrowChain ω rate ys 0 T} := by
    rintro ω ⟨u, hu, v, hv, t, ht, hp⟩
    obtain ⟨xs, hnd, hhd, hlst, hch, hwk⟩ := exists_nodup_hasWalkArrowChain_of_hasOpenPath hp
    have hdist_uv : intLInfDist u v ≤ xs.length - 1 :=
      intLInfDist_le_length_sub_one_of_isChain xs hhd hlst hch
    have hdist_0u : intLInfDist 0 u ≤ m := mem_intLInfBall.mp hu
    have htri := intLInfDist_triangle (0 : Fin d → ℤ) u v
    have hxs_pos : 1 ≤ xs.length := by cases xs <;> simp at hhd ⊢
    have hk_le : k + 1 ≤ xs.length := by dsimp only [k]; omega
    let ys := xs.take (k + 1)
    have hys_len : ys.length = k + 1 := by simp [ys, List.length_take, Nat.min_eq_left hk_le]
    have hys_nd : ys.Nodup := hnd.sublist (List.take_sublist _ _)
    have hys_ch : ys.IsChain (intLatticeGraph d).Adj := hch.take _
    have hys_hd : ys.head? = some u := by
      cases xs with
      | nil => simp at hhd
      | cons a rest => simpa [ys] using hhd
    have hys_mem : ys ∈ walks := Finset.mem_filter.mpr
      ⟨Finset.mem_biUnion.mpr ⟨u, hu, mem_latticeWalksFrom k u ys hys_len hys_hd hys_ch⟩, hys_nd⟩
    have hys_wk : HasWalkArrowChain ω rate ys 0 T :=
      hasWalkArrowChain_take (k + 1) (hasWalkArrowChain_mono le_rfl ht.2 hwk)
    exact Set.mem_biUnion hys_mem hys_wk
  let μ := contactGraphicalMeasure (Fin d → ℤ)
  have hcard_walks : (walks.card : ℝ) ≤
      ((intLInfBall (0 : Fin d → ℤ) m).card : ℝ) * (2 * (d : ℝ)) ^ k := by
    have hnat : walks.card ≤ (intLInfBall (0 : Fin d → ℤ) m).card * (2 * d) ^ k := by
      calc walks.card
          ≤ ((intLInfBall (0 : Fin d → ℤ) m).biUnion (latticeWalksFrom d k)).card :=
            Finset.card_filter_le _ _
        _ ≤ ∑ u ∈ intLInfBall (0 : Fin d → ℤ) m, (latticeWalksFrom d k u).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _u ∈ intLInfBall (0 : Fin d → ℤ) m, (2 * d) ^ k :=
            Finset.sum_le_sum fun u _ ↦ card_latticeWalksFrom_le d k u
        _ = (intLInfBall (0 : Fin d → ℤ) m).card * (2 * d) ^ k := by
            rw [Finset.sum_const, smul_eq_mul]
    exact_mod_cast hnat
  have hterm (ys : List (Fin d → ℤ)) (hys : ys ∈ walks) :
      μ.real {ω | HasWalkArrowChain ω rate ys 0 T} ≤ (rate * T) ^ k / (k.factorial : ℝ) := by
    have hnd : ys.Nodup := (Finset.mem_filter.mp hys).2
    have hmem_bi := (Finset.mem_filter.mp hys).1
    obtain ⟨u, _, hmem_w⟩ := Finset.mem_biUnion.mp hmem_bi
    have hlen : ∀ (n : ℕ) (w : Fin d → ℤ) (l : List (Fin d → ℤ)),
        l ∈ latticeWalksFrom d n w → l.length = n + 1 := by
      intro n
      induction n with
      | zero => intro w l hl; simp [latticeWalksFrom] at hl; simp [hl]
      | succ n ihn =>
        intro w l hl
        rw [latticeWalksFrom, Finset.mem_biUnion] at hl
        obtain ⟨v', _, hl'⟩ := hl
        obtain ⟨rest, hrest, rfl⟩ := Finset.mem_image.mp hl'
        simp [ihn v' rest hrest]
    exact prob_hasWalkArrowChain_le hr k ys hnd (hlen k u ys hmem_w) hT
  have h1 : μ.real {ω | ∃ u ∈ intLInfBall (0 : Fin d → ℤ) m, ∃ v : Fin d → ℤ, L ≤ intLInfDist 0 v ∧
        ∃ t ∈ Set.Icc 0 T,
          (canonicalHarrisEnv rate ω).HasOpenPath (intLatticeGraph d) rate 0 u t v} ≤
      ∑ ys ∈ walks, μ.real {ω | HasWalkArrowChain ω rate ys 0 T} :=
    (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsub)).trans
      (measureReal_biUnion_finset_le walks _)
  have h2 : ∑ ys ∈ walks, μ.real {ω | HasWalkArrowChain ω rate ys 0 T} ≤
      (walks.card : ℝ) * ((rate * T) ^ k / (k.factorial : ℝ)) :=
    (Finset.sum_le_sum hterm).trans (by rw [Finset.sum_const, nsmul_eq_mul])
  have h3 : (walks.card : ℝ) * ((rate * T) ^ k / (k.factorial : ℝ)) ≤
      ((intLInfBall (0 : Fin d → ℤ) m).card : ℝ) *
        ((2 * (d : ℝ) * rate * T) ^ k / (k.factorial : ℝ)) := by
    have hpow : (2 * (d : ℝ)) ^ k * ((rate * T) ^ k / (k.factorial : ℝ)) =
        (2 * (d : ℝ) * rate * T) ^ k / (k.factorial : ℝ) := by
      rw [mul_div_assoc', ← mul_pow]; ring_nf
    calc (walks.card : ℝ) * ((rate * T) ^ k / (k.factorial : ℝ))
        ≤ (((intLInfBall (0 : Fin d → ℤ) m).card : ℝ) * (2 * (d : ℝ)) ^ k) *
            ((rate * T) ^ k / (k.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_right hcard_walks (by positivity)
      _ = ((intLInfBall (0 : Fin d → ℤ) m).card : ℝ) *
            ((2 * (d : ℝ) * rate * T) ^ k / (k.factorial : ℝ)) := by
          rw [mul_assoc, hpow]
  exact h1.trans (h2.trans h3)

/-- Starting from `intLInfBall 0 m`, the probability of escaping to `ℓ_∞`-distance `≥ L` within
finite time `[0, T]` vanishes as `L → ∞`. -/
theorem tendsto_escape_intLInfBall_zero {d : ℕ} {rate T : ℝ} (hr : 0 < rate) (hT : 0 ≤ T)
    (m : ℕ) :
    Tendsto (fun L : ℕ ↦ (contactGraphicalMeasure (Fin d → ℤ)).real
      {ω | ∃ u ∈ intLInfBall (0 : Fin d → ℤ) m, ∃ v : Fin d → ℤ, L ≤ intLInfDist 0 v ∧
        ∃ t ∈ Set.Icc 0 T,
          (canonicalHarrisEnv rate ω).HasOpenPath (intLatticeGraph d) rate 0 u t v})
      atTop (𝓝 0) := by
  have hsum : Tendsto (fun k : ℕ ↦
      ((intLInfBall (0 : Fin d → ℤ) m).card : ℝ) *
        ((2 * (d : ℝ) * rate * T) ^ k / (k.factorial : ℝ))) atTop (𝓝 0) := by
    have h0 := (Real.summable_pow_div_factorial (2 * (d : ℝ) * rate * T)).tendsto_atTop_zero
    simpa using h0.const_mul ((intLInfBall (0 : Fin d → ℤ) m).card : ℝ)
  have hshift : Tendsto (fun L : ℕ ↦
      ((intLInfBall (0 : Fin d → ℤ) m).card : ℝ) *
        ((2 * (d : ℝ) * rate * T) ^ (L - m) / ((L - m).factorial : ℝ))) atTop (𝓝 0) :=
    hsum.comp (tendsto_sub_atTop_nat m)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg) ?_ hshift
  filter_upwards [eventually_ge_atTop m] with L hmL
  exact contactGraphicalMeasure_real_escape_intLInfBall_le hr hT hmL

/-- Finite-box localization: if `ω` admits no open path from `B(0, m)` to distance `≥ L + 1`
within `[0, T]`, then for all `u ∈ B(0, m)`, `v ∈ B(0, L)`, and `t ∈ [0, T]`, open paths from
`(0, u)` to `(t, v)` in `intLatticeGraph d` coincide with open paths inside the induced finite
box `G[B(0, L)]`. -/
theorem hasOpenPath_induce_intLInfBall_iff_of_not_escape {d : ℕ} {rate T : ℝ} {m L : ℕ}
    (hmL : m ≤ L) {ω : ContactGraphicalSample (Fin d → ℤ)}
    (hno : ¬ ∃ u ∈ intLInfBall (0 : Fin d → ℤ) m, ∃ w : Fin d → ℤ, L + 1 ≤ intLInfDist 0 w ∧
      ∃ s ∈ Set.Icc 0 T,
        (canonicalHarrisEnv rate ω).HasOpenPath (intLatticeGraph d) rate 0 u s w)
    {u v : Fin d → ℤ} (hu : u ∈ intLInfBall (0 : Fin d → ℤ) m)
    (hv : v ∈ intLInfBall (0 : Fin d → ℤ) L) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    (canonicalHarrisEnv rate (comapGraphicalSample
        (Subtype.val : ↥(intLInfBall (0 : Fin d → ℤ) L : Set _) → _) ω)).HasOpenPath
        ((intLatticeGraph d).induce (intLInfBall (0 : Fin d → ℤ) L : Set _)) rate
        0 ⟨u, mem_intLInfBall.mpr ((mem_intLInfBall.mp hu).trans hmL)⟩ t ⟨v, hv⟩ ↔
      (canonicalHarrisEnv rate ω).HasOpenPath (intLatticeGraph d) rate 0 u t v := by
  let B : Finset (Fin d → ℤ) := intLInfBall (0 : Fin d → ℤ) L
  let f : ↥(B : Set _) → (Fin d → ℤ) := Subtype.val
  let envB := canonicalHarrisEnv rate (comapGraphicalSample f ω)
  let env := canonicalHarrisEnv rate ω
  let GB := (intLatticeGraph d).induce (B : Set _)
  have hrec_iff (x : ↥(B : Set _)) (τ : ℝ) : τ ∈ envB.recoveries x ↔ τ ∈ env.recoveries x.1 := by
    simp only [envB, env, mem_recoveries_canonicalHarrisEnv_iff, recoveryArrival_def,
      comapGraphicalSample_inl, f]
  have harr_iff (x y : ↥(B : Set _)) (τ : ℝ) :
      envB.HasActiveArrow GB rate x y τ ↔
        env.HasActiveArrow (intLatticeGraph d) rate x.1 y.1 τ := by
    simp only [envB, env, GB, hasActiveArrow_canonicalHarrisEnv_iff, SimpleGraph.induce_adj,
      comapGraphicalSample_inr, f]
  have hrf_iff (x : ↥(B : Set _)) (a b : ℝ) :
      envB.IsRecoveryFree x a b ↔ env.IsRecoveryFree x.1 a b := by
    simp only [HarrisEnv.isRecoveryFree_iff, hrec_iff]
  have hrf_singleton {x : Fin d → ℤ} {a : ℝ} (hnot : a ∉ env.recoveries x) :
      env.IsRecoveryFree x a a :=
    (HarrisEnv.isRecoveryFree_iff ..).mpr fun τ hτ ↦ by
      rw [le_antisymm hτ.2 hτ.1]; exact hnot
  constructor
  · suffices hfwd : ∀ ⦃s₁ s₂ : ℝ⦄ ⦃x y : ↥(B : Set _)⦄,
        envB.HasOpenPath GB rate s₁ x s₂ y →
        env.HasOpenPath (intLatticeGraph d) rate s₁ x.1 s₂ y.1 from fun hp ↦ hfwd hp
    intro s₁ s₂ x y hp
    induction hp with
    | residence hle hf => exact .residence hle ((hrf_iff _ _ _).mp hf)
    | arrowStep hsm hmt hf ha _ ih =>
      exact .arrowStep hsm hmt ((hrf_iff _ _ _).mp hf) ((harr_iff _ _ _).mp ha) ih
  · intro hp
    have hgen : ∀ ⦃s₁ s₂ : ℝ⦄ ⦃x y : Fin d → ℤ⦄,
        env.HasOpenPath (intLatticeGraph d) rate s₁ x s₂ y →
        0 ≤ s₁ → s₂ ≤ T → env.HasOpenPath (intLatticeGraph d) rate 0 u s₁ x →
        ∀ (hx : x ∈ B) (hy : y ∈ B), envB.HasOpenPath GB rate s₁ ⟨x, hx⟩ s₂ ⟨y, hy⟩ := by
      intro s₁ s₂ x y hxy
      induction hxy with
      | residence hle hf =>
        intro _ _ _ hx _
        exact .residence hle ((hrf_iff ⟨_, hx⟩ _ _).mpr hf)
      | @arrowStep s₁ m' s₂ x w y hsm hmt hf ha hrest ih =>
        intro hs₁ hs₂ hux hx hy
        have huw : env.HasOpenPath (intLatticeGraph d) rate 0 u m' w :=
          hux.trans (.arrowStep hsm le_rfl hf ha
            (.residence le_rfl (hrf_singleton hrest.not_mem_recoveries_left)))
        have hwB : w ∈ B := by
          rw [mem_intLInfBall]
          by_contra hgt
          exact hno ⟨u, hu, w, by omega, m', ⟨hs₁.trans hsm, hmt.trans hs₂⟩, huw⟩
        exact .arrowStep hsm hmt ((hrf_iff ⟨x, hx⟩ _ _).mpr hf)
          ((harr_iff ⟨x, hx⟩ ⟨w, hwB⟩ m').mpr ha) (ih (hs₁.trans hsm) hs₂ huw hwB hy)
    exact hgen hp le_rfl ht.2 (.residence le_rfl (hrf_singleton hp.not_mem_recoveries_left))
      (mem_intLInfBall.mpr ((mem_intLInfBall.mp hu).trans hmL)) hv

end EscapeBound

end ProbabilityTheory
