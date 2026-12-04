module

public import PaperLib.Probability.ContactProcessPhaseTransition.DiscreteContact

import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Discrete Duminil-Copin–Tassion Sharpness and Logistic Margulis–Russo Calculus

This module develops the discrete-time Duminil-Copin–Tassion sharpness framework on an arbitrary
finite simple graph `G`:

1. **Outer space-time boundary and $\varphi$-functional**: `ProbabilityTheory.edgeSrc`,
   `ProbabilityTheory.edgeDst`, `ProbabilityTheory.isGraphEdge`, `ProbabilityTheory.outerBdy`,
   `ProbabilityTheory.discretePhi`, and `ProbabilityTheory.badSet`.
2. **Exterior invariance and pivotality**: `ProbabilityTheory.badSet_eq_congr_exterior` and
   `ProbabilityTheory.pivotal_iff_badSet`.
3. **Logistic Margulis–Russo differential inequality**:
   `ProbabilityTheory.hasDerivAt_survProb_logistic` and
   `ProbabilityTheory.exists_small_discretePhi_of_survProb_lt`.

## Main declarations

* `ProbabilityTheory.edgeSrc`, `ProbabilityTheory.edgeDst`, `ProbabilityTheory.isGraphEdge`.
* `ProbabilityTheory.outerBdy`, `ProbabilityTheory.discretePhi`, `ProbabilityTheory.badSet`.
* `ProbabilityTheory.badSet_eq_congr_exterior`, `ProbabilityTheory.pivotal_iff_badSet`.
* `ProbabilityTheory.hasDerivAt_survProb_logistic`,
  `ProbabilityTheory.exists_small_discretePhi_of_survProb_lt`.
-/

@[expose] public section

noncomputable section

open Finset SimpleGraph

namespace ProbabilityTheory

/-! ### Outer space-time boundary and discrete $\varphi$-functional -/

section OuterBoundary

variable {V : Type*}

/-- Source vertex of a single-step space-time edge `e : StepEdge V`. -/
def edgeSrc : StepEdge V → V
  | .inl u => u
  | .inr (u, _) => u

/-- Target vertex of a single-step space-time edge `e : StepEdge V`. -/
def edgeDst : StepEdge V → V
  | .inl u => u
  | .inr (_, w) => w

/-- Whether `e : StepEdge V` is an active edge of `G` (vertical or adjacent diagonal). -/
def isGraphEdge (G : SimpleGraph V) : StepEdge V → Prop
  | .inl _ => True
  | .inr (u, w) => G.Adj u w

/-- Source of a vertical step edge `.inl u` is `u`. -/
@[simp]
theorem edgeSrc_inl (u : V) : edgeSrc (.inl u) = u := rfl

/-- Source of a diagonal step edge `.inr (u, w)` is `u`. -/
@[simp]
theorem edgeSrc_inr (u w : V) : edgeSrc (.inr (u, w)) = u := rfl

/-- Target of a vertical step edge `.inl u` is `u`. -/
@[simp]
theorem edgeDst_inl (u : V) : edgeDst (.inl u) = u := rfl

/-- Target of a diagonal step edge `.inr (u, w)` is `w`. -/
@[simp]
theorem edgeDst_inr (u w : V) : edgeDst (.inr (u, w)) = w := rfl

/-- Every vertical step edge `.inl u` is a graph edge. -/
@[simp]
theorem isGraphEdge_inl (G : SimpleGraph V) (u : V) : isGraphEdge G (.inl u) := trivial

/-- A diagonal step edge `.inr (u, w)` is a graph edge iff `G.Adj u w`. -/
@[simp]
theorem isGraphEdge_inr (G : SimpleGraph V) (u w : V) :
    isGraphEdge G (.inr (u, w)) ↔ G.Adj u w := Iff.rfl

/-- Characterization of `isInteriorEdge` in terms of `edgeSrc` and `edgeDst`. -/
theorem isInteriorEdge_iff_src_dst {K : ℕ} (S : Finset (V × Fin K))
    (e : Fin K × StepEdge V) :
    isInteriorEdge S e ↔
      ∃ hnext : e.1.val + 1 < K,
        (edgeSrc e.2, e.1) ∈ S ∧ (edgeDst e.2, ⟨e.1.val + 1, hnext⟩) ∈ S := by
  rcases e with ⟨t, u | ⟨u, w⟩⟩ <;> rfl

/-- Outer space-time edge boundary of `S : Finset (V × Fin M)`: graph edges starting in `S` that
are not interior to `S`. -/
def outerBdy [Fintype V] (G : SimpleGraph V) (M : ℕ) (S : Finset (V × Fin M)) :
    Finset (Fin M × StepEdge V) := by
  classical
  exact Finset.univ.filter fun e ↦
    isGraphEdge G e.2 ∧ (edgeSrc e.2, e.1) ∈ S ∧ ¬ isInteriorEdge S e

/-- Membership characterization for `outerBdy`. -/
@[simp]
theorem mem_outerBdy [Fintype V] (G : SimpleGraph V) (M : ℕ) (S : Finset (V × Fin M))
    (e : Fin M × StepEdge V) :
    e ∈ outerBdy G M S ↔
      isGraphEdge G e.2 ∧ (edgeSrc e.2, e.1) ∈ S ∧ ¬ isInteriorEdge S e := by
  classical simp [outerBdy]

/-- Discrete Duminil-Copin–Tassion boundary functional $\varphi_M(S)$. -/
def discretePhi [Fintype V] (G : SimpleGraph V) (M : ℕ) (o : V) (p q : ℝ)
    (S : Finset (V × Fin M)) : ℝ :=
  ∑ e ∈ outerBdy G M S,
    stParam G M p q e *
      bernProb (stParam G M p q) (fun ω ↦ HasDiscretePathIn G ω S 0 o e.1.val (edgeSrc e.2))

/-- Definitional expansion of `discretePhi`. -/
theorem discretePhi_def [Fintype V] (G : SimpleGraph V) (M : ℕ) (o : V) (p q : ℝ)
    (S : Finset (V × Fin M)) :
    discretePhi G M o p q S =
      ∑ e ∈ outerBdy G M S,
        stParam G M p q e *
          bernProb (stParam G M p q)
            (fun ω ↦ HasDiscretePathIn G ω S 0 o e.1.val (edgeSrc e.2)) := rfl

/-- Nonnegativity of `discretePhi`. -/
theorem discretePhi_nonneg [Fintype V] (G : SimpleGraph V) (M : ℕ) (o : V) {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (S : Finset (V × Fin M)) :
    0 ≤ discretePhi G M o p q S := by
  rw [discretePhi_def]
  refine Finset.sum_nonneg fun e _ ↦ mul_nonneg (stParam_mem_Icc G M hp0 hp1 hq0 hq1 e).1 ?_
  exact bernProb_nonneg (stParam_mem_Icc G M hp0 hp1 hq0 hq1) _

/-- Monotonicity of `discretePhi` in the edge parameters `(p, q)`. -/
theorem discretePhi_mono_param [Fintype V] (G : SimpleGraph V) (M : ℕ) (o : V)
    {p₁ p₂ q₁ q₂ : ℝ} (hp₁0 : 0 ≤ p₁) (hp₁1 : p₁ ≤ 1)
    (hq₁0 : 0 ≤ q₁) (hq₁1 : q₁ ≤ 1) (hp₂0 : 0 ≤ p₂) (hp₂1 : p₂ ≤ 1)
    (hq₂0 : 0 ≤ q₂) (hq₂1 : q₂ ≤ 1) (hp : p₁ ≤ p₂) (hq : q₁ ≤ q₂)
    (S : Finset (V × Fin M)) :
    discretePhi G M o p₁ q₁ S ≤ discretePhi G M o p₂ q₂ S := by
  have hle : ∀ e : Fin M × StepEdge V, stParam G M p₁ q₁ e ≤ stParam G M p₂ q₂ e := by
    rintro ⟨t, u | ⟨u, w⟩⟩
    · simpa using hq
    · by_cases hadj : G.Adj u w
      · rw [stParam_apply, stParam_apply, stepParam_inr_of_adj hadj, stepParam_inr_of_adj hadj]
        exact hp
      · rw [stParam_apply, stParam_apply, stepParam_inr_of_not_adj hadj,
          stepParam_inr_of_not_adj hadj]
  rw [discretePhi_def, discretePhi_def]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  have hmono : IsBoolMono (fun ω : Fin M × StepEdge V → Bool ↦
      HasDiscretePathIn G ω S 0 o e.1.val (edgeSrc e.2)) :=
    fun _ _ hω h ↦ h.mono hω
  exact mul_le_mul (hle e)
    (bernProb_mono_param (stParam_mem_Icc G M hp₁0 hp₁1 hq₁0 hq₁1)
      (stParam_mem_Icc G M hp₂0 hp₂1 hq₂0 hq₂1) hle hmono)
    (bernProb_nonneg (stParam_mem_Icc G M hp₁0 hp₁1 hq₁0 hq₁1) _)
    (stParam_mem_Icc G M hp₂0 hp₂1 hq₂0 hq₂1 e).1

/-- Space-time set of vertices `(v, t)` with no open path to level `M`. -/
def badSet [Fintype V] (G : SimpleGraph V) (M : ℕ) (ω : Fin M × StepEdge V → Bool) :
    Finset (V × Fin M) := by
  classical
  exact Finset.univ.filter fun p ↦ ¬ ∃ y : V, HasDiscretePath G ω p.2.val p.1 M y

/-- Membership characterization for `badSet`. -/
@[simp]
theorem mem_badSet [Fintype V] (G : SimpleGraph V) (M : ℕ) (ω : Fin M × StepEdge V → Bool)
    (p : V × Fin M) :
    p ∈ badSet G M ω ↔ ¬ ∃ y : V, HasDiscretePath G ω p.2.val p.1 M y := by
  classical simp [badSet]

/-- Prepending a single open graph edge to a discrete path. -/
theorem step_path_of_graphEdge {G : SimpleGraph V} {K : ℕ}
    {ω : Fin K × StepEdge V → Bool} {e : Fin K × StepEdge V}
    (hge : isGraphEdge G e.2) (hopen : ω e = true) {b : ℕ} {y : V}
    (hrest : HasDiscretePath G ω (e.1.val + 1) (edgeDst e.2) b y) :
    HasDiscretePath G ω e.1.val (edgeSrc e.2) b y := by
  rcases e with ⟨t, u | ⟨u, w⟩⟩
  · exact .stepVert t.isLt hopen hrest
  · exact .stepDiag t.isLt hge hopen hrest

/-- Forward invariance of `HasDiscretePath` under edge agreement at times `≥ t₀`. -/
theorem hasDiscretePath_of_agree_ge {G : SimpleGraph V} {K : ℕ}
    {ω₁ ω₂ : Fin K × StepEdge V → Bool} {t₀ : ℕ}
    (hω : ∀ e : Fin K × StepEdge V, t₀ ≤ e.1.val → ω₁ e = ω₂ e)
    {a b : ℕ} {u v : V} (ha : t₀ ≤ a) (hp : HasDiscretePath G ω₁ a u b v) :
    HasDiscretePath G ω₂ a u b v := by
  induction hp with
  | refl k hk z => exact .refl k hk z
  | @stepVert k b' hk u' v' hopen _ ih =>
    exact .stepVert hk (hω (⟨k, hk⟩, .inl u') ha ▸ hopen) (ih (by omega))
  | @stepDiag k b' hk u' w' v' hadj hopen _ ih =>
    exact .stepDiag hk hadj (hω (⟨k, hk⟩, .inr (u', w')) ha ▸ hopen) (ih (by omega))

/-- Congruence of `HasDiscretePath` for configurations agreeing at times `≥ t₀`. -/
theorem hasDiscretePath_congr_ge {G : SimpleGraph V} {K : ℕ}
    {ω₁ ω₂ : Fin K × StepEdge V → Bool} {t₀ : ℕ}
    (hω : ∀ e : Fin K × StepEdge V, t₀ ≤ e.1.val → ω₁ e = ω₂ e)
    {a b : ℕ} {u v : V} (ha : t₀ ≤ a) :
    HasDiscretePath G ω₁ a u b v ↔ HasDiscretePath G ω₂ a u b v :=
  ⟨hasDiscretePath_of_agree_ge hω ha,
    hasDiscretePath_of_agree_ge (fun e he ↦ (hω e he).symm) ha⟩

/-- Forward invariance of `HasDiscretePathIn` under edge agreement at times `< t₁`. -/
theorem hasDiscretePathIn_of_agree_lt {G : SimpleGraph V} {K : ℕ}
    {ω₁ ω₂ : Fin K × StepEdge V → Bool} {S : Finset (V × Fin K)} {t₁ : ℕ}
    (hω : ∀ e : Fin K × StepEdge V, e.1.val < t₁ → ω₁ e = ω₂ e)
    {a b : ℕ} {u v : V} (hb : b ≤ t₁) (hp : HasDiscretePathIn G ω₁ S a u b v) :
    HasDiscretePathIn G ω₂ S a u b v := by
  induction hp with
  | refl k hk z hz => exact .refl k hk z hz
  | @stepVert k' b' hk' u' v' hu' hopen hrest ih =>
    have hlt : k' < t₁ := by have := hrest.toPath.le.1; omega
    exact .stepVert hk' hu' (hω (⟨k', hk'⟩, .inl u') hlt ▸ hopen) (ih hb)
  | @stepDiag k' b' hk' u' w' v' hu' hadj hopen hrest ih =>
    have hlt : k' < t₁ := by have := hrest.toPath.le.1; omega
    exact .stepDiag hk' hu' hadj (hω (⟨k', hk'⟩, .inr (u', w')) hlt ▸ hopen) (ih hb)

/-- Congruence of `HasDiscretePathIn` for configurations agreeing at times `< t₁`. -/
theorem hasDiscretePathIn_congr_lt {G : SimpleGraph V} {K : ℕ}
    {ω₁ ω₂ : Fin K × StepEdge V → Bool} {S : Finset (V × Fin K)} {t₁ : ℕ}
    (hω : ∀ e : Fin K × StepEdge V, e.1.val < t₁ → ω₁ e = ω₂ e)
    {a b : ℕ} {u v : V} (hb : b ≤ t₁) :
    HasDiscretePathIn G ω₁ S a u b v ↔ HasDiscretePathIn G ω₂ S a u b v :=
  ⟨hasDiscretePathIn_of_agree_lt hω hb,
    hasDiscretePathIn_of_agree_lt (fun e he ↦ (hω e he).symm) hb⟩

/-- The event `badSet G M ω = S` depends only on exterior edges `¬ isInteriorEdge S e`. -/
theorem badSet_eq_congr_exterior [Fintype V] (G : SimpleGraph V) (M : ℕ)
    (S : Finset (V × Fin M)) {ω₁ ω₂ : Fin M × StepEdge V → Bool}
    (hω : ∀ e : Fin M × StepEdge V, ¬ isInteriorEdge S e → ω₁ e = ω₂ e) :
    badSet G M ω₁ = S ↔ badSet G M ω₂ = S := by
  have imp : ∀ {a b : Fin M × StepEdge V → Bool},
      (∀ e, ¬ isInteriorEdge S e → a e = b e) → badSet G M a = S → badSet G M b = S := by
    intro a b hab hbad
    have hmem_a (v : V) (t : Fin M) :
        (v, t) ∈ S ↔ ¬ ∃ y : V, HasDiscretePath G a t.val v M y := by
      rw [← hbad, mem_badSet]
    ext ⟨v, t⟩
    rw [mem_badSet]
    constructor
    · intro hno
      by_contra hnotS
      obtain ⟨y, hp⟩ := not_not.mp ((not_congr (hmem_a v t)).mp hnotS)
      have htrans : ∀ {k j : ℕ} {u z : V}, HasDiscretePath G a k u j z → j = M →
          HasDiscretePath G b k u j z := by
        intro k j u z h
        induction h with
        | refl r hr w => intro _; exact .refl r hr w
        | @stepVert r j' hr u' z' hopen hrest ih =>
          intro hj
          have hnot_in : (u', ⟨r, hr⟩) ∉ S := fun hin ↦
            (hmem_a u' ⟨r, hr⟩).mp hin ⟨z', hj ▸ .stepVert hr hopen hrest⟩
          have hnot_int : ¬ isInteriorEdge S (⟨r, hr⟩, .inl u') := fun hi ↦
            hnot_in ((isInteriorEdge_iff_src_dst S _).mp hi).choose_spec.1
          exact .stepVert hr (hab _ hnot_int ▸ hopen) (ih hj)
        | @stepDiag r j' hr u' w' z' hadj hopen hrest ih =>
          intro hj
          have hnot_in : (u', ⟨r, hr⟩) ∉ S := fun hin ↦
            (hmem_a u' ⟨r, hr⟩).mp hin ⟨z', hj ▸ .stepDiag hr hadj hopen hrest⟩
          have hnot_int : ¬ isInteriorEdge S (⟨r, hr⟩, .inr (u', w')) := fun hi ↦
            hnot_in ((isInteriorEdge_iff_src_dst S _).mp hi).choose_spec.1
          exact .stepDiag hr hadj (hab _ hnot_int ▸ hopen) (ih hj)
      exact hno ⟨y, htrans hp rfl⟩
    · intro hvS ⟨y, hp⟩
      have hexit_false : ∀ {r : ℕ} (hr : r < M) {e : StepEdge V},
          isGraphEdge G e → (edgeSrc e, ⟨r, hr⟩) ∈ S →
          b (⟨r, hr⟩, e) = true → ¬ isInteriorEdge S (⟨r, hr⟩, e) → False := by
        intro r hr e hge huS hb_open hnot_int
        have ha_open : a (⟨r, hr⟩, e) = true := (hab _ hnot_int).symm ▸ hb_open
        by_cases hnext : r + 1 < M
        · have hnot_dst : (edgeDst e, ⟨r + 1, hnext⟩) ∉ S := fun hmem ↦
            hnot_int ((isInteriorEdge_iff_src_dst S (⟨r, hr⟩, e)).mpr ⟨hnext, huS, hmem⟩)
          obtain ⟨y', hpy'⟩ :=
            not_not.mp ((not_congr (hmem_a (edgeDst e) ⟨r + 1, hnext⟩)).mp hnot_dst)
          exact (hmem_a (edgeSrc e) ⟨r, hr⟩).mp huS
            ⟨y', step_path_of_graphEdge (e := (⟨r, hr⟩, e)) hge ha_open hpy'⟩
        · have hreq : r + 1 = M := by omega
          have hrefl : HasDiscretePath G a (r + 1) (edgeDst e) M (edgeDst e) := by
            rw [hreq]; exact .refl M le_rfl (edgeDst e)
          exact (hmem_a (edgeSrc e) ⟨r, hr⟩).mp huS
            ⟨edgeDst e, step_path_of_graphEdge (e := (⟨r, hr⟩, e)) hge ha_open hrefl⟩
      have hcontra : ∀ {k j : ℕ} {u z : V}, HasDiscretePath G b k u j z → j = M →
          ∀ (hk : k < M), (u, ⟨k, hk⟩) ∈ S → False := by
        intro k j u z h
        induction h with
        | refl r _ _ => intro hj hr _; omega
        | @stepVert r j' hr u' z' hopen _ ih =>
          intro hj _ huS
          by_cases hint : isInteriorEdge S (⟨r, hr⟩, .inl u')
          · obtain ⟨hnext, _, hdstS⟩ := (isInteriorEdge_iff_src_dst S _).mp hint
            exact ih hj hnext hdstS
          · exact hexit_false (e := .inl u') hr trivial huS hopen hint
        | @stepDiag r j' hr u' w' z' hadj hopen _ ih =>
          intro hj _ huS
          by_cases hint : isInteriorEdge S (⟨r, hr⟩, .inr (u', w'))
          · obtain ⟨hnext, _, hdstS⟩ := (isInteriorEdge_iff_src_dst S _).mp hint
            exact ih hj hnext hdstS
          · exact hexit_false (e := .inr (u', w')) hr hadj huS hopen hint
      exact hcontra hp rfl t.isLt hvS
  exact ⟨imp hω, imp fun e he ↦ (hω e he).symm⟩

/-- Exact characterization of pivotal closed edges for survival to level `M` via `badSet` and
`outerBdy`. -/
theorem pivotal_iff_badSet [Fintype V] [DecidableEq V] (G : SimpleGraph V) {M : ℕ} (hM : 0 < M)
    (o : V) (ω : Fin M × StepEdge V → Bool) {e : Fin M × StepEdge V} (he : isGraphEdge G e.2) :
    (ω e = false ∧ ¬ (∃ y : V, HasDiscretePath G ω 0 o M y) ∧
        (∃ y : V, HasDiscretePath G (Function.update ω e true) 0 o M y)) ↔
      ((o, ⟨0, hM⟩) ∈ badSet G M ω ∧ e ∈ outerBdy G M (badSet G M ω) ∧
        HasDiscretePathIn G ω (badSet G M ω) 0 o e.1.val (edgeSrc e.2)) := by
  let S := badSet G M ω
  have hmemS (v : V) (t : Fin M) :
      (v, t) ∈ S ↔ ¬ ∃ y : V, HasDiscretePath G ω t.val v M y := mem_badSet G M ω (v, t)
  constructor
  · rintro ⟨_, hno, ⟨y, hp'⟩⟩
    have ho : (o, ⟨0, hM⟩) ∈ S := (hmemS o ⟨0, hM⟩).mpr hno
    refine ⟨ho, ?_⟩
    have hhit : ∀ {r : ℕ} (hr : r < M) {e' : StepEdge V} {z' : V},
        (⟨r, hr⟩, e') = e → (edgeSrc e', ⟨r, hr⟩) ∈ S →
        HasDiscretePath G (Function.update ω e true) (r + 1) (edgeDst e') M z' →
        e ∈ outerBdy G M S ∧
          HasDiscretePathIn G ω S r (edgeSrc e') e.1.val (edgeSrc e.2) := by
      intro r hr e' z' heq huS hrest
      have ht : e.1 = ⟨r, hr⟩ := congrArg Prod.fst heq.symm
      have hsrc : edgeSrc e.2 = edgeSrc e' := by rw [← heq]
      have hdst : edgeDst e.2 = edgeDst e' := by rw [← heq]
      have hnot_int : ¬ isInteriorEdge S e := by
        intro hi
        obtain ⟨hnext, _, hdstS⟩ := (isInteriorEdge_iff_src_dst S e).mp hi
        have hnext' : r + 1 < M := by simpa [ht] using hnext
        have hdstS' : (edgeDst e', ⟨r + 1, hnext'⟩) ∈ S := by
          convert hdstS using 1
          exact Prod.ext hdst.symm (Fin.ext (by simp [ht]))
        have hrest_ω : HasDiscretePath G ω (r + 1) (edgeDst e') M z' :=
          hasDiscretePath_of_agree_ge (t₀ := r + 1) (fun f hf ↦ by
            have hne : f ≠ e := fun hfe ↦ by
              have hval := congrArg (fun x : Fin M × StepEdge V ↦ x.1.val) hfe
              simp only [ht] at hval; omega
            exact Function.update_of_ne hne true ω) le_rfl hrest
        exact (hmemS (edgeDst e') ⟨r + 1, hnext'⟩).mp hdstS' ⟨z', hrest_ω⟩
      refine ⟨(mem_outerBdy G M S e).mpr ⟨he, by rwa [ht, hsrc], hnot_int⟩, ?_⟩
      rw [ht, hsrc]; exact .refl r hr (edgeSrc e') huS
    have hstay : ∀ {r : ℕ} (hr : r < M) {e' : StepEdge V},
        isGraphEdge G e' → (edgeSrc e', ⟨r, hr⟩) ∈ S → ω (⟨r, hr⟩, e') = true →
        ∃ hnext : r + 1 < M, (edgeDst e', ⟨r + 1, hnext⟩) ∈ S := by
      intro r hr e' hge' huS hopen
      have hnext : r + 1 < M := by
        by_contra hge
        have hreq : r + 1 = M := by omega
        have hrefl : HasDiscretePath G ω (r + 1) (edgeDst e') M (edgeDst e') := by
          rw [hreq]; exact .refl M le_rfl (edgeDst e')
        exact (hmemS (edgeSrc e') ⟨r, hr⟩).mp huS
          ⟨edgeDst e', step_path_of_graphEdge (e := (⟨r, hr⟩, e')) hge' hopen hrefl⟩
      refine ⟨hnext, ?_⟩
      by_contra hnot
      obtain ⟨y', hpy'⟩ :=
        not_not.mp ((not_congr (hmemS (edgeDst e') ⟨r + 1, hnext⟩)).mp hnot)
      exact (hmemS (edgeSrc e') ⟨r, hr⟩).mp huS
        ⟨y', step_path_of_graphEdge (e := (⟨r, hr⟩, e')) hge' hopen hpy'⟩
    have hrec : ∀ {k j : ℕ} {u z : V},
        HasDiscretePath G (Function.update ω e true) k u j z → j = M →
        ∀ (hk : k < M), (u, ⟨k, hk⟩) ∈ S →
        e ∈ outerBdy G M S ∧ HasDiscretePathIn G ω S k u e.1.val (edgeSrc e.2) := by
      intro k j u z h
      induction h with
      | refl r _ _ => intro hj hr _; omega
      | @stepVert r j' hr u' z' hopen' hrest ih =>
        intro hj _ huS
        by_cases heq : ((⟨r, hr⟩, .inl u') : Fin M × StepEdge V) = e
        · exact hhit hr heq huS (hj ▸ hrest)
        · have hopen : ω (⟨r, hr⟩, .inl u') = true := by
            rwa [Function.update_of_ne heq] at hopen'
          obtain ⟨hnext, hnextS⟩ := hstay (e' := .inl u') hr trivial huS hopen
          obtain ⟨heb, hpin⟩ := ih hj hnext hnextS
          exact ⟨heb, .stepVert hr huS hopen hpin⟩
      | @stepDiag r j' hr u' w' z' hadj hopen' hrest ih =>
        intro hj _ huS
        by_cases heq : ((⟨r, hr⟩, .inr (u', w')) : Fin M × StepEdge V) = e
        · exact hhit hr heq huS (hj ▸ hrest)
        · have hopen : ω (⟨r, hr⟩, .inr (u', w')) = true := by
            rwa [Function.update_of_ne heq] at hopen'
          obtain ⟨hnext, hnextS⟩ := hstay (e' := .inr (u', w')) hr hadj huS hopen
          obtain ⟨heb, hpin⟩ := ih hj hnext hnextS
          exact ⟨heb, .stepDiag hr huS hadj hopen hpin⟩
    exact hrec hp' rfl hM ho
  · rintro ⟨ho, heb, hpin⟩
    obtain ⟨hge, hsrcS, hnot_int⟩ := (mem_outerBdy G M S e).mp heb
    have htail : ∃ y : V, HasDiscretePath G ω (e.1.val + 1) (edgeDst e.2) M y := by
      by_cases hnext : e.1.val + 1 < M
      · have hnotS : (edgeDst e.2, ⟨e.1.val + 1, hnext⟩) ∉ S := fun hmem ↦
          hnot_int ((isInteriorEdge_iff_src_dst S e).mpr ⟨hnext, hsrcS, hmem⟩)
        exact not_not.mp ((not_congr (hmemS (edgeDst e.2) ⟨e.1.val + 1, hnext⟩)).mp hnotS)
      · have hreq : e.1.val + 1 = M := by have := e.1.isLt; omega
        refine ⟨edgeDst e.2, ?_⟩
        rw [hreq]; exact .refl M le_rfl (edgeDst e.2)
    have hclosed : ω e = false := by
      by_contra hne
      have hopen : ω e = true := Bool.eq_true_of_not_eq_false hne
      obtain ⟨y, hpy⟩ := htail
      exact (hmemS (edgeSrc e.2) e.1).mp hsrcS ⟨y, step_path_of_graphEdge hge hopen hpy⟩
    have hmono : ∀ f, ω f = true → Function.update ω e true f = true := fun f hf ↦ by
      by_cases hfe : f = e
      · subst hfe; simp
      · simp [hfe, hf]
    obtain ⟨y, hpy⟩ := htail
    have hpath' : HasDiscretePath G (Function.update ω e true) 0 o M y :=
      (hpin.toPath.mono hmono).trans
        (step_path_of_graphEdge hge (Function.update_self e true ω) (hpy.mono hmono))
    exact ⟨hclosed, (hmemS o ⟨0, hM⟩).mp ho, ⟨y, hpath'⟩⟩

end OuterBoundary

/-! ### Logistic Margulis–Russo differential inequality -/

section LogisticRusso

variable {V : Type*} [Fintype V]

/-- Exact derivative of survival probability along the logistic parameter trajectory
`u ↦ (logisticParam p₀ u, logisticParam q₀ u)` expressed via `discretePhi` and `badSet`. -/
theorem hasDerivAt_survProb_logistic [DecidableEq V] (G : SimpleGraph V) {M : ℕ} (hM : 0 < M)
    (o : V) {p₀ q₀ : ℝ} (hp0 : 0 < p₀) (hp1 : p₀ < 1)
    (hq0 : 0 < q₀) (hq1 : q₀ < 1) (u₀ : ℝ) :
    HasDerivAt
      (fun u ↦ ((discreteOp G (logisticParam p₀ u) (logisticParam q₀ u))^[M]
        contactSurvObs) {o})
      (∑ S ∈ Finset.univ.filter (fun S : Finset (V × Fin M) ↦ (o, ⟨0, hM⟩) ∈ S),
        discretePhi G M o (logisticParam p₀ u₀) (logisticParam q₀ u₀) S *
          bernProb (stParam G M (logisticParam p₀ u₀) (logisticParam q₀ u₀))
            (fun ω ↦ badSet G M ω = S)) u₀ := by
  classical
  let π : ℝ → Fin M × StepEdge V → ℝ :=
    fun u ↦ stParam G M (logisticParam p₀ u) (logisticParam q₀ u)
  let surv : (Fin M × StepEdge V → Bool) → Prop :=
    fun ω ↦ ∃ y : V, HasDiscretePath G ω 0 o M y
  have hfun : (fun u ↦ ((discreteOp G (logisticParam p₀ u) (logisticParam q₀ u))^[M]
      contactSurvObs) {o}) = fun u ↦ bernProb (π u) surv :=
    funext fun u ↦ discreteOp_iter_contactSurvObs_singleton G M _ _ o
  rw [hfun]
  have hπ_deriv (e : Fin M × StepEdge V) :
      HasDerivAt (fun u ↦ π u e) (π u₀ e * (1 - π u₀ e)) u₀ := by
    rcases e with ⟨t, x | ⟨x, w⟩⟩
    · simpa [π] using hasDerivAt_logisticParam hq0 hq1 u₀
    · by_cases hadj : G.Adj x w
      · have hconst : (fun u ↦ π u (t, .inr (x, w))) = logisticParam p₀ :=
          funext fun u ↦ by simp [π, stepParam_inr_of_adj hadj]
        rw [hconst]
        simpa [π, stepParam_inr_of_adj hadj] using hasDerivAt_logisticParam hp0 hp1 u₀
      · have hconst : (fun u ↦ π u (t, .inr (x, w))) = fun _ ↦ (0 : ℝ) :=
          funext fun u ↦ by simp [π, stepParam_inr_of_not_adj hadj]
        rw [hconst]
        simpa [π, stepParam_inr_of_not_adj hadj] using hasDerivAt_const u₀ (0 : ℝ)
  have hsurv_mono : IsBoolMono surv := fun _ _ hω ⟨y, hp⟩ ↦ ⟨y, hp.mono hω⟩
  refine (hasDerivAt_bernProb_logistic hπ_deriv hsurv_mono).congr_deriv ?_
  have hterm (e : Fin M × StepEdge V) :
      π u₀ e *
          bernProb (π u₀)
            (fun ω ↦ ω e = false ∧ ¬ surv ω ∧ surv (Function.update ω e true)) =
        ∑ S ∈ Finset.univ.filter (fun S : Finset (V × Fin M) ↦ (o, ⟨0, hM⟩) ∈ S),
          if e ∈ outerBdy G M S then
            π u₀ e *
              bernProb (π u₀) (fun ω ↦ HasDiscretePathIn G ω S 0 o e.1.val (edgeSrc e.2)) *
              bernProb (π u₀) (fun ω ↦ badSet G M ω = S)
          else 0 := by
    by_cases hge : isGraphEdge G e.2
    · have hdecomp :
          bernProb (π u₀)
            (fun ω ↦ ω e = false ∧ ¬ surv ω ∧ surv (Function.update ω e true)) =
            ∑ S ∈ Finset.univ.filter (fun S : Finset (V × Fin M) ↦ (o, ⟨0, hM⟩) ∈ S),
              if e ∈ outerBdy G M S then
                bernProb (π u₀)
                  (fun ω ↦ HasDiscretePathIn G ω S 0 o e.1.val (edgeSrc e.2) ∧
                    badSet G M ω = S)
              else 0 := by
        rw [bernProb_def]
        have hind (ω : Fin M × StepEdge V → Bool) :
            Set.indicator
              {ω' | ω' e = false ∧ ¬ surv ω' ∧ surv (Function.update ω' e true)}
              (fun _ ↦ (1 : ℝ)) ω =
            ∑ S ∈ Finset.univ.filter (fun S : Finset (V × Fin M) ↦ (o, ⟨0, hM⟩) ∈ S),
              if e ∈ outerBdy G M S then
                Set.indicator {ω' | HasDiscretePathIn G ω' S 0 o e.1.val (edgeSrc e.2) ∧
                  badSet G M ω' = S} (fun _ ↦ (1 : ℝ)) ω
              else 0 := by
          have hiff := pivotal_iff_badSet G hM o ω hge
          by_cases hpiv : ω e = false ∧ ¬ surv ω ∧ surv (Function.update ω e true)
          · obtain ⟨ho, heb, hpin⟩ := hiff.mp hpiv
            rw [Set.indicator_of_mem hpiv]
            rw [Finset.sum_eq_single (badSet G M ω)]
            · simp [Set.indicator, heb, hpin]
            · intro S _ hne
              split_ifs
              · simp [Set.indicator, Ne.symm hne]
              · rfl
            · intro hnot
              exact False.elim (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ho⟩))
          · rw [Set.indicator_of_notMem hpiv]
            symm
            refine Finset.sum_eq_zero fun S hS ↦ ?_
            split_ifs with heb
            · refine Set.indicator_of_notMem ?_ _
              rintro ⟨hpin, hbad⟩
              have ho : (o, ⟨0, hM⟩) ∈ badSet G M ω := hbad ▸ (Finset.mem_filter.mp hS).2
              exact hpiv (hiff.mpr ⟨ho, hbad ▸ heb, hbad ▸ hpin⟩)
            · rfl
        rw [show Set.indicator
            {ω' | ω' e = false ∧ ¬ surv ω' ∧ surv (Function.update ω' e true)}
            (fun _ ↦ (1 : ℝ)) = _ from funext hind, bernExp_sum]
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        split_ifs
        · rw [bernProb_def]
        · exact bernExp_const _ 0 |>.trans (by simp)
      rw [hdecomp, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      split_ifs with heb
      · rw [bernProb_and_of_disjoint (π u₀) (isInteriorEdge S)
          (fun _ _ h ↦ hasDiscretePathIn_congr_interior h)
          (fun _ _ h ↦ badSet_eq_congr_exterior G M S h), mul_assoc]
      · simp
    · have hzero : π u₀ e = 0 := by
        rcases e with ⟨t, x | ⟨x, w⟩⟩
        · exact False.elim (hge trivial)
        · simp [π, stepParam_inr_of_not_adj hge]
      rw [hzero, zero_mul]
      symm
      refine Finset.sum_eq_zero fun S _ ↦ ?_
      have hnot : e ∉ outerBdy G M S := fun h ↦ hge ((mem_outerBdy G M S e).mp h).1
      simp [hnot]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [discretePhi_def, Finset.sum_mul, ← Finset.sum_filter]
  have hfilt : (Finset.univ.filter fun e : Fin M × StepEdge V ↦ e ∈ outerBdy G M S) =
      outerBdy G M S := by ext e; simp
  rw [hfilt]

/-- Discrete Duminil-Copin–Tassion sharpness witness: if survival at logistic shift `U ≥ 0` is
strictly below `1 - exp (-U / 2)`, then there exists a space-time set `S ∋ (o, 0)` with
`discretePhi G M o p₀ q₀ S < 1 / 2`. -/
theorem exists_small_discretePhi_of_survProb_lt (G : SimpleGraph V) {M : ℕ} (hM : 0 < M) (o : V)
    {p₀ q₀ U : ℝ} (hp0 : 0 < p₀) (hp1 : p₀ < 1)
    (hq0 : 0 < q₀) (hq1 : q₀ < 1) (hU : 0 ≤ U)
    (hsurv : ((discreteOp G (logisticParam p₀ U) (logisticParam q₀ U))^[M] contactSurvObs) {o} <
      1 - Real.exp (-U / 2)) :
    ∃ S : Finset (V × Fin M),
      (o, ⟨0, hM⟩) ∈ S ∧ discretePhi G M o p₀ q₀ S < 1 / 2 := by
  classical
  by_contra hall
  push Not at hall
  let f : ℝ → ℝ := fun u ↦
    ((discreteOp G (logisticParam p₀ u) (logisticParam q₀ u))^[M] contactSurvObs) {o}
  let g : ℝ → ℝ := fun u ↦ Real.exp (u / 2) * (1 - f u)
  have hf_deriv (u : ℝ) : HasDerivAt f
      (∑ S ∈ Finset.univ.filter (fun S : Finset (V × Fin M) ↦ (o, ⟨0, hM⟩) ∈ S),
        discretePhi G M o (logisticParam p₀ u) (logisticParam q₀ u) S *
          bernProb (stParam G M (logisticParam p₀ u) (logisticParam q₀ u))
            (fun ω ↦ badSet G M ω = S)) u :=
    hasDerivAt_survProb_logistic G hM o hp0 hp1 hq0 hq1 u
  have hsum_bad (u : ℝ) :
      ∑ S ∈ Finset.univ.filter (fun S : Finset (V × Fin M) ↦ (o, ⟨0, hM⟩) ∈ S),
        bernProb (stParam G M (logisticParam p₀ u) (logisticParam q₀ u))
          (fun ω ↦ badSet G M ω = S) = 1 - f u := by
    let πu := stParam G M (logisticParam p₀ u) (logisticParam q₀ u)
    have hpart :
        ∑ S ∈ Finset.univ.filter (fun S : Finset (V × Fin M) ↦ (o, ⟨0, hM⟩) ∈ S),
          bernProb πu (fun ω ↦ badSet G M ω = S) =
        bernProb πu (fun ω ↦ (o, ⟨0, hM⟩) ∈ badSet G M ω) := by
      simp_rw [bernProb_def]
      rw [← bernExp_sum]
      congr 1; funext ω
      by_cases ho : (o, ⟨0, hM⟩) ∈ badSet G M ω
      · simp only [Set.indicator, Set.mem_ofPred_eq, ho, ↓reduceIte]
        rw [Finset.sum_eq_single (badSet G M ω)]
        · simp
        · intro S _ hne; simp [Ne.symm hne]
        · intro hnot; exact False.elim (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ho⟩))
      · simp only [Set.indicator, Set.mem_ofPred_eq, ho, ↓reduceIte]
        refine Finset.sum_eq_zero fun S hS ↦ ?_
        have hne : badSet G M ω ≠ S := fun hbad ↦ ho (hbad ▸ (Finset.mem_filter.mp hS).2)
        simp [hne]
    rw [hpart]
    have heq_not : bernProb πu (fun ω ↦ (o, ⟨0, hM⟩) ∈ badSet G M ω) =
        bernProb πu (fun ω ↦ ¬ ∃ y : V, HasDiscretePath G ω 0 o M y) :=
      bernProb_congr πu fun ω ↦ mem_badSet G M ω (o, ⟨0, hM⟩)
    rw [heq_not, bernProb_not]
    dsimp only [f]
    rw [discreteOp_iter_contactSurvObs_singleton]
  have hf_ge (u : ℝ) (hu : 0 ≤ u) :
      (1 / 2 : ℝ) * (1 - f u) ≤
        ∑ S ∈ Finset.univ.filter (fun S : Finset (V × Fin M) ↦ (o, ⟨0, hM⟩) ∈ S),
          discretePhi G M o (logisticParam p₀ u) (logisticParam q₀ u) S *
            bernProb (stParam G M (logisticParam p₀ u) (logisticParam q₀ u))
              (fun ω ↦ badSet G M ω = S) := by
    rw [← hsum_bad u, Finset.mul_sum]
    refine Finset.sum_le_sum fun S hS ↦ ?_
    have hpu0 := (logisticParam_pos hp0 hp1 u).le
    have hpu1 := (logisticParam_lt_one hp0 hp1 u).le
    have hqu0 := (logisticParam_pos hq0 hq1 u).le
    have hqu1 := (logisticParam_lt_one hq0 hq1 u).le
    have hprob_nn := bernProb_nonneg (stParam_mem_Icc G M hpu0 hpu1 hqu0 hqu1)
      (fun ω ↦ badSet G M ω = S)
    have hphi_ge : 1 / 2 ≤ discretePhi G M o (logisticParam p₀ u) (logisticParam q₀ u) S := by
      refine (hall S (Finset.mem_filter.mp hS).2).trans ?_
      refine discretePhi_mono_param G M o hp0.le hp1.le hq0.le hq1.le hpu0 hpu1 hqu0 hqu1 ?_ ?_ S
      · simpa using logisticParam_mono hp0 hp1 hu
      · simpa using logisticParam_mono hq0 hq1 hu
    exact mul_le_mul_of_nonneg_right hphi_ge hprob_nn
  have hg_deriv (u : ℝ) : HasDerivAt g
      (Real.exp (u / 2) * ((1 / 2 : ℝ) * (1 - f u) -
        ∑ S ∈ Finset.univ.filter (fun S : Finset (V × Fin M) ↦ (o, ⟨0, hM⟩) ∈ S),
          discretePhi G M o (logisticParam p₀ u) (logisticParam q₀ u) S *
            bernProb (stParam G M (logisticParam p₀ u) (logisticParam q₀ u))
              (fun ω ↦ badSet G M ω = S))) u := by
    have hd1 : HasDerivAt (fun x ↦ Real.exp (x / 2)) (Real.exp (u / 2) * (1 / 2)) u := by
      have hdiv : HasDerivAt (fun x : ℝ ↦ x / 2) (1 / 2) u := by
        simpa using (hasDerivAt_id u).div_const (2 : ℝ)
      exact hdiv.exp
    have hd2 : HasDerivAt (fun x ↦ 1 - f x) (-(∑ S ∈ Finset.univ.filter
        (fun S : Finset (V × Fin M) ↦ (o, ⟨0, hM⟩) ∈ S),
          discretePhi G M o (logisticParam p₀ u) (logisticParam q₀ u) S *
            bernProb (stParam G M (logisticParam p₀ u) (logisticParam q₀ u))
              (fun ω ↦ badSet G M ω = S))) u := by
      simpa using (hasDerivAt_const u (1 : ℝ)).fun_sub (hf_deriv u)
    exact (hd1.mul hd2).congr_deriv (by ring)
  have hg_anti : AntitoneOn g (Set.Icc 0 U) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 U)
      (continuous_iff_continuousAt.mpr fun u ↦ (hg_deriv u).continuousAt).continuousOn
      (Differentiable.differentiableOn fun u ↦ (hg_deriv u).differentiableAt) fun u hu ↦ ?_
    rw [(hg_deriv u).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _)
      (sub_nonpos.mpr (hf_ge u (interior_subset hu).1))
  have hle : g U ≤ g 0 := hg_anti ⟨le_rfl, hU⟩ ⟨hU, le_rfl⟩ hU
  have hf0_nn : 0 ≤ f 0 := by
    dsimp only [f]
    rw [logisticParam_zero, logisticParam_zero, discreteOp_iter_contactSurvObs_singleton]
    exact bernProb_nonneg (stParam_mem_Icc G M hp0.le hp1.le hq0.le hq1.le) _
  have hg0 : g 0 ≤ 1 := by
    dsimp only [g]; rw [zero_div, Real.exp_zero, one_mul]; linarith
  have hgu : Real.exp (U / 2) * (1 - f U) ≤ 1 := hle.trans hg0
  have hmul := mul_le_mul_of_nonneg_left hgu (Real.exp_nonneg (-U / 2))
  have hcancel : Real.exp (-U / 2) * (Real.exp (U / 2) * (1 - f U)) = 1 - f U := by
    rw [← mul_assoc, ← Real.exp_add, show -U / 2 + U / 2 = 0 by ring, Real.exp_zero, one_mul]
  rw [hcancel, mul_one] at hmul
  have : 1 - Real.exp (-U / 2) ≤ f U := by linarith
  exact (not_le_of_gt hsurv) this

end LogisticRusso

end ProbabilityTheory

end
