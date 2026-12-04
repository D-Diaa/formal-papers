module

public import PaperLib.Combinatorics.CoxeterPoset.WeakLattice
public import PaperLib.GroupTheory.Coxeter.TitsCone
public import PaperLib.RingTheory.PowerSeries.WeightedAutomaton
public import Mathlib.Computability.DFA

import TauCeti.GroupTheory.Coxeter.Matsumoto

/-!
# Garside Shadows, Garside Projections, and Garside Shadow Automata

For an arbitrary Coxeter system `cs : CoxeterSystem M W` on a group `W` with simple reflections
indexed by `B`, this module develops the Dyer–Hohlweg theory of Garside shadows and the
Hohlweg–Nadeau–Williams theory of Garside shadow automata:

1. **Garside shadows (`CoxeterSystem.IsGarsideShadow`)**: subsets `G : Set W` containing `1` and all
   simple reflections `Set.range cs.simple`, closed under bounded binary joins in the right weak
   order, and closed under suffixes of reduced products (`cs.length (u * v) = cs.length u +
   cs.length v`). Proves the equivalent left-descent stripping criterion
   (`isGarsideShadow_iff_isLeftDescent`), automaticity of `1 ∈ G` for nonempty suffix-closed sets,
   closure under intersections (`isGarsideShadow_univ`, `isGarsideShadow_sInter`,
   `isGarsideShadow_iInter`), and standard parabolic join/suffix closure
   (`parabolic_rightWeakBddSup_mem`, `parabolic_mem_of_mul_length_add`).
2. **Garside projections (`CoxeterSystem.garsideProjection`)**: for any Garside shadow `G`, the
   right-weak join `π_G(w)` of `{g ∈ G | cs.RightWeakLE g w}` lies in `G`, precedes `w` in the
   right weak order, satisfies `∀ g ∈ G, cs.RightWeakLE g w ↔ cs.RightWeakLE g (π_G w)`, acts as the
   identity on `G`, and preserves left descents (`isLeftDescent_garsideProjection_iff`).
3. **Garside shadow automata (`CoxeterSystem.garsideDFA`)**: deterministic automaton over alphabet
   `B` on state space `Option G` (`some ⟨g, hg⟩` for live states, `none` for the dead sink) with
   initial state `some ⟨1, _⟩`, accepting set `{q | q.isSome}`, and step
   `some g ↦ some (π_G(s * g))`
   when `¬ cs.IsLeftDescent g s` (else `none`). Proves the Hohlweg–Nadeau–Williams evaluation
   formula `eval_garsideDFA` (`ω` evaluates to `some ⟨π_G(cs.wordProd ω.reverse), _⟩` when
   `cs.IsReduced ω` and `none` otherwise) and language recognition `accepts_garsideDFA`
   (`{ω | cs.IsReduced ω}`).
4. **Regularity and rationality for finite Garside shadows**: when `[Finite B]` and `G.Finite`,
   `{ω : List B | cs.IsReduced ω}` is regular (`isRegular_isReduced_of_finite_garsideShadow`), and
   its length counting series `cs.reducedWordSeries` is `ℕ`-rational
   (`isSemiringRational_reducedWordSeries`, via `PowerSeries.isSemiringRational_dfaCountingSeries`).
5. **Non-vacuity witnesses**: verified on `CoxeterMatrix.infiniteDihedral` (`I₂(∞)`) with the
   `3`-element finite Garside shadow `G = {1, cs.simple 0, cs.simple 1}`.

## Main declarations

* `CoxeterSystem.IsGarsideShadow`, `CoxeterSystem.isGarsideShadow_def`,
  `CoxeterSystem.isGarsideShadow_iff`, `CoxeterSystem.IsGarsideShadow.one_mem`,
  `CoxeterSystem.IsGarsideShadow.simple_mem`, `CoxeterSystem.isGarsideShadow_iff_isLeftDescent`,
  `CoxeterSystem.isGarsideShadow_univ`, `CoxeterSystem.isGarsideShadow_sInter`,
  `CoxeterSystem.isGarsideShadow_iInter`, `CoxeterSystem.parabolic_rightWeakBddSup_mem`,
  `CoxeterSystem.parabolic_mem_of_mul_length_add`.
* `CoxeterSystem.garsideProjection`, `CoxeterSystem.garsideProjection_mem`,
  `CoxeterSystem.garsideProjection_rightWeakLE`, `CoxeterSystem.le_garsideProjection_of_mem`,
  `CoxeterSystem.mem_rightWeakLE_iff_le_garsideProjection`, `CoxeterSystem.garsideProjection_one`,
  `CoxeterSystem.garsideProjection_eq_self`, `CoxeterSystem.garsideProjection_idem`,
  `CoxeterSystem.isLeftDescent_garsideProjection_iff`.
* `CoxeterSystem.garsideStep`, `CoxeterSystem.garsideDFA`, `CoxeterSystem.eval_garsideDFA`,
  `CoxeterSystem.accepts_garsideDFA`, `CoxeterSystem.isRegular_isReduced_of_finite_garsideShadow`.
* `PowerSeries.dfaCountingSeries`, `PowerSeries.isSemiringRational_dfaCountingSeries`,
  `CoxeterSystem.reducedWordSeries`, `CoxeterSystem.isSemiringRational_reducedWordSeries`.
* `CoxeterSystem.garsideShadow_infiniteDihedral_witness`.
-/

public section

namespace PowerSeries

section DFACountingSeries

/-- The formal power series over `ℕ` counting words of each length accepted by a deterministic
automaton `M : DFA α σ` over an alphabet `α`. -/
noncomputable def dfaCountingSeries {α σ : Type*} (M : DFA α σ) : PowerSeries ℕ :=
  PowerSeries.mk fun n ↦ Set.ncard {f : Fin n → α | M.eval (List.ofFn f) ∈ M.accept}

theorem dfaCountingSeries_def {α σ : Type*} (M : DFA α σ) :
    dfaCountingSeries M =
      PowerSeries.mk (fun n ↦ Set.ncard {f : Fin n → α | M.eval (List.ofFn f) ∈ M.accept}) := by
  unfold dfaCountingSeries
  rfl

@[simp, grind =]
theorem coeff_dfaCountingSeries {α σ : Type*} (M : DFA α σ) (n : ℕ) :
    PowerSeries.coeff n (dfaCountingSeries M) =
      Set.ncard {f : Fin n → α | M.eval (List.ofFn f) ∈ M.accept} := by
  rw [dfaCountingSeries_def, PowerSeries.coeff_mk]

/-- Every finite deterministic automaton over a finite alphabet has an `ℕ`-rational length
counting series (`PowerSeries.IsSemiringRational`). -/
theorem isSemiringRational_dfaCountingSeries {α σ : Type*} [Finite α] [Finite σ]
    (M : DFA α σ) : PowerSeries.IsSemiringRational (dfaCountingSeries M) := by
  classical
  cases nonempty_fintype α
  cases nonempty_fintype σ
  let eα : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let eσ : σ ≃ Fin (Fintype.card σ) := Fintype.equivFin σ
  let V := Option (Fin (Fintype.card σ))
  let EdgeType :=
    (Fin (Fintype.card σ) × Fin (Fintype.card α)) ⊕
      {q : Fin (Fintype.card σ) // eσ.symm q ∈ M.accept}
  let A : WeightedAutomaton ℕ V :=
    { Edge := EdgeType
      src := fun e ↦ match e with
        | Sum.inl (q, _) => some q
        | Sum.inr ⟨q, _⟩ => some q
      dst := fun e ↦ match e with
        | Sum.inl (q, a) => some (eσ (M.step (eσ.symm q) (eα.symm a)))
        | Sum.inr _ => none
      weight := fun e ↦ match e with
        | Sum.inl _ => Polynomial.X
        | Sum.inr _ => 1 }
  have hproper : A.IsCycleProper := by
    intro v p hp
    cases p with
    | nil => simp at hp
    | cons e hs hd rest =>
      rcases e with (⟨q, a⟩ | ⟨q, hq⟩)
      · have hsplit : WeightedAutomaton.AutomatonPath.cons (Sum.inl (q, a)) hs hd rest =
            (WeightedAutomaton.AutomatonPath.cons (Sum.inl (q, a)) hs hd
              (WeightedAutomaton.AutomatonPath.nil _)).append rest := rfl
        have hw1 : (WeightedAutomaton.AutomatonPath.cons (A := A) (Sum.inl (q, a)) hs hd
            (WeightedAutomaton.AutomatonPath.nil _)).pathWeight = Polynomial.X := by
          change A.weight (Sum.inl (q, a)) * 1 = Polynomial.X
          simp [A]
        rw [hsplit, WeightedAutomaton.AutomatonPath.pathWeight_append, hw1]
        simp [Polynomial.mul_coeff_zero]
      · dsimp [A] at hs hd
        subst hd
        cases rest with
        | nil => nomatch hs
        | cons e₂ hs₂ _ _ => rcases e₂ with (⟨_, _⟩ | ⟨_, _⟩) <;> nomatch hs₂
  have hstep_some : ∀ (q r : Fin (Fintype.card σ)),
      A.stepMatrix (some q) (some r) =
        ∑ a ∈ Finset.univ.filter
          (fun a : Fin (Fintype.card α) ↦ eσ (M.step (eσ.symm q) (eα.symm a)) = r),
          ((Polynomial.X : Polynomial ℕ) : PowerSeries ℕ) := by
    intro q r
    rw [WeightedAutomaton.stepMatrix_apply]
    have hbij : Finset.univ.filter (fun e : A.Edge ↦ A.src e = some q ∧ A.dst e = some r) =
        (Finset.univ.filter
          (fun a : Fin (Fintype.card α) ↦ eσ (M.step (eσ.symm q) (eα.symm a)) = r)).map
          ⟨fun a ↦ Sum.inl (q, a), fun a₁ a₂ h ↦ by injection h with hp; injection hp⟩ := by
      ext e
      rcases e with (⟨q', a⟩ | ⟨q', hq'⟩)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, A]
        refine ⟨fun ⟨hq1, hr1⟩ ↦ ?_, fun ⟨a1, hr1, hinj⟩ ↦ ?_⟩
        · injection hq1 with hq_eq
          subst hq_eq
          injection hr1 with hr_eq
          exact ⟨a, hr_eq, rfl⟩
        · change Sum.inl (q, a1) = Sum.inl (q', a) at hinj
          injection hinj with hpair
          injection hpair with hq_eq ha_eq
          subst hq_eq
          subst ha_eq
          exact ⟨rfl, congrArg some hr1⟩
      · simp [A]
    rw [hbij, Finset.sum_map]
    rfl
  have hstep_none_right : ∀ q : Fin (Fintype.card σ),
      A.stepMatrix (some q) none = if eσ.symm q ∈ M.accept then 1 else 0 := by
    intro q
    rw [WeightedAutomaton.stepMatrix_apply]
    by_cases hq : eσ.symm q ∈ M.accept
    · rw [ite_eq_left hq]
      have h1 : (((A.weight (Sum.inr (⟨q, hq⟩ : {x // eσ.symm x ∈ M.accept}))) :
          Polynomial ℕ) : PowerSeries ℕ) = 1 := by simp [A]
      rw [← h1]
      refine Finset.sum_eq_single (Sum.inr (⟨q, hq⟩ : {x // eσ.symm x ∈ M.accept})) ?_ ?_
      · rintro (⟨q', a⟩ | ⟨q', hq'⟩) hm hne
        · simp [A] at hm
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, A] at hm
          injection hm.1 with hq_eq
          subst hq_eq
          exact absurd rfl hne
      · intro hnot
        exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, rfl⟩) hnot
    · rw [ite_eq_right hq]
      refine Finset.sum_eq_zero fun e hm ↦ ?_
      rcases e with (⟨q', a⟩ | ⟨q', hq'⟩)
      · simp [A] at hm
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, A] at hm
        injection hm.1 with hq_eq
        subst hq_eq
        exact absurd hq' hq
  have hstep_none_left : ∀ v : V, A.stepMatrix none v = 0 := by
    intro v
    rw [WeightedAutomaton.stepMatrix_apply]
    refine Finset.sum_eq_zero fun e hm ↦ ?_
    rcases e with (⟨_, _⟩ | ⟨_, _⟩) <;> simp [A] at hm
  have hrec_none : A.recognizedSeries none none = 1 := by
    rw [hproper.recognizedSeries_eq_delta_add_sum none none, ite_eq_left rfl]
    suffices ∑ w : V, A.stepMatrix none w * A.recognizedSeries w none = 0 by rw [this, add_zero]
    exact Finset.sum_eq_zero fun w _ ↦ by rw [hstep_none_left, zero_mul]
  have hrec_some : ∀ q : σ,
      A.recognizedSeries (some (eσ q)) none =
        (if q ∈ M.accept then 1 else 0) +
          ∑ a : α, PowerSeries.X * A.recognizedSeries (some (eσ (M.step q a))) none := by
    intro q
    rw [hproper.recognizedSeries_eq_delta_add_sum (some (eσ q)) none]
    simp only [reduceCtorEq, ↓reduceIte, zero_add]
    rw [Fintype.sum_option, hstep_none_right, eσ.symm_apply_apply, hrec_none, mul_one]
    congr 1
    simp_rw [hstep_some, Finset.sum_mul, Polynomial.coe_X]
    have hcongr : ∑ r : Fin (Fintype.card σ),
        ∑ a ∈ Finset.univ.filter
          (fun a : Fin (Fintype.card α) ↦ eσ (M.step (eσ.symm (eσ q)) (eα.symm a)) = r),
          PowerSeries.X * A.recognizedSeries (some r) none =
        ∑ r : Fin (Fintype.card σ),
          ∑ a ∈ Finset.univ.filter
            (fun a : Fin (Fintype.card α) ↦ eσ (M.step (eσ.symm (eσ q)) (eα.symm a)) = r),
            PowerSeries.X * A.recognizedSeries
              (some (eσ (M.step (eσ.symm (eσ q)) (eα.symm a)))) none :=
      Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun a ha ↦ by
        rw [(Finset.mem_filter.mp ha).2]
    rw [hcongr, Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _)]
    simp only [eσ.symm_apply_apply]
    exact Fintype.sum_equiv eα.symm _ _ fun _ ↦ rfl
  have hcoeff_eq : ∀ (n : ℕ) (q : σ),
      PowerSeries.coeff n (A.recognizedSeries (some (eσ q)) none) =
        Set.ncard {f : Fin n → α | M.evalFrom q (List.ofFn f) ∈ M.accept} := by
    intro n
    induction n with
    | zero =>
      intro q
      rw [hrec_some q, map_add, map_sum]
      have h0 : ∑ x : α, (PowerSeries.coeff 0)
          (PowerSeries.X * A.recognizedSeries (some (eσ (M.step q x))) none) = 0 :=
        Finset.sum_eq_zero fun a _ ↦ by simp
      rw [h0, add_zero]
      by_cases hq : q ∈ M.accept
      · rw [ite_eq_left hq]
        have huniv : {f : Fin 0 → α | M.evalFrom q (List.ofFn f) ∈ M.accept} = Set.univ := by
          ext f; simp [hq]
        rw [huniv, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin,
          pow_zero]
        simp
      · rw [ite_eq_right hq, map_zero]
        have hemp : {f : Fin 0 → α | M.evalFrom q (List.ofFn f) ∈ M.accept} = ∅ := by
          ext f; simp [hq]
        rw [hemp, Set.ncard_empty]
    | succ n ih =>
      intro q
      rw [hrec_some q, map_add, map_sum]
      have hc0 : PowerSeries.coeff (n + 1) (if q ∈ M.accept then (1 : PowerSeries ℕ) else 0) = 0 :=
        by split_ifs <;> simp
      rw [hc0, zero_add]
      simp_rw [PowerSeries.coeff_succ_X_mul, ih]
      have hncard_eq : ∀ (a : α),
          Set.ncard {g : Fin n → α | M.evalFrom (M.step q a) (List.ofFn g) ∈ M.accept} =
            (Finset.univ.filter
              fun g : Fin n → α ↦ M.evalFrom (M.step q a) (List.ofFn g) ∈ M.accept).card := by
        intro a
        rw [← Set.ncard_coe_finset]
        congr 1
        ext g
        simp
      simp_rw [hncard_eq, ← Finset.card_sigma]
      have hS_eq : Set.ncard {f : Fin (n + 1) → α | M.evalFrom q (List.ofFn f) ∈ M.accept} =
          (Finset.univ.filter
            fun f : Fin (n + 1) → α ↦ M.evalFrom q (List.ofFn f) ∈ M.accept).card := by
        rw [← Set.ncard_coe_finset]
        congr 1
        ext f
        simp
      rw [hS_eq]
      refine Finset.card_bij (fun ⟨a, g⟩ _ ↦ Fin.cons a g) ?_ ?_ ?_
      · rintro ⟨a, g⟩ hm
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hm ⊢
        simpa [List.ofFn_succ] using hm
      · rintro ⟨a₁, g₁⟩ _ ⟨a₂, g₂⟩ _ heq
        have ha : a₁ = a₂ := by simpa using congrFun heq 0
        subst ha
        have hg : g₁ = g₂ := by
          ext i
          simpa using congrFun heq i.succ
        subst hg
        rfl
      · intro f hf
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
        refine ⟨⟨f 0, Fin.tail f⟩, ?_, Fin.cons_self_tail f⟩
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and]
        rw [List.ofFn_succ, DFA.evalFrom_cons] at hf
        exact hf
  have hser : A.recognizedSeries (some (eσ M.start)) none = dfaCountingSeries M := by
    ext n
    rw [hcoeff_eq n M.start, coeff_dfaCountingSeries]
    rfl
  rw [← hser]
  exact hproper.isSemiringRational (some (eσ M.start)) none

end DFACountingSeries

end PowerSeries

namespace CoxeterSystem

section GarsideShadow

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- A subset `G : Set W` is a **Garside shadow** for `cs` (Dyer–Hohlweg) if it contains `1` and all
simple reflections `Set.range cs.simple`, is closed under bounded binary joins in the right weak
order, and is closed under suffixes of reduced products (`cs.length (u * v) = cs.length u +
cs.length v`). Including `1 ∈ G` explicitly handles the empty-rank case `B = ∅` where the empty
join is `1`. -/
def IsGarsideShadow (G : Set W) : Prop :=
  (1 : W) ∈ G ∧
    Set.range cs.simple ⊆ G ∧
    (∀ ⦃a b : W⦄, a ∈ G → b ∈ G →
      ∀ h : ∃ z : W, cs.RightWeakLE a z ∧ cs.RightWeakLE b z, cs.rightWeakBddSup h ∈ G) ∧
    (∀ ⦃u v : W⦄, u * v ∈ G → cs.length (u * v) = cs.length u + cs.length v → v ∈ G)

theorem isGarsideShadow_def (G : Set W) :
    cs.IsGarsideShadow G =
      ((1 : W) ∈ G ∧
        Set.range cs.simple ⊆ G ∧
        (∀ ⦃a b : W⦄, a ∈ G → b ∈ G →
          ∀ h : ∃ z : W, cs.RightWeakLE a z ∧ cs.RightWeakLE b z, cs.rightWeakBddSup h ∈ G) ∧
        (∀ ⦃u v : W⦄, u * v ∈ G → cs.length (u * v) = cs.length u + cs.length v → v ∈ G)) := by
  unfold IsGarsideShadow
  rfl

@[simp, grind =]
theorem isGarsideShadow_iff {G : Set W} :
    cs.IsGarsideShadow G ↔
      (1 : W) ∈ G ∧
        Set.range cs.simple ⊆ G ∧
        (∀ ⦃a b : W⦄, a ∈ G → b ∈ G →
          ∀ h : ∃ z : W, cs.RightWeakLE a z ∧ cs.RightWeakLE b z, cs.rightWeakBddSup h ∈ G) ∧
        (∀ ⦃u v : W⦄, u * v ∈ G → cs.length (u * v) = cs.length u + cs.length v → v ∈ G) :=
  Iff.rfl

/-- Every nonempty subset `G` closed under suffixes of reduced products contains `1` (so `1 ∈ G`
is automatic whenever `B` is nonempty). -/
theorem one_mem_of_nonempty_of_suffix_closed {G : Set W} (hne : G.Nonempty)
    (hsuf : ∀ ⦃u v : W⦄, u * v ∈ G → cs.length (u * v) = cs.length u + cs.length v → v ∈ G) :
    (1 : W) ∈ G := by
  obtain ⟨g, hg⟩ := hne
  exact hsuf (u := g) (v := 1) (by simpa using hg) (by simp)

end GarsideShadow

section GarsideShadowMethods

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- Every Garside shadow contains the identity `1`. -/
theorem IsGarsideShadow.one_mem {G : Set W} (hG : cs.IsGarsideShadow G) : (1 : W) ∈ G := hG.1

/-- Every Garside shadow contains all simple reflections. -/
theorem IsGarsideShadow.simple_mem {G : Set W} (hG : cs.IsGarsideShadow G) (i : B) :
    cs.simple i ∈ G :=
  hG.2.1 ⟨i, rfl⟩

/-- Every Garside shadow is closed under bounded binary joins in the right weak order. -/
theorem IsGarsideShadow.rightWeakBddSup_mem {G : Set W} (hG : cs.IsGarsideShadow G)
    {a b : W} (ha : a ∈ G) (hb : b ∈ G) (h : ∃ z : W, cs.RightWeakLE a z ∧ cs.RightWeakLE b z) :
    cs.rightWeakBddSup h ∈ G :=
  hG.2.2.1 ha hb h

/-- Every Garside shadow is closed under suffixes of reduced decompositions. -/
theorem IsGarsideShadow.mem_of_mul_length_add {G : Set W} (hG : cs.IsGarsideShadow G)
    {u v : W} (huv : u * v ∈ G) (hlen : cs.length (u * v) = cs.length u + cs.length v) :
    v ∈ G :=
  hG.2.2.2 huv hlen

/-- Left-weak order formulation of suffix closure: if `w ∈ G` and `cs.LeftWeakLE v w`, then
`v ∈ G`. -/
theorem IsGarsideShadow.mem_of_leftWeakLE {G : Set W} (hG : cs.IsGarsideShadow G)
    {v w : W} (hw : w ∈ G) (hvw : cs.LeftWeakLE v w) : v ∈ G := by
  have hprod : (w * v⁻¹) * v = w := inv_mul_cancel_right w v
  have hlen : cs.length ((w * v⁻¹) * v) = cs.length (w * v⁻¹) + cs.length v := by
    rw [hprod]
    exact (cs.leftWeakLE_iff.mp hvw).symm
  exact hG.mem_of_mul_length_add (hprod.symm ▸ hw) hlen

/-- Stripping a left descent from an element of a Garside shadow stays inside the Garside shadow. -/
theorem IsGarsideShadow.simple_mul_mem_of_isLeftDescent {G : Set W} (hG : cs.IsGarsideShadow G)
    {w : W} (hw : w ∈ G) {i : B} (hi : cs.IsLeftDescent w i) :
    cs.simple i * w ∈ G := by
  have hprod : cs.simple i * (cs.simple i * w) = w := cs.simple_mul_simple_cancel_left (i := i)
  have hlen : cs.length (cs.simple i * (cs.simple i * w)) =
      cs.length (cs.simple i) + cs.length (cs.simple i * w) := by
    rw [hprod, cs.length_simple]
    have := cs.isLeftDescent_iff.mp hi
    omega
  exact hG.mem_of_mul_length_add (u := cs.simple i) (v := cs.simple i * w) (hprod.symm ▸ hw) hlen

/-- Existence and uniqueness of the Garside projection `π_G(w)` of `w : W` onto a Garside shadow
`G`: the unique element of `G` below `w` in the right weak order that dominates every `g ∈ G` with
`cs.RightWeakLE g w`. -/
theorem IsGarsideShadow.existsUnique_projection {G : Set W} (hG : cs.IsGarsideShadow G) (w : W) :
    ∃! p : W, p ∈ G ∧ cs.RightWeakLE p w ∧ ∀ g ∈ G, cs.RightWeakLE g w → cs.RightWeakLE g p := by
  classical
  have hfin : {g ∈ G | cs.RightWeakLE g w}.Finite :=
    (cs.finite_setOf_rightWeakLE w).subset fun _ hg ↦ hg.2
  have hfold : ∀ S : Finset W, (∀ g ∈ S, g ∈ G ∧ cs.RightWeakLE g w) →
      ∃ p : W, p ∈ G ∧ cs.RightWeakLE p w ∧ ∀ g ∈ S, cs.RightWeakLE g p := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      exact fun _ ↦ ⟨1, hG.one_mem, cs.one_rightWeakLE w, by simp⟩
    | insert a s ha ih =>
      intro hS
      have ha_mem := hS a (Finset.mem_insert_self a s)
      obtain ⟨p₀, hp₀G, hp₀w, hp₀_ge⟩ := ih fun g hg ↦ hS g (Finset.mem_insert_of_mem hg)
      let hub : ∃ z : W, cs.RightWeakLE a z ∧ cs.RightWeakLE p₀ z := ⟨w, ha_mem.2, hp₀w⟩
      refine ⟨cs.rightWeakBddSup hub, hG.rightWeakBddSup_mem ha_mem.1 hp₀G hub,
        cs.rightWeakBddSup_le hub ha_mem.2 hp₀w, fun g hg ↦ ?_⟩
      rcases Finset.mem_insert.mp hg with rfl | hgs
      · exact cs.le_rightWeakBddSup_left hub
      · exact (hp₀_ge g hgs).trans (cs.le_rightWeakBddSup_right hub)
  obtain ⟨p, hpG, hpw, hp_ge⟩ := hfold hfin.toFinset fun g hg ↦ hfin.mem_toFinset.mp hg
  refine ⟨p, ⟨hpG, hpw, fun g hgG hgw ↦ hp_ge g (hfin.mem_toFinset.mpr ⟨hgG, hgw⟩)⟩, ?_⟩
  rintro q ⟨hqG, hqw, hq_ge⟩
  exact (hp_ge q (hfin.mem_toFinset.mpr ⟨hqG, hqw⟩)).antisymm (hq_ge p hpG hpw)

end GarsideShadowMethods

section GarsideProjectionAndAutomaton

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- Characterization of Garside shadows replacing general reduced-product suffix closure by
single-step left-descent stripping `cs.IsLeftDescent w i → cs.simple i * w ∈ G`. -/
theorem isGarsideShadow_iff_isLeftDescent {G : Set W} :
    cs.IsGarsideShadow G ↔
      (1 : W) ∈ G ∧
        Set.range cs.simple ⊆ G ∧
        (∀ ⦃a b : W⦄, a ∈ G → b ∈ G →
          ∀ h : ∃ z : W, cs.RightWeakLE a z ∧ cs.RightWeakLE b z, cs.rightWeakBddSup h ∈ G) ∧
        (∀ ⦃w : W⦄, w ∈ G → ∀ i : B, cs.IsLeftDescent w i → cs.simple i * w ∈ G) := by
  refine ⟨fun hG ↦ ⟨hG.one_mem, hG.2.1, hG.2.2.1,
    fun _ hw _ hi ↦ hG.simple_mul_mem_of_isLeftDescent hw hi⟩,
    fun ⟨h1, hS, hsup, hdesc⟩ ↦ ⟨h1, hS, hsup, ?_⟩⟩
  suffices ∀ (n : ℕ) ⦃u v : W⦄, cs.length u = n → u * v ∈ G →
      cs.length (u * v) = cs.length u + cs.length v → v ∈ G from
    fun u v huv hlen ↦ this (cs.length u) rfl huv hlen
  intro n
  induction n with
  | zero =>
    intro u v hu0 huv _
    rw [cs.length_eq_zero_iff.mp hu0, one_mul] at huv
    exact huv
  | succ n ih =>
    intro u v hun huv hlen
    have hu_ne : u ≠ 1 := fun h ↦ by rw [h, cs.length_one] at hun; omega
    obtain ⟨i, hi⟩ := cs.exists_leftDescent_of_ne_one hu_ne
    have hiu_len : cs.length (cs.simple i * u) = n := by
      have := cs.isLeftDescent_iff.mp hi; omega
    have hi_uv : cs.IsLeftDescent (u * v) i := by
      have hmul : cs.simple i * (u * v) = (cs.simple i * u) * v := (mul_assoc _ _ _).symm
      have hle := cs.length_mul_le (cs.simple i * u) v
      rcases cs.length_simple_mul (u * v) i with hinc | hdec
      · rw [hmul] at hinc; omega
      · exact cs.isLeftDescent_iff.mpr hdec
    have huv' : (cs.simple i * u) * v ∈ G := by
      rw [mul_assoc]
      exact hdesc huv i hi_uv
    have hlen' : cs.length ((cs.simple i * u) * v) =
        cs.length (cs.simple i * u) + cs.length v := by
      have hle := cs.length_mul_le (cs.simple i * u) v
      have hge := cs.length_mul_le (cs.simple i) ((cs.simple i * u) * v)
      rw [← mul_assoc, cs.simple_mul_simple_cancel_left, cs.length_simple] at hge
      omega
    exact ih hiu_len huv' hlen'

/-- The full Coxeter group `Set.univ` is a Garside shadow. -/
theorem isGarsideShadow_univ : cs.IsGarsideShadow Set.univ :=
  ⟨trivial, Set.subset_univ _, fun _ _ _ _ _ ↦ trivial, fun _ _ _ _ ↦ trivial⟩

/-- Any intersection of Garside shadows is a Garside shadow. -/
theorem isGarsideShadow_sInter {𝒮 : Set (Set W)} (h : ∀ G ∈ 𝒮, cs.IsGarsideShadow G) :
    cs.IsGarsideShadow (⋂₀ 𝒮) :=
  ⟨fun G hG ↦ (h G hG).one_mem,
    fun _ hx G hG ↦ (h G hG).2.1 hx,
    fun _ _ ha hb hub G hG ↦ (h G hG).rightWeakBddSup_mem (ha G hG) (hb G hG) hub,
    fun _ _ huv hlen G hG ↦ (h G hG).mem_of_mul_length_add (huv G hG) hlen⟩

/-- Any indexed intersection of Garside shadows is a Garside shadow. -/
theorem isGarsideShadow_iInter {ι : Sort*} {f : ι → Set W}
    (h : ∀ i, cs.IsGarsideShadow (f i)) : cs.IsGarsideShadow (⋂ i, f i) := by
  rw [← Set.sInter_range]
  exact cs.isGarsideShadow_sInter (by rintro _ ⟨i, rfl⟩; exact h i)

private lemma mem_parabolic_of_rightWeakLE {I : Set B} {x y : W}
    (hy : y ∈ cs.parabolic I) (hxy : cs.RightWeakLE x y) : x ∈ cs.parabolic I := by
  have hinv : cs.leftInversions (cs.parabolicProj I x) = cs.leftInversions x := by
    rw [cs.leftInversions_parabolicProj]
    exact Set.inter_eq_self_of_subset_left
      ((cs.rightWeakLE_iff_leftInversions_subset.mp hxy).trans
        (cs.leftInversions_subset_parabolic hy))
  rw [← cs.leftInversions_injective hinv]
  exact cs.parabolicProj_mem I x

/-- Every standard parabolic subgroup `cs.parabolic I` is closed under bounded right-weak joins. -/
theorem parabolic_rightWeakBddSup_mem (I : Set B) {a b : W}
    (ha : a ∈ cs.parabolic I) (hb : b ∈ cs.parabolic I)
    (hub : ∃ z : W, cs.RightWeakLE a z ∧ cs.RightWeakLE b z) :
    cs.rightWeakBddSup hub ∈ cs.parabolic I := by
  rcases hub with ⟨z, haz, hbz⟩
  have hap : cs.RightWeakLE a (cs.parabolicProj I z) :=
    (cs.rightWeakLE_parabolicProj_iff ha).mpr haz
  have hbp : cs.RightWeakLE b (cs.parabolicProj I z) :=
    (cs.rightWeakLE_parabolicProj_iff hb).mpr hbz
  exact cs.mem_parabolic_of_rightWeakLE (cs.parabolicProj_mem I z)
    (cs.rightWeakBddSup_le ⟨z, haz, hbz⟩ hap hbp)

/-- Every standard parabolic subgroup `cs.parabolic I` is closed under reduced-product suffixes. -/
theorem parabolic_mem_of_mul_length_add (I : Set B) {u v : W}
    (huv : u * v ∈ cs.parabolic I) (hlen : cs.length (u * v) = cs.length u + cs.length v) :
    v ∈ cs.parabolic I := by
  have hinv_le : cs.RightWeakLE v⁻¹ (u * v)⁻¹ := by
    rw [cs.rightWeakLE_iff]
    have heq : (v⁻¹)⁻¹ * (u * v)⁻¹ = u⁻¹ := by group
    rw [heq, cs.length_inv, cs.length_inv, cs.length_inv, add_comm]
    exact hlen.symm
  exact inv_inv v ▸ inv_mem (cs.mem_parabolic_of_rightWeakLE (inv_mem huv) hinv_le)

/-- The **Garside projection** `π_G(w)` of `w : W` onto a Garside shadow `G`, defined as the
right-weak join of `{g ∈ G | cs.RightWeakLE g w}`. -/
noncomputable def garsideProjection {G : Set W} (hG : cs.IsGarsideShadow G) (w : W) : W :=
  (hG.existsUnique_projection w).choose

theorem garsideProjection_def {G : Set W} (hG : cs.IsGarsideShadow G) (w : W) :
    cs.garsideProjection hG w = (hG.existsUnique_projection w).choose := by
  unfold garsideProjection
  rfl

/-- `cs.garsideProjection hG w` lies in `G`. -/
theorem garsideProjection_mem {G : Set W} (hG : cs.IsGarsideShadow G) (w : W) :
    cs.garsideProjection hG w ∈ G :=
  (hG.existsUnique_projection w).choose_spec.1.1

/-- `cs.garsideProjection hG w` precedes `w` in the right weak order. -/
theorem garsideProjection_rightWeakLE {G : Set W} (hG : cs.IsGarsideShadow G) (w : W) :
    cs.RightWeakLE (cs.garsideProjection hG w) w :=
  (hG.existsUnique_projection w).choose_spec.1.2.1

/-- Every `g ∈ G` preceding `w` in the right weak order precedes `cs.garsideProjection hG w`. -/
theorem le_garsideProjection_of_mem {G : Set W} (hG : cs.IsGarsideShadow G) {g w : W}
    (hg : g ∈ G) (hgw : cs.RightWeakLE g w) :
    cs.RightWeakLE g (cs.garsideProjection hG w) :=
  (hG.existsUnique_projection w).choose_spec.1.2.2 g hg hgw

/-- Universal property of `cs.garsideProjection`: for `g ∈ G`, `cs.RightWeakLE g w` if and only if
`cs.RightWeakLE g (cs.garsideProjection hG w)`. -/
theorem mem_rightWeakLE_iff_le_garsideProjection {G : Set W} (hG : cs.IsGarsideShadow G)
    {g w : W} (hg : g ∈ G) :
    cs.RightWeakLE g (cs.garsideProjection hG w) ↔ cs.RightWeakLE g w :=
  ⟨fun h ↦ h.trans (cs.garsideProjection_rightWeakLE hG w),
    cs.le_garsideProjection_of_mem hG hg⟩

/-- Uniqueness characterization of `cs.garsideProjection hG w`. -/
theorem garsideProjection_eq_iff {G : Set W} (hG : cs.IsGarsideShadow G) {p w : W} :
    cs.garsideProjection hG w = p ↔
      p ∈ G ∧ cs.RightWeakLE p w ∧ ∀ g ∈ G, cs.RightWeakLE g w → cs.RightWeakLE g p :=
  ⟨fun h ↦ h ▸ (hG.existsUnique_projection w).choose_spec.1,
    fun hp ↦ ((hG.existsUnique_projection w).choose_spec.2 p hp).symm⟩

/-- `cs.garsideProjection hG` fixes every element of `G`. -/
theorem garsideProjection_eq_self {G : Set W} (hG : cs.IsGarsideShadow G) {g : W} (hg : g ∈ G) :
    cs.garsideProjection hG g = g :=
  (cs.garsideProjection_eq_iff hG).mpr ⟨hg, cs.rightWeakLE_refl g, fun _ _ h ↦ h⟩

@[simp, grind =]
theorem garsideProjection_one {G : Set W} (hG : cs.IsGarsideShadow G) :
    cs.garsideProjection hG 1 = 1 :=
  cs.garsideProjection_eq_self hG hG.one_mem

@[simp, grind =]
theorem garsideProjection_simple {G : Set W} (hG : cs.IsGarsideShadow G) (i : B) :
    cs.garsideProjection hG (cs.simple i) = cs.simple i :=
  cs.garsideProjection_eq_self hG (hG.simple_mem i)

@[simp, grind =]
theorem garsideProjection_idem {G : Set W} (hG : cs.IsGarsideShadow G) (w : W) :
    cs.garsideProjection hG (cs.garsideProjection hG w) = cs.garsideProjection hG w :=
  cs.garsideProjection_eq_self hG (cs.garsideProjection_mem hG w)

/-- Monotonicity of `cs.garsideProjection hG` with respect to `cs.RightWeakLE`. -/
theorem garsideProjection_mono {G : Set W} (hG : cs.IsGarsideShadow G) {u w : W}
    (huw : cs.RightWeakLE u w) :
    cs.RightWeakLE (cs.garsideProjection hG u) (cs.garsideProjection hG w) :=
  cs.le_garsideProjection_of_mem hG (cs.garsideProjection_mem hG u)
    ((cs.garsideProjection_rightWeakLE hG u).trans huw)

/-- **Hohlweg–Nadeau–Williams left-descent invariance** (Proposition 2.6 of
Hohlweg–Nadeau–Williams): `cs.garsideProjection hG w` and `w` have the exact same left descents. -/
@[simp, grind =]
theorem isLeftDescent_garsideProjection_iff {G : Set W} (hG : cs.IsGarsideShadow G)
    (w : W) (s : B) :
    cs.IsLeftDescent (cs.garsideProjection hG w) s ↔ cs.IsLeftDescent w s := by
  rw [← cs.simple_rightWeakLE_iff_isLeftDescent, ← cs.simple_rightWeakLE_iff_isLeftDescent]
  exact cs.mem_rightWeakLE_iff_le_garsideProjection hG (hG.simple_mem s)

/-- Key transition identity of Hohlweg–Nadeau–Williams (Lemma 2.7): for any `w : W` and `s : B`
with `¬ cs.IsLeftDescent w s`, setting `p = cs.garsideProjection hG w`, we have
`cs.garsideProjection hG (cs.simple s * p) = cs.garsideProjection hG (cs.simple s * w)`. -/
theorem garsideProjection_simple_mul_garsideProjection {G : Set W} (hG : cs.IsGarsideShadow G)
    {w : W} {s : B} (hs : ¬ cs.IsLeftDescent w s) :
    cs.garsideProjection hG (cs.simple s * cs.garsideProjection hG w) =
      cs.garsideProjection hG (cs.simple s * w) := by
  set p := cs.garsideProjection hG w
  have hp_not : ¬ cs.IsLeftDescent p s := by
    rwa [cs.isLeftDescent_garsideProjection_iff]
  have hsp_s : cs.IsLeftDescent (cs.simple s * p) s := by
    rw [cs.isLeftDescent_iff_not_isLeftDescent_mul, cs.simple_mul_simple_cancel_left]
    exact hp_not
  have hsw_s : cs.IsLeftDescent (cs.simple s * w) s := by
    rw [cs.isLeftDescent_iff_not_isLeftDescent_mul, cs.simple_mul_simple_cancel_left]
    exact hs
  have hsp_le_sw : cs.RightWeakLE (cs.simple s * p) (cs.simple s * w) := by
    rw [cs.rightWeakLE_simple_mul_iff hsp_s hsw_s, cs.simple_mul_simple_cancel_left,
      cs.simple_mul_simple_cancel_left]
    exact cs.garsideProjection_rightWeakLE hG w
  refine (cs.garsideProjection_mono hG hsp_le_sw).antisymm ?_
  set q := cs.garsideProjection hG (cs.simple s * w)
  have hqG : q ∈ G := cs.garsideProjection_mem hG (cs.simple s * w)
  have hq_le_sw : cs.RightWeakLE q (cs.simple s * w) :=
    cs.garsideProjection_rightWeakLE hG (cs.simple s * w)
  have hq_s : cs.IsLeftDescent q s :=
    (cs.isLeftDescent_garsideProjection_iff hG (cs.simple s * w) s).mpr hsw_s
  have hsqG : cs.simple s * q ∈ G := hG.simple_mul_mem_of_isLeftDescent hqG hq_s
  have hsq_le_w : cs.RightWeakLE (cs.simple s * q) w := by
    have h := (cs.rightWeakLE_simple_mul_iff hq_s hsw_s).mp hq_le_sw
    rwa [cs.simple_mul_simple_cancel_left] at h
  have hsq_le_p : cs.RightWeakLE (cs.simple s * q) p :=
    cs.le_garsideProjection_of_mem hG hsqG hsq_le_w
  have hq_le_sp : cs.RightWeakLE q (cs.simple s * p) := by
    rw [cs.rightWeakLE_simple_mul_iff hq_s hsp_s, cs.simple_mul_simple_cancel_left]
    exact hsq_le_p
  exact cs.le_garsideProjection_of_mem hG hqG hq_le_sp

/-- Partial transition step on `Option G` for the Garside shadow automaton `𝒜_G`: from live state
`some ⟨g, hg⟩` on input `s : B`, steps to `some ⟨π_G(s * g), _⟩` when `¬ cs.IsLeftDescent g s`
(`ℓ(s g) > ℓ(g)`), and to the dead sink `none` otherwise. -/
noncomputable def garsideStep {G : Set W} (hG : cs.IsGarsideShadow G) :
    Option G → B → Option G
  | none, _ => none
  | some g, s =>
    by
      classical
      exact if ¬ cs.IsLeftDescent g.1 s then
        some ⟨cs.garsideProjection hG (cs.simple s * g.1), cs.garsideProjection_mem hG _⟩
      else
        none

@[simp]
theorem garsideStep_none {G : Set W} (hG : cs.IsGarsideShadow G) (s : B) :
    cs.garsideStep hG none s = none := by
  unfold garsideStep
  rfl

theorem garsideStep_some_of_not_isLeftDescent {G : Set W} (hG : cs.IsGarsideShadow G)
    (g : G) {s : B} (hs : ¬ cs.IsLeftDescent g.1 s) :
    cs.garsideStep hG (some g) s =
      some ⟨cs.garsideProjection hG (cs.simple s * g.1), cs.garsideProjection_mem hG _⟩ := by
  classical
  unfold garsideStep
  simp [hs]

theorem garsideStep_some_of_isLeftDescent {G : Set W} (hG : cs.IsGarsideShadow G)
    (g : G) {s : B} (hs : cs.IsLeftDescent g.1 s) :
    cs.garsideStep hG (some g) s = none := by
  classical
  unfold garsideStep
  simp [hs]

/-- The **Garside shadow automaton** `𝒜_G` completed to a total deterministic automaton
`DFA B (Option G)` by adjoining a single non-accepting dead state `none`. -/
noncomputable def garsideDFA {G : Set W} (hG : cs.IsGarsideShadow G) : DFA B (Option G) where
  step := cs.garsideStep hG
  start := some ⟨1, hG.one_mem⟩
  accept := {q | q.isSome = true}

theorem garsideDFA_def {G : Set W} (hG : cs.IsGarsideShadow G) :
    cs.garsideDFA hG =
      { step := cs.garsideStep hG
        start := some ⟨1, hG.one_mem⟩
        accept := {q | q.isSome = true} } := by
  unfold garsideDFA
  rfl

@[simp]
theorem evalFrom_garsideDFA_none {G : Set W} (hG : cs.IsGarsideShadow G) (ω : List B) :
    (cs.garsideDFA hG).evalFrom none ω = none := by
  induction ω with
  | nil => rfl
  | cons s ω ih =>
    rw [DFA.evalFrom_cons]
    have hstep : (cs.garsideDFA hG).step none s = none := by
      rw [cs.garsideDFA_def]
      exact cs.garsideStep_none hG s
    rw [hstep]
    exact ih

/-- **Hohlweg–Nadeau–Williams evaluation theorem** (`Theorem 1.2` of Hohlweg–Nadeau–Williams):
for every word `ω : List B`, `(cs.garsideDFA hG).eval ω` equals
`some ⟨cs.garsideProjection hG (cs.wordProd ω.reverse), _⟩` if `cs.IsReduced ω`, and `none`
otherwise. -/
theorem eval_garsideDFA {G : Set W} (hG : cs.IsGarsideShadow G) (ω : List B) :
    (cs.garsideDFA hG).eval ω =
      (by
        classical
        exact if cs.IsReduced ω then
          some ⟨cs.garsideProjection hG (cs.wordProd ω.reverse), cs.garsideProjection_mem hG _⟩
        else
          none) := by
  classical
  induction ω using List.reverseRecOn with
  | nil =>
    have hred : cs.IsReduced ([] : List B) := by simp [IsReduced]
    simp [garsideDFA_def, DFA.eval, hred]
  | append_singleton ω s ih =>
    rw [DFA.eval_append_singleton, ih, List.reverse_append, List.reverse_singleton,
      List.singleton_append, cs.wordProd_cons]
    by_cases hω : cs.IsReduced ω
    · rw [ite_eq_left hω]
      have hrev_red : cs.IsReduced ω.reverse := (cs.isReduced_reverse_iff ω).mpr hω
      have hcat_iff : cs.IsReduced (ω ++ [s]) ↔ ¬ cs.IsLeftDescent (cs.wordProd ω.reverse) s := by
        rw [← cs.isReduced_reverse_iff (ω ++ [s]), List.reverse_append, List.reverse_singleton,
          List.singleton_append]
        refine ⟨fun hcs hL ↦ ?_, fun hnotL ↦ ?_⟩
        · have hlt := cs.isLeftDescent_iff.mp hL
          have heq := hcs.eq
          rw [cs.wordProd_cons, List.length_cons, ← hrev_red.eq] at heq
          omega
        · rw [IsReduced, cs.wordProd_cons, List.length_cons, ← hrev_red.eq]
          rcases cs.length_simple_mul (cs.wordProd ω.reverse) s with hinc | hdec
          · exact hinc
          · exact absurd (cs.isLeftDescent_iff.mpr hdec) hnotL
      by_cases hnotL : ¬ cs.IsLeftDescent (cs.wordProd ω.reverse) s
      · have hcat : cs.IsReduced (ω ++ [s]) := hcat_iff.mpr hnotL
        rw [ite_eq_left hcat]
        have hp_notL : ¬ cs.IsLeftDescent (cs.garsideProjection hG (cs.wordProd ω.reverse)) s := by
          rwa [cs.isLeftDescent_garsideProjection_iff]
        rw [cs.garsideDFA_def]
        change cs.garsideStep hG (some ⟨cs.garsideProjection hG (cs.wordProd ω.reverse), _⟩) s = _
        rw [cs.garsideStep_some_of_not_isLeftDescent hG _ hp_notL]
        exact congrArg some
          (Subtype.ext (cs.garsideProjection_simple_mul_garsideProjection hG hnotL))
      · have hcat : ¬ cs.IsReduced (ω ++ [s]) := fun hc ↦ hnotL (hcat_iff.mp hc)
        rw [ite_eq_right hcat]
        push Not at hnotL
        have hp_L : cs.IsLeftDescent (cs.garsideProjection hG (cs.wordProd ω.reverse)) s :=
          (cs.isLeftDescent_garsideProjection_iff hG _ s).mpr hnotL
        rw [cs.garsideDFA_def]
        change cs.garsideStep hG (some ⟨cs.garsideProjection hG (cs.wordProd ω.reverse), _⟩) s = _
        exact cs.garsideStep_some_of_isLeftDescent hG _ hp_L
    · have hcat : ¬ cs.IsReduced (ω ++ [s]) := fun hc ↦
        hω (by simpa using hc.take ω.length)
      rw [ite_eq_right hω, ite_eq_right hcat, cs.garsideDFA_def]
      exact cs.garsideStep_none hG s

/-- **Hohlweg–Nadeau–Williams language theorem** (`thm:GarsideAutomaton`): for any Garside shadow
`G`, the Garside shadow automaton `cs.garsideDFA hG` recognizes the exact language of reduced words
`{ω : List B | cs.IsReduced ω}`. -/
@[simp, grind =]
theorem accepts_garsideDFA {G : Set W} (hG : cs.IsGarsideShadow G) :
    (cs.garsideDFA hG).accepts = {ω : List B | cs.IsReduced ω} := by
  classical
  ext ω
  change (cs.garsideDFA hG).eval ω ∈ (cs.garsideDFA hG).accept ↔ cs.IsReduced ω
  have hacc : (cs.garsideDFA hG).accept = {q | q.isSome = true} := by
    rw [cs.garsideDFA_def]
  rw [hacc, Set.mem_ofPred_eq, cs.eval_garsideDFA hG ω]
  by_cases h : cs.IsReduced ω
  · rw [ite_eq_left h]; simp [h]
  · rw [ite_eq_right h]; simp [h]

/-- Whenever `cs` admits a finite Garside shadow `G`, the language of reduced words
`{ω : List B | cs.IsReduced ω}` is regular. -/
theorem isRegular_isReduced_of_finite_garsideShadow {G : Set W} (hG : cs.IsGarsideShadow G)
    (hfin : G.Finite) : Language.IsRegular ({ω : List B | cs.IsReduced ω} : Language B) := by
  have _ : Finite G := hfin.to_subtype
  cases nonempty_fintype (Option G)
  exact Language.isRegular_iff.mpr ⟨Option G, inferInstance, cs.garsideDFA hG,
    cs.accepts_garsideDFA hG⟩

/-- The formal power series over `ℕ` counting reduced words of each length in `cs`:
`Red(X) = ∑_{n ≥ 0} |{f : Fin n → B | cs.IsReduced (List.ofFn f)}| X^n`. -/
noncomputable def reducedWordSeries : PowerSeries ℕ :=
  PowerSeries.mk fun n ↦ Set.ncard {f : Fin n → B | cs.IsReduced (List.ofFn f)}

theorem reducedWordSeries_def :
    cs.reducedWordSeries =
      PowerSeries.mk (fun n ↦ Set.ncard {f : Fin n → B | cs.IsReduced (List.ofFn f)}) := by
  unfold reducedWordSeries
  rfl

@[simp, grind =]
theorem coeff_reducedWordSeries (n : ℕ) :
    PowerSeries.coeff n cs.reducedWordSeries =
      Set.ncard {f : Fin n → B | cs.IsReduced (List.ofFn f)} := by
  rw [reducedWordSeries_def, PowerSeries.coeff_mk]

/-- For any Garside shadow `G`, the DFA counting series of `cs.garsideDFA hG` coincides with
`cs.reducedWordSeries`. -/
theorem dfaCountingSeries_garsideDFA {G : Set W} (hG : cs.IsGarsideShadow G) :
    PowerSeries.dfaCountingSeries (cs.garsideDFA hG) = cs.reducedWordSeries := by
  ext n
  rw [PowerSeries.coeff_dfaCountingSeries, cs.coeff_reducedWordSeries]
  congr 1
  ext f
  change List.ofFn f ∈ (cs.garsideDFA hG).accepts ↔ cs.IsReduced (List.ofFn f)
  rw [cs.accepts_garsideDFA hG]
  rfl

/-- Whenever `[Finite B]` and `cs` admits a finite Garside shadow `G`, the reduced-word Poincaré
series `cs.reducedWordSeries` is `ℕ`-rational (`PowerSeries.IsSemiringRational`). -/
theorem isSemiringRational_reducedWordSeries [Finite B] {G : Set W}
    (hG : cs.IsGarsideShadow G) (hfin : G.Finite) :
    PowerSeries.IsSemiringRational cs.reducedWordSeries := by
  have _ : Finite G := hfin.to_subtype
  rw [← cs.dfaCountingSeries_garsideDFA hG]
  exact PowerSeries.isSemiringRational_dfaCountingSeries (cs.garsideDFA hG)

end GarsideProjectionAndAutomaton

section Witnesses

/-- Non-vacuity witness on the infinite dihedral Coxeter group `I₂(∞)`
(`CoxeterMatrix.infiniteDihedral`): the `3`-element subset `G = {1, cs.simple 0, cs.simple 1}` is a
finite Garside shadow of cardinality `3` strictly smaller than `Set.univ`,
`(cs.garsideDFA hG).accepts` equals `{ω | cs.IsReduced ω}`, and `cs.reducedWordSeries` is
`ℕ`-rational with `coeff 2 = 2`. -/
theorem garsideShadow_infiniteDihedral_witness :
    let cs := CoxeterMatrix.infiniteDihedral.toCoxeterSystem
    let G : Set CoxeterMatrix.infiniteDihedral.Group := {1, cs.simple 0, cs.simple 1}
    ∃ hG : cs.IsGarsideShadow G,
      G.Finite ∧ G.ncard = 3 ∧ G ≠ Set.univ ∧
      (cs.garsideDFA hG).accepts = {ω : List (Fin 2) | cs.IsReduced ω} ∧
      Language.IsRegular ({ω : List (Fin 2) | cs.IsReduced ω} : Language (Fin 2)) ∧
      PowerSeries.IsSemiringRational cs.reducedWordSeries ∧
      PowerSeries.coeff 2 cs.reducedWordSeries = 2 := by
  let cs := CoxeterMatrix.infiniteDihedral.toCoxeterSystem
  let G : Set CoxeterMatrix.infiniteDihedral.Group := {1, cs.simple 0, cs.simple 1}
  have hM01 : CoxeterMatrix.infiniteDihedral 0 1 = 0 := by
    simp [CoxeterMatrix.infiniteDihedral_apply]
  have hM10 : CoxeterMatrix.infiniteDihedral 1 0 = 0 := by
    simp [CoxeterMatrix.infiniteDihedral_apply]
  have hred01 : cs.IsReduced ([0, 1] : List (Fin 2)) := by
    simpa [alternatingWord] using
      cs.isReduced_alternatingWord (i := 0) (i' := 1) (m := 2) (.inr hM01)
  have hred10 : cs.IsReduced ([1, 0] : List (Fin 2)) := by
    simpa [alternatingWord] using
      cs.isReduced_alternatingWord (i := 1) (i' := 0) (m := 2) (.inr hM10)
  have hlen01 : cs.length (cs.simple 0 * cs.simple 1) = 2 := by
    simpa [cs.wordProd_cons, cs.wordProd_singleton] using hred01.eq
  have hlen10 : cs.length (cs.simple 1 * cs.simple 0) = 2 := by
    simpa [cs.wordProd_cons, cs.wordProd_singleton] using hred10.eq
  have hno_both : ∀ z : CoxeterMatrix.infiniteDihedral.Group,
      ¬ (cs.IsLeftDescent z 0 ∧ cs.IsLeftDescent z 1) := by
    rintro z ⟨h0, h1⟩
    have hpos := cs.matrix_pos_of_isLeftDescent_pair (by decide : (0 : Fin 2) ≠ 1) h0 h1
    omega
  have hsup_eq_left {x y : CoxeterMatrix.infiniteDihedral.Group} (hxy : cs.RightWeakLE y x)
      (h : ∃ z, cs.RightWeakLE x z ∧ cs.RightWeakLE y z) :
      cs.rightWeakBddSup h = x :=
    (cs.rightWeakBddSup_le h (cs.rightWeakLE_refl x) hxy).antisymm (cs.le_rightWeakBddSup_left h)
  have hsup_eq_right {x y : CoxeterMatrix.infiniteDihedral.Group} (hxy : cs.RightWeakLE x y)
      (h : ∃ z, cs.RightWeakLE x z ∧ cs.RightWeakLE y z) :
      cs.rightWeakBddSup h = y :=
    (cs.rightWeakBddSup_le h hxy (cs.rightWeakLE_refl y)).antisymm (cs.le_rightWeakBddSup_right h)
  have hG : cs.IsGarsideShadow G := by
    rw [cs.isGarsideShadow_iff_isLeftDescent]
    refine ⟨Or.inl rfl, ?_, ?_, ?_⟩
    · rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · intro a b ha hb h
      rcases ha with rfl | rfl | rfl
      · rw [hsup_eq_right (cs.one_rightWeakLE b) h]
        exact hb
      · rcases hb with rfl | rfl | rfl
        · rw [hsup_eq_left (cs.one_rightWeakLE _) h]
          exact Or.inr (Or.inl rfl)
        · rw [hsup_eq_left (cs.rightWeakLE_refl _) h]
          exact Or.inr (Or.inl rfl)
        · obtain ⟨z, haz, hbz⟩ := h
          exact False.elim (hno_both z ⟨cs.simple_rightWeakLE_iff_isLeftDescent.mp haz,
            cs.simple_rightWeakLE_iff_isLeftDescent.mp hbz⟩)
      · rcases hb with rfl | rfl | rfl
        · rw [hsup_eq_left (cs.one_rightWeakLE _) h]
          exact Or.inr (Or.inr rfl)
        · obtain ⟨z, haz, hbz⟩ := h
          exact False.elim (hno_both z ⟨cs.simple_rightWeakLE_iff_isLeftDescent.mp hbz,
            cs.simple_rightWeakLE_iff_isLeftDescent.mp haz⟩)
        · rw [hsup_eq_left (cs.rightWeakLE_refl _) h]
          exact Or.inr (Or.inr rfl)
    · rintro w (rfl | rfl | rfl) i hi
      · exact absurd hi (cs.not_isLeftDescent_one i)
      · fin_cases i
        · change cs.simple 0 * cs.simple 0 ∈ G
          rw [cs.simple_mul_simple_self]
          exact Or.inl rfl
        · exfalso
          have hlt : cs.length (cs.simple 1 * cs.simple 0) + 1 = cs.length (cs.simple 0) :=
            cs.isLeftDescent_iff.mp hi
          rw [hlen10, cs.length_simple] at hlt
          omega
      · fin_cases i
        · exfalso
          have hlt : cs.length (cs.simple 0 * cs.simple 1) + 1 = cs.length (cs.simple 1) :=
            cs.isLeftDescent_iff.mp hi
          rw [hlen01, cs.length_simple] at hlt
          omega
        · change cs.simple 1 * cs.simple 1 ∈ G
          rw [cs.simple_mul_simple_self]
          exact Or.inl rfl
  have hfin : G.Finite := ((Set.finite_singleton _).insert _).insert _
  have hs0_ne_1 : cs.simple 0 ≠ 1 := cs.simple_ne_one 0
  have hs1_ne_1 : cs.simple 1 ≠ 1 := cs.simple_ne_one 1
  have hs0_ne_s1 : cs.simple 0 ≠ cs.simple 1 := cs.simple_injective.ne (by decide)
  have hcard : G.ncard = 3 := by
    dsimp [G]
    rw [Set.ncard_insert_of_notMem (by simp [hs0_ne_1.symm, hs1_ne_1.symm]),
      Set.ncard_pair hs0_ne_s1]
  have hne_univ : G ≠ Set.univ := by
    intro huniv
    have hm : cs.simple 0 * cs.simple 1 ∈ G := huniv ▸ Set.mem_univ _
    rcases hm with h | h | h
    · rw [h, cs.length_one] at hlen01; omega
    · rw [h, cs.length_simple] at hlen01; omega
    · rw [h, cs.length_simple] at hlen01; omega
  have hcoeff2 : PowerSeries.coeff 2 cs.reducedWordSeries = 2 := by
    rw [cs.coeff_reducedWordSeries]
    have hset : {f : Fin 2 → Fin 2 | cs.IsReduced (List.ofFn f)} =
        {![0, 1], ![1, 0]} := by
      ext f
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      have hfn : List.ofFn f = [f 0, f 1] := by simp [List.ofFn_succ]
      rw [hfn]
      rcases Fin.eq_zero_or_eq_succ (f 0) with h0 | ⟨k0, hk0⟩ <;>
        rcases Fin.eq_zero_or_eq_succ (f 1) with h1 | ⟨k1, hk1⟩
      · have hnot : ¬ cs.IsReduced ([0, 0] : List (Fin 2)) := by
          rw [IsReduced, cs.wordProd_cons, cs.wordProd_singleton, cs.simple_mul_simple_self,
            cs.length_one]
          decide
        refine ⟨fun hr ↦ absurd (by simpa [h0, h1] using hr) hnot, ?_⟩
        rintro (h | h)
        · have := congrFun h 1; simp [h1] at this
        · have := congrFun h 0; simp [h0] at this
      · have hk1' : k1 = 0 := Subsingleton.elim _ _
        have h1' : f 1 = 1 := by rw [hk1, hk1']; rfl
        refine ⟨fun _ ↦ Or.inl ?_, fun _ ↦ by simpa [h0, h1'] using hred01⟩
        ext i; fin_cases i <;> simp [h0, h1']
      · have hk0' : k0 = 0 := Subsingleton.elim _ _
        have h0' : f 0 = 1 := by rw [hk0, hk0']; rfl
        refine ⟨fun _ ↦ Or.inr ?_, fun _ ↦ by simpa [h0', h1] using hred10⟩
        ext i; fin_cases i <;> simp [h0', h1]
      · have hk0' : k0 = 0 := Subsingleton.elim _ _
        have hk1' : k1 = 0 := Subsingleton.elim _ _
        have h0' : f 0 = 1 := by rw [hk0, hk0']; rfl
        have h1' : f 1 = 1 := by rw [hk1, hk1']; rfl
        have hnot : ¬ cs.IsReduced ([1, 1] : List (Fin 2)) := by
          rw [IsReduced, cs.wordProd_cons, cs.wordProd_singleton, cs.simple_mul_simple_self,
            cs.length_one]
          decide
        refine ⟨fun hr ↦ absurd (by simpa [h0', h1'] using hr) hnot, ?_⟩
        rintro (h | h)
        · have := congrFun h 0; simp [h0'] at this
        · have := congrFun h 1; simp [h1'] at this
    rw [hset, Set.ncard_pair (fun h ↦ by have := congrFun h 0; simp at this)]
  exact ⟨hG, hfin, hcard, hne_univ, cs.accepts_garsideDFA hG,
    cs.isRegular_isReduced_of_finite_garsideShadow hG hfin,
    cs.isSemiringRational_reducedWordSeries hG hfin, hcoeff2⟩

end Witnesses

end CoxeterSystem
