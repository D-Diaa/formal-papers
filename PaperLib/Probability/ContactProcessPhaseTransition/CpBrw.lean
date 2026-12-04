module

public import PaperLib.Probability.ContactProcessPhaseTransition.AbsorbedOccupation

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Contact Process--Branching Random Walk Comparison

One-step CP--BRW offspring means, multi-step chain products, target means, sink-set monotonicity,
Contact Process--Branching Random Walk (CP--BRW) comparison, subharmonic upper bounds, three-sink
geometric-series identities, and finite-graph positivity and cut-vanishing examples over
`ProbabilityTheory.contactGraphicalMeasure`.

## Main declarations

* `cpBrwStepMean`, `cpBrwStepMean_def`, `cpBrwStepMean_of_ne`, `cpBrwStepMean_of_nonpos`,
  `cpBrwStepMean_pair_eq`, `cpBrwStepMean_mono`, `cpBrwStepMean_eq_zero_of_cut`: one-step CP--BRW
  offspring mean and monotonicity/cut properties.
* `cpBrwChainProd`, `cpBrwChainProd_append_cons`, `cpBrwTargetMean`, `cpBrwTargetMean_def`,
  `cpBrwTargetMean_of_ne`, `cpBrwTargetMean_pair_eq`: multi-step chain products and target means.
* `cpBrwTargetMean_mono_set`, `contactExpectedAbsorbed_le_cpBrwTargetMean`,
  `cpBrwTargetMean_le_of_subharmonic`, `cpBrwTargetMean_three_sinks_eq`,
  `cpBrwTargetMean_three_sinks_eq_of_cut`, `contactExpectedAbsorbed_le_three_sinks_of_cut`,
  `contactSetExpectedAbsorbed_le_three_sinks_of_cut`: sink-set monotonicity, CP--BRW comparison,
  subharmonic upper bounds, and three-sink geometric-series identities.
* `cpBrwTargetMean_complete_fin2_pos`, `cpBrwStepMean_path3_cut_and_pos`: positivity and
  cut-vanishing examples on $K_2$ and $P_3$.
-/

noncomputable section

open MeasureTheory SimpleGraph
open scoped ENNReal

namespace ProbabilityTheory

/-! ### Contact Process--Branching Random Walk (CP--BRW) comparison -/

section CpBrw

variable {V : Type*}

private theorem tsum_sum_ennreal {α β : Type*} (f : α ⊕ β → ℝ≥0∞) :
    ∑' x, f x = (∑' a, f (.inl a)) + ∑' b, f (.inr b) := by
  have h : f = fun x ↦ (match x with | .inl a => f (.inl a) | .inr _ => 0) +
      (match x with | .inl _ => 0 | .inr b => f (.inr b)) := by ext (_ | _) <;> simp
  conv_lhs => rw [h]
  rw [tsum_add]; congr 1
  · exact (Function.Injective.tsum_eq (fun _ _ h ↦ Sum.inl.inj h) fun x hx ↦ by
      cases x with | inl a => exact ⟨a, rfl⟩ | inr _ => exact absurd rfl hx).symm
  · exact (Function.Injective.tsum_eq (fun _ _ h ↦ Sum.inr.inj h) fun x hx ↦ by
      cases x with | inl _ => exact absurd rfl hx | inr b => exact ⟨b, rfl⟩).symm

private theorem tsum_list_eq_nil_add_cons {α : Type*} (f : List α → ℝ≥0∞) :
    ∑' l : List α, f l = f [] + ∑' p : α × List α, f (p.1 :: p.2) := by
  let e : Unit ⊕ (α × List α) ≃ List α :=
    { toFun := Sum.elim (fun _ ↦ []) (fun p ↦ p.1 :: p.2)
      invFun := fun l ↦ match l with | [] => .inl () | a :: l => .inr (a, l)
      left_inv := fun x ↦ by rcases x with ⟨⟩ | ⟨a, l⟩ <;> rfl
      right_inv := fun l ↦ by cases l <;> rfl }
  rw [← e.tsum_eq, tsum_sum_ennreal,
    tsum_eq_single () fun u hu ↦ by cases u; exact absurd rfl hu]
  rfl

private theorem tsum_comp_le_of_injective {α β : Type*} {f : α → β} (hf : Function.Injective f)
    (g : β → ℝ≥0∞) : ∑' a : α, g (f a) ≤ ∑' b : β, g b := by
  classical
  rw [tsum_eq_iSup_sum]
  exact iSup_le fun s ↦ by
    rw [← Finset.sum_image (f := g) fun _ _ _ _ h ↦ hf h]; exact sum_le_tsum _

private theorem tsum_eq_tsum_fiber {α : Type*} (φ : α → ℕ) (g : α → ℝ≥0∞) :
    ∑' a : α, g a = ∑' n : ℕ, ∑' a : α, if φ a = n then g a else 0 := by
  rw [tsum_comm]
  exact tsum_congr fun a ↦ by
    rw [tsum_eq_single (φ a) (fun _ h ↦ ite_eq_right (Ne.symm h)), ite_eq_left rfl]

private theorem tsum_iSup_le_iSup_tsum {ι : Type*} {f : ℕ → ι → ℝ≥0∞}
    (hf : ∀ i, Monotone fun k ↦ f k i) : ∑' i, ⨆ k, f k i ≤ ⨆ k, ∑' i, f k i := by
  classical
  rw [tsum_eq_iSup_sum]; refine iSup_le fun s ↦ ?_
  have hfin : ∑ i ∈ s, ⨆ k, f k i ≤ ⨆ k, ∑ i ∈ s, f k i := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      refine (add_le_add le_rfl ih).trans ?_
      rw [ENNReal.iSup_add, iSup_le_iff]; intro k₁
      rw [ENNReal.add_iSup, iSup_le_iff]; intro k₂
      exact le_iSup_of_le (max k₁ k₂) (by
        rw [Finset.sum_insert ha]
        exact add_le_add (hf a (le_max_left _ _))
          (Finset.sum_le_sum fun i _ ↦ hf i (le_max_right _ _)))
  exact hfin.trans (iSup_mono fun k ↦ sum_le_tsum s)

/-- One-step CP--BRW offspring mean from `x` to `y` on sink set `S`: vanishes on the diagonal and
equals `contactExpectedAbsorbed G lam x (S \ {x}) y` for `x ≠ y`. -/
@[expose]
public def cpBrwStepMean (G : SimpleGraph V) (lam : ℝ) (S : Set V) (x y : V) : ℝ≥0∞ := by
  classical exact if x = y then 0 else contactExpectedAbsorbed G lam x (S \ {x}) y

/-- Definitional expansion of `cpBrwStepMean`. -/
public theorem cpBrwStepMean_def (G : SimpleGraph V) (lam : ℝ) (S : Set V) (x y : V)
    [Decidable (x = y)] :
    cpBrwStepMean G lam S x y =
      if x = y then 0 else contactExpectedAbsorbed G lam x (S \ {x}) y := by
  classical simp only [cpBrwStepMean]; split_ifs <;> rfl

@[simp, grind =]
public theorem cpBrwStepMean_self (G : SimpleGraph V) (lam : ℝ) (S : Set V) (x : V) :
    cpBrwStepMean G lam S x x = 0 := by
  classical simp [cpBrwStepMean_def]

/-- Off-diagonal evaluation of `cpBrwStepMean`. -/
public theorem cpBrwStepMean_of_ne (G : SimpleGraph V) (lam : ℝ) (S : Set V) {x y : V}
    (hxy : x ≠ y) :
    cpBrwStepMean G lam S x y = contactExpectedAbsorbed G lam x (S \ {x}) y := by
  classical simp [cpBrwStepMean_def, hxy]

/-- The one-step CP--BRW mean vanishes for nonpositive transmission rates `lam ≤ 0`. -/
public theorem cpBrwStepMean_of_nonpos (G : SimpleGraph V) {lam : ℝ} (hlam : lam ≤ 0) (S : Set V)
    (x y : V) : cpBrwStepMean G lam S x y = 0 := by
  classical
  rw [cpBrwStepMean_def]; split_ifs
  · rfl
  · exact contactExpectedAbsorbed_of_nonpos G hlam x (S \ {x}) y

/-- On a two-vertex sink set `{x, y}` with `x ≠ y`, `cpBrwStepMean` agrees with
`contactExpectedAbsorbed G lam x {y} y`. -/
public theorem cpBrwStepMean_pair_eq (G : SimpleGraph V) (lam : ℝ) {x y : V} (hxy : x ≠ y) :
    cpBrwStepMean G lam {x, y} x y = contactExpectedAbsorbed G lam x {y} y := by
  rw [cpBrwStepMean_of_ne G lam _ hxy, show ({x, y} : Set V) \ {x} = {y} from by
    ext z; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨h, hne⟩ ↦ h.resolve_left hne, fun h ↦ ⟨Or.inr h, h ▸ hxy.symm⟩⟩]

/-- Joint monotonicity of `cpBrwStepMean` in `G` and `lam`, and antitonicity in `S`. -/
public theorem cpBrwStepMean_mono [Countable V] {G₁ G₂ : SimpleGraph V} (hG : G₁ ≤ G₂)
    {lam₁ lam₂ : ℝ} (hlam : lam₁ ≤ lam₂) {S₁ S₂ : Set V} (hS : S₂ ⊆ S₁) (x y : V) :
    cpBrwStepMean G₁ lam₁ S₁ x y ≤ cpBrwStepMean G₂ lam₂ S₂ x y := by
  classical
  simp only [cpBrwStepMean_def]; split_ifs
  · exact le_rfl
  · exact contactExpectedAbsorbed_mono hG hlam (Set.sdiff_subset_sdiff_left hS) x y

/-- If `w ∈ S` (`x ≠ w`, `w ≠ v`) cuts `x` from `v` in `G`, then `cpBrwStepMean G lam S x v = 0`. -/
public theorem cpBrwStepMean_eq_zero_of_cut (G : SimpleGraph V) (lam : ℝ) {S : Set V} {x w v : V}
    (hwS : w ∈ S) (hxw : x ≠ w) (hwv : w ≠ v)
    (hcut : ¬ (sinkAvoidingGraph G {w}).Reachable x v) :
    cpBrwStepMean G lam S x v = 0 := by
  by_cases hxv : x = v
  · rw [hxv, cpBrwStepMean_self]
  · rw [cpBrwStepMean_of_ne G lam S hxv, contactExpectedAbsorbed_def]
    refine contactSetExpectedAbsorbed_eq_zero_of_not_reachable G lam fun a ha u huv hreach ↦ ?_
    have hax : a = x := Set.mem_singleton_iff.mp ha; rw [hax] at hreach
    have hw_sub : ({w} : Set V) ⊆ S \ {x} := Set.singleton_subset_iff.mpr ⟨hwS, hxw.symm⟩
    by_cases huw : u = w
    · obtain ⟨wlk⟩ := huw ▸ hreach
      cases hrev : wlk.reverse with
      | nil => exact hxw rfl
      | cons hadj _ => exact hadj.2.1 ⟨hwS, hxw.symm⟩
    · exact hcut ((hreach.mono (sinkAvoidingGraph_anti G hw_sub)).trans
        (show (sinkAvoidingGraph G {w}).Adj u v from ⟨huv, huw, hwv.symm⟩).reachable)

/-- Product of one-step CP--BRW means along an intermediate vertex list `l` from `x` to `y`. -/
@[expose]
public def cpBrwChainProd (G : SimpleGraph V) (lam : ℝ) (S : Set V) : V → List V → V → ℝ≥0∞
  | x, [], y => cpBrwStepMean G lam S x y
  | x, z :: l, y => cpBrwStepMean G lam S x z * cpBrwChainProd G lam S z l y

@[simp, grind =]
public theorem cpBrwChainProd_nil (G : SimpleGraph V) (lam : ℝ) (S : Set V) (x y : V) :
    cpBrwChainProd G lam S x [] y = cpBrwStepMean G lam S x y := rfl

@[simp, grind =]
public theorem cpBrwChainProd_cons (G : SimpleGraph V) (lam : ℝ) (S : Set V)
    (x z : V) (l : List V) (y : V) :
    cpBrwChainProd G lam S x (z :: l) y =
      cpBrwStepMean G lam S x z * cpBrwChainProd G lam S z l y := rfl

/-- Multiplicativity of `cpBrwChainProd` under list concatenation at an intermediate vertex `z`. -/
public theorem cpBrwChainProd_append_cons (G : SimpleGraph V) (lam : ℝ) (S : Set V) (x : V)
    (l₁ : List V) (z : V) (l₂ : List V) (y : V) :
    cpBrwChainProd G lam S x (l₁ ++ z :: l₂) y =
      cpBrwChainProd G lam S x l₁ z * cpBrwChainProd G lam S z l₂ y := by
  induction l₁ generalizing x with
  | nil => rfl
  | cons u l₁ ih => simp [cpBrwChainProd, ih, mul_assoc]

private theorem cpBrwChainProd_of_nonpos (G : SimpleGraph V) {lam : ℝ} (hlam : lam ≤ 0) (S : Set V)
    (x : V) (l : List V) (y : V) : cpBrwChainProd G lam S x l y = 0 := by
  cases l with
  | nil => exact cpBrwStepMean_of_nonpos G hlam S x y
  | cons z l => simp [cpBrwChainProd_cons, cpBrwStepMean_of_nonpos G hlam S x z]

/-- Expected CP--BRW target mean from `x` to `v` on sink set `S`: equals `1` if `x = v`, and the
sum of `cpBrwChainProd G lam S x l v` over intermediate lists `l` in `S \ {v}` otherwise. -/
@[expose]
public def cpBrwTargetMean (G : SimpleGraph V) (lam : ℝ) (S : Set V) (x v : V) : ℝ≥0∞ := by
  classical
  exact if x = v then 1 else
    ∑' l : List V, if ∀ z ∈ l, z ∈ S ∧ z ≠ v then cpBrwChainProd G lam S x l v else 0

/-- Definitional expansion of `cpBrwTargetMean`. -/
public theorem cpBrwTargetMean_def (G : SimpleGraph V) (lam : ℝ) (S : Set V) (x v : V)
    [Decidable (x = v)] [DecidablePred fun l : List V ↦ ∀ z ∈ l, z ∈ S ∧ z ≠ v] :
    cpBrwTargetMean G lam S x v = if x = v then 1 else
      ∑' l : List V, if ∀ z ∈ l, z ∈ S ∧ z ≠ v then cpBrwChainProd G lam S x l v else 0 := by
  classical
  simp only [cpBrwTargetMean]; split_ifs
  · rfl
  · exact tsum_congr fun _ ↦ by split_ifs <;> rfl

@[simp, grind =]
public theorem cpBrwTargetMean_self (G : SimpleGraph V) (lam : ℝ) (S : Set V) (v : V) :
    cpBrwTargetMean G lam S v v = 1 := by
  classical simp [cpBrwTargetMean_def]

/-- Off-diagonal expansion of `cpBrwTargetMean`. -/
public theorem cpBrwTargetMean_of_ne (G : SimpleGraph V) (lam : ℝ) (S : Set V) {x v : V}
    (hxv : x ≠ v) [DecidablePred fun l : List V ↦ ∀ z ∈ l, z ∈ S ∧ z ≠ v] :
    cpBrwTargetMean G lam S x v =
      ∑' l : List V, if ∀ z ∈ l, z ∈ S ∧ z ≠ v then cpBrwChainProd G lam S x l v else 0 := by
  classical simp [cpBrwTargetMean_def, hxv]

/-- On a two-vertex sink set `{x, v}` with `x ≠ v`, `cpBrwTargetMean` reduces to
`contactExpectedAbsorbed G lam x {v} v`. -/
public theorem cpBrwTargetMean_pair_eq (G : SimpleGraph V) (lam : ℝ) {x v : V} (hxv : x ≠ v) :
    cpBrwTargetMean G lam {x, v} x v = contactExpectedAbsorbed G lam x {v} v := by
  classical
  rw [cpBrwTargetMean_of_ne G lam _ hxv, tsum_eq_single ([] : List V),
    ite_eq_left (by simp), cpBrwChainProd_nil, cpBrwStepMean_pair_eq G lam hxv]
  intro l hl; cases l with
  | nil => exact absurd rfl hl
  | cons z l' =>
    split_ifs with h
    · have hz : z = x := (h z List.mem_cons_self).1.resolve_right (h z List.mem_cons_self).2
      rw [hz, cpBrwChainProd_cons, cpBrwStepMean_self, zero_mul]
    · rfl

private theorem cpBrwStepMean_le_tsum_of_subset [Countable V] (G : SimpleGraph V) {lam : ℝ}
    (hlam : 0 < lam) {S₁ S₂ : Set V} (hS : S₁ ⊆ S₂) {a b : V} (hb : b ∈ S₁) (hab : a ≠ b) :
    cpBrwStepMean G lam S₁ a b ≤
      ∑' l : List V, by
        classical
        exact if ∀ z ∈ l, z ∈ (S₂ \ S₁) ∪ {a} then cpBrwChainProd G lam S₂ a l b else 0 := by
  classical
  let U : Set V := (S₂ \ S₁) ∪ {a}; let A : Set V := S₁ \ {a}; let H := sinkAvoidingGraph G A
  let R (k : ℕ) (y : V) : ℝ≥0∞ := ENNReal.ofReal lam * ∑' u : V, if G.Adj u b then
    ∫⁻ t in Set.Ioi (0 : ℝ), contactGraphicalMeasure V
      {ω | HasOpenPathLe (canonicalHarrisEnv lam ω) H lam k 0 y t u} else 0
  let W (y : V) : ℝ≥0∞ := ∑' l : List V, if ∀ z ∈ l, z ∈ U then cpBrwChainProd G lam S₂ y l b else 0
  have hW_step (y : V) : cpBrwStepMean G lam S₂ y b +
      ∑' z : V, (if z ∈ U then cpBrwStepMean G lam S₂ y z * W z else 0) = W y := by
    dsimp only [W]
    rw [tsum_list_eq_nil_add_cons, ite_eq_left (by simp), cpBrwChainProd_nil]
    congr 1
    rw [tsum_prod']; refine tsum_congr fun z ↦ ?_
    by_cases hz : z ∈ U
    · rw [ite_eq_left hz, ← ENNReal.tsum_mul_left]
      exact tsum_congr fun l ↦ by by_cases hl : ∀ w ∈ l, w ∈ U <;> simp [hz, hl]
    · rw [ite_eq_right hz]; exact (tsum_eq_zero_iff.mpr fun l ↦ by simp [hz]).symm
  have hR_le : ∀ k : ℕ, ∀ y ∈ U, R k y ≤ W y := by
    intro k; induction k with
    | zero =>
      intro y hy
      have hyb : y ≠ b := fun h ↦ hy.elim (fun h1 ↦ h1.2 (h ▸ hb)) (fun h1 ↦ hab (h1.symm.trans h))
      refine le_trans ?_ (le_self_add.trans (hW_step y).le)
      rw [cpBrwStepMean_of_ne G lam S₂ hyb, contactExpectedAbsorbed_def,
        contactSetExpectedAbsorbed_def, max_eq_left hlam.le]
      refine mul_le_mul' le_rfl (tsum_le_tsum fun u ↦ ?_)
      split_ifs with hub
      · exact setLIntegral_mono' measurableSet_Ioi fun _ _ ↦
          measure_mono fun _ hp ↦ by
            rcases (hasOpenPathLe_zero _ H lam _ _ _ _).mp hp with ⟨rfl, h0t, hf⟩
            exact ⟨y, rfl, .residence h0t hf⟩
      · exact le_rfl
    | succ k ih =>
      intro y hy
      have hyb : y ≠ b := fun h ↦ hy.elim (fun h1 ↦ h1.2 (h ▸ hb)) (fun h1 ↦ hab (h1.symm.trans h))
      have hAB : A ∪ (S₂ \ {y}) = S₂ \ {y} := Set.union_eq_right.mpr fun z ⟨hz1, hza⟩ ↦
        ⟨hS hz1, fun hzy ↦ hy.elim (fun h1 ↦ h1.2 (hzy ▸ hz1)) (fun h1 ↦ hza (hzy.trans h1))⟩
      have hdisj : Disjoint ({y} : Set V) (A ∪ (S₂ \ {y})) := by rw [hAB]; simp
      have hstep_u (u : V) :
          ∫⁻ t in Set.Ioi (0 : ℝ), contactGraphicalMeasure V
            {ω | HasOpenPathLe (canonicalHarrisEnv lam ω) H lam (k + 1) 0 y t u} ≤
          contactSetTotalOccupation (sinkAvoidingGraph G (S₂ \ {y})) lam {y} u +
          ∑' z : V, if z ∈ U then cpBrwStepMean G lam S₂ y z *
            ∫⁻ t in Set.Ioi (0 : ℝ), contactGraphicalMeasure V
              {ω | HasOpenPathLe (canonicalHarrisEnv lam ω) H lam k 0 z t u} else 0 := by
        have heq_ev : (fun t : ℝ ↦ contactGraphicalMeasure V
              {ω | HasOpenPathLe (canonicalHarrisEnv lam ω) H lam (k + 1) 0 y t u}) =
            fun t : ℝ ↦ contactGraphicalMeasure V
              {ω | ∃ a₀ ∈ ({y} : Set V), HasOpenPathLe (canonicalHarrisEnv lam ω) H lam (k + 1)
                0 a₀ t u} := funext fun t ↦ congrArg _ (by ext; simp)
        rw [heq_ev]
        refine (lintegral_exists_hasOpenPathLe_first_entry G hlam hdisj u k).trans ?_
        rw [hAB]; refine add_le_add le_rfl (tsum_le_tsum fun z ↦ ?_)
        by_cases hz : z ∈ S₂ \ {y} ∧ z ∉ A
        · have hzU : z ∈ U := by
            by_cases hz1 : z ∈ S₁
            · exact Or.inr (by by_contra hne; exact hz.2 ⟨hz1, hne⟩)
            · exact Or.inl ⟨hz.1.1, hz1⟩
          rw [ite_eq_left hz, ite_eq_left hzU, cpBrwStepMean_of_ne G lam S₂ (Ne.symm hz.1.2),
            contactExpectedAbsorbed_def]
        · rw [ite_eq_right hz]; exact zero_le
      calc R (k + 1) y
          ≤ ENNReal.ofReal lam * ∑' u : V, if G.Adj u b then
              (contactSetTotalOccupation (sinkAvoidingGraph G (S₂ \ {y})) lam {y} u +
              ∑' z : V, if z ∈ U then cpBrwStepMean G lam S₂ y z *
                ∫⁻ t in Set.Ioi (0 : ℝ), contactGraphicalMeasure V
                  {ω | HasOpenPathLe (canonicalHarrisEnv lam ω) H lam k 0 z t u} else 0)
              else 0 := mul_le_mul' le_rfl (tsum_le_tsum fun u ↦ by
                split_ifs with hub
                · exact hstep_u u
                · exact le_rfl)
        _ = cpBrwStepMean G lam S₂ y b +
              ∑' z : V, if z ∈ U then cpBrwStepMean G lam S₂ y z * R k z else 0 := by
            rw [show (∑' u : V, if G.Adj u b then _ else 0) =
                (∑' u : V, if G.Adj u b then contactSetTotalOccupation
                  (sinkAvoidingGraph G (S₂ \ {y})) lam {y} u else 0) +
                ∑' u : V, if G.Adj u b then ∑' z : V, if z ∈ U then cpBrwStepMean G lam S₂ y z *
                  ∫⁻ t in Set.Ioi (0 : ℝ), contactGraphicalMeasure V
                    {ω | HasOpenPathLe (canonicalHarrisEnv lam ω) H lam k 0 z t u} else 0
                  else 0 from by
                rw [← tsum_add]; exact tsum_congr fun u ↦ by split_ifs <;> simp,
              mul_add]
            congr 1
            · rw [cpBrwStepMean_of_ne G lam S₂ hyb, contactExpectedAbsorbed_def,
                contactSetExpectedAbsorbed_def, max_eq_left hlam.le]
            · rw [← ENNReal.tsum_mul_left, show (∑' u : V, ENNReal.ofReal lam *
                  if G.Adj u b then _ else 0) = ∑' u : V, ∑' z : V,
                  if z ∈ U then cpBrwStepMean G lam S₂ y z * (ENNReal.ofReal lam *
                    if G.Adj u b then ∫⁻ t in Set.Ioi (0 : ℝ), contactGraphicalMeasure V
                      {ω | HasOpenPathLe (canonicalHarrisEnv lam ω) H lam k 0 z t u} else 0)
                  else 0 from tsum_congr fun u ↦ by
                    by_cases hub : G.Adj u b
                    · rw [ite_eq_left hub, ← ENNReal.tsum_mul_left]
                      exact tsum_congr fun z ↦ by
                        by_cases hz : z ∈ U
                        · rw [ite_eq_left hz, ite_eq_left hz, ite_eq_left hub]; ring
                        · simp [hz]
                    · rw [ite_eq_right hub, mul_zero]
                      exact (tsum_eq_zero_iff.mpr fun z ↦ by simp [hub]).symm, tsum_comm]
              exact tsum_congr fun z ↦ by
                by_cases hz : z ∈ U
                · simp_rw [ite_eq_left hz, ENNReal.tsum_mul_left]; rfl
                · simp [hz]
        _ ≤ cpBrwStepMean G lam S₂ y b +
              ∑' z : V, if z ∈ U then cpBrwStepMean G lam S₂ y z * W z else 0 :=
            add_le_add le_rfl (tsum_le_tsum fun z ↦ by
              by_cases hz : z ∈ U
              · rw [ite_eq_left hz, ite_eq_left hz]; exact mul_le_mul' le_rfl (ih z hz)
              · simp [hz])
        _ = W y := hW_step y
  have hsup : cpBrwStepMean G lam S₁ a b ≤ ⨆ k : ℕ, R k a := by
    rw [cpBrwStepMean_of_ne G lam S₁ hab, contactExpectedAbsorbed_def,
      contactSetExpectedAbsorbed_def, max_eq_left hlam.le]
    have hocc (u : V) : contactSetTotalOccupation H lam {a} u =
        ⨆ k : ℕ, ∫⁻ t in Set.Ioi (0 : ℝ),
          contactGraphicalMeasure V
            {ω | HasOpenPathLe (canonicalHarrisEnv lam ω) H lam k 0 a t u} := by
      rw [contactSetTotalOccupation_def]
      simp_rw [show ∀ t : ℝ, contactGraphicalMeasure V
          {ω | u ∈ (canonicalHarrisEnv lam ω).infectedSet H lam {a} t} =
          ⨆ k : ℕ, contactGraphicalMeasure V
            {ω | HasOpenPathLe (canonicalHarrisEnv lam ω) H lam k 0 a t u} from fun t ↦ by
        rw [show {ω | u ∈ (canonicalHarrisEnv lam ω).infectedSet H lam {a} t} =
            ⋃ k : ℕ, {ω | HasOpenPathLe (canonicalHarrisEnv lam ω) H lam k 0 a t u} from by
              ext; simp [HarrisEnv.mem_infectedSet, hasOpenPath_iff_exists_le],
          Monotone.measure_iUnion (s := fun k : ℕ ↦
            {ω | HasOpenPathLe (canonicalHarrisEnv lam ω) H lam k 0 a t u})
            fun _ _ hk _ hp ↦ hasOpenPathLe_mono_step hk hp]]
      exact lintegral_iSup (fun k ↦ measurable_measure_prodMk_left (measurableSet_hasOpenPathLe_comp
        H lam k a u measurable_snd measurable_const measurable_fst))
        (fun _ _ hk _ ↦ measure_mono fun _ hp ↦ hasOpenPathLe_mono_step hk hp)
    rw [show (∑' u : V, if G.Adj u b then contactSetTotalOccupation H lam {a} u else 0) =
        ∑' u : V, ⨆ k : ℕ, if G.Adj u b then ∫⁻ t in Set.Ioi (0 : ℝ), contactGraphicalMeasure V
          {ω | HasOpenPathLe (canonicalHarrisEnv lam ω) H lam k 0 a t u} else 0 from
      tsum_congr fun u ↦ by by_cases hub : G.Adj u b <;> simp [hub, hocc u]]
    refine (mul_le_mul' le_rfl (tsum_iSup_le_iSup_tsum fun u _ _ hk ↦ by
      split_ifs
      · exact setLIntegral_mono' measurableSet_Ioi fun _ _ ↦
          measure_mono fun _ hp ↦ hasOpenPathLe_mono_step hk hp
      · exact le_rfl)).trans ?_
    rw [ENNReal.mul_iSup]
  exact hsup.trans (iSup_le fun k ↦ hR_le k a (Or.inr rfl))

private def sSwitches {V : Type*} (S₁ : Set V) [DecidablePred (· ∈ S₁)] [DecidableEq V] :
    V → List V → ℕ
  | _, [] => 0
  | a, z :: l => if z ∈ S₁ ∧ z ≠ a then 1 + sSwitches S₁ z l else sSwitches S₁ a l

private def splitFirstS1 {V : Type*} (S₁ : Set V) [DecidablePred (· ∈ S₁)] [DecidableEq V] :
    V → List V → List V × Option (V × List V)
  | _, [] => ([], none)
  | a, z :: l =>
      if z ∈ S₁ ∧ z ≠ a then ([], some (z, l))
      else let p := splitFirstS1 S₁ a l; (z :: p.1, p.2)

/-- **CP--BRW sink-set monotonicity**: enlarging the sink set `S₁ ⊆ S₂` monotonically increases
`cpBrwTargetMean G lam S x v` for all `x, v ∈ S₁`. -/
public theorem cpBrwTargetMean_mono_set [Countable V] (G : SimpleGraph V) (lam : ℝ)
    {S₁ S₂ : Set V} (hS : S₁ ⊆ S₂) {x v : V} (hx : x ∈ S₁) (hv : v ∈ S₁) :
    cpBrwTargetMean G lam S₁ x v ≤ cpBrwTargetMean G lam S₂ x v := by
  classical
  by_cases hxv : x = v
  · rw [hxv, cpBrwTargetMean_self, cpBrwTargetMean_self]
  by_cases hlam : 0 < lam
  · have hsw_zero (a : V) (l₁ : List V) (h1 : ∀ w ∈ l₁, w ∈ (S₂ \ S₁) ∪ {a}) :
        sSwitches S₁ a l₁ = 0 := by
      induction l₁ with
      | nil => rfl
      | cons w l₁ ih =>
        have hnot : ¬ (w ∈ S₁ ∧ w ≠ a) := fun ⟨hw1, hwa⟩ ↦
          (h1 w List.mem_cons_self).elim (fun h ↦ h.2 hw1) (fun h ↦ hwa h)
        simp [sSwitches, hnot, ih fun u hu ↦ h1 u (List.mem_cons_of_mem w hu)]
    have hsw_app (a b : V) (l₁ l₂ : List V) (h1 : ∀ w ∈ l₁, w ∈ (S₂ \ S₁) ∪ {a})
        (hb : b ∈ S₁ ∧ b ≠ a) :
        sSwitches S₁ a (l₁ ++ b :: l₂) = 1 + sSwitches S₁ b l₂ := by
      induction l₁ with
      | nil => simp [sSwitches, hb]
      | cons w l₁ ih =>
        have hnot : ¬ (w ∈ S₁ ∧ w ≠ a) := fun ⟨hw1, hwa⟩ ↦
          (h1 w List.mem_cons_self).elim (fun h ↦ h.2 hw1) (fun h ↦ hwa h)
        simp [sSwitches, hnot, ih fun u hu ↦ h1 u (List.mem_cons_of_mem w hu)]
    have hspl_app (a b : V) (l₁ l₂ : List V) (h1 : ∀ w ∈ l₁, w ∈ (S₂ \ S₁) ∪ {a})
        (hb : b ∈ S₁ ∧ b ≠ a) :
        splitFirstS1 S₁ a (l₁ ++ b :: l₂) = (l₁, some (b, l₂)) := by
      induction l₁ with
      | nil => simp [splitFirstS1, hb]
      | cons w l₁ ih =>
        have hnot : ¬ (w ∈ S₁ ∧ w ≠ a) := fun ⟨hw1, hwa⟩ ↦
          (h1 w List.mem_cons_self).elim (fun h ↦ h.2 hw1) (fun h ↦ hwa h)
        simp [splitFirstS1, hnot, ih fun u hu ↦ h1 u (List.mem_cons_of_mem w hu)]
    let U_n (n : ℕ) (a : V) : ℝ≥0∞ := ∑' l : List V,
      if l.length = n ∧ ∀ z ∈ l, z ∈ S₁ ∧ z ≠ v then cpBrwChainProd G lam S₁ a l v else 0
    let T_n (n : ℕ) (a : V) : ℝ≥0∞ := ∑' l : List V,
      if sSwitches S₁ a l = n ∧ ∀ z ∈ l, z ∈ S₂ ∧ z ≠ v then cpBrwChainProd G lam S₂ a l v else 0
    have hind : ∀ n : ℕ, ∀ a ∈ S₁, a ≠ v → U_n n a ≤ T_n n a := by
      intro n; induction n with
      | zero =>
        intro a ha hav
        have hU0 : U_n 0 a = cpBrwStepMean G lam S₁ a v := by
          dsimp only [U_n]; rw [tsum_eq_single ([] : List V)]
          · simp
          · intro l hl; cases l with | nil => exact absurd rfl hl | cons _ _ => simp
        rw [hU0]
        refine (cpBrwStepMean_le_tsum_of_subset G hlam hS hv hav).trans (tsum_le_tsum fun l ↦ ?_)
        by_cases hl : ∀ z ∈ l, z ∈ (S₂ \ S₁) ∪ {a}
        · rw [ite_eq_left hl, ite_eq_left ⟨hsw_zero a l hl, fun z hz ↦
            (hl z hz).elim (fun h ↦ ⟨h.1, fun hzv ↦ h.2 (hzv ▸ hv)⟩)
              (fun h ↦ ⟨hS (h.symm ▸ ha), fun hzv ↦ hav (h.symm.trans hzv)⟩)⟩]
        · rw [ite_eq_right hl]; exact zero_le
      | succ n ih =>
        intro a ha hav
        have hU_succ : U_n (n + 1) a = ∑' z : V, if z ∈ S₁ ∧ z ≠ v ∧ z ≠ a then
            cpBrwStepMean G lam S₁ a z * U_n n z else 0 := by
          dsimp only [U_n]
          rw [tsum_list_eq_nil_add_cons, ite_eq_right (by simp), zero_add, tsum_prod']
          refine tsum_congr fun z ↦ ?_
          by_cases hz : z ∈ S₁ ∧ z ≠ v ∧ z ≠ a
          · rw [ite_eq_left hz, ← ENNReal.tsum_mul_left]
            exact tsum_congr fun l ↦ by
              by_cases hl : l.length = n ∧ ∀ w ∈ l, w ∈ S₁ ∧ w ≠ v <;> simp [hz, hl]
          · rw [ite_eq_right hz]; refine tsum_eq_zero_iff.mpr fun l ↦ ?_
            by_cases hza : z = a
            · split_ifs <;> simp [hza]
            · rw [ite_eq_right fun h ↦ hz ⟨(h.2 z List.mem_cons_self).1,
                (h.2 z List.mem_cons_self).2, hza⟩]
        let P (q : V × List V × List V) : Prop :=
          q.1 ∈ S₁ ∧ q.1 ≠ v ∧ q.1 ≠ a ∧ (∀ w ∈ q.2.1, w ∈ (S₂ \ S₁) ∪ {a}) ∧
          sSwitches S₁ q.1 q.2.2 = n ∧ ∀ w ∈ q.2.2, w ∈ S₂ ∧ w ≠ v
        have hstep : U_n (n + 1) a ≤ ∑' q : {q : V × List V × List V // P q},
            cpBrwChainProd G lam S₂ a (q.1.2.1 ++ q.1.1 :: q.1.2.2) v := by
          rw [hU_succ]
          calc _ ≤ ∑' z : V, if z ∈ S₁ ∧ z ≠ v ∧ z ≠ a then
                (∑' l₁ : List V, if ∀ w ∈ l₁, w ∈ (S₂ \ S₁) ∪ {a} then
                  cpBrwChainProd G lam S₂ a l₁ z else 0) * T_n n z else 0 :=
              tsum_le_tsum fun z ↦ by
                by_cases hz : z ∈ S₁ ∧ z ≠ v ∧ z ≠ a
                · rw [ite_eq_left hz, ite_eq_left hz]
                  exact mul_le_mul' (cpBrwStepMean_le_tsum_of_subset G hlam hS hz.1 hz.2.2.symm)
                    (ih z hz.1 hz.2.1)
                · rw [ite_eq_right hz, ite_eq_right hz]
            _ = ∑' q : V × List V × List V, if P q then
                cpBrwChainProd G lam S₂ a (q.2.1 ++ q.1 :: q.2.2) v else 0 := by
              rw [tsum_prod']; refine tsum_congr fun z ↦ ?_; rw [tsum_prod']
              by_cases hz : z ∈ S₁ ∧ z ≠ v ∧ z ≠ a
              · rw [ite_eq_left hz, ← ENNReal.tsum_mul_right]
                refine tsum_congr fun l₁ ↦ ?_
                by_cases h1 : ∀ w ∈ l₁, w ∈ (S₂ \ S₁) ∪ {a}
                · rw [ite_eq_left h1, ← ENNReal.tsum_mul_left]
                  refine tsum_congr fun l₂ ↦ ?_
                  by_cases h2 : sSwitches S₁ z l₂ = n ∧ ∀ w ∈ l₂, w ∈ S₂ ∧ w ≠ v
                  · rw [ite_eq_left h2, ite_eq_left ⟨hz.1, hz.2.1, hz.2.2, h1, h2.1, h2.2⟩,
                      cpBrwChainProd_append_cons]
                  · rw [ite_eq_right h2, mul_zero,
                      ite_eq_right fun h ↦ h2 ⟨h.2.2.2.2.1, h.2.2.2.2.2⟩]
                · rw [ite_eq_right h1, zero_mul]
                  exact (tsum_eq_zero_iff.mpr fun l₂ ↦ by
                    rw [ite_eq_right fun h ↦ h1 h.2.2.2.1]).symm
              · rw [ite_eq_right hz]
                exact (tsum_eq_zero_iff.mpr fun l₁ ↦ tsum_eq_zero_iff.mpr fun l₂ ↦ by
                  rw [ite_eq_right fun h ↦ hz ⟨h.1, h.2.1, h.2.2.1⟩]).symm
            _ = _ := by
              rw [← tsum_subtype_eq_of_support_subset (s := {q | P q}) (fun q hq ↦ by
                by_contra hn; exact hq (ite_eq_right (Set.mem_ofPred.not.mp hn)))]
              exact tsum_congr fun q ↦ ite_eq_left q.2
        refine hstep.trans ?_
        let emb (q : {q : V × List V × List V // P q}) : List V := q.1.2.1 ++ q.1.1 :: q.1.2.2
        have hinj : Function.Injective emb := fun ⟨⟨z₁, l₁, l₂⟩, hp₁⟩ ⟨⟨z₂, m₁, m₂⟩, hp₂⟩ h ↦ by
          have hsp := congrArg (splitFirstS1 S₁ a) h
          rw [hspl_app a z₁ l₁ l₂ hp₁.2.2.2.1 ⟨hp₁.1, hp₁.2.2.1⟩,
            hspl_app a z₂ m₁ m₂ hp₂.2.2.2.1 ⟨hp₂.1, hp₂.2.2.1⟩] at hsp
          rcases Prod.mk.inj hsp with ⟨rfl, hopt⟩
          rcases Prod.mk.inj (Option.some.inj hopt) with ⟨rfl, rfl⟩; rfl
        calc _ = ∑' q : {q : V × List V × List V // P q},
              (if sSwitches S₁ a (emb q) = n + 1 ∧ ∀ w ∈ emb q, w ∈ S₂ ∧ w ≠ v then
                cpBrwChainProd G lam S₂ a (emb q) v else 0) := tsum_congr fun ⟨⟨z, l₁, l₂⟩, hp⟩ ↦ by
                rw [ite_eq_left]
                refine ⟨by rw [hsw_app a z l₁ l₂ hp.2.2.2.1 ⟨hp.1, hp.2.2.1⟩, hp.2.2.2.2.1]; omega,
                  fun w hw ↦ ?_⟩
                rcases List.mem_append.mp hw with h1 | h2
                · exact (hp.2.2.2.1 w h1).elim (fun h ↦ ⟨h.1, fun hzv ↦ h.2 (hzv ▸ hv)⟩)
                    (fun h ↦ ⟨hS (h.symm ▸ ha), fun hzv ↦ hav (h.symm.trans hzv)⟩)
                · rcases List.mem_cons.mp h2 with rfl | h2'
                  · exact ⟨hS hp.1, hp.2.1⟩
                  · exact hp.2.2.2.2.2 w h2'
          _ ≤ T_n (n + 1) a := tsum_comp_le_of_injective hinj fun l : List V ↦
            if sSwitches S₁ a l = n + 1 ∧ ∀ z ∈ l, z ∈ S₂ ∧ z ≠ v then
              cpBrwChainProd G lam S₂ a l v else 0
    rw [cpBrwTargetMean_of_ne G lam S₁ hxv, cpBrwTargetMean_of_ne G lam S₂ hxv,
      tsum_eq_tsum_fiber List.length, tsum_eq_tsum_fiber (sSwitches S₁ x)]
    refine tsum_le_tsum fun n ↦ ?_
    calc (∑' l : List V, if l.length = n then
            if ∀ z ∈ l, z ∈ S₁ ∧ z ≠ v then cpBrwChainProd G lam S₁ x l v else 0 else 0)
        = U_n n x := tsum_congr fun l ↦ by by_cases h1 : l.length = n <;> simp [h1]
      _ ≤ T_n n x := hind n x hx hxv
      _ = _ := tsum_congr fun l ↦ by by_cases h1 : sSwitches S₁ x l = n <;> simp [h1]
  · rw [cpBrwTargetMean_of_ne G lam S₁ hxv, tsum_eq_zero_iff.mpr fun l ↦ by
      split_ifs
      · exact cpBrwChainProd_of_nonpos G (not_lt.mp hlam) S₁ x l v
      · rfl]
    exact zero_le

/-- **Contact Process--CP--BRW comparison**: for any sink set `S` containing distinct `x, v`,
`contactExpectedAbsorbed G lam x {v} v ≤ cpBrwTargetMean G lam S x v`. -/
public theorem contactExpectedAbsorbed_le_cpBrwTargetMean [Countable V] (G : SimpleGraph V)
    (lam : ℝ) {S : Set V} {x v : V} (hx : x ∈ S) (hv : v ∈ S) (hxv : x ≠ v) :
    contactExpectedAbsorbed G lam x {v} v ≤ cpBrwTargetMean G lam S x v := by
  rw [← cpBrwTargetMean_pair_eq G lam hxv]
  exact cpBrwTargetMean_mono_set G lam (Set.pair_subset hx hv) (Set.mem_insert x {v})
    (Set.mem_insert_of_mem x (Set.mem_singleton v))

/-- **Subharmonic upper bound on `cpBrwTargetMean`**: if `W : V → ℝ≥0∞` satisfies `1 ≤ W v` and
the CP--BRW supermartingale inequality at every `w ∈ S \ {v}`, then
`cpBrwTargetMean G lam S o v ≤ W o` for every `o ∈ S`. -/
public theorem cpBrwTargetMean_le_of_subharmonic (G : SimpleGraph V) (lam : ℝ) {S : Set V} {v : V}
    (hvS : v ∈ S) (W : V → ℝ≥0∞) (hv : 1 ≤ W v)
    (hsub : ∀ w ∈ S, w ≠ v →
      ∑' u : V, (by classical exact if u ∈ S then cpBrwStepMean G lam S w u * W u else 0) ≤ W w)
    {o : V} (ho : o ∈ S) : cpBrwTargetMean G lam S o v ≤ W o := by
  classical
  by_cases hov : o = v
  · rw [hov, cpBrwTargetMean_self]; exact hv
  let V_n (N : ℕ) (w : V) : ℝ≥0∞ := ∑' l : List V,
    if l.length ≤ N ∧ ∀ z ∈ l, z ∈ S ∧ z ≠ v then cpBrwChainProd G lam S w l v else 0
  have hind : ∀ N : ℕ, ∀ w ∈ S, w ≠ v → V_n N w ≤ W w := by
    intro N; induction N with
    | zero =>
      intro w hw hwv
      calc V_n 0 w = cpBrwStepMean G lam S w v := by
            dsimp only [V_n]; rw [tsum_eq_single ([] : List V)]
            · simp
            · intro l hl; cases l with | nil => exact absurd rfl hl | cons _ _ => simp
        _ ≤ cpBrwStepMean G lam S w v * W v := by simpa using mul_le_mul' le_rfl hv
        _ ≤ ∑' u : V, if u ∈ S then cpBrwStepMean G lam S w u * W u else 0 := by
            simpa [hvS] using le_tsum (f := fun u : V ↦
              if u ∈ S then cpBrwStepMean G lam S w u * W u else 0) v
        _ ≤ W w := hsub w hw hwv
    | succ N ih =>
      intro w hw hwv
      have hsplit : V_n (N + 1) w = cpBrwStepMean G lam S w v +
          ∑' z : V, if z ∈ S ∧ z ≠ v then cpBrwStepMean G lam S w z * V_n N z else 0 := by
        dsimp only [V_n]
        rw [tsum_list_eq_nil_add_cons, ite_eq_left (by simp), cpBrwChainProd_nil]
        congr 1
        rw [tsum_prod']; refine tsum_congr fun z ↦ ?_
        by_cases hz : z ∈ S ∧ z ≠ v
        · rw [ite_eq_left hz, ← ENNReal.tsum_mul_left]
          exact tsum_congr fun l ↦ by
            by_cases hl : l.length ≤ N ∧ ∀ u ∈ l, u ∈ S ∧ u ≠ v <;> simp [hz, hl]
        · rw [ite_eq_right hz]; exact tsum_eq_zero_iff.mpr fun l ↦ by simp [hz]
      calc V_n (N + 1) w
          ≤ cpBrwStepMean G lam S w v * W v +
              ∑' z : V, if z ∈ S ∧ z ≠ v then cpBrwStepMean G lam S w z * W z else 0 := by
            rw [hsplit]
            exact add_le_add (by simpa using mul_le_mul' le_rfl hv) (tsum_le_tsum fun z ↦ by
              by_cases hz : z ∈ S ∧ z ≠ v
              · rw [ite_eq_left hz, ite_eq_left hz]; exact mul_le_mul' le_rfl (ih z hz.1 hz.2)
              · simp [hz])
        _ = ∑' u : V, if u ∈ S then cpBrwStepMean G lam S w u * W u else 0 := by
            symm; rw [tsum_eq_add_tsum_ite v, ite_eq_left hvS]
            congr 1; exact tsum_congr fun u ↦ by
              by_cases huv : u = v <;> by_cases hu : u ∈ S <;> simp [huv, hu]
        _ ≤ W w := hsub w hw hwv
  rw [cpBrwTargetMean_of_ne G lam S hov, tsum_eq_iSup_sum]
  refine iSup_le fun s ↦ ?_
  let N := s.sup List.length
  calc ∑ l ∈ s, (if ∀ z ∈ l, z ∈ S ∧ z ≠ v then cpBrwChainProd G lam S o l v else 0)
      = ∑ l ∈ s, (if l.length ≤ N ∧ ∀ z ∈ l, z ∈ S ∧ z ≠ v then
          cpBrwChainProd G lam S o l v else 0) := Finset.sum_congr rfl fun l hl ↦ by
          have hle : l.length ≤ N := Finset.le_sup (f := List.length) hl
          simp [hle]
    _ ≤ V_n N o := sum_le_tsum s
    _ ≤ W o := hind N o ho hov

private def altList {V : Type*} (a b : V) : ℕ → List V
  | 0 => []
  | n + 1 => b :: altList b a n

/-- Exact geometric-series formula for `cpBrwTargetMean` on a three-vertex sink set `{x, w, v}`. -/
public theorem cpBrwTargetMean_three_sinks_eq (G : SimpleGraph V) (lam : ℝ) {x w v : V}
    (hxv : x ≠ v) (hwv : w ≠ v) :
    cpBrwTargetMean G lam {x, w, v} x v =
      (cpBrwStepMean G lam {x, w, v} x v +
        cpBrwStepMean G lam {x, w, v} x w * cpBrwStepMean G lam {x, w, v} w v) *
        ∑' k : ℕ, (cpBrwStepMean G lam {x, w, v} x w * cpBrwStepMean G lam {x, w, v} w x) ^ k := by
  classical
  let S : Set V := {x, w, v}
  have hvanish : ∀ (l : List V) (a b : V), ({a, b, v} : Set V) = S →
      l ≠ altList a b l.length → (∀ z ∈ l, z ∈ S ∧ z ≠ v) →
      cpBrwChainProd G lam S a l v = 0 := by
    intro l; induction l with
    | nil => intro _ _ _ hne _; exact absurd rfl hne
    | cons z l ih =>
      intro a b hS hne hall
      have hzS : z ∈ ({a, b, v} : Set V) := hS.symm ▸ (hall z List.mem_cons_self).1
      have hzv : z ≠ v := (hall z List.mem_cons_self).2
      rcases hzS with rfl | rfl | rfl
      · rw [cpBrwChainProd_cons, cpBrwStepMean_self, zero_mul]
      · have hne' : l ≠ altList z a l.length := fun h ↦ hne (by rw [List.length_cons, altList, ← h])
        have hS' : ({z, a, v} : Set V) = S := by
          rw [← hS]; ext u; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
        rw [cpBrwChainProd_cons, ih z a hS' hne' fun u hu ↦ hall u (List.mem_cons_of_mem z hu),
          mul_zero]
      · exact absurd rfl hzv
  have halt_mem : ∀ n : ℕ, ∀ a b : V, a ∈ S → b ∈ S → a ≠ v → b ≠ v →
      ∀ z ∈ altList a b n, z ∈ S ∧ z ≠ v := by
    intro n; induction n with
    | zero => intro _ _ _ _ _ _ _ hz; cases hz
    | succ n ih =>
      intro a b ha hb hav hbv z hz
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact ⟨hb, hbv⟩
      · exact ih b a hb ha hbv hav z hz'
  have halt_len : ∀ n : ℕ, ∀ a b : V, (altList a b n).length = n := by
    intro n; induction n with | zero => simp [altList] | succ n ih => intro a b; simp [altList, ih]
  have heven (k : ℕ) : cpBrwChainProd G lam S x (altList x w (2 * k)) v =
      (cpBrwStepMean G lam S x w * cpBrwStepMean G lam S w x) ^ k * cpBrwStepMean G lam S x v := by
    induction k with
    | zero => simp [altList]
    | succ k ih =>
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, altList, altList, cpBrwChainProd_cons,
        cpBrwChainProd_cons, ih, pow_succ']; ring
  have hodd (k : ℕ) : cpBrwChainProd G lam S x (altList x w (2 * k + 1)) v =
      (cpBrwStepMean G lam S x w * cpBrwStepMean G lam S w x) ^ k *
        (cpBrwStepMean G lam S x w * cpBrwStepMean G lam S w v) := by
    induction k with
    | zero => simp [altList]
    | succ k ih =>
      rw [show 2 * (k + 1) + 1 = (2 * k + 2) + 1 by omega, altList, altList, cpBrwChainProd_cons,
        cpBrwChainProd_cons, ih, pow_succ']; ring
  have htarget : cpBrwTargetMean G lam S x v =
      ∑' n : ℕ, cpBrwChainProd G lam S x (altList x w n) v := by
    rw [cpBrwTargetMean_of_ne G lam S hxv, tsum_eq_tsum_fiber List.length]
    refine tsum_congr fun n ↦ ?_
    rw [tsum_eq_single (altList x w n)]
    · rw [ite_eq_left (halt_len n x w),
        ite_eq_left (halt_mem n x w (Set.mem_insert _ _)
          (Set.mem_insert_of_mem _ (Set.mem_insert _ _)) hxv hwv)]
    · intro l hl; by_cases hlen : l.length = n
      · rw [ite_eq_left hlen]; split_ifs with hall
        · exact hvanish l x w rfl (hlen.symm ▸ hl) hall
        · rfl
      · rw [ite_eq_right hlen]
  have hsplit_nat (f : ℕ → ℝ≥0∞) :
      ∑' n : ℕ, f n = (∑' k : ℕ, f (2 * k)) + ∑' k : ℕ, f (2 * k + 1) := by
    let e : ℕ ⊕ ℕ ≃ ℕ :=
      { toFun := Sum.elim (fun k ↦ 2 * k) (fun k ↦ 2 * k + 1)
        invFun := fun n ↦ if n % 2 = 0 then Sum.inl (n / 2) else Sum.inr (n / 2)
        left_inv := fun s ↦ by
          rcases s with k | k
          · simp
          · have h1 : (2 * k + 1) % 2 = 1 := by omega
            have h2 : (2 * k + 1) / 2 = k := by omega
            simp [h1, h2]
        right_inv := fun n ↦ by dsimp only; split_ifs with h <;> simp <;> omega }
    rw [← e.tsum_eq, tsum_sum_ennreal]; rfl
  rw [htarget, hsplit_nat]
  simp_rw [heven, hodd, ENNReal.tsum_mul_right]; ring

/-- Three-sink formula when `w` cuts `x` from `v`. -/
public theorem cpBrwTargetMean_three_sinks_eq_of_cut (G : SimpleGraph V) (lam : ℝ) {x w v : V}
    (hxw : x ≠ w) (hxv : x ≠ v) (hwv : w ≠ v)
    (hcut : ¬ (sinkAvoidingGraph G {w}).Reachable x v) :
    cpBrwTargetMean G lam {x, w, v} x v =
      cpBrwStepMean G lam {x, w, v} x w * cpBrwStepMean G lam {x, w, v} w v *
        ∑' k : ℕ, (cpBrwStepMean G lam {x, w, v} x w * cpBrwStepMean G lam {x, w, v} w x) ^ k := by
  rw [cpBrwTargetMean_three_sinks_eq G lam hxv hwv,
    cpBrwStepMean_eq_zero_of_cut G lam (Set.mem_insert_of_mem x (Set.mem_insert w {v}))
      hxw hwv hcut, zero_add]

/-- Singleton expected absorbed arrivals bounded by the three-sink cut formula. -/
public theorem contactExpectedAbsorbed_le_three_sinks_of_cut [Countable V] (G : SimpleGraph V)
    (lam : ℝ) {x w v : V} (hxw : x ≠ w) (hxv : x ≠ v) (hwv : w ≠ v)
    (hcut : ¬ (sinkAvoidingGraph G {w}).Reachable x v) :
    contactExpectedAbsorbed G lam x {v} v ≤
      cpBrwStepMean G lam {x, w, v} x w * cpBrwStepMean G lam {x, w, v} w v *
        ∑' k : ℕ, (cpBrwStepMean G lam {x, w, v} x w * cpBrwStepMean G lam {x, w, v} w x) ^ k := by
  rw [← cpBrwTargetMean_three_sinks_eq_of_cut G lam hxw hxv hwv hcut]
  exact contactExpectedAbsorbed_le_cpBrwTargetMean G lam (Set.mem_insert x _)
    (Set.mem_insert_of_mem x (Set.mem_insert_of_mem w (Set.mem_singleton v))) hxv

/-- Set-initial-condition expected absorbed arrivals bounded by the three-sink cut formula
factoring through cut vertex `w ∉ A`. -/
public theorem contactSetExpectedAbsorbed_le_three_sinks_of_cut [Countable V] (G : SimpleGraph V)
    (lam : ℝ) {A : Set V} {x w v : V} (hwA : w ∉ A) (hxw : x ≠ w) (hxv : x ≠ v) (hwv : w ≠ v)
    (hcutA : ∀ a ∈ A, ¬ (sinkAvoidingGraph G {w}).Reachable a v)
    (hcutx : ¬ (sinkAvoidingGraph G {w}).Reachable x v) :
    contactSetExpectedAbsorbed G lam A {v} v ≤
      contactSetExpectedAbsorbed G lam A {w} w * cpBrwStepMean G lam {x, w, v} w v *
        ∑' k : ℕ, (cpBrwStepMean G lam {x, w, v} w x * cpBrwStepMean G lam {x, w, v} x w) ^ k := by
  have hS : ({w, x, v} : Set V) = {x, w, v} := by ext; simp; tauto
  have hbrw : contactExpectedAbsorbed G lam w {v} v ≤ cpBrwStepMean G lam {x, w, v} w v *
      ∑' k : ℕ, (cpBrwStepMean G lam {x, w, v} w x * cpBrwStepMean G lam {x, w, v} x w) ^ k := by
    refine (contactExpectedAbsorbed_le_cpBrwTargetMean G lam (S := {w, x, v})
      (Set.mem_insert w _) (Set.mem_insert_of_mem w (Set.mem_insert_of_mem x rfl)) hwv).trans ?_
    rw [cpBrwTargetMean_three_sinks_eq G lam hwv hxv, hS,
      cpBrwStepMean_eq_zero_of_cut G lam (Set.mem_insert_of_mem x (Set.mem_insert w {v}))
        hxw hwv hcutx, mul_zero, add_zero]
  exact (contactSetExpectedAbsorbed_le_mul_of_cut G lam hwA hwv hcutA).trans
    ((mul_le_mul' le_rfl hbrw).trans_eq (by rw [mul_assoc]))

end CpBrw

/-! ### Examples on small finite graphs -/

section Witnesses

/-- On the complete graph on `Fin 2` at positive rate `lam > 0`, both expected absorbed arrivals
and the CP--BRW target mean between `0` and `1` are strictly positive. -/
public theorem cpBrwTargetMean_complete_fin2_pos {lam : ℝ} (hlam : 0 < lam) :
    0 < contactExpectedAbsorbed (⊤ : SimpleGraph (Fin 2)) lam 0 {1} 1 ∧
      0 < cpBrwTargetMean (⊤ : SimpleGraph (Fin 2)) lam {0, 1} 0 1 := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hpos : (0 : ℝ≥0∞) < contactExpectedAbsorbed (⊤ : SimpleGraph (Fin 2)) lam 0 {1} 1 := by
    have hlow := pow_div_one_add_le_contactGraphicalMeasure_real_hittingEvent
      (⊤ : SimpleGraph (Fin 2)) hlam (x := (0 : Fin 2)) (y := (1 : Fin 2))
      (SimpleGraph.Adj.reachable (by simp [h01]))
    have hpos_r : 0 < (lam / (1 + lam)) ^ ((⊤ : SimpleGraph (Fin 2)).dist 0 1) := by positivity
    calc (0 : ℝ≥0∞) < ENNReal.ofReal ((lam / (1 + lam)) ^ ((⊤ : SimpleGraph (Fin 2)).dist 0 1)) :=
          ENNReal.ofReal_pos.mpr hpos_r
      _ ≤ ENNReal.ofReal ((contactGraphicalMeasure (Fin 2)).real
            (hittingEvent (⊤ : SimpleGraph (Fin 2)) lam 0 1)) := ENNReal.ofReal_le_ofReal hlow
      _ = contactGraphicalMeasure (Fin 2) (hittingEvent (⊤ : SimpleGraph (Fin 2)) lam 0 1) := by
          rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
      _ ≤ contactExpectedAbsorbed (⊤ : SimpleGraph (Fin 2)) lam 0 {1} 1 :=
          contactGraphicalMeasure_hittingEvent_le _ lam h01
  exact ⟨hpos, by rwa [cpBrwTargetMean_pair_eq _ lam h01]⟩

/-- On the three-vertex path `0 - 1 - 2` on `Fin 3` at positive rate `lam > 0`, the cut vertex `1`
forces `cpBrwStepMean` from `0` to `2` to vanish while `cpBrwStepMean` from `0` to `1` is strictly
positive. -/
public theorem cpBrwStepMean_path3_cut_and_pos {lam : ℝ} (hlam : 0 < lam) :
    let path3 : SimpleGraph (Fin 3) :=
      SimpleGraph.fromRel fun a b : Fin 3 ↦ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2)
    cpBrwStepMean path3 lam {0, 1, 2} 0 2 = 0 ∧ 0 < cpBrwStepMean path3 lam {0, 1, 2} 0 1 := by
  intro path3
  have hcut : ¬ (sinkAvoidingGraph path3 {1}).Reachable 0 2 := fun ⟨wlk⟩ ↦ by
    cases wlk with
    | cons hadj _ =>
      have h2 := hadj.2.2
      rcases hadj.1.2 with (⟨_, rfl⟩ | ⟨h, _⟩) | (⟨_, h⟩ | ⟨_, h⟩)
      · exact h2 rfl
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · exact absurd h (by decide)
  refine ⟨cpBrwStepMean_eq_zero_of_cut path3 lam (by simp) (by decide) (by decide) hcut, ?_⟩
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have hadj01 : path3.Adj 0 1 := ⟨h01, Or.inl (Or.inl ⟨rfl, rfl⟩)⟩
  have hlow := pow_div_one_add_le_contactGraphicalMeasure_real_hittingEvent
    (sinkAvoidingGraph path3 {2}) hlam (x := (0 : Fin 3)) (y := (1 : Fin 3))
    (show (sinkAvoidingGraph path3 {2}).Adj 0 1 from ⟨hadj01, by simp, by simp⟩).reachable
  have hpos_r : 0 < (lam / (1 + lam)) ^ ((sinkAvoidingGraph path3 {2}).dist 0 1) := by positivity
  rw [cpBrwStepMean_of_ne path3 lam _ h01, show ({0, 1, 2} : Set (Fin 3)) \ {0} = {1, 2} from by
    ext z; fin_cases z <;> simp]
  calc (0 : ℝ≥0∞) < ENNReal.ofReal ((lam / (1 + lam)) ^ ((sinkAvoidingGraph path3 {2}).dist 0 1)) :=
        ENNReal.ofReal_pos.mpr hpos_r
    _ ≤ contactGraphicalMeasure (Fin 3) (hittingEvent (sinkAvoidingGraph path3 {2}) lam 0 1) := by
        rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ← measureReal_def]
        exact ENNReal.ofReal_le_ofReal hlow
    _ ≤ contactExpectedAbsorbed (sinkAvoidingGraph path3 {2}) lam 0 {1} 1 :=
        contactGraphicalMeasure_hittingEvent_le _ lam h01
    _ ≤ contactExpectedAbsorbed path3 lam 0 {1, 2} 1 := by
        classical
        rw [contactExpectedAbsorbed_def, contactExpectedAbsorbed_def,
          contactSetExpectedAbsorbed_def, contactSetExpectedAbsorbed_def]
        refine mul_le_mul' le_rfl (tsum_le_tsum fun u ↦ ?_)
        by_cases h1 : (sinkAvoidingGraph path3 {2}).Adj u 1
        · rw [ite_eq_left h1, ite_eq_left h1.1, sinkAvoidingGraph_sinkAvoidingGraph,
            show ({2} : Set (Fin 3)) ∪ {1} = {1, 2} from by ext z; fin_cases z <;> simp]
        · rw [ite_eq_right h1]; exact zero_le

end Witnesses

end ProbabilityTheory
