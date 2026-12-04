module

public import PaperLib.Probability.SpinGlassConformalKPZ.ParisiGenericContinuity
public import PaperLib.Probability.SpinGlassConformalKPZ.RuelleMultiLim

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Distributions.Gaussian.Basic

/-!
# Ruelle Tree Node Decomposition and Dyadic Cascade Approximation

Flattens `RuelleGaussState k B` into an i.i.d. standard Gaussian vector indexed by the finite
node type `RuelleNode k B`, expresses `leafField` and its covariance matrix in terms of tree
ancestry `ruelleNodeMem` and `meetDepth`, proves `B`-independent `L²` gradient bounds for
Poincaré variance control, and bridges `parisiDyadicInit` to strictly increasing
`StrictRuelleWeights` cascades.
-/

@[expose] public section

open Filter Finset MeasureTheory Set
open scoped Topology ENNReal

namespace ProbabilityTheory

/-! ### Finite node index type and Gaussian flattening for `RuelleGaussState` -/

section RuelleNodeGauss

/-- Finite type of Gaussian noise nodes in a `k`-level Ruelle tree with branching `B`. -/
inductive RuelleNode : (k : ℕ) → (Fin k → ℕ) → Type
  | top {k : ℕ} {B : Fin (k + 1) → ℕ} : Fin (B 0) → RuelleNode (k + 1) B
  | sub {k : ℕ} {B : Fin (k + 1) → ℕ} :
      Fin (B 0) → RuelleNode k (B ∘ Fin.succ) → RuelleNode (k + 1) B
  deriving DecidableEq

instance instIsEmptyRuelleNodeZero (B : Fin 0 → ℕ) : IsEmpty (RuelleNode 0 B) :=
  ⟨fun x ↦ by cases x⟩

/-- Equivalence decomposing `RuelleNode (k + 1) B` into root children and subtree nodes. -/
def ruelleNodeSuccEquiv (k : ℕ) (B : Fin (k + 1) → ℕ) :
    RuelleNode (k + 1) B ≃ Fin (B 0) ⊕ (Fin (B 0) × RuelleNode k (B ∘ Fin.succ)) where
  toFun
    | .top i => Sum.inl i
    | .sub i nd => Sum.inr (i, nd)
  invFun
    | Sum.inl i => .top i
    | Sum.inr (i, nd) => .sub i nd
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with i | ⟨i, nd⟩ <;> rfl

instance instFintypeRuelleNode : ∀ {k : ℕ} (B : Fin k → ℕ), Fintype (RuelleNode k B)
  | 0, _ => Fintype.ofIsEmpty
  | _ + 1, B =>
      let _ := instFintypeRuelleNode (B ∘ Fin.succ)
      Fintype.ofEquiv _ (ruelleNodeSuccEquiv _ B).symm

/-- Depth `0 .. k-1` of a node in `RuelleNode k B`. -/
def ruelleNodeDepth : ∀ {k : ℕ} {B : Fin k → ℕ}, RuelleNode k B → Fin k
  | _ + 1, _, .top _ => 0
  | _ + 1, _, .sub _ nd => (ruelleNodeDepth nd).succ

/-- Boolean ancestor indicator: `true` iff `nd` lies on the root-to-leaf path `α`. -/
def ruelleNodeMem : ∀ {k : ℕ} {B : Fin k → ℕ}, RuelleLeaf k B → RuelleNode k B → Bool
  | _ + 1, _, α, .top i => decide (α.1 = i)
  | _ + 1, _, α, .sub i nd => decide (α.1 = i) && ruelleNodeMem α.2 nd

/-- The unique ancestor node of leaf `α` at depth `r`. -/
def leafNodeAt : ∀ {k : ℕ} {B : Fin k → ℕ}, RuelleLeaf k B → Fin k → RuelleNode k B
  | 0, _, _, r => Fin.elim0 r
  | _ + 1, _, α, r => Fin.cases (.top α.1) (fun r' ↦ .sub α.1 (leafNodeAt α.2 r')) r

lemma ruelleNodeDepth_leafNodeAt :
    ∀ {k : ℕ} {B : Fin k → ℕ} (α : RuelleLeaf k B) (r : Fin k),
      ruelleNodeDepth (leafNodeAt α r) = r
  | 0, _, _, r => Fin.elim0 r
  | _ + 1, _, α, r => by
      refine Fin.cases (by simp [leafNodeAt, ruelleNodeDepth]) (fun r' ↦ ?_) r
      simp [leafNodeAt, ruelleNodeDepth, ruelleNodeDepth_leafNodeAt α.2 r']

lemma ruelleNodeMem_leafNodeAt :
    ∀ {k : ℕ} {B : Fin k → ℕ} (α : RuelleLeaf k B) (r : Fin k),
      ruelleNodeMem α (leafNodeAt α r) = true
  | 0, _, _, r => Fin.elim0 r
  | _ + 1, _, α, r => by
      refine Fin.cases (by simp [leafNodeAt, ruelleNodeMem]) (fun r' ↦ ?_) r
      simp [leafNodeAt, ruelleNodeMem, ruelleNodeMem_leafNodeAt α.2 r']

lemma ruelleNodeDepth_eq_and_mem_iff :
    ∀ {k : ℕ} {B : Fin k → ℕ} (α : RuelleLeaf k B) (r : Fin k) (nd : RuelleNode k B),
      (ruelleNodeDepth nd = r ∧ ruelleNodeMem α nd = true) ↔ nd = leafNodeAt α r
  | 0, _, _, r, _ => Fin.elim0 r
  | _ + 1, _, α, r, nd => by
      constructor
      · rintro ⟨hdep, hmem⟩
        cases nd with
        | top i =>
          have hr0 : r = 0 := hdep.symm
          subst hr0
          simp only [ruelleNodeMem, decide_eq_true_eq] at hmem
          subst hmem
          rfl
        | sub i nd' =>
          simp only [ruelleNodeDepth] at hdep
          rw [← hdep]
          simp only [ruelleNodeMem, Bool.and_eq_true, decide_eq_true_eq] at hmem
          rcases hmem with ⟨hα, hmem'⟩
          subst hα
          have hsub := (ruelleNodeDepth_eq_and_mem_iff α.2 (ruelleNodeDepth nd') nd').mp
            ⟨rfl, hmem'⟩
          rw [leafNodeAt, Fin.cases_succ, ← hsub]
      · rintro rfl
        exact ⟨ruelleNodeDepth_leafNodeAt α r, ruelleNodeMem_leafNodeAt α r⟩

/-- Measurable equivalence flattening `RuelleGaussState k B` into `RuelleNode k B → ℝ`. -/
def ruelleGaussEquiv : (k : ℕ) → (B : Fin k → ℕ) →
    RuelleGaussState k B ≃ᵐ (RuelleNode k B → ℝ)
  | 0, _ =>
    { toFun _ nd := (IsEmpty.false nd).elim
      invFun _ := ()
      left_inv x := by cases x; rfl
      right_inv f := funext fun nd ↦ (IsEmpty.false nd).elim
      measurable_toFun := measurable_const
      measurable_invFun := measurable_const }
  | k + 1, B =>
    let eSub := ruelleGaussEquiv k (B ∘ Fin.succ)
    { toFun ωG nd := match nd with
        | .top i => (ωG i).1
        | .sub i nd' => eSub (ωG i).2 nd'
      invFun f i := (f (RuelleNode.top i), eSub.symm fun nd' ↦ f (RuelleNode.sub i nd'))
      left_inv ωG := funext fun i ↦ Prod.ext rfl (by
        change eSub.symm (fun nd' ↦ eSub (ωG i).2 nd') = (ωG i).2
        simp)
      right_inv f := funext fun nd ↦ by
        cases nd with
        | top i => rfl
        | sub i nd' =>
          change eSub (eSub.symm fun x ↦ f (RuelleNode.sub i x)) nd' = f (RuelleNode.sub i nd')
          simp
      measurable_toFun := measurable_pi_iff.mpr fun nd ↦ by
        cases nd with
        | top i => exact measurable_fst.comp (measurable_pi_apply i)
        | sub i nd' =>
          exact (measurable_pi_apply nd').comp (eSub.measurable.comp
            (measurable_snd.comp (measurable_pi_apply i)))
      measurable_invFun := measurable_pi_iff.mpr fun i ↦
        (measurable_pi_apply (RuelleNode.top i)).prodMk (eSub.symm.measurable.comp
          (measurable_pi_iff.mpr fun nd' ↦ measurable_pi_apply (RuelleNode.sub i nd'))) }

lemma measurePreserving_ruelleGaussEquiv :
    ∀ (k : ℕ) (B : Fin k → ℕ),
      MeasurePreserving (ruelleGaussEquiv k B) (ruelleGaussMeasure k B)
        (Measure.pi fun _ : RuelleNode k B ↦ gaussianReal 0 1)
  | 0, B => by
    refine ⟨(ruelleGaussEquiv 0 B).measurable, ?_⟩
    symm
    refine Measure.pi_eq fun s _ ↦ ?_
    have hpi : Set.univ.pi s = Set.univ :=
      Set.eq_univ_iff_forall.mpr fun _ nd _ ↦ (IsEmpty.false nd).elim
    rw [hpi, MeasurableEquiv.map_apply, Set.preimage_univ]
    change (Measure.dirac ()) Set.univ = ∏ _ : RuelleNode 0 B, gaussianReal 0 1 _
    rw [measure_univ, Fintype.prod_empty]
  | k + 1, B => by
    let γ : Measure ℝ := gaussianReal 0 1
    let eSub := ruelleGaussEquiv k (B ∘ Fin.succ)
    have ih := (measurePreserving_ruelleGaussEquiv k (B ∘ Fin.succ)).map_eq
    refine ⟨(ruelleGaussEquiv (k + 1) B).measurable, ?_⟩
    symm
    refine Measure.pi_eq fun s hs ↦ ?_
    let sTop : Fin (B 0) → Set ℝ := fun i ↦ s (RuelleNode.top i)
    let sSub : Fin (B 0) → Set (RuelleGaussState k (B ∘ Fin.succ)) :=
      fun i ↦ eSub ⁻¹' Set.univ.pi (fun nd' ↦ s (RuelleNode.sub i nd'))
    have hpre : (ruelleGaussEquiv (k + 1) B) ⁻¹' Set.univ.pi s =
        Set.univ.pi fun i : Fin (B 0) ↦ sTop i ×ˢ sSub i := by
      ext ωG
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod,
        sTop, sSub]
      constructor
      · intro h i
        refine ⟨h (RuelleNode.top i), fun nd' ↦ h (RuelleNode.sub i nd')⟩
      · rintro h (i | ⟨i, nd'⟩)
        · exact (h i).1
        · exact (h i).2 nd'
    rw [MeasurableEquiv.map_apply, hpre]
    have hm1 : ruelleGaussMeasure (k + 1) B
        (Set.univ.pi fun i : Fin (B 0) ↦ sTop i ×ˢ sSub i) =
        ∏ i : Fin (B 0),
          (γ.prod (ruelleGaussMeasure k (B ∘ Fin.succ))) (sTop i ×ˢ sSub i) := by
      change (Measure.pi fun _ : Fin (B 0) ↦
          γ.prod (ruelleGaussMeasure k (B ∘ Fin.succ)))
          (Set.univ.pi fun i ↦ sTop i ×ˢ sSub i) = _
      exact Measure.pi_pi _ _
    rw [hm1]
    have hprod_i (i : Fin (B 0)) :
        (γ.prod (ruelleGaussMeasure k (B ∘ Fin.succ))) (sTop i ×ˢ sSub i) =
          γ (s (RuelleNode.top i)) * ∏ nd' : RuelleNode k (B ∘ Fin.succ),
            γ (s (RuelleNode.sub i nd')) := by
      rw [Measure.prod_prod]
      refine congrArg₂ (· * ·) rfl ?_
      have hs_sub : MeasurableSet (Set.univ.pi fun nd' ↦ s (RuelleNode.sub i nd')) :=
        MeasurableSet.univ_pi fun nd' ↦ hs _
      have hmap : ruelleGaussMeasure k (B ∘ Fin.succ) (sSub i) =
          (Measure.pi fun _ : RuelleNode k (B ∘ Fin.succ) ↦ γ)
            (Set.univ.pi fun nd' ↦ s (RuelleNode.sub i nd')) := by
        rw [← ih, MeasurableEquiv.map_apply]
      rw [hmap, Measure.pi_pi]
    simp_rw [hprod_i, Finset.prod_mul_distrib, ← Fintype.prod_prod_type']
    have hsum_eq := Fintype.prod_equiv (ruelleNodeSuccEquiv k B)
      (fun nd ↦ γ (s nd))
      (fun x ↦ match x with
        | Sum.inl i => γ (s (RuelleNode.top i))
        | Sum.inr (i, nd') => γ (s (RuelleNode.sub i nd')))
      (fun nd ↦ by cases nd <;> rfl)
    rw [hsum_eq, Fintype.prod_sum_type]

lemma leafField_eq_sum_ruelleNode :
    ∀ {k : ℕ} {B : Fin k → ℕ} (a : Fin k → ℝ)
      (ωG : RuelleGaussState k B) (α : RuelleLeaf k B),
      leafField a ωG α =
        ∑ nd : RuelleNode k B,
          (if ruelleNodeMem α nd then a (ruelleNodeDepth nd) else 0) *
            ruelleGaussEquiv k B ωG nd
  | 0, _, _, _, _ => by simp
  | k + 1, B, a, ωG, α => by
    rw [leafField_succ]
    have hsplit :
        (∑ nd : RuelleNode (k + 1) B,
          (if ruelleNodeMem α nd then a (ruelleNodeDepth nd) else 0) *
            ruelleGaussEquiv (k + 1) B ωG nd) =
          (∑ i : Fin (B 0),
            (if α.1 = i then a 0 else 0) * (ωG i).1) +
          ∑ i : Fin (B 0), ∑ nd' : RuelleNode k (B ∘ Fin.succ),
            (if α.1 = i ∧ ruelleNodeMem α.2 nd' = true
              then a (ruelleNodeDepth nd').succ else 0) *
              ruelleGaussEquiv k (B ∘ Fin.succ) (ωG i).2 nd' := by
      have heq := Fintype.sum_equiv (ruelleNodeSuccEquiv k B)
        (fun nd : RuelleNode (k + 1) B ↦
          (if ruelleNodeMem α nd then a (ruelleNodeDepth nd) else 0) *
            ruelleGaussEquiv (k + 1) B ωG nd)
        (fun x ↦ match x with
          | Sum.inl i => (if α.1 = i then a 0 else 0) * (ωG i).1
          | Sum.inr (i, nd') =>
              (if α.1 = i ∧ ruelleNodeMem α.2 nd' = true
                then a (ruelleNodeDepth nd').succ else 0) *
                ruelleGaussEquiv k (B ∘ Fin.succ) (ωG i).2 nd')
        (fun nd ↦ by
          cases nd with
          | top i =>
              simp [ruelleNodeSuccEquiv, ruelleNodeMem, ruelleNodeDepth, ruelleGaussEquiv]
          | sub i nd' =>
              simp [ruelleNodeSuccEquiv, ruelleNodeMem, ruelleNodeDepth, ruelleGaussEquiv])
      rw [heq, Fintype.sum_sum_type, Fintype.sum_prod_type]
    rw [hsplit]
    have h1 : (∑ i : Fin (B 0), (if α.1 = i then a 0 else 0) * (ωG i).1) =
        a 0 * (ωG α.1).1 := by
      simp [eq_comm]
    have h2 :
        (∑ i : Fin (B 0), ∑ nd' : RuelleNode k (B ∘ Fin.succ),
          (if α.1 = i ∧ ruelleNodeMem α.2 nd' = true
            then a (ruelleNodeDepth nd').succ else 0) *
            ruelleGaussEquiv k (B ∘ Fin.succ) (ωG i).2 nd') =
          leafField (fun r ↦ a r.succ) (ωG α.1).2 α.2 := by
      have hsub (i : Fin (B 0)) :
          (∑ nd' : RuelleNode k (B ∘ Fin.succ),
            (if α.1 = i ∧ ruelleNodeMem α.2 nd' = true
              then a (ruelleNodeDepth nd').succ else 0) *
              ruelleGaussEquiv k (B ∘ Fin.succ) (ωG i).2 nd') =
            if i = α.1 then leafField (fun r ↦ a r.succ) (ωG i).2 α.2 else 0 := by
        by_cases hi : i = α.1
        · subst hi
          simp only [↓reduceIte, true_and]
          rw [leafField_eq_sum_ruelleNode]
        · have hne : α.1 ≠ i := Ne.symm hi
          simp [hi, hne]
      simp_rw [hsub]
      simp
    rw [h1, h2]

lemma sum_ruelleNode_mul_eq_meetDepth :
    ∀ {k : ℕ} {B : Fin k → ℕ} (a : Fin k → ℝ) (α γ : RuelleLeaf k B),
      (∑ nd : RuelleNode k B,
        (if ruelleNodeMem α nd then a (ruelleNodeDepth nd) else 0) *
          (if ruelleNodeMem γ nd then a (ruelleNodeDepth nd) else 0)) =
        ∑ r : Fin k, if (r : ℕ) < (meetDepth α γ : ℕ) then (a r) ^ 2 else 0
  | 0, _, _, _, _ => by simp
  | k + 1, B, a, α, γ => by
    have heq := Equiv.sum_comp (ruelleNodeSuccEquiv k B).symm
      (fun nd : RuelleNode (k + 1) B ↦
        (if ruelleNodeMem α nd then a (ruelleNodeDepth nd) else 0) *
          (if ruelleNodeMem γ nd then a (ruelleNodeDepth nd) else 0))
    rw [← heq, Fintype.sum_sum_type, Fintype.sum_prod_type]
    have htop :
        (∑ i : Fin (B 0),
          (if ruelleNodeMem α (.top i) then a (ruelleNodeDepth (.top i)) else 0) *
            (if ruelleNodeMem γ (.top i) then a (ruelleNodeDepth (.top i)) else 0)) =
          if α.1 = γ.1 then (a 0) ^ 2 else 0 := by
      have hterm (i : Fin (B 0)) :
          (if ruelleNodeMem α (.top i) then a (ruelleNodeDepth (.top i)) else 0) *
            (if ruelleNodeMem γ (.top i) then a (ruelleNodeDepth (.top i)) else 0) =
            if i = α.1 ∧ α.1 = γ.1 then (a 0) ^ 2 else 0 := by
        simp only [ruelleNodeMem, ruelleNodeDepth, decide_eq_true_eq]
        by_cases h1 : α.1 = i <;> by_cases h2 : γ.1 = i <;> simp [h1, h2, sq] <;> omega
      simp_rw [hterm]
      by_cases hαγ : α.1 = γ.1
      · simp [hαγ]
      · simp [hαγ]
    have hsub :
        (∑ i : Fin (B 0), ∑ nd' : RuelleNode k (B ∘ Fin.succ),
          (if ruelleNodeMem α (.sub i nd') then a (ruelleNodeDepth (.sub i nd')) else 0) *
            (if ruelleNodeMem γ (.sub i nd') then a (ruelleNodeDepth (.sub i nd')) else 0)) =
          if α.1 = γ.1 then
            ∑ r' : Fin k,
              if (r' : ℕ) < (meetDepth α.2 γ.2 : ℕ) then (a r'.succ) ^ 2 else 0
          else 0 := by
      have hinner (i : Fin (B 0)) :
          (∑ nd' : RuelleNode k (B ∘ Fin.succ),
            (if ruelleNodeMem α (.sub i nd') then a (ruelleNodeDepth (.sub i nd')) else 0) *
              (if ruelleNodeMem γ (.sub i nd') then a (ruelleNodeDepth (.sub i nd')) else 0)) =
            if i = α.1 ∧ α.1 = γ.1 then
              ∑ r' : Fin k,
                if (r' : ℕ) < (meetDepth α.2 γ.2 : ℕ) then (a r'.succ) ^ 2 else 0
            else 0 := by
        by_cases hi : i = α.1
        · by_cases hαγ : α.1 = γ.1
          · simp only [hi, hαγ, and_self, ↓reduceIte]
            rw [← sum_ruelleNode_mul_eq_meetDepth (fun r' ↦ a r'.succ) α.2 γ.2]
            refine Finset.sum_congr rfl fun nd' _ ↦ ?_
            simp [ruelleNodeMem, ruelleNodeDepth, hαγ]
          · simp only [hi, hαγ, and_false, ↓reduceIte]
            refine Finset.sum_eq_zero fun nd' _ ↦ ?_
            simp [ruelleNodeMem, Ne.symm hαγ]
        · have hne : α.1 ≠ i := Ne.symm hi
          simp only [hi, false_and, ↓reduceIte]
          refine Finset.sum_eq_zero fun nd' _ ↦ ?_
          simp [ruelleNodeMem, hne]
      simp_rw [hinner]
      by_cases hαγ : α.1 = γ.1
      · simp [hαγ]
      · simp [hαγ]
    change (∑ i : Fin (B 0),
        (if ruelleNodeMem α (.top i) then a (ruelleNodeDepth (.top i)) else 0) *
          (if ruelleNodeMem γ (.top i) then a (ruelleNodeDepth (.top i)) else 0)) +
      (∑ i : Fin (B 0), ∑ nd' : RuelleNode k (B ∘ Fin.succ),
        (if ruelleNodeMem α (.sub i nd') then a (ruelleNodeDepth (.sub i nd')) else 0) *
          (if ruelleNodeMem γ (.sub i nd') then a (ruelleNodeDepth (.sub i nd')) else 0)) = _
    rw [htop, hsub, Fin.sum_univ_succ]
    by_cases hαγ : α.1 = γ.1
    · have hmd : meetDepth α γ = (meetDepth α.2 γ.2).succ := by
        change (if α.1 = γ.1 then (meetDepth α.2 γ.2).succ else 0) = _
        split_ifs; rfl
      simp only [hmd, hαγ, ↓reduceIte, Fin.val_zero, Fin.val_succ, Nat.succ_pos,
        Nat.succ_lt_succ_iff]
    · simp [hαγ]

private lemma sum_sq_le_sq_sum_of_nonneg {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ s, f i ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, add_sq]
    have hfi := hf i (Finset.mem_insert_self i s)
    have hfs : 0 ≤ ∑ j ∈ s, f j :=
      Finset.sum_nonneg fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have ih' := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    nlinarith

/-- `B`-independent tree-partition Poincaré bound: for any nonnegative leaf weights `W` summing
to at most `1` and any signed coefficients `v nd` bounded in `L¹` over leaves passing through
`nd`, `∑ nd, (v nd)^2 ≤ ∑ r : Fin k, (c r)^2` uniformly in `B`. -/
lemma sum_sq_ruelleNode_bound {k : ℕ} {B : Fin k → ℕ} (c : Fin k → ℝ)
    (W : RuelleLeaf k B → ℝ) (hW_nn : ∀ α, 0 ≤ W α) (hW_sum : ∑ α, W α ≤ 1)
    (v : RuelleNode k B → ℝ)
    (hv : ∀ nd, |v nd| ≤ |c (ruelleNodeDepth nd)| *
      ∑ α : RuelleLeaf k B, if ruelleNodeMem α nd then W α else 0) :
    ∑ nd : RuelleNode k B, v nd ^ 2 ≤ ∑ r : Fin k, c r ^ 2 := by
  have hdep :
      (∑ nd : RuelleNode k B, v nd ^ 2) =
        ∑ r : Fin k,
          ∑ nd ∈ Finset.univ.filter (fun x : RuelleNode k B ↦ ruelleNodeDepth x = r),
          v nd ^ 2 := by
    rw [← Finset.sum_fiberwise Finset.univ ruelleNodeDepth (fun nd ↦ v nd ^ 2)]
  rw [hdep]
  refine Finset.sum_le_sum fun r _ ↦ ?_
  let S_r := Finset.univ.filter (fun x : RuelleNode k B ↦ ruelleNodeDepth x = r)
  let A (nd : RuelleNode k B) : ℝ :=
    ∑ α : RuelleLeaf k B, if ruelleNodeMem α nd then W α else 0
  have hA_nn (nd : RuelleNode k B) : 0 ≤ A nd :=
    Finset.sum_nonneg fun α _ ↦ by split_ifs <;> [exact hW_nn α; exact le_rfl]
  have hsq_le (nd : RuelleNode k B) (hnd : nd ∈ S_r) : v nd ^ 2 ≤ c r ^ 2 * A nd ^ 2 := by
    have hdep_nd : ruelleNodeDepth nd = r := (Finset.mem_filter.mp hnd).2
    have h1 := pow_le_pow_left₀ (abs_nonneg (v nd)) (hv nd) 2
    rw [sq_abs, mul_pow, sq_abs, hdep_nd] at h1
    exact h1
  have hsum_A : ∑ nd ∈ S_r, A nd = ∑ α : RuelleLeaf k B, W α := by
    dsimp only [A]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    have huniq : ∀ nd ∈ S_r,
        (if ruelleNodeMem α nd then W α else 0) = if nd = leafNodeAt α r then W α else 0 := by
      intro nd hnd
      have hdep_nd : ruelleNodeDepth nd = r := (Finset.mem_filter.mp hnd).2
      by_cases hmem : ruelleNodeMem α nd = true
      · have hnd_eq : nd = leafNodeAt α r :=
          (ruelleNodeDepth_eq_and_mem_iff α r nd).mp ⟨hdep_nd, hmem⟩
        simp [hnd_eq, ruelleNodeMem_leafNodeAt]
      · have hnd_ne : nd ≠ leafNodeAt α r := by
          intro heq
          exact hmem ((ruelleNodeDepth_eq_and_mem_iff α r nd).mpr heq).2
        simp only [hmem, Bool.false_eq_true, ↓reduceIte, hnd_ne]
    rw [Finset.sum_congr rfl huniq, Finset.sum_ite_eq']
    have hmem_leaf : leafNodeAt α r ∈ S_r :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ruelleNodeDepth_leafNodeAt α r⟩
    simp [hmem_leaf]
  calc ∑ nd ∈ S_r, v nd ^ 2
      ≤ ∑ nd ∈ S_r, c r ^ 2 * A nd ^ 2 := Finset.sum_le_sum hsq_le
    _ = c r ^ 2 * ∑ nd ∈ S_r, A nd ^ 2 := (Finset.mul_sum _ _ _).symm
    _ ≤ c r ^ 2 * (∑ nd ∈ S_r, A nd) ^ 2 :=
        mul_le_mul_of_nonneg_left (sum_sq_le_sq_sum_of_nonneg S_r (fun nd _ ↦ hA_nn nd))
          (sq_nonneg _)
    _ = c r ^ 2 * (∑ α : RuelleLeaf k B, W α) ^ 2 := by rw [hsum_A]
    _ ≤ c r ^ 2 * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        have hnn : 0 ≤ ∑ α : RuelleLeaf k B, W α := Finset.sum_nonneg fun α _ ↦ hW_nn α
        nlinarith
    _ = c r ^ 2 := mul_one _

end RuelleNodeGauss

/-! ### Parisi step-op cascades and strictly increasing dyadic approximation -/

section ParisiCascadeOp

/-- Recursive `parisiStepOp` cascade starting from `parisiTerminal` with weights `m` and
variance increments `v`. -/
noncomputable def parisiCascadeOp :
    {k : ℕ} → (Fin k → ℝ) → (Fin k → ℝ) → ℝ → ℝ
  | 0, _, _, x => parisiTerminal x
  | _ + 1, m, v, x => parisiStepOp (m 0) (v 0) (parisiCascadeOp (fun r ↦ m r.succ)
      (fun r ↦ v r.succ)) x

@[simp]
lemma parisiCascadeOp_zero (m v : Fin 0 → ℝ) (x : ℝ) :
    parisiCascadeOp m v x = parisiTerminal x := rfl

@[simp]
lemma parisiCascadeOp_succ {k : ℕ} (m v : Fin (k + 1) → ℝ) (x : ℝ) :
    parisiCascadeOp m v x =
      parisiStepOp (m 0) (v 0) (parisiCascadeOp (fun r ↦ m r.succ) (fun r ↦ v r.succ)) x := rfl

lemma log_cascadeExp_two_cosh_eq_parisiCascadeOp :
    ∀ {k : ℕ} (m a : Fin k → ℝ),
      (∀ r : Fin k, 0 < m r ∧ m r ≤ 1) → (∀ r : Fin k, 0 ≤ a r) → ∀ x : ℝ,
        Real.log (cascadeExp m a (fun y ↦ 2 * Real.cosh y) x) =
          parisiCascadeOp m (fun r ↦ a r ^ 2) x
  | 0, _, _, _, _, x => by simp [cascadeExp_zero, parisiTerminal_def]
  | k + 1, m, a, hm, ha, x => by
    have hm0 : 0 < m 0 := (hm 0).1
    have ha0 : 0 ≤ a 0 := ha 0
    let m' : Fin k → ℝ := fun r ↦ m r.succ
    let a' : Fin k → ℝ := fun r ↦ a r.succ
    have hm' : ∀ r : Fin k, 0 < m' r ∧ m' r ≤ 1 := fun r ↦ hm r.succ
    have ha' : ∀ r : Fin k, 0 ≤ a' r := fun r ↦ ha r.succ
    have hsub (y : ℝ) :
        cascadeExp m' a' (fun u ↦ 2 * Real.cosh u) y =
          Real.exp (parisiCascadeOp m' (fun r ↦ a' r ^ 2) y) := by
      have hpos := cascadeExp_pos m' a' hm' admissibleLeaf_two_cosh y
      rw [← log_cascadeExp_two_cosh_eq_parisiCascadeOp m' a' hm' ha' y, Real.exp_log hpos]
    have hfn :
        (fun z : ℝ ↦
            (cascadeExp m' a' (fun u ↦ 2 * Real.cosh u) (x + a 0 * z)) ^ (m 0)) =
          fun z : ℝ ↦
            Real.exp (m 0 * parisiCascadeOp m' (fun r ↦ a' r ^ 2) (x + z * √(a 0 ^ 2))) := by
      ext z
      rw [hsub, ← Real.exp_mul, Real.sqrt_sq ha0, mul_comm z (a 0), mul_comm _ (m 0)]
    have hcas_pos := cascadeExp_pos m a hm admissibleLeaf_two_cosh x
    have hint_pos :
        0 < ∫ z : ℝ,
            Real.exp (m 0 * parisiCascadeOp m' (fun r ↦ a' r ^ 2) (x + z * √(a 0 ^ 2)))
              ∂gaussianReal 0 1 := by
      by_contra hle
      push Not at hle
      have h0 :
          ∫ z : ℝ,
              Real.exp (m 0 * parisiCascadeOp m' (fun r ↦ a' r ^ 2) (x + z * √(a 0 ^ 2)))
                ∂gaussianReal 0 1 = 0 :=
        le_antisymm hle (integral_nonneg fun _ ↦ (Real.exp_pos _).le)
      rw [cascadeExp_succ, hfn, h0, Real.zero_rpow (div_ne_zero one_ne_zero hm0.ne')] at hcas_pos
      exact lt_irrefl 0 hcas_pos
    rw [cascadeExp_succ, hfn, Real.log_rpow hint_pos, parisiCascadeOp_succ,
      parisiStepOp_def, parisiLogMoment_def, one_div]
    split_ifs
    rfl

private lemma parisiCascadeOp_lipschitz_one :
    ∀ {k : ℕ} (m v : Fin k → ℝ), (∀ r, 0 ≤ m r) →
      ∀ x y : ℝ, |parisiCascadeOp m v x - parisiCascadeOp m v y| ≤ |x - y|
  | 0, _, _, _, x, y => abs_parisiTerminal_sub_le x y
  | _ + 1, m, v, hm, x, y => by
    rw [parisiCascadeOp_succ, parisiCascadeOp_succ]
    exact parisiStepOp_lipschitz_one (hm 0)
      (parisiCascadeOp_lipschitz_one _ _ (fun r ↦ hm r.succ)) x y

private lemma parisiDyadicBackward_eq_parisiCascadeOp
    (β : ℕ → ℝ) (ζ : ParisiMeasure) (n : ℕ) :
    ∀ (j : ℕ), j ≤ 2 ^ n → ∀ (x : ℝ),
      parisiDyadicBackward β ζ n j x =
        parisiCascadeOp
          (fun r : Fin j ↦ parisiCDF ζ (((2 ^ n - j + r.1 : ℕ) : ℝ) / (2 : ℝ) ^ n))
          (fun r : Fin j ↦
            pSpinCovDeriv β (((2 ^ n - j + r.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
              pSpinCovDeriv β (((2 ^ n - j + r.1 : ℕ) : ℝ) / (2 : ℝ) ^ n)) x
  | 0, _, x => by simp [parisiDyadicBackward]
  | j + 1, hj, x => by
    have hlt : j < 2 ^ n := Nat.lt_of_succ_le hj
    have ih := parisiDyadicBackward_eq_parisiCascadeOp β ζ n j hlt.le
    rw [parisiDyadicBackward_succ_lt β ζ n j hlt, parisiCascadeOp_succ]
    have hidx : 2 ^ n - 1 - j = 2 ^ n - (j + 1) := by omega
    have hr0 : (2 ^ n - (j + 1) + (0 : Fin (j + 1)).1 : ℕ) = 2 ^ n - 1 - j := by
      simp [hidx]
    have htail_m :
        (fun r : Fin j ↦
          parisiCDF ζ (((2 ^ n - (j + 1) + r.succ.1 : ℕ) : ℝ) / (2 : ℝ) ^ n)) =
          fun r : Fin j ↦ parisiCDF ζ (((2 ^ n - j + r.1 : ℕ) : ℝ) / (2 : ℝ) ^ n) := by
      funext r
      congr 2
      have hsucc : 2 ^ n - (j + 1) + (r.1 + 1) = 2 ^ n - j + r.1 := by omega
      simp [Fin.val_succ, hsucc]
    have htail_v :
        (fun r : Fin j ↦
          pSpinCovDeriv β (((2 ^ n - (j + 1) + r.succ.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
            pSpinCovDeriv β (((2 ^ n - (j + 1) + r.succ.1 : ℕ) : ℝ) / (2 : ℝ) ^ n)) =
          fun r : Fin j ↦
            pSpinCovDeriv β (((2 ^ n - j + r.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
              pSpinCovDeriv β (((2 ^ n - j + r.1 : ℕ) : ℝ) / (2 : ℝ) ^ n) := by
      funext r
      have hsucc : 2 ^ n - (j + 1) + (r.1 + 1) = 2 ^ n - j + r.1 := by omega
      simp [Fin.val_succ, hsucc]
    have hf : parisiDyadicBackward β ζ n j =
        parisiCascadeOp
          (fun r : Fin j ↦ parisiCDF ζ (((2 ^ n - j + r.1 : ℕ) : ℝ) / (2 : ℝ) ^ n))
          (fun r : Fin j ↦
            pSpinCovDeriv β (((2 ^ n - j + r.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
              pSpinCovDeriv β (((2 ^ n - j + r.1 : ℕ) : ℝ) / (2 : ℝ) ^ n)) := funext ih
    rw [htail_m, htail_v, ← hf, hr0]

lemma parisiDyadicInit_eq_parisiCascadeOp
    (β : ℕ → ℝ) (ζ : ParisiMeasure) (n : ℕ) (x : ℝ) :
    parisiDyadicInit β ζ n x =
      parisiCascadeOp
        (fun r : Fin (2 ^ n) ↦ parisiCDF ζ ((r.1 : ℝ) / (2 : ℝ) ^ n))
        (fun r : Fin (2 ^ n) ↦
          pSpinCovDeriv β (((r.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
            pSpinCovDeriv β ((r.1 : ℝ) / (2 : ℝ) ^ n)) x := by
  have h := parisiDyadicBackward_eq_parisiCascadeOp β ζ n (2 ^ n) le_rfl x
  simpa [parisiDyadicInit_def, Nat.sub_self, zero_add] using h

private lemma abs_parisiCascadeOp_sub_of_weights_le {V : ℝ} :
    ∀ {k : ℕ} (m₁ m₂ v : Fin k → ℝ),
      (∀ r, 0 ≤ m₁ r ∧ m₁ r ≤ 1) → (∀ r, 0 ≤ m₂ r ∧ m₂ r ≤ 1) →
      (∀ r, 0 ≤ v r ∧ v r ≤ V) → ∀ x : ℝ,
      |parisiCascadeOp m₁ v x - parisiCascadeOp m₂ v x| ≤
        (parisiCovBound V / 2) * ∑ r : Fin k, |m₁ r - m₂ r| * v r
  | 0, _, _, _, _, _, _, x => by simp
  | _ + 1, m₁, m₂, v, hm₁, hm₂, hv, x => by
    rw [parisiCascadeOp_succ, parisiCascadeOp_succ, Fin.sum_univ_succ]
    let f₁ := parisiCascadeOp (fun r ↦ m₁ r.succ) (fun r ↦ v r.succ)
    let f₂ := parisiCascadeOp (fun r ↦ m₂ r.succ) (fun r ↦ v r.succ)
    have hf₁_lip : ∀ a b, |f₁ a - f₁ b| ≤ |a - b| :=
      parisiCascadeOp_lipschitz_one _ _ (fun r ↦ (hm₁ r.succ).1)
    have hf₂_lip : ∀ a b, |f₂ a - f₂ b| ≤ |a - b| :=
      parisiCascadeOp_lipschitz_one _ _ (fun r ↦ (hm₂ r.succ).1)
    have h1 : |parisiStepOp (m₁ 0) (v 0) f₁ x - parisiStepOp (m₂ 0) (v 0) f₁ x| ≤
        (parisiCovBound V / 2) * |m₁ 0 - m₂ 0| * v 0 := by
      rcases le_total (m₁ 0) (m₂ 0) with hle | hle
      · rw [abs_sub_comm (parisiStepOp (m₁ 0) (v 0) f₁ x), abs_sub_comm (m₁ 0) (m₂ 0)]
        have hbd := parisiStepOp_alpha_bounds
          (hm₁ 0).1 hle (hm₂ 0).2 (hv 0).1 (hv 0).2 hf₁_lip x
        rw [abs_of_nonneg hbd.1, abs_of_nonneg (sub_nonneg.mpr hle)]
        exact hbd.2
      · have hbd := parisiStepOp_alpha_bounds
          (hm₂ 0).1 hle (hm₁ 0).2 (hv 0).1 (hv 0).2 hf₁_lip x
        rw [abs_of_nonneg hbd.1, abs_of_nonneg (sub_nonneg.mpr hle)]
        exact hbd.2
    have h2 : |parisiStepOp (m₂ 0) (v 0) f₁ x - parisiStepOp (m₂ 0) (v 0) f₂ x| ≤
        (parisiCovBound V / 2) * ∑ r : Fin _, |m₁ r.succ - m₂ r.succ| * v r.succ :=
      abs_parisiStepOp_sub_leGen (hm₂ 0).1 hf₁_lip hf₂_lip
        (abs_parisiCascadeOp_sub_of_weights_le (fun r ↦ m₁ r.succ) (fun r ↦ m₂ r.succ)
          (fun r ↦ v r.succ) (fun r ↦ hm₁ r.succ) (fun r ↦ hm₂ r.succ)
          (fun r ↦ hv r.succ)) x
    calc |parisiStepOp (m₁ 0) (v 0) f₁ x - parisiStepOp (m₂ 0) (v 0) f₂ x|
        ≤ |parisiStepOp (m₁ 0) (v 0) f₁ x - parisiStepOp (m₂ 0) (v 0) f₁ x| +
            |parisiStepOp (m₂ 0) (v 0) f₁ x -
              parisiStepOp (m₂ 0) (v 0) f₂ x| := abs_sub_le _ _ _
      _ ≤ (parisiCovBound V / 2) * |m₁ 0 - m₂ 0| * v 0 +
            (parisiCovBound V / 2) * ∑ r : Fin _, |m₁ r.succ - m₂ r.succ| * v r.succ :=
          add_le_add h1 h2
      _ = (parisiCovBound V / 2) * (|m₁ 0 - m₂ 0| * v 0 +
            ∑ r : Fin _, |m₁ r.succ - m₂ r.succ| * v r.succ) := by ring

lemma monotoneOn_pSpinCovTheta {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β) :
    MonotoneOn (pSpinCovTheta β) (Set.Icc 0 1) := by
  intro q₁ hq₁ q₂ hq₂ hq₁₂
  have h1 : |q₁| ≤ 1 := abs_le.mpr ⟨by linarith [hq₁.1], hq₁.2⟩
  have h2 : |q₂| ≤ 1 := abs_le.mpr ⟨by linarith [hq₂.1], hq₂.2⟩
  have heq (q : ℝ) (hq : |q| ≤ 1) :
      pSpinCovTheta β q = ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * β (k + 2) ^ 2 * q ^ (k + 2) := by
    rw [pSpinCovTheta_def, pSpinCovDeriv_def, ← tsum_mul_left, pSpinCovSeries_def,
      ← ((hβ.summable_covDeriv hq).mul_left q).tsum_sub (hβ.summable_covSeries hq)]
    refine tsum_congr fun k ↦ ?_
    push_cast; ring
  have hs (q : ℝ) (hq : |q| ≤ 1) :
      Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * β (k + 2) ^ 2 * q ^ (k + 2)) := by
    refine ((hβ.summable_covDeriv hq).mul_left q).sub (hβ.summable_covSeries hq) |>.congr
      fun k ↦ ?_
    push_cast; ring
  rw [heq q₁ h1, heq q₂ h2]
  exact (hs q₁ h1).tsum_le_tsum (fun k ↦ mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hq₁.1 hq₁₂ _) (by positivity)) (hs q₂ h2)

/-- Perturbed strictly increasing dyadic Parisi weights in `(0, 1)`. -/
noncomputable def strictDyadicWeights (ζ : ParisiMeasure) (n : ℕ) (η : ℝ) :
    Fin (2 ^ n) → ℝ :=
  fun r ↦ (1 - 2 * η) * parisiCDF ζ ((r.1 : ℝ) / (2 : ℝ) ^ n) + η +
    η * ((r.1 : ℝ) / (2 : ℝ) ^ n)

lemma strictRuelleWeights_strictDyadicWeights (ζ : ParisiMeasure) (n : ℕ) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η ≤ 1 / 4) :
    StrictRuelleWeights (strictDyadicWeights ζ n η) := by
  refine ⟨fun r ↦ ⟨?_, ?_⟩, fun r₁ r₂ hlt ↦ ?_⟩
  · have hcdf := parisiCDF_nonnegGen ζ ((r.1 : ℝ) / (2 : ℝ) ^ n)
    have hq : 0 ≤ (r.1 : ℝ) / (2 : ℝ) ^ n := by positivity
    dsimp only [strictDyadicWeights]
    nlinarith
  · have hcdf := parisiCDF_le_oneGen ζ ((r.1 : ℝ) / (2 : ℝ) ^ n)
    have hr1 : ((r.1 : ℝ) + 1) ≤ (2 : ℝ) ^ n := by exact_mod_cast r.2
    have hq : (r.1 : ℝ) / (2 : ℝ) ^ n < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    dsimp only [strictDyadicWeights]
    nlinarith
  · have hq : (r₁.1 : ℝ) / (2 : ℝ) ^ n < (r₂.1 : ℝ) / (2 : ℝ) ^ n := by
      gcongr; exact_mod_cast hlt
    have hcdf := parisiCDF_monoGen ζ hq.le
    dsimp only [strictDyadicWeights]
    nlinarith

lemma abs_strictDyadicWeights_sub_parisiCDF_le (ζ : ParisiMeasure) (n : ℕ) {η : ℝ}
    (hη0 : 0 ≤ η) (r : Fin (2 ^ n)) :
    |strictDyadicWeights ζ n η r - parisiCDF ζ ((r.1 : ℝ) / (2 : ℝ) ^ n)| ≤ 2 * η := by
  have hcdf0 := parisiCDF_nonnegGen ζ ((r.1 : ℝ) / (2 : ℝ) ^ n)
  have hcdf1 := parisiCDF_le_oneGen ζ ((r.1 : ℝ) / (2 : ℝ) ^ n)
  have hq0 : 0 ≤ (r.1 : ℝ) / (2 : ℝ) ^ n := by positivity
  have hq1 : (r.1 : ℝ) / (2 : ℝ) ^ n ≤ 1 := by
    rw [div_le_one (by positivity)]; exact_mod_cast r.2.le
  dsimp only [strictDyadicWeights]
  rw [abs_le]
  constructor <;> nlinarith

/-- Given any admissible `β`, `ζ`, `h`, and `ε > 0`, there exists a dyadic level `n` and
perturbation `η ∈ (0, 1/4]` such that the strictly increasing dyadic cascade functional
approximates `parisiFunctional β h ζ` within `ε`. -/
theorem exists_strictDyadic_parisiFunctional_lt {β : ℕ → ℝ}
    (hβ : IsAdmissiblePSpinWeights β) (ζ : ParisiMeasure) (h : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (η : ℝ), 0 < η ∧ η ≤ 1 / 4 ∧
      let k := 2 ^ n
      let m := strictDyadicWeights ζ n η
      let q : Fin (k + 1) → ℝ := fun r ↦ (r.1 : ℝ) / (k : ℝ)
      let v : Fin k → ℝ :=
        fun r ↦ pSpinCovDeriv β (q r.succ) - pSpinCovDeriv β (q r.castSucc)
      let θ : Fin k → ℝ :=
        fun r ↦ pSpinCovTheta β (q r.succ) - pSpinCovTheta β (q r.castSucc)
      parisiCascadeOp m v h - (1 / 2 : ℝ) * ∑ r : Fin k, m r * θ r <
        parisiFunctional β h ζ + ε := by
  let C₁ : ℝ := (parisiCovBound (pSpinCovDeriv β 1) / 2) * pSpinCovSecondDeriv β 1
  let C_grid : ℝ := C₁ + pSpinCovSecondDeriv β 1 / 2
  have htend_pow : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
  have htend_grid : Tendsto (fun n : ℕ ↦ C_grid * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa using htend_pow.const_mul C_grid
  obtain ⟨n, hn⟩ := (Metric.tendsto_atTop.mp htend_grid) (ε / 2) (half_pos hε)
  have hgrid_lt : C_grid * (1 / 2 : ℝ) ^ n < ε / 2 := by
    have h0 := hn n le_rfl
    rw [Real.dist_eq, sub_zero] at h0
    exact (le_abs_self _).trans_lt h0
  let C₂ : ℝ := parisiCovBound (pSpinCovDeriv β 1) * pSpinCovDeriv β 1 + pSpinCovTheta β 1
  have hC₂_nn : 0 ≤ C₂ := add_nonneg
    (mul_nonneg (parisiCovBound_nonneg _) (pSpinCovDeriv_one_nonneg β))
    (pSpinCovTheta_nonneg hβ zero_le_one le_rfl)
  let η : ℝ := min (1 / 4 : ℝ) ((ε / 4) / (C₂ + 1))
  have hη0 : 0 < η := lt_min (by norm_num) (div_pos (by positivity) (by linarith))
  have hη1 : η ≤ 1 / 4 := min_le_left _ _
  have hη_bound : C₂ * η < ε / 2 := by
    have hη_le : η ≤ (ε / 4) / (C₂ + 1) := min_le_right _ _
    have h1 : C₂ * η ≤ C₂ * ((ε / 4) / (C₂ + 1)) :=
      mul_le_mul_of_nonneg_left hη_le hC₂_nn
    have h2 : C₂ * ((ε / 4) / (C₂ + 1)) ≤ ε / 4 := by
      have hdiv : C₂ / (C₂ + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      calc C₂ * ((ε / 4) / (C₂ + 1))
          = (C₂ / (C₂ + 1)) * (ε / 4) := by ring
        _ ≤ 1 * (ε / 4) := mul_le_mul_of_nonneg_right hdiv (by positivity)
        _ = ε / 4 := one_mul _
    linarith
  refine ⟨n, η, hη0, hη1, ?_⟩
  dsimp only
  set k : ℕ := 2 ^ n
  let m : Fin k → ℝ := strictDyadicWeights ζ n η
  let q : Fin (k + 1) → ℝ := fun r ↦ (r.1 : ℝ) / (k : ℝ)
  let v : Fin k → ℝ := fun r ↦ pSpinCovDeriv β (q r.succ) - pSpinCovDeriv β (q r.castSucc)
  let θ : Fin k → ℝ := fun r ↦ pSpinCovTheta β (q r.succ) - pSpinCovTheta β (q r.castSucc)
  let m_cdf : Fin k → ℝ := fun r ↦ parisiCDF ζ ((r.1 : ℝ) / (2 : ℝ) ^ n)
  have hq0 (r : Fin (k + 1)) : 0 ≤ q r := by dsimp only [q]; positivity
  have hq1 (r : Fin (k + 1)) : q r ≤ 1 := by
    dsimp only [q]
    rw [div_le_one (by positivity)]
    exact_mod_cast Nat.le_of_lt_succ r.2
  have hq_le (r : Fin k) : q r.castSucc ≤ q r.succ := by
    dsimp only [q]; gcongr; exact_mod_cast Nat.le_succ r.1
  have hmcdf (r : Fin k) : m_cdf r = parisiCDF ζ (q r.castSucc) := by
    simp [m_cdf, q, k]
  have hv_bd (r : Fin k) : 0 ≤ v r ∧ v r ≤ pSpinCovDeriv β 1 := by
    refine ⟨sub_nonneg.mpr
      (monotoneOn_pSpinCovDeriv hβ ⟨hq0 _, hq1 _⟩ ⟨hq0 _, hq1 _⟩ (hq_le r)), ?_⟩
    have hle := monotoneOn_pSpinCovDeriv hβ
      ⟨hq0 _, hq1 _⟩ ⟨zero_le_one, le_rfl⟩ (hq1 r.succ)
    linarith [pSpinCovDeriv_nonneg (β := β) (hq0 r.castSucc)]
  have hθ_bd (r : Fin k) : 0 ≤ θ r :=
    sub_nonneg.mpr (monotoneOn_pSpinCovTheta hβ ⟨hq0 _, hq1 _⟩ ⟨hq0 _, hq1 _⟩ (hq_le r))
  have hm_strict := strictRuelleWeights_strictDyadicWeights ζ n hη0 hη1
  have hm_bd (r : Fin k) : 0 ≤ m r ∧ m r ≤ 1 :=
    ⟨(hm_strict.1 r).1.le, (hm_strict.1 r).2.le⟩
  have hcdf_bd (r : Fin k) : 0 ≤ m_cdf r ∧ m_cdf r ≤ 1 :=
    ⟨parisiCDF_nonnegGen ζ _, parisiCDF_le_oneGen ζ _⟩
  have hdyad_eq : parisiDyadicInit β ζ n h = parisiCascadeOp m_cdf v h := by
    rw [parisiDyadicInit_eq_parisiCascadeOp]
    congr 1
    funext r
    simp [v, q, k]
  have hinit1 : |parisiInit β ζ h - parisiDyadicInit β ζ n h| ≤ C₁ * (1 / 2 : ℝ) ^ n :=
    abs_parisiInit_sub_parisiDyadicInit_leGen hβ ζ n h
  have fin_sum_sub (f : Fin (k + 1) → ℝ) :
      (∑ r : Fin k, (f r.succ - f r.castSucc)) = f (Fin.last k) - f 0 := by
    let g : ℕ → ℝ := fun r ↦ if h : r ≤ k then f ⟨r, Nat.lt_succ_of_le h⟩ else 0
    have hsum : (∑ r : Fin k, (f r.succ - f r.castSucc)) =
        ∑ r ∈ Finset.range k, (g (r + 1) - g r) := by
      rw [← Fin.sum_univ_eq_sum_range (fun r : ℕ ↦ g (r + 1) - g r)]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp [g, r.isLt.le, Nat.succ_le_of_lt r.isLt]
      rfl
    rw [hsum, Finset.sum_range_sub g k]
    simp [g, Fin.last]
  have hsum_v : ∑ r : Fin k, v r = pSpinCovDeriv β 1 := by
    have htel := fin_sum_sub (fun r : Fin (k + 1) ↦ pSpinCovDeriv β (q r))
    have hq_zero : q 0 = 0 := by simp [q]
    have hq_last : q (Fin.last k) = 1 := by simp [q, k]
    have hsum_eq : (∑ r : Fin k, v r) = ∑ r : Fin k,
        (pSpinCovDeriv β (q r.succ) - pSpinCovDeriv β (q r.castSucc)) := rfl
    rw [hsum_eq, htel, hq_last, hq_zero, pSpinCovDeriv_zero_right, sub_zero]
  have hinit2 : |parisiCascadeOp m v h - parisiDyadicInit β ζ n h| ≤
      parisiCovBound (pSpinCovDeriv β 1) * pSpinCovDeriv β 1 * η := by
    rw [hdyad_eq]
    refine (abs_parisiCascadeOp_sub_of_weights_le m m_cdf v hm_bd hcdf_bd hv_bd h).trans ?_
    calc (parisiCovBound (pSpinCovDeriv β 1) / 2) * ∑ r : Fin k, |m r - m_cdf r| * v r
        ≤ (parisiCovBound (pSpinCovDeriv β 1) / 2) * ∑ r : Fin k, (2 * η) * v r := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ ↦ ?_)
            (div_nonneg (parisiCovBound_nonneg _) zero_le_two)
          exact mul_le_mul_of_nonneg_right
            (abs_strictDyadicWeights_sub_parisiCDF_le ζ n hη0.le r) (hv_bd r).1
      _ = parisiCovBound (pSpinCovDeriv β 1) * pSpinCovDeriv β 1 * η := by
          rw [← Finset.mul_sum, hsum_v]; ring
  have hsum_θ : ∑ r : Fin k, θ r = pSpinCovTheta β 1 := by
    have htel := fin_sum_sub (fun r : Fin (k + 1) ↦ pSpinCovTheta β (q r))
    have hq_zero : q 0 = 0 := by simp [q]
    have hq_last : q (Fin.last k) = 1 := by simp [q, k]
    have hsum_eq : (∑ r : Fin k, θ r) = ∑ r : Fin k,
        (pSpinCovTheta β (q r.succ) - pSpinCovTheta β (q r.castSucc)) := rfl
    rw [hsum_eq, htel, hq_last, hq_zero, pSpinCovTheta_zero_right, sub_zero]
  have hθ_sum1 : |∑ r : Fin k, m r * θ r - ∑ r : Fin k, m_cdf r * θ r| ≤
      2 * pSpinCovTheta β 1 * η := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ r : Fin k, |m r * θ r - m_cdf r * θ r|
        = ∑ r : Fin k, |m r - m_cdf r| * θ r := Finset.sum_congr rfl fun r _ ↦ by
          rw [← sub_mul, abs_mul, abs_of_nonneg (hθ_bd r)]
      _ ≤ ∑ r : Fin k, (2 * η) * θ r := Finset.sum_le_sum fun r _ ↦
          mul_le_mul_of_nonneg_right
            (abs_strictDyadicWeights_sub_parisiCDF_le ζ n hη0.le r) (hθ_bd r)
      _ = 2 * pSpinCovTheta β 1 * η := by rw [← Finset.mul_sum, hsum_θ]; ring
  have hint_split :
      (∫ t in Set.Icc (0 : ℝ) 1, t * pSpinCovSecondDeriv β t * parisiCDF ζ t) =
        ∑ r : Fin k, ∫ t in (q r.castSucc)..(q r.succ),
          t * pSpinCovSecondDeriv β t * parisiCDF ζ t := by
    have hcont_t : ContinuousOn (fun t : ℝ ↦ t * pSpinCovSecondDeriv β t) (Set.Icc 0 1) :=
      continuousOn_id.mul ((continuousOn_pSpinCovSecondDeriv hβ).mono
        (Set.Icc_subset_Icc (by norm_num) le_rfl))
    have hbound_int : IntegrableOn (fun t : ℝ ↦ t * pSpinCovSecondDeriv β t * parisiCDF ζ t)
        (Set.Icc (0 : ℝ) 1) := by
      have hdom : IntegrableOn (fun t : ℝ ↦ t * pSpinCovSecondDeriv β t)
          (Set.Icc (0 : ℝ) 1) := hcont_t.integrableOn_Icc
      have hmeas : AEStronglyMeasurable
          (fun t : ℝ ↦ t * pSpinCovSecondDeriv β t * parisiCDF ζ t)
          (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
        (hcont_t.aestronglyMeasurable measurableSet_Icc).mul
          ((parisiCDF_monoGen ζ).measurable.aestronglyMeasurable)
      refine hdom.mono' hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      have hnn : 0 ≤ t * pSpinCovSecondDeriv β t :=
        mul_nonneg ht.1 (pSpinCovSecondDeriv_nonneg ht.1)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn,
        abs_of_nonneg (parisiCDF_nonnegGen ζ t)]
      exact mul_le_of_le_one_right hnn (parisiCDF_le_oneGen ζ t)
    let qNat : ℕ → ℝ := fun r ↦ (r : ℝ) / (k : ℝ)
    have hIntNat : ∀ r : ℕ, r < k →
        IntervalIntegrable (fun t : ℝ ↦ t * pSpinCovSecondDeriv β t * parisiCDF ζ t)
          volume (qNat r) (qNat (r + 1)) := by
      intro r hr
      have hle : qNat r ≤ qNat (r + 1) := by
        dsimp only [qNat]; gcongr; exact Nat.le_succ r
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle]
      refine hbound_int.mono_set (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc ?_ ?_))
      · dsimp only [qNat]; positivity
      · dsimp only [qNat]; rw [div_le_one (by positivity)]; exact_mod_cast hr
    have hsum_int := intervalIntegral.sum_integral_adjacent_intervals hIntNat
    have h0' : qNat 0 = 0 := by simp [qNat]
    have hk' : qNat k = 1 := by simp [qNat, k]
    rw [h0', hk', intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
      at hsum_int
    rw [← hsum_int, ← Fin.sum_univ_eq_sum_range (n := k) (fun r : ℕ ↦
      ∫ t in (qNat r)..(qNat (r + 1)), t * pSpinCovSecondDeriv β t * parisiCDF ζ t)]
    refine Finset.sum_congr rfl fun r _ ↦ rfl
  have hI_piece (r : Fin k) :
      m_cdf r * θ r ≤
        ∫ t in (q r.castSucc)..(q r.succ), t * pSpinCovSecondDeriv β t * parisiCDF ζ t ∧
      (∫ t in (q r.castSucc)..(q r.succ), t * pSpinCovSecondDeriv β t * parisiCDF ζ t) -
        m_cdf r * θ r ≤
        (parisiCDF ζ (q r.succ) - m_cdf r) * (pSpinCovSecondDeriv β 1 * (1 / 2 : ℝ) ^ n) := by
    have hderiv_t : ∀ t ∈ Set.uIcc (q r.castSucc) (q r.succ),
        HasDerivAt (pSpinCovTheta β) (t * pSpinCovSecondDeriv β t) t := by
      rw [Set.uIcc_of_le (hq_le r)]
      intro t ht
      have htabs : |t| ≤ 1 := abs_le.mpr ⟨by linarith [hq0 r.castSucc, ht.1],
        ht.2.trans (hq1 r.succ)⟩
      have hd := ((hasDerivAt_id t).mul (hasDerivAt_pSpinCovDeriv hβ htabs)).sub
        (hasDerivAt_pSpinCovSeries hβ htabs)
      convert hd using 1
      · ext s; rfl
      · simp only [id_eq]; ring
    have hcont_w : ContinuousOn (fun t : ℝ ↦ t * pSpinCovSecondDeriv β t)
        (Set.uIcc (q r.castSucc) (q r.succ)) := by
      rw [Set.uIcc_of_le (hq_le r)]
      exact continuousOn_id.mul ((continuousOn_pSpinCovSecondDeriv hβ).mono
        (Set.Icc_subset_Icc (by linarith [hq0 r.castSucc]) (hq1 r.succ)))
    have hI_theta : (∫ t in (q r.castSucc)..(q r.succ), t * pSpinCovSecondDeriv β t) = θ r :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_t hcont_w.intervalIntegrable
    have hInt_f : IntervalIntegrable
        (fun t : ℝ ↦ t * pSpinCovSecondDeriv β t * parisiCDF ζ t)
        volume (q r.castSucc) (q r.succ) := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (hq_le r)]
      have hdom : IntegrableOn (fun t : ℝ ↦ t * pSpinCovSecondDeriv β t)
          (Set.Ioc (q r.castSucc) (q r.succ)) :=
        hcont_w.intervalIntegrable.1
      have hcont_icc : ContinuousOn (fun t : ℝ ↦ t * pSpinCovSecondDeriv β t)
          (Set.Icc (q r.castSucc) (q r.succ)) := by
        rwa [Set.uIcc_of_le (hq_le r)] at hcont_w
      have hmeas_f : AEStronglyMeasurable
          (fun t : ℝ ↦ t * pSpinCovSecondDeriv β t * parisiCDF ζ t)
          (volume.restrict (Set.Ioc (q r.castSucc) (q r.succ))) :=
        ((hcont_icc.aestronglyMeasurable measurableSet_Icc).mono_set
          Set.Ioc_subset_Icc_self).mul (parisiCDF_monoGen ζ).measurable.aestronglyMeasurable
      refine hdom.mono' hmeas_f ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have ht0 : 0 ≤ t := (hq0 r.castSucc).trans ht.1.le
      have hnn : 0 ≤ t * pSpinCovSecondDeriv β t :=
        mul_nonneg ht0 (pSpinCovSecondDeriv_nonneg ht0)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn, abs_of_nonneg (parisiCDF_nonnegGen ζ t)]
      exact mul_le_of_le_one_right hnn (parisiCDF_le_oneGen ζ t)
    have hlo : m_cdf r * θ r ≤
        ∫ t in (q r.castSucc)..(q r.succ), t * pSpinCovSecondDeriv β t * parisiCDF ζ t := by
      have h1 : (∫ t in (q r.castSucc)..(q r.succ), t * pSpinCovSecondDeriv β t * m_cdf r) ≤
          ∫ t in (q r.castSucc)..(q r.succ), t * pSpinCovSecondDeriv β t * parisiCDF ζ t := by
        refine intervalIntegral.integral_mono_on (hq_le r)
          (hcont_w.intervalIntegrable.mul_const _) hInt_f fun t ht ↦ ?_
        have ht0 : 0 ≤ t := (hq0 r.castSucc).trans ht.1
        have hnn : 0 ≤ t * pSpinCovSecondDeriv β t :=
          mul_nonneg ht0 (pSpinCovSecondDeriv_nonneg ht0)
        refine mul_le_mul_of_nonneg_left ?_ hnn
        rw [hmcdf]
        exact parisiCDF_monoGen ζ ht.1
      simpa [intervalIntegral.integral_mul_const, hI_theta, mul_comm] using h1
    have hhi :
        (∫ t in (q r.castSucc)..(q r.succ), t * pSpinCovSecondDeriv β t * parisiCDF ζ t) ≤
        parisiCDF ζ (q r.succ) * θ r := by
      have h1 :
          (∫ t in (q r.castSucc)..(q r.succ), t * pSpinCovSecondDeriv β t * parisiCDF ζ t) ≤
          ∫ t in (q r.castSucc)..(q r.succ),
            t * pSpinCovSecondDeriv β t * parisiCDF ζ (q r.succ) := by
        refine intervalIntegral.integral_mono_on (hq_le r) hInt_f
          (hcont_w.intervalIntegrable.mul_const _) fun t ht ↦ ?_
        have ht0 : 0 ≤ t := (hq0 r.castSucc).trans ht.1
        have hnn : 0 ≤ t * pSpinCovSecondDeriv β t :=
          mul_nonneg ht0 (pSpinCovSecondDeriv_nonneg ht0)
        exact mul_le_mul_of_nonneg_left (parisiCDF_monoGen ζ ht.2) hnn
      simpa [intervalIntegral.integral_mul_const, hI_theta, mul_comm] using h1
    have hθ_step : θ r ≤ pSpinCovSecondDeriv β 1 * (1 / 2 : ℝ) ^ n := by
      have h1 : (∫ t in (q r.castSucc)..(q r.succ), t * pSpinCovSecondDeriv β t) ≤
          ∫ _t in (q r.castSucc)..(q r.succ), pSpinCovSecondDeriv β 1 := by
        refine intervalIntegral.integral_mono_on (hq_le r) hcont_w.intervalIntegrable
          intervalIntegrable_const fun t ht ↦ ?_
        have ht0 : 0 ≤ t := (hq0 r.castSucc).trans ht.1
        have ht1 : t ≤ 1 := ht.2.trans (hq1 r.succ)
        have h2d : pSpinCovSecondDeriv β t ≤ pSpinCovSecondDeriv β 1 := by
          have htabs : |t| ≤ 1 := abs_le.mpr ⟨by linarith, ht1⟩
          rw [pSpinCovSecondDeriv_def, pSpinCovSecondDeriv_def]
          exact (hβ.summable_covSecondDeriv htabs).tsum_le_tsum (fun j ↦
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht0 ht1 j) (by positivity))
            (hβ.summable_covSecondDeriv (by norm_num))
        nlinarith [pSpinCovSecondDeriv_nonneg (β := β) ht0]
      rw [hI_theta, intervalIntegral.integral_const, smul_eq_mul] at h1
      have hdiff : q r.succ - q r.castSucc = (1 / 2 : ℝ) ^ n := by
        dsimp only [q, k]
        simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one, Nat.cast_pow,
          Nat.cast_ofNat]
        rw [one_div, inv_pow]
        ring
      rwa [hdiff, mul_comm] at h1
    have hcdf_diff_nn : 0 ≤ parisiCDF ζ (q r.succ) - m_cdf r := by
      rw [hmcdf]
      exact sub_nonneg.mpr (parisiCDF_monoGen ζ (hq_le r))
    refine ⟨hlo, ?_⟩
    calc (∫ t in (q r.castSucc)..(q r.succ), t * pSpinCovSecondDeriv β t * parisiCDF ζ t) -
            m_cdf r * θ r
        ≤ (parisiCDF ζ (q r.succ) - m_cdf r) * θ r := by linarith
      _ ≤ (parisiCDF ζ (q r.succ) - m_cdf r) * (pSpinCovSecondDeriv β 1 * (1 / 2 : ℝ) ^ n) :=
          mul_le_mul_of_nonneg_left hθ_step hcdf_diff_nn
  have hθ_sum2 :
      |(∫ t in Set.Icc (0 : ℝ) 1, t * pSpinCovSecondDeriv β t * parisiCDF ζ t) -
          ∑ r : Fin k, m_cdf r * θ r| ≤ pSpinCovSecondDeriv β 1 * (1 / 2 : ℝ) ^ n := by
    rw [hint_split, ← Finset.sum_sub_distrib]
    have hnn : 0 ≤ ∑ r : Fin k,
        ((∫ t in (q r.castSucc)..(q r.succ), t * pSpinCovSecondDeriv β t * parisiCDF ζ t) -
          m_cdf r * θ r) :=
      Finset.sum_nonneg fun r _ ↦ sub_nonneg.mpr (hI_piece r).1
    rw [abs_of_nonneg hnn]
    calc ∑ r : Fin k,
          ((∫ t in (q r.castSucc)..(q r.succ), t * pSpinCovSecondDeriv β t * parisiCDF ζ t) -
            m_cdf r * θ r)
        ≤ ∑ r : Fin k, (parisiCDF ζ (q r.succ) - m_cdf r) *
            (pSpinCovSecondDeriv β 1 * (1 / 2 : ℝ) ^ n) :=
          Finset.sum_le_sum fun r _ ↦ (hI_piece r).2
      _ = (∑ r : Fin k, (parisiCDF ζ (q r.succ) - parisiCDF ζ (q r.castSucc))) *
            (pSpinCovSecondDeriv β 1 * (1 / 2 : ℝ) ^ n) := by
          rw [← Finset.sum_mul]
          simp_rw [hmcdf]
      _ = (parisiCDF ζ 1 - parisiCDF ζ 0) * (pSpinCovSecondDeriv β 1 * (1 / 2 : ℝ) ^ n) := by
          have htel := fin_sum_sub (fun r : Fin (k + 1) ↦ parisiCDF ζ (q r))
          have hq0' : q 0 = 0 := by simp [q]
          have hqk' : q (Fin.last k) = 1 := by simp [q, k]
          rw [htel, hq0', hqk']
      _ ≤ 1 * (pSpinCovSecondDeriv β 1 * (1 / 2 : ℝ) ^ n) := by
          refine mul_le_mul_of_nonneg_right ?_
            (mul_nonneg (pSpinCovSecondDeriv_nonneg zero_le_one) (by positivity))
          linarith [parisiCDF_le_oneGen ζ 1, parisiCDF_nonnegGen ζ 0]
      _ = pSpinCovSecondDeriv β 1 * (1 / 2 : ℝ) ^ n := one_mul _
  rw [parisiFunctional_def]
  have htri_init : |parisiCascadeOp m v h - parisiInit β ζ h| ≤
      parisiCovBound (pSpinCovDeriv β 1) * pSpinCovDeriv β 1 * η + C₁ * (1 / 2 : ℝ) ^ n := by
    calc |parisiCascadeOp m v h - parisiInit β ζ h|
        ≤ |parisiCascadeOp m v h - parisiDyadicInit β ζ n h| +
            |parisiDyadicInit β ζ n h - parisiInit β ζ h| := abs_sub_le _ _ _
      _ = |parisiCascadeOp m v h - parisiDyadicInit β ζ n h| +
            |parisiInit β ζ h - parisiDyadicInit β ζ n h| := by
          rw [abs_sub_comm (parisiDyadicInit β ζ n h)]
      _ ≤ _ := add_le_add hinit2 hinit1
  have htri_theta :
      |(1 / 2 : ℝ) * ∑ r : Fin k, m r * θ r -
          (1 / 2 : ℝ) *
            ∫ t in Set.Icc (0 : ℝ) 1, t * pSpinCovSecondDeriv β t * parisiCDF ζ t| ≤
        pSpinCovTheta β 1 * η + (pSpinCovSecondDeriv β 1 / 2) * (1 / 2 : ℝ) ^ n := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (by norm_num)]
    have hdiff := abs_sub_le (∑ r : Fin k, m r * θ r) (∑ r : Fin k, m_cdf r * θ r)
      (∫ t in Set.Icc (0 : ℝ) 1, t * pSpinCovSecondDeriv β t * parisiCDF ζ t)
    rw [abs_sub_comm (∑ r : Fin k, m_cdf r * θ r)] at hdiff
    linarith [hθ_sum1, hθ_sum2]
  have htot :
      (parisiCascadeOp m v h - (1 / 2 : ℝ) * ∑ r : Fin k, m r * θ r) -
        (parisiInit β ζ h -
          (1 / 2 : ℝ) *
            ∫ t in Set.Icc (0 : ℝ) 1, t * pSpinCovSecondDeriv β t * parisiCDF ζ t) ≤
        C₂ * η + C_grid * (1 / 2 : ℝ) ^ n := by
    have h1 := (abs_le.mp htri_init).2
    have h2 := (abs_le.mp htri_theta).1
    have hC_sum : parisiCovBound (pSpinCovDeriv β 1) * pSpinCovDeriv β 1 * η +
        C₁ * (1 / 2 : ℝ) ^ n +
        (pSpinCovTheta β 1 * η + (pSpinCovSecondDeriv β 1 / 2) * (1 / 2 : ℝ) ^ n) =
        C₂ * η + C_grid * (1 / 2 : ℝ) ^ n := by
      dsimp only [C₂, C_grid]; ring
    linarith
  linarith

end ParisiCascadeOp

end ProbabilityTheory
