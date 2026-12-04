module

public import PaperLib.AlgebraicGeometry.PlaneCurveBranch.PuiseuxIntersection

/-!
# Minimal-Step Puiseux Contact Formula and Pullback Comparison

Puiseux cluster approximation of plane curve branches in `TauCeti.analyticGerms ℂ (0 : Fin 2 → ℂ)`,
minimal separating step index `ℓ`, the planar contact formula
`[δ, δ'] = min (e_ℓ * [δ', ζ_ℓ]) (e'_ℓ * [δ, ζ_ℓ])`, and its pullback along local `ℂ`-algebra
homomorphisms.

## Main declarations

* `AlgebraicGeometry.IsPuiseuxApprox`, `AlgebraicGeometry.isPuiseuxApprox_def`: Puiseux cluster
  approximation predicate for a non-vertical plane curve branch.
* `AlgebraicGeometry.IsPuiseuxSepStep`, `AlgebraicGeometry.puiseuxStepIndex`,
  `AlgebraicGeometry.puiseuxStepIndex_spec`, `AlgebraicGeometry.puiseuxStepIndex_min`: minimal
  separating step along a sequence of approximating curvette branches.
* `AlgebraicGeometry.planeCurveInterMult_eq_min_minimalStep`,
  `AlgebraicGeometry.pullbackBranchInterMult_eq_min_minimalStep`: minimal-step Puiseux contact
  formulas on `(ℂ², 0)` and on local complex surface domains.
-/

@[expose] public section

open Filter Function IsLocalRing TauCeti TauCeti.analyticGerms
open scoped TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry

private noncomputable abbrev PlaneGerm := analyticGerms ℂ (0 : Fin 2 → ℂ)

section MinimalStepContact

private lemma addVal_puiseux_add_eq_left {x y : TauCeti.puiseuxField ℂ}
    (hlt : TauCeti.puiseuxField.addVal ℂ x < TauCeti.puiseuxField.addVal ℂ y) :
    TauCeti.puiseuxField.addVal ℂ (x + y) = TauCeti.puiseuxField.addVal ℂ x := by
  let v := TauCeti.puiseuxField.addVal ℂ
  refine le_antisymm ?_
    (le_trans (le_min le_rfl hlt.le)
      (v.map_add_le (min_le_left (v x) (v y)) (min_le_right (v x) (v y))))
  by_contra hnot
  push Not at hnot
  have h1 : v x < min (v (x + y)) (v (-y)) := by
    rw [v.map_neg]
    exact lt_min hnot hlt
  have h2 := lt_of_lt_of_le h1
    (v.map_add_le (min_le_left (v (x + y)) (v (-y))) (min_le_right (v (x + y)) (v (-y))))
  rw [add_neg_cancel_right] at h2
  exact lt_irrefl _ h2

private lemma addVal_puiseux_sub_eq_left {x y : TauCeti.puiseuxField ℂ}
    (hlt : TauCeti.puiseuxField.addVal ℂ x < TauCeti.puiseuxField.addVal ℂ y) :
    TauCeti.puiseuxField.addVal ℂ (x - y) = TauCeti.puiseuxField.addVal ℂ x := by
  rw [sub_eq_add_neg]
  exact addVal_puiseux_add_eq_left (by rwa [(TauCeti.puiseuxField.addVal ℂ).map_neg])

private lemma addVal_puiseux_sub_eq_right {x y : TauCeti.puiseuxField ℂ}
    (hlt : TauCeti.puiseuxField.addVal ℂ y < TauCeti.puiseuxField.addVal ℂ x) :
    TauCeti.puiseuxField.addVal ℂ (x - y) = TauCeti.puiseuxField.addVal ℂ y := by
  rw [← neg_sub, (TauCeti.puiseuxField.addVal ℂ).map_neg]
  exact addVal_puiseux_sub_eq_left hlt

private lemma addVal_puiseux_sub_eq_min {x y z : TauCeti.puiseuxField ℂ}
    (hne : TauCeti.puiseuxField.addVal ℂ (x - z) ≠ TauCeti.puiseuxField.addVal ℂ (y - z)) :
    TauCeti.puiseuxField.addVal ℂ (x - y) =
      min (TauCeti.puiseuxField.addVal ℂ (y - z)) (TauCeti.puiseuxField.addVal ℂ (x - z)) := by
  have hdiff : x - y = (x - z) - (y - z) := by ring
  rw [hdiff]
  rcases lt_trichotomy (TauCeti.puiseuxField.addVal ℂ (x - z))
      (TauCeti.puiseuxField.addVal ℂ (y - z)) with hlt | heq | hgt
  · rw [addVal_puiseux_sub_eq_left hlt, min_eq_right hlt.le]
  · exact (hne heq).elim
  · rw [addVal_puiseux_sub_eq_right hgt, min_eq_left hgt.le]

/-- A non-vertical plane curve branch `ζ` is a **Puiseux approximation** of `δ` with cluster
multiplicity `e > 0` if `I₀(x, δ) = e · I₀(x, ζ)`, all intra-cluster root differences
`y^{(r)} - z^{(s)}` (`r ≡ s mod I₀(x, ζ)`) share a common Puiseux valuation, and that
intra-cluster valuation strictly exceeds every pairwise root valuation `v_x(z^{(s₁)} - z^{(s₂)})`
(`s₁ ≠ s₂`) of `ζ`. -/
def IsPuiseuxApprox
    (δ ζ : AnalyticBranch (analyticGerms ℂ (0 : Fin 2 → ℂ))) (e : ℕ) : Prop :=
  ∃ (hn : 0 < δ.natInterMult (planeCoordGerm 0))
    (hm : 0 < ζ.natInterMult (planeCoordGerm 0)),
    0 < e ∧
    δ.natInterMult (planeCoordGerm 0) = e * ζ.natInterMult (planeCoordGerm 0) ∧
    (∀ (r₁ r₂ : Fin (δ.natInterMult (planeCoordGerm 0)))
       (s₁ s₂ : Fin (ζ.natInterMult (planeCoordGerm 0))),
       r₁.1 % ζ.natInterMult (planeCoordGerm 0) = s₁.1 →
       r₂.1 % ζ.natInterMult (planeCoordGerm 0) = s₂.1 →
       TauCeti.puiseuxField.addVal ℂ
         (puiseuxRootsOfBranch δ hn r₁ - puiseuxRootsOfBranch ζ hm s₁) =
       TauCeti.puiseuxField.addVal ℂ
         (puiseuxRootsOfBranch δ hn r₂ - puiseuxRootsOfBranch ζ hm s₂)) ∧
    (∀ (r : Fin (δ.natInterMult (planeCoordGerm 0)))
       (s₁ s₂ : Fin (ζ.natInterMult (planeCoordGerm 0))),
       r.1 % ζ.natInterMult (planeCoordGerm 0) = s₁.1 →
       s₁ ≠ s₂ →
       TauCeti.puiseuxField.addVal ℂ
         (puiseuxRootsOfBranch ζ hm s₁ - puiseuxRootsOfBranch ζ hm s₂) <
       TauCeti.puiseuxField.addVal ℂ
         (puiseuxRootsOfBranch δ hn r - puiseuxRootsOfBranch ζ hm s₁))

/-- Definitional unfolding of `IsPuiseuxApprox`. -/
theorem isPuiseuxApprox_def
    (δ ζ : AnalyticBranch (analyticGerms ℂ (0 : Fin 2 → ℂ))) (e : ℕ) :
    IsPuiseuxApprox δ ζ e ↔
      ∃ (hn : 0 < δ.natInterMult (planeCoordGerm 0))
        (hm : 0 < ζ.natInterMult (planeCoordGerm 0)),
        0 < e ∧
        δ.natInterMult (planeCoordGerm 0) = e * ζ.natInterMult (planeCoordGerm 0) ∧
        (∀ (r₁ r₂ : Fin (δ.natInterMult (planeCoordGerm 0)))
           (s₁ s₂ : Fin (ζ.natInterMult (planeCoordGerm 0))),
           r₁.1 % ζ.natInterMult (planeCoordGerm 0) = s₁.1 →
           r₂.1 % ζ.natInterMult (planeCoordGerm 0) = s₂.1 →
           TauCeti.puiseuxField.addVal ℂ
             (puiseuxRootsOfBranch δ hn r₁ - puiseuxRootsOfBranch ζ hm s₁) =
           TauCeti.puiseuxField.addVal ℂ
             (puiseuxRootsOfBranch δ hn r₂ - puiseuxRootsOfBranch ζ hm s₂)) ∧
        (∀ (r : Fin (δ.natInterMult (planeCoordGerm 0)))
           (s₁ s₂ : Fin (ζ.natInterMult (planeCoordGerm 0))),
           r.1 % ζ.natInterMult (planeCoordGerm 0) = s₁.1 →
           s₁ ≠ s₂ →
           TauCeti.puiseuxField.addVal ℂ
             (puiseuxRootsOfBranch ζ hm s₁ - puiseuxRootsOfBranch ζ hm s₂) <
           TauCeti.puiseuxField.addVal ℂ
             (puiseuxRootsOfBranch δ hn r - puiseuxRootsOfBranch ζ hm s₁)) :=
  Iff.rfl

/-- Separation predicate at step `k` of a Puiseux approximation tower `ζ : ℕ → AnalyticBranch`:
`[δ, ζ k] / I₀(x, δ) ≠ [δ', ζ k] / I₀(x, δ')` in `WithTop ℚ`. -/
def IsPuiseuxSepStep
    (δ δ' : AnalyticBranch (analyticGerms ℂ (0 : Fin 2 → ℂ)))
    (ζ : ℕ → AnalyticBranch (analyticGerms ℂ (0 : Fin 2 → ℂ))) (k : ℕ) : Prop :=
  (planeCurveInterMult δ (ζ k)).map
      (fun m : ℕ ↦ (m : ℚ) / δ.natInterMult (planeCoordGerm 0)) ≠
    (planeCurveInterMult δ' (ζ k)).map
      (fun m : ℕ ↦ (m : ℚ) / δ'.natInterMult (planeCoordGerm 0))

/-- Definitional unfolding of `IsPuiseuxSepStep`. -/
theorem isPuiseuxSepStep_def
    (δ δ' : AnalyticBranch (analyticGerms ℂ (0 : Fin 2 → ℂ)))
    (ζ : ℕ → AnalyticBranch (analyticGerms ℂ (0 : Fin 2 → ℂ))) (k : ℕ) :
    IsPuiseuxSepStep δ δ' ζ k ↔
      (planeCurveInterMult δ (ζ k)).map
          (fun m : ℕ ↦ (m : ℚ) / δ.natInterMult (planeCoordGerm 0)) ≠
        (planeCurveInterMult δ' (ζ k)).map
          (fun m : ℕ ↦ (m : ℚ) / δ'.natInterMult (planeCoordGerm 0)) :=
  Iff.rfl

/-- Minimal step index `ℓ` in a Puiseux approximation tower `ζ` separating `δ` and `δ'`. -/
noncomputable def puiseuxStepIndex
    (δ δ' : AnalyticBranch (analyticGerms ℂ (0 : Fin 2 → ℂ)))
    (ζ : ℕ → AnalyticBranch (analyticGerms ℂ (0 : Fin 2 → ℂ)))
    (hsep : ∃ k, IsPuiseuxSepStep δ δ' ζ k) : ℕ := by
  classical
  exact Nat.find hsep

/-- At `ℓ = puiseuxStepIndex δ δ' ζ hsep`, `IsPuiseuxSepStep δ δ' ζ ℓ` holds. -/
@[simp]
theorem puiseuxStepIndex_spec
    (δ δ' : AnalyticBranch (analyticGerms ℂ (0 : Fin 2 → ℂ)))
    (ζ : ℕ → AnalyticBranch (analyticGerms ℂ (0 : Fin 2 → ℂ)))
    (hsep : ∃ k, IsPuiseuxSepStep δ δ' ζ k) :
    IsPuiseuxSepStep δ δ' ζ (puiseuxStepIndex δ δ' ζ hsep) := by
  classical
  exact Nat.find_spec hsep

/-- Minimality of `puiseuxStepIndex δ δ' ζ hsep`. -/
theorem puiseuxStepIndex_min
    (δ δ' : AnalyticBranch (analyticGerms ℂ (0 : Fin 2 → ℂ)))
    (ζ : ℕ → AnalyticBranch (analyticGerms ℂ (0 : Fin 2 → ℂ)))
    (hsep : ∃ k, IsPuiseuxSepStep δ δ' ζ k)
    {k : ℕ} (hk : k < puiseuxStepIndex δ δ' ζ hsep) :
    ¬ IsPuiseuxSepStep δ δ' ζ k := by
  classical
  exact Nat.find_min hsep hk

private lemma fiber_mod_card {m e : ℕ} (hm : 0 < m) (s : Fin m) :
    (Finset.univ.filter fun r : Fin (e * m) ↦ r.1 % m = s.1).card = e := by
  let f : Fin e ↪ Fin (e * m) :=
    ⟨fun q ↦ ⟨q.1 * m + s.1, by
      calc q.1 * m + s.1 < q.1 * m + m := Nat.add_lt_add_left s.2 _
        _ = (q.1 + 1) * m := by ring
        _ ≤ e * m := Nat.mul_le_mul_right m q.2⟩,
     fun q₁ q₂ h ↦ by
       have h1 : q₁.1 * m + s.1 = q₂.1 * m + s.1 := congrArg Fin.val h
       exact Fin.ext (Nat.mul_right_cancel hm (Nat.add_right_cancel h1))⟩
  have hf_apply : ∀ q : Fin e, (f q).1 = q.1 * m + s.1 := fun _ ↦ rfl
  have heq : Finset.univ.filter (fun r : Fin (e * m) ↦ r.1 % m = s.1) = Finset.univ.map f := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · intro hmod
      refine ⟨⟨r.1 / m, (Nat.div_lt_iff_lt_mul hm).mpr r.2⟩, Fin.ext ?_⟩
      rw [hf_apply]
      dsimp only
      have hdiv := Nat.div_add_mod r.1 m
      rw [Nat.mul_comm] at hdiv
      omega
    · rintro ⟨q, rfl⟩
      rw [hf_apply, Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt s.2]
  rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private lemma fiber_mod_card_of_eq {n m e : ℕ} (hm : 0 < m) (hn : n = e * m) (s : Fin m) :
    (Finset.univ.filter fun r : Fin n ↦ r.1 % m = s.1).card = e := by
  subst hn
  exact fiber_mod_card hm s

private lemma sum_over_mod_fibers {n m : ℕ} (hm : 0 < m) (g : Fin n → WithTop ℚ) :
    ∑ r : Fin n, g r =
      ∑ s : Fin m, ∑ r ∈ Finset.univ.filter (fun r : Fin n ↦ r.1 % m = s.1), g r := by
  have hpart :
      (Finset.univ : Finset (Fin n)) =
        Finset.univ.biUnion (fun s : Fin m ↦ Finset.univ.filter fun r : Fin n ↦ r.1 % m = s.1) := by
    ext r
    simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff]
    exact ⟨⟨r.1 % m, Nat.mod_lt _ hm⟩, rfl⟩
  conv_lhs => rw [hpart]
  refine Finset.sum_biUnion fun s₁ _ s₂ _ hne ↦ Finset.disjoint_left.mpr fun r hr₁ hr₂ ↦ ?_
  rw [Finset.mem_filter] at hr₁ hr₂
  exact hne (Fin.ext (hr₁.2.symm.trans hr₂.2))

private lemma nsmul_withTop_rat (e : ℕ) (x : WithTop ℚ) :
    e • x = (e : WithTop ℚ) * x := by
  cases e with
  | zero => simp
  | succ e =>
    have he' : ((e + 1 : ℕ) : WithTop ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero e)
    cases x with
    | top =>
      rw [succ_nsmul, WithTop.add_top, WithTop.mul_top he']
    | coe q =>
      rw [← WithTop.coe_nsmul, nsmul_eq_mul, WithTop.coe_mul, WithTop.coe_natCast]

private lemma natCast_withTop_mul_add (e : ℕ) (x y : WithTop ℚ) :
    (e : WithTop ℚ) * (x + y) = (e : WithTop ℚ) * x + (e : WithTop ℚ) * y := by
  by_cases he : e = 0
  · subst he; simp
  · have he' : (e : WithTop ℚ) ≠ 0 := Nat.cast_ne_zero.mpr he
    cases x with
    | top =>
      rw [WithTop.top_add, WithTop.mul_top he', WithTop.top_add]
    | coe a =>
      cases y with
      | top =>
        rw [WithTop.add_top, WithTop.mul_top he', WithTop.add_top]
      | coe b =>
        rw [← WithTop.coe_natCast e]
        simp only [← WithTop.coe_add, ← WithTop.coe_mul, WithTop.coe_eq_coe]
        exact mul_add (e : ℚ) a b

private lemma natCast_withTop_mul_sum {ι : Type*} (e : ℕ) (S : Finset ι) (f : ι → WithTop ℚ) :
    (e : WithTop ℚ) * ∑ i ∈ S, f i = ∑ i ∈ S, (e : WithTop ℚ) * f i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, natCast_withTop_mul_add, ih]

private lemma natCast_withTop_mul_mul (e e' : ℕ) (x : WithTop ℚ) :
    (e : WithTop ℚ) * ((e' : WithTop ℚ) * x) = ((e * e' : ℕ) : WithTop ℚ) * x := by
  by_cases he : e = 0
  · subst he; simp
  by_cases he' : e' = 0
  · subst he'; simp
  have h1 : (e : WithTop ℚ) ≠ 0 := Nat.cast_ne_zero.mpr he
  have h2 : (e' : WithTop ℚ) ≠ 0 := Nat.cast_ne_zero.mpr he'
  have h12 : ((e * e' : ℕ) : WithTop ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (mul_ne_zero he he')
  cases x with
  | top =>
    rw [WithTop.mul_top h2, WithTop.mul_top h1, WithTop.mul_top h12]
  | coe q =>
    rw [← WithTop.coe_natCast e, ← WithTop.coe_natCast e', ← WithTop.coe_natCast (e * e')]
    simp only [Nat.cast_mul, ← WithTop.coe_mul, WithTop.coe_eq_coe]
    ring

private lemma natCast_withTop_mul_min {c : ℕ} (hc : 0 < c) (x y : WithTop ℚ) :
    (c : WithTop ℚ) * min x y = min ((c : WithTop ℚ) * x) ((c : WithTop ℚ) * y) := by
  have hc' : (c : WithTop ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  have hcq : (0 : ℚ) ≤ (c : ℚ) := Nat.cast_nonneg c
  cases x with
  | top =>
    rw [min_eq_right le_top, WithTop.mul_top hc', min_eq_right le_top]
  | coe a =>
    cases y with
    | top =>
      rw [min_eq_left le_top, WithTop.mul_top hc', min_eq_left le_top]
    | coe b =>
      rw [← WithTop.coe_min, ← WithTop.coe_natCast c]
      simp only [← WithTop.coe_mul, ← WithTop.coe_min, WithTop.coe_eq_coe]
      exact mul_min_of_nonneg a b hcq

private lemma withTop_rat_min_add_right (x y z : WithTop ℚ) :
    min x y + z = min (x + z) (y + z) := by
  cases x with
  | top =>
    cases y with
    | top => simp
    | coe b => cases z <;> simp
  | coe a =>
    cases y with
    | top => cases z <;> simp
    | coe b =>
      cases z with
      | top => simp
      | coe c =>
        rw [← WithTop.coe_min, ← WithTop.coe_add, ← WithTop.coe_add, ← WithTop.coe_add,
          ← WithTop.coe_min, WithTop.coe_eq_coe]
        exact (min_add_add_right a b c).symm

private lemma enat_map_natCast_min (x y : ℕ∞) :
    (min x y).map (Nat.cast : ℕ → ℚ) =
      min (x.map (Nat.cast : ℕ → ℚ)) (y.map (Nat.cast : ℕ → ℚ)) := by
  cases x with
  | top => simp
  | coe a =>
    cases y with
    | top => simp
    | coe b =>
      by_cases hab : a ≤ b
      · have hab1 : (a : ℕ∞) ≤ (b : ℕ∞) := Nat.cast_le.mpr hab
        have hab2 : (a : WithTop ℚ) ≤ (b : WithTop ℚ) := by exact_mod_cast hab
        simp [min_eq_left hab1, min_eq_left hab2]
      · have hba : b ≤ a := le_of_not_ge hab
        have hba1 : (b : ℕ∞) ≤ (a : ℕ∞) := Nat.cast_le.mpr hba
        have hba2 : (b : WithTop ℚ) ≤ (a : WithTop ℚ) := by exact_mod_cast hba
        simp [min_eq_right hba1, min_eq_right hba2]

private lemma puiseuxApprox_cross_val
    {δ ζ : AnalyticBranch PlaneGerm}
    (hn : 0 < δ.natInterMult (planeCoordGerm 0))
    (hm : 0 < ζ.natInterMult (planeCoordGerm 0))
    (hdom : ∀ (r : Fin (δ.natInterMult (planeCoordGerm 0)))
       (s₁ s₂ : Fin (ζ.natInterMult (planeCoordGerm 0))),
       r.1 % ζ.natInterMult (planeCoordGerm 0) = s₁.1 →
       s₁ ≠ s₂ →
       TauCeti.puiseuxField.addVal ℂ
         (puiseuxRootsOfBranch ζ hm s₁ - puiseuxRootsOfBranch ζ hm s₂) <
       TauCeti.puiseuxField.addVal ℂ
         (puiseuxRootsOfBranch δ hn r - puiseuxRootsOfBranch ζ hm s₁))
    (r : Fin (δ.natInterMult (planeCoordGerm 0)))
    (s : Fin (ζ.natInterMult (planeCoordGerm 0)))
    (hne : r.1 % ζ.natInterMult (planeCoordGerm 0) ≠ s.1) :
    TauCeti.puiseuxField.addVal ℂ
      (puiseuxRootsOfBranch δ hn r - puiseuxRootsOfBranch ζ hm s) =
    TauCeti.puiseuxField.addVal ℂ
      (puiseuxRootsOfBranch ζ hm ⟨r.1 % ζ.natInterMult (planeCoordGerm 0), Nat.mod_lt _ hm⟩ -
        puiseuxRootsOfBranch ζ hm s) := by
  let a : Fin (ζ.natInterMult (planeCoordGerm 0)) :=
    ⟨r.1 % ζ.natInterMult (planeCoordGerm 0), Nat.mod_lt _ hm⟩
  have has : a ≠ s := fun h ↦ hne (congrArg Fin.val h)
  have hsplit :
      puiseuxRootsOfBranch δ hn r - puiseuxRootsOfBranch ζ hm s =
        (puiseuxRootsOfBranch ζ hm a - puiseuxRootsOfBranch ζ hm s) +
          (puiseuxRootsOfBranch δ hn r - puiseuxRootsOfBranch ζ hm a) := by ring
  rw [hsplit]
  exact addVal_puiseux_add_eq_left (hdom r a s rfl has)

private lemma planeCurveInterMult_eq_min_of_approx
    {δ δ' ζ : AnalyticBranch PlaneGerm} {e e' : ℕ}
    (happrox : IsPuiseuxApprox δ ζ e) (happrox' : IsPuiseuxApprox δ' ζ e')
    (hsep : (planeCurveInterMult δ ζ).map
        (fun m : ℕ ↦ (m : ℚ) / δ.natInterMult (planeCoordGerm 0)) ≠
      (planeCurveInterMult δ' ζ).map
        (fun m : ℕ ↦ (m : ℚ) / δ'.natInterMult (planeCoordGerm 0))) :
    planeCurveInterMult δ δ' =
      min ((e : ℕ∞) * planeCurveInterMult δ' ζ) ((e' : ℕ∞) * planeCurveInterMult δ ζ) := by
  obtain ⟨hn, hm, he_pos, hn_eq, hconst, hdom⟩ := happrox
  obtain ⟨hn', hm', he'_pos, hn'_eq, hconst', hdom'⟩ := happrox'
  let n := δ.natInterMult (planeCoordGerm 0)
  let n' := δ'.natInterMult (planeCoordGerm 0)
  let m := ζ.natInterMult (planeCoordGerm 0)
  let r₀ : Fin n := ⟨0, hn⟩
  let r'₀ : Fin n' := ⟨0, hn'⟩
  let s₀ : Fin m := ⟨0, hm⟩
  let α : WithTop ℚ := TauCeti.puiseuxField.addVal ℂ
    (puiseuxRootsOfBranch δ hn r₀ - puiseuxRootsOfBranch ζ hm s₀)
  let α' : WithTop ℚ := TauCeti.puiseuxField.addVal ℂ
    (puiseuxRootsOfBranch δ' hn' r'₀ - puiseuxRootsOfBranch ζ hm s₀)
  let offDiag : WithTop ℚ :=
    ∑ s₁ : Fin m, ∑ s₂ ∈ Finset.univ.erase s₁,
      TauCeti.puiseuxField.addVal ℂ (puiseuxRootsOfBranch ζ hm s₁ - puiseuxRootsOfBranch ζ hm s₂)
  have hδζ_sum :
      ((planeCurveInterMult δ ζ).map (Nat.cast : ℕ → ℚ)) =
        (e : WithTop ℚ) * ((m : WithTop ℚ) * α + offDiag) := by
    rw [planeCurveInterMult_eq_sum_puiseuxVal δ ζ hn hm, Finset.sum_comm]
    have hper_s : ∀ s : Fin m,
        (∑ r : Fin n, TauCeti.puiseuxField.addVal ℂ
            (puiseuxRootsOfBranch δ hn r - puiseuxRootsOfBranch ζ hm s)) =
          (e : WithTop ℚ) * (α + ∑ s₂ ∈ Finset.univ.erase s,
            TauCeti.puiseuxField.addVal ℂ
              (puiseuxRootsOfBranch ζ hm s - puiseuxRootsOfBranch ζ hm s₂)) := by
      intro s
      rw [sum_over_mod_fibers (n := n) (m := m) hm]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s)]
      have hdiag :
          (∑ r ∈ Finset.univ.filter (fun r : Fin n ↦ r.1 % m = s.1),
            TauCeti.puiseuxField.addVal ℂ
              (puiseuxRootsOfBranch δ hn r - puiseuxRootsOfBranch ζ hm s)) =
            (e : WithTop ℚ) * α := by
        have hconst_fib : ∀ r ∈ Finset.univ.filter (fun r : Fin n ↦ r.1 % m = s.1),
            TauCeti.puiseuxField.addVal ℂ
              (puiseuxRootsOfBranch δ hn r - puiseuxRootsOfBranch ζ hm s) = α := by
          intro r hr
          exact hconst r r₀ s s₀ (Finset.mem_filter.mp hr).2 (Nat.zero_mod m)
        rw [Finset.sum_congr rfl hconst_fib, Finset.sum_const,
          fiber_mod_card_of_eq hm hn_eq s, nsmul_withTop_rat]
      have hoff :
          (∑ s₁ ∈ Finset.univ.erase s,
            ∑ r ∈ Finset.univ.filter (fun r : Fin n ↦ r.1 % m = s₁.1),
              TauCeti.puiseuxField.addVal ℂ
                (puiseuxRootsOfBranch δ hn r - puiseuxRootsOfBranch ζ hm s)) =
            (e : WithTop ℚ) * ∑ s₁ ∈ Finset.univ.erase s,
              TauCeti.puiseuxField.addVal ℂ
                (puiseuxRootsOfBranch ζ hm s - puiseuxRootsOfBranch ζ hm s₁) := by
        rw [natCast_withTop_mul_sum]
        refine Finset.sum_congr rfl fun s₁ hs₁ ↦ ?_
        have hsne : s₁.1 ≠ s.1 := fun h ↦ (Finset.ne_of_mem_erase hs₁) (Fin.ext h)
        have hconst_fib : ∀ r ∈ Finset.univ.filter (fun r : Fin n ↦ r.1 % m = s₁.1),
            TauCeti.puiseuxField.addVal ℂ
              (puiseuxRootsOfBranch δ hn r - puiseuxRootsOfBranch ζ hm s) =
            TauCeti.puiseuxField.addVal ℂ
              (puiseuxRootsOfBranch ζ hm s - puiseuxRootsOfBranch ζ hm s₁) := by
          intro r hr
          have hmod := (Finset.mem_filter.mp hr).2
          rw [puiseuxApprox_cross_val hn hm hdom r s (hmod.symm ▸ hsne)]
          have ha_eq : (⟨r.1 % m, Nat.mod_lt _ hm⟩ : Fin m) = s₁ := Fin.ext hmod
          rw [ha_eq, ← neg_sub, (TauCeti.puiseuxField.addVal ℂ).map_neg]
        rw [Finset.sum_congr rfl hconst_fib, Finset.sum_const,
          fiber_mod_card_of_eq hm hn_eq s₁, nsmul_withTop_rat]
      rw [hdiag, hoff, ← natCast_withTop_mul_add]
    rw [Finset.sum_congr rfl fun s _ ↦ hper_s s, ← natCast_withTop_mul_sum,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_withTop_rat]
  have hδ'ζ_sum :
      ((planeCurveInterMult δ' ζ).map (Nat.cast : ℕ → ℚ)) =
        (e' : WithTop ℚ) * ((m : WithTop ℚ) * α' + offDiag) := by
    rw [planeCurveInterMult_eq_sum_puiseuxVal δ' ζ hn' hm, Finset.sum_comm]
    have hper_s : ∀ s : Fin m,
        (∑ r' : Fin n', TauCeti.puiseuxField.addVal ℂ
            (puiseuxRootsOfBranch δ' hn' r' - puiseuxRootsOfBranch ζ hm s)) =
          (e' : WithTop ℚ) * (α' + ∑ s₂ ∈ Finset.univ.erase s,
            TauCeti.puiseuxField.addVal ℂ
              (puiseuxRootsOfBranch ζ hm s - puiseuxRootsOfBranch ζ hm s₂)) := by
      intro s
      rw [sum_over_mod_fibers (n := n') (m := m) hm]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s)]
      have hdiag :
          (∑ r' ∈ Finset.univ.filter (fun r' : Fin n' ↦ r'.1 % m = s.1),
            TauCeti.puiseuxField.addVal ℂ
              (puiseuxRootsOfBranch δ' hn' r' - puiseuxRootsOfBranch ζ hm s)) =
            (e' : WithTop ℚ) * α' := by
        have hconst_fib : ∀ r' ∈ Finset.univ.filter (fun r' : Fin n' ↦ r'.1 % m = s.1),
            TauCeti.puiseuxField.addVal ℂ
              (puiseuxRootsOfBranch δ' hn' r' - puiseuxRootsOfBranch ζ hm s) = α' := by
          intro r' hr'
          exact hconst' r' r'₀ s s₀ (Finset.mem_filter.mp hr').2 (Nat.zero_mod m)
        rw [Finset.sum_congr rfl hconst_fib, Finset.sum_const,
          fiber_mod_card_of_eq hm hn'_eq s, nsmul_withTop_rat]
      have hoff :
          (∑ s₁ ∈ Finset.univ.erase s,
            ∑ r' ∈ Finset.univ.filter (fun r' : Fin n' ↦ r'.1 % m = s₁.1),
              TauCeti.puiseuxField.addVal ℂ
                (puiseuxRootsOfBranch δ' hn' r' - puiseuxRootsOfBranch ζ hm s)) =
            (e' : WithTop ℚ) * ∑ s₁ ∈ Finset.univ.erase s,
              TauCeti.puiseuxField.addVal ℂ
                (puiseuxRootsOfBranch ζ hm s - puiseuxRootsOfBranch ζ hm s₁) := by
        rw [natCast_withTop_mul_sum]
        refine Finset.sum_congr rfl fun s₁ hs₁ ↦ ?_
        have hsne : s₁.1 ≠ s.1 := fun h ↦ (Finset.ne_of_mem_erase hs₁) (Fin.ext h)
        have hconst_fib : ∀ r' ∈ Finset.univ.filter (fun r' : Fin n' ↦ r'.1 % m = s₁.1),
            TauCeti.puiseuxField.addVal ℂ
              (puiseuxRootsOfBranch δ' hn' r' - puiseuxRootsOfBranch ζ hm s) =
            TauCeti.puiseuxField.addVal ℂ
              (puiseuxRootsOfBranch ζ hm s - puiseuxRootsOfBranch ζ hm s₁) := by
          intro r' hr'
          have hmod := (Finset.mem_filter.mp hr').2
          rw [puiseuxApprox_cross_val hn' hm hdom' r' s (hmod.symm ▸ hsne)]
          have ha_eq : (⟨r'.1 % m, Nat.mod_lt _ hm⟩ : Fin m) = s₁ := Fin.ext hmod
          rw [ha_eq, ← neg_sub, (TauCeti.puiseuxField.addVal ℂ).map_neg]
        rw [Finset.sum_congr rfl hconst_fib, Finset.sum_const,
          fiber_mod_card_of_eq hm hn'_eq s₁, nsmul_withTop_rat]
      rw [hdiag, hoff, ← natCast_withTop_mul_add]
    rw [Finset.sum_congr rfl fun s _ ↦ hper_s s, ← natCast_withTop_mul_sum,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_withTop_rat]
  have hα_ne : α ≠ α' := by
    intro hα_eq
    apply hsep
    have hsum_eq_top :
        ((planeCurveInterMult δ ζ).map (Nat.cast : ℕ → ℚ)) = ⊤ ↔
          ((planeCurveInterMult δ' ζ).map (Nat.cast : ℕ → ℚ)) = ⊤ := by
      have he_ne : (e : WithTop ℚ) ≠ 0 := Nat.cast_ne_zero.mpr he_pos.ne'
      have he'_ne : (e' : WithTop ℚ) ≠ 0 := Nat.cast_ne_zero.mpr he'_pos.ne'
      rw [hδζ_sum, hδ'ζ_sum, hα_eq]
      cases (m : WithTop ℚ) * α' + offDiag with
      | top =>
        rw [WithTop.mul_top he_ne, WithTop.mul_top he'_ne]
      | coe q => simp [← WithTop.coe_natCast, ← WithTop.coe_mul]
    cases h1 : planeCurveInterMult δ ζ with
    | top =>
      have htop1 : ((planeCurveInterMult δ ζ).map (Nat.cast : ℕ → ℚ)) = ⊤ := by simp [h1]
      have htop2 := hsum_eq_top.mp htop1
      cases h2 : planeCurveInterMult δ' ζ with
      | top => rfl
      | coe N' =>
        rw [h2] at htop2
        simp [ENat.map_natCast] at htop2
    | coe N =>
      cases h2 : planeCurveInterMult δ' ζ with
      | top =>
        have htop2 : ((planeCurveInterMult δ' ζ).map (Nat.cast : ℕ → ℚ)) = ⊤ := by simp [h2]
        have htop1 := hsum_eq_top.mpr htop2
        rw [h1] at htop1
        simp [ENat.map_natCast] at htop1
      | coe N' =>
        have hfin1 : ((planeCurveInterMult δ ζ).map (Nat.cast : ℕ → ℚ)) = (N : WithTop ℚ) := by
          simp [h1]
        have hfin2 : ((planeCurveInterMult δ' ζ).map (Nat.cast : ℕ → ℚ)) = (N' : WithTop ℚ) := by
          simp [h2]
        rw [hfin1] at hδζ_sum
        rw [hfin2, ← hα_eq] at hδ'ζ_sum
        cases hq_val : (m : WithTop ℚ) * α + offDiag with
        | top =>
          have he_ne : (e : WithTop ℚ) ≠ 0 := Nat.cast_ne_zero.mpr he_pos.ne'
          rw [hq_val, WithTop.mul_top he_ne] at hδζ_sum
          simp at hδζ_sum
        | coe q =>
          rw [hq_val] at hδζ_sum hδ'ζ_sum
          have hNq : (N : ℚ) = (e : ℚ) * q := by
            rw [← WithTop.coe_natCast, ← WithTop.coe_natCast e, ← WithTop.coe_mul,
              WithTop.coe_eq_coe] at hδζ_sum
            exact hδζ_sum
          have hN'q : (N' : ℚ) = (e' : ℚ) * q := by
            rw [← WithTop.coe_natCast, ← WithTop.coe_natCast e', ← WithTop.coe_mul,
              WithTop.coe_eq_coe] at hδ'ζ_sum
            exact hδ'ζ_sum
          have hn_q : (n : ℚ) = (e : ℚ) * (m : ℚ) := by exact_mod_cast hn_eq
          have hn'_q : (n' : ℚ) = (e' : ℚ) * (m : ℚ) := by exact_mod_cast hn'_eq
          have he_q : (e : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr he_pos.ne'
          have he'_q : (e' : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr he'_pos.ne'
          have hm_q : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
          simp only [ENat.map_natCast, WithTop.coe_eq_coe]
          rw [hNq, hN'q, hn_q, hn'_q]
          field_simp [he_q, he'_q, hm_q]
  have hδδ'_sum :
      ((planeCurveInterMult δ δ').map (Nat.cast : ℕ → ℚ)) =
        (e : WithTop ℚ) * ((e' : WithTop ℚ) * ((m : WithTop ℚ) * min α' α + offDiag)) := by
    rw [planeCurveInterMult_eq_sum_puiseuxVal δ δ' hn hn']
    rw [sum_over_mod_fibers (n := n) (m := m) hm]
    have hper_s1 : ∀ s₁ : Fin m,
        (∑ r ∈ Finset.univ.filter (fun r : Fin n ↦ r.1 % m = s₁.1),
          ∑ r' : Fin n', TauCeti.puiseuxField.addVal ℂ
            (puiseuxRootsOfBranch δ hn r - puiseuxRootsOfBranch δ' hn' r')) =
        (e : WithTop ℚ) * ((e' : WithTop ℚ) * (min α' α + ∑ s₂ ∈ Finset.univ.erase s₁,
          TauCeti.puiseuxField.addVal ℂ
            (puiseuxRootsOfBranch ζ hm s₁ - puiseuxRootsOfBranch ζ hm s₂))) := by
      intro s₁
      have hper_r : ∀ r ∈ Finset.univ.filter (fun r : Fin n ↦ r.1 % m = s₁.1),
          (∑ r' : Fin n', TauCeti.puiseuxField.addVal ℂ
            (puiseuxRootsOfBranch δ hn r - puiseuxRootsOfBranch δ' hn' r')) =
          (e' : WithTop ℚ) * (min α' α + ∑ s₂ ∈ Finset.univ.erase s₁,
            TauCeti.puiseuxField.addVal ℂ
              (puiseuxRootsOfBranch ζ hm s₁ - puiseuxRootsOfBranch ζ hm s₂)) := by
        intro r hr
        have hmod_r := (Finset.mem_filter.mp hr).2
        rw [sum_over_mod_fibers (n := n') (m := m) hm,
          ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s₁)]
        have hdiag' :
            (∑ r' ∈ Finset.univ.filter (fun r' : Fin n' ↦ r'.1 % m = s₁.1),
              TauCeti.puiseuxField.addVal ℂ
                (puiseuxRootsOfBranch δ hn r - puiseuxRootsOfBranch δ' hn' r')) =
              (e' : WithTop ℚ) * min α' α := by
          have hcf : ∀ r' ∈ Finset.univ.filter (fun r' : Fin n' ↦ r'.1 % m = s₁.1),
              TauCeti.puiseuxField.addVal ℂ
                (puiseuxRootsOfBranch δ hn r - puiseuxRootsOfBranch δ' hn' r') = min α' α := by
            intro r' hr'
            have hmod_r' := (Finset.mem_filter.mp hr').2
            have hv1 := hconst r r₀ s₁ s₀ hmod_r (Nat.zero_mod m)
            have hv2 := hconst' r' r'₀ s₁ s₀ hmod_r' (Nat.zero_mod m)
            rw [addVal_puiseux_sub_eq_min (z := puiseuxRootsOfBranch ζ hm s₁)
              (by rw [hv1, hv2]; exact hα_ne), hv1, hv2]
          rw [Finset.sum_congr rfl hcf, Finset.sum_const,
            fiber_mod_card_of_eq hm hn'_eq s₁, nsmul_withTop_rat]
        have hoff' :
            (∑ s₂ ∈ Finset.univ.erase s₁,
              ∑ r' ∈ Finset.univ.filter (fun r' : Fin n' ↦ r'.1 % m = s₂.1),
                TauCeti.puiseuxField.addVal ℂ
                  (puiseuxRootsOfBranch δ hn r - puiseuxRootsOfBranch δ' hn' r')) =
              (e' : WithTop ℚ) * ∑ s₂ ∈ Finset.univ.erase s₁,
                TauCeti.puiseuxField.addVal ℂ
                  (puiseuxRootsOfBranch ζ hm s₁ - puiseuxRootsOfBranch ζ hm s₂) := by
          rw [natCast_withTop_mul_sum]
          refine Finset.sum_congr rfl fun s₂ hs₂ ↦ ?_
          have hsne : s₁ ≠ s₂ := (Finset.ne_of_mem_erase hs₂).symm
          have hcf : ∀ r' ∈ Finset.univ.filter (fun r' : Fin n' ↦ r'.1 % m = s₂.1),
              TauCeti.puiseuxField.addVal ℂ
                (puiseuxRootsOfBranch δ hn r - puiseuxRootsOfBranch δ' hn' r') =
              TauCeti.puiseuxField.addVal ℂ
                (puiseuxRootsOfBranch ζ hm s₁ - puiseuxRootsOfBranch ζ hm s₂) := by
            intro r' hr'
            have hmod_r' := (Finset.mem_filter.mp hr').2
            have hv_mid :
                TauCeti.puiseuxField.addVal ℂ
                  (puiseuxRootsOfBranch δ hn r - puiseuxRootsOfBranch ζ hm s₂) =
                TauCeti.puiseuxField.addVal ℂ
                  (puiseuxRootsOfBranch ζ hm s₁ - puiseuxRootsOfBranch ζ hm s₂) := by
              have hc := puiseuxApprox_cross_val hn hm hdom r s₂
                (fun h ↦ hsne (Fin.ext (hmod_r.symm.trans h)))
              have ha_eq : (⟨r.1 % m, Nat.mod_lt _ hm⟩ : Fin m) = s₁ := Fin.ext hmod_r
              rwa [ha_eq] at hc
            have hlt_dom :
                TauCeti.puiseuxField.addVal ℂ
                  (puiseuxRootsOfBranch δ hn r - puiseuxRootsOfBranch ζ hm s₂) <
                TauCeti.puiseuxField.addVal ℂ
                  (puiseuxRootsOfBranch δ' hn' r' - puiseuxRootsOfBranch ζ hm s₂) := by
              rw [hv_mid, ← neg_sub (puiseuxRootsOfBranch ζ hm s₂) (puiseuxRootsOfBranch ζ hm s₁),
                (TauCeti.puiseuxField.addVal ℂ).map_neg]
              exact hdom' r' s₂ s₁ hmod_r' hsne.symm
            have hsplit :
                puiseuxRootsOfBranch δ hn r - puiseuxRootsOfBranch δ' hn' r' =
                  (puiseuxRootsOfBranch δ hn r - puiseuxRootsOfBranch ζ hm s₂) -
                    (puiseuxRootsOfBranch δ' hn' r' - puiseuxRootsOfBranch ζ hm s₂) := by ring
            rw [hsplit]
            exact (addVal_puiseux_sub_eq_left hlt_dom).trans hv_mid
          rw [Finset.sum_congr rfl hcf, Finset.sum_const,
            fiber_mod_card_of_eq hm hn'_eq s₂, nsmul_withTop_rat]
        rw [hdiag', hoff', ← natCast_withTop_mul_add]
      rw [Finset.sum_congr rfl hper_r, Finset.sum_const,
        fiber_mod_card_of_eq hm hn_eq s₁, nsmul_withTop_rat]
    rw [Finset.sum_congr rfl fun s₁ _ ↦ hper_s1 s₁, ← natCast_withTop_mul_sum,
      ← natCast_withTop_mul_sum, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_fin, nsmul_withTop_rat]
  have hmin_rat :
      ((planeCurveInterMult δ δ').map (Nat.cast : ℕ → ℚ)) =
        ((min ((e : ℕ∞) * planeCurveInterMult δ' ζ)
          ((e' : ℕ∞) * planeCurveInterMult δ ζ)).map (Nat.cast : ℕ → ℚ)) := by
    have hmap_mul1 :
        (((e : ℕ∞) * planeCurveInterMult δ' ζ).map (Nat.cast : ℕ → ℚ)) =
          (e : WithTop ℚ) * ((planeCurveInterMult δ' ζ).map (Nat.cast : ℕ → ℚ)) := by
      have he_ne : (e : ℕ∞) ≠ 0 := Nat.cast_ne_zero.mpr he_pos.ne'
      cases planeCurveInterMult δ' ζ <;> simp [he_ne, he_pos.ne']
    have hmap_mul2 :
        (((e' : ℕ∞) * planeCurveInterMult δ ζ).map (Nat.cast : ℕ → ℚ)) =
          (e' : WithTop ℚ) * ((planeCurveInterMult δ ζ).map (Nat.cast : ℕ → ℚ)) := by
      have he'_ne : (e' : ℕ∞) ≠ 0 := Nat.cast_ne_zero.mpr he'_pos.ne'
      cases planeCurveInterMult δ ζ <;> simp [he'_ne, he'_pos.ne']
    rw [enat_map_natCast_min, hmap_mul1, hmap_mul2, hδ'ζ_sum, hδζ_sum, hδδ'_sum]
    rw [natCast_withTop_mul_min hm, withTop_rat_min_add_right, natCast_withTop_mul_mul,
      natCast_withTop_mul_min (Nat.mul_pos he_pos he'_pos),
      ← natCast_withTop_mul_mul e e']
    conv_lhs => arg 2; rw [Nat.mul_comm e e', ← natCast_withTop_mul_mul e' e]
  cases hL : planeCurveInterMult δ δ' with
  | top =>
    cases hR : min ((e : ℕ∞) * planeCurveInterMult δ' ζ)
        ((e' : ℕ∞) * planeCurveInterMult δ ζ) with
    | top => rfl
    | coe b =>
      rw [hL, hR] at hmin_rat
      simp at hmin_rat
  | coe a =>
    cases hR : min ((e : ℕ∞) * planeCurveInterMult δ' ζ)
        ((e' : ℕ∞) * planeCurveInterMult δ ζ) with
    | top =>
      rw [hL, hR] at hmin_rat
      simp at hmin_rat
    | coe b =>
      rw [hL, hR] at hmin_rat
      exact congrArg Nat.cast (Nat.cast_injective (WithTop.coe_inj.mp hmin_rat))

/-- **Minimal-step Puiseux contact formula**: at `ℓ = puiseuxStepIndex δ δ' ζ hsep` where
`[δ, ζ ℓ] / I₀(x, δ) ≠ [δ', ζ ℓ] / I₀(x, δ')`, the intersection multiplicity of two plane curve
branches `δ, δ'` satisfies `[δ, δ'] = min (e ℓ * [δ', ζ ℓ]) (e' ℓ * [δ, ζ ℓ])`. -/
theorem planeCurveInterMult_eq_min_minimalStep
    (δ δ' : AnalyticBranch (analyticGerms ℂ (0 : Fin 2 → ℂ)))
    (ζ : ℕ → AnalyticBranch (analyticGerms ℂ (0 : Fin 2 → ℂ)))
    (e e' : ℕ → ℕ)
    (hsep : ∃ k, IsPuiseuxSepStep δ δ' ζ k)
    (happrox : IsPuiseuxApprox δ (ζ (puiseuxStepIndex δ δ' ζ hsep))
      (e (puiseuxStepIndex δ δ' ζ hsep)))
    (happrox' : IsPuiseuxApprox δ' (ζ (puiseuxStepIndex δ δ' ζ hsep))
      (e' (puiseuxStepIndex δ δ' ζ hsep))) :
    planeCurveInterMult δ δ' =
      min ((e (puiseuxStepIndex δ δ' ζ hsep) : ℕ∞) *
            planeCurveInterMult δ' (ζ (puiseuxStepIndex δ δ' ζ hsep)))
        ((e' (puiseuxStepIndex δ δ' ζ hsep) : ℕ∞) *
            planeCurveInterMult δ (ζ (puiseuxStepIndex δ δ' ζ hsep))) :=
  planeCurveInterMult_eq_min_of_approx happrox happrox' (puiseuxStepIndex_spec δ δ' ζ hsep)

/-- **Pullback minimal-step Puiseux contact formula**: for analytic branches `γ, γ'` on a local
complex domain `(A, 𝔪_A)` projecting along `φ : analyticGerms ℂ (0 : Fin 2 → ℂ) →ₐ[ℂ] A` to
plane curve branches `δ, δ'` with direct image degrees `k = branchDirectImageDegree φ γ δ hγ` and
`k' = branchDirectImageDegree φ γ' δ' hγ'`, if `ρ` generates `(ζ ℓ).branchPrime` at the minimal
separating step `ℓ = puiseuxStepIndex δ δ' ζ hsep`, then
`[δ, δ'] = min (e ℓ * I_z(γ', φ(ρ)) / k') (e' ℓ * I_z(γ, φ(ρ)) / k)` in `WithTop ℚ`. -/
theorem pullbackBranchInterMult_eq_min_minimalStep
    {A : Type*} [CommRing A] [IsDomain A] [IsLocalRing A] [Algebra ℂ A]
    [IsComplexResidueLocal A]
    (φ : analyticGerms ℂ (0 : Fin 2 → ℂ) →ₐ[ℂ] A)
    (γ γ' : AnalyticBranch A)
    (δ δ' : AnalyticBranch (analyticGerms ℂ (0 : Fin 2 → ℂ)))
    (hγ : δ.branchPrime = γ.branchPrime.comap φ.toRingHom)
    (hγ' : δ'.branchPrime = γ'.branchPrime.comap φ.toRingHom)
    (ζ : ℕ → AnalyticBranch (analyticGerms ℂ (0 : Fin 2 → ℂ)))
    (e e' : ℕ → ℕ)
    (hsep : ∃ k, IsPuiseuxSepStep δ δ' ζ k)
    (happrox : IsPuiseuxApprox δ (ζ (puiseuxStepIndex δ δ' ζ hsep))
      (e (puiseuxStepIndex δ δ' ζ hsep)))
    (happrox' : IsPuiseuxApprox δ' (ζ (puiseuxStepIndex δ δ' ζ hsep))
      (e' (puiseuxStepIndex δ δ' ζ hsep)))
    {ρ : analyticGerms ℂ (0 : Fin 2 → ℂ)}
    (hρ : (ζ (puiseuxStepIndex δ δ' ζ hsep)).branchPrime = Ideal.span {ρ}) :
    (planeCurveInterMult δ δ').map (Nat.cast : ℕ → ℚ) =
      min ((γ'.interMult (φ ρ)).map
            (fun m : ℕ ↦ (e (puiseuxStepIndex δ δ' ζ hsep) : ℚ) * m /
              branchDirectImageDegree φ γ' δ' hγ'))
        ((γ.interMult (φ ρ)).map
            (fun m : ℕ ↦ (e' (puiseuxStepIndex δ δ' ζ hsep) : ℚ) * m /
              branchDirectImageDegree φ γ δ hγ)) := by
  let ℓ := puiseuxStepIndex δ δ' ζ hsep
  let k := branchDirectImageDegree φ γ δ hγ
  let k' := branchDirectImageDegree φ γ' δ' hγ'
  have hk_pos : 0 < k := branchDirectImageDegree_pos φ γ δ hγ
  have hk'_pos : 0 < k' := branchDirectImageDegree_pos φ γ' δ' hγ'
  have hmin := planeCurveInterMult_eq_min_minimalStep δ δ' ζ e e' hsep happrox happrox'
  obtain ⟨_, _, he_pos, _⟩ := happrox
  obtain ⟨_, _, he'_pos, _⟩ := happrox'
  have h1 : γ.interMult (φ ρ) = (k : ℕ∞) * planeCurveInterMult δ (ζ ℓ) := by
    rw [interMult_pullback_eq_mul φ γ δ hγ ρ,
      planeCurveInterMult_eq_interMult_of_span δ (ζ ℓ) hρ]
  have h2 : γ'.interMult (φ ρ) = (k' : ℕ∞) * planeCurveInterMult δ' (ζ ℓ) := by
    rw [interMult_pullback_eq_mul φ γ' δ' hγ' ρ,
      planeCurveInterMult_eq_interMult_of_span δ' (ζ ℓ) hρ]
  rw [hmin, h1, h2, enat_map_natCast_min]
  congr 1
  · have hk'_ne : (k' : ℕ∞) ≠ 0 := Nat.cast_ne_zero.mpr hk'_pos.ne'
    have hk'_q : (k' : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk'_pos.ne'
    have he_ne : (e ℓ : ℕ∞) ≠ 0 := Nat.cast_ne_zero.mpr he_pos.ne'
    cases planeCurveInterMult δ' (ζ ℓ) with
    | top =>
      change ENat.map (Nat.cast : ℕ → ℚ) ((e ℓ : ℕ∞) * ⊤) =
        ENat.map (fun r : ℕ ↦ (e ℓ : ℚ) * r / k') ((k' : ℕ∞) * ⊤)
      simp [he_ne, hk'_ne]
    | coe m =>
      change ENat.map (Nat.cast : ℕ → ℚ) ((e ℓ : ℕ∞) * (m : ℕ∞)) =
        ENat.map (fun r : ℕ ↦ (e ℓ : ℚ) * r / k') ((k' : ℕ∞) * (m : ℕ∞))
      have hmul1 : (e ℓ : ℕ∞) * (m : ℕ∞) = ((e ℓ * m : ℕ) : ℕ∞) := (Nat.cast_mul (e ℓ) m).symm
      have hmul2 : (k' : ℕ∞) * (m : ℕ∞) = ((k' * m : ℕ) : ℕ∞) := (Nat.cast_mul k' m).symm
      rw [hmul1, hmul2, ENat.map_natCast, ENat.map_natCast, WithTop.coe_eq_coe,
        Nat.cast_mul, Nat.cast_mul]
      field_simp [hk'_q]
  · have hk_ne : (k : ℕ∞) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
    have hk_q : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
    have he'_ne : (e' ℓ : ℕ∞) ≠ 0 := Nat.cast_ne_zero.mpr he'_pos.ne'
    cases planeCurveInterMult δ (ζ ℓ) with
    | top =>
      change ENat.map (Nat.cast : ℕ → ℚ) ((e' ℓ : ℕ∞) * ⊤) =
        ENat.map (fun r : ℕ ↦ (e' ℓ : ℚ) * r / k) ((k : ℕ∞) * ⊤)
      simp [he'_ne, hk_ne]
    | coe m =>
      change ENat.map (Nat.cast : ℕ → ℚ) ((e' ℓ : ℕ∞) * (m : ℕ∞)) =
        ENat.map (fun r : ℕ ↦ (e' ℓ : ℚ) * r / k) ((k : ℕ∞) * (m : ℕ∞))
      have hmul1 : (e' ℓ : ℕ∞) * (m : ℕ∞) = ((e' ℓ * m : ℕ) : ℕ∞) := (Nat.cast_mul (e' ℓ) m).symm
      have hmul2 : (k : ℕ∞) * (m : ℕ∞) = ((k * m : ℕ) : ℕ∞) := (Nat.cast_mul k m).symm
      rw [hmul1, hmul2, ENat.map_natCast, ENat.map_natCast, WithTop.coe_eq_coe,
        Nat.cast_mul, Nat.cast_mul]
      field_simp [hk_q]


end MinimalStepContact

end AlgebraicGeometry
