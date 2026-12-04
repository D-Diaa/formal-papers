module

public import PaperLib.AlgebraicGeometry.ModuliCurveK3.DiagonalIntegral

/-!
# Diagonal Pullback Evaluation and `diagIntegral` Recursion

This file completes the algebraic diagonal-restriction theory on `EvenCohom g n`:
1. Evaluates `CurveCohomAlg.diagPullback` on `single`, `pt`, `gamma`, and `delta`.
2. Proves the fundamental integral adjunction
   `(delta b a * f).integral = (diagPullback b a hba f).integral`.
3. Packages `EvenCohom.eDiagPullback : EvenCohom g (n + 1) →+* EvenCohom g n` and proves
   compatibility with `ePt`, `eDelta`, `expNilp`, and `todd`.
4. Defines `EvenCohom.diagClass` and `EvenCohom.diagIntegral` and proves the exact base case
   `diagIntegral_zero_t` and divisor-restriction recursion `diagIntegral_step`, matching the
   geometric Euler characteristic of line bundles on `C^n`.
-/

namespace AlgebraicGeometry.BrillNoetherFormula

@[expose] public section

open scoped BigOperators

variable {g n : ℕ}

/-! ### 1. Index-Merging Map `mergeIdx` -/

/-- Index map `Fin (n + 1) → Fin n` merging `a` into `b` (for `b < a`) and shifting indices
above `a` down by one. -/
def mergeIdx (b a : Fin (n + 1)) (hba : b < a) (c : Fin (n + 1)) : Fin n :=
  if c = a then ⟨b.1, by omega⟩
  else if hlt : c.1 < a.1 then ⟨c.1, by omega⟩
  else ⟨c.1 - 1, by omega⟩

@[simp]
lemma mergeIdx_right (b a : Fin (n + 1)) (hba : b < a) :
    mergeIdx b a hba a = ⟨b.1, by omega⟩ := by
  simp [mergeIdx]

@[simp]
lemma mergeIdx_left (b a : Fin (n + 1)) (hba : b < a) :
    mergeIdx b a hba b = ⟨b.1, by omega⟩ := by
  have hne : b ≠ a := ne_of_lt hba
  have hlt : b.1 < a.1 := hba
  simp [mergeIdx, hne, hlt]

@[simp]
lemma mergeIdx_succAbove (b a : Fin (n + 1)) (hba : b < a) (k : Fin n) :
    mergeIdx b a hba (a.succAbove k) = k := by
  have hne : a.succAbove k ≠ a := Fin.succAbove_ne a k
  unfold mergeIdx
  rw [ite_eq_right_iff.mpr fun h => (hne h).elim]
  by_cases h : k.castSucc < a
  · rw [Fin.succAbove_of_castSucc_lt a k h]
    have hlt : (k.castSucc).1 < a.1 := h
    simp only [hlt, ↓reduceDIte]
    exact Fin.ext rfl
  · rw [Fin.succAbove_of_le_castSucc a k (not_lt.mp h)]
    have hnot : ¬ (k.succ).1 < a.1 := by
      simp only [Fin.val_succ, not_lt]
      have : a.1 ≤ k.1 := not_lt.mp h
      omega
    simp only [hnot, ↓reduceDIte]
    exact Fin.ext (by simp)

lemma succAbove_mergeIdx (b a : Fin (n + 1)) (hba : b < a) {c : Fin (n + 1)} (hca : c ≠ a) :
    a.succAbove (mergeIdx b a hba c) = c := by
  unfold mergeIdx
  rw [ite_eq_right_iff.mpr fun h => (hca h).elim]
  by_cases hlt : c.1 < a.1
  · simp only [hlt, ↓reduceDIte]
    rw [Fin.succAbove_of_castSucc_lt a ⟨c.1, by omega⟩ hlt]
    exact Fin.ext rfl
  · simp only [hlt, ↓reduceDIte]
    have hgt : a.1 < c.1 := by
      have : c.1 ≠ a.1 := fun h => hca (Fin.ext h)
      omega
    have hle : a ≤ (⟨c.1 - 1, by omega⟩ : Fin n).castSucc := by
      change a.1 ≤ c.1 - 1; omega
    rw [Fin.succAbove_of_le_castSucc a ⟨c.1 - 1, by omega⟩ hle]
    exact Fin.ext (by simp; omega)

lemma mergeIdx_eq_iff (b a : Fin (n + 1)) (hba : b < a) (c d : Fin (n + 1)) :
    mergeIdx b a hba c = mergeIdx b a hba d ↔
      c = d ∨ (c = b ∧ d = a) ∨ (c = a ∧ d = b) := by
  have hb' : a.succAbove ⟨b.1, by omega⟩ = b := by
    rw [Fin.succAbove_of_castSucc_lt a ⟨b.1, by omega⟩ hba]; exact Fin.ext rfl
  constructor
  · intro h
    by_cases hca : c = a
    · subst c
      rw [mergeIdx_right] at h
      by_cases hda : d = a
      · exact Or.inl hda.symm
      · right; right; refine ⟨rfl, ?_⟩
        have h1 := congrArg a.succAbove h
        rw [succAbove_mergeIdx b a hba hda, hb'] at h1
        exact h1.symm
    · by_cases hda : d = a
      · subst d
        rw [mergeIdx_right] at h
        right; left; refine ⟨?_, rfl⟩
        have h1 := congrArg a.succAbove h
        rw [succAbove_mergeIdx b a hba hca, hb'] at h1
        exact h1
      · left
        have h1 := congrArg a.succAbove h
        rwa [succAbove_mergeIdx b a hba hca, succAbove_mergeIdx b a hba hda] at h1
  · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · rw [mergeIdx_left, mergeIdx_right]
    · rw [mergeIdx_right, mergeIdx_left]

lemma mergeIdx_ne_of_lt_of_ne {b a c d : Fin (n + 1)} (hba : b < a) (hcd : c < d)
    (hne : (c, d) ≠ (b, a)) :
    mergeIdx b a hba c ≠ mergeIdx b a hba d := by
  intro heq
  rw [mergeIdx_eq_iff] at heq
  rcases heq with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact lt_irrefl _ hcd
  · exact hne rfl
  · exact absurd (lt_trans hba hcd) (lt_irrefl _)

/-! ### 2. Evaluating `diagPullback` on Generators and Integral Adjunction -/

namespace CurveCohomAlg

lemma diagPullback_single (b a : Fin (n + 1)) (hba : b < a)
    (c : Fin (n + 1)) (x : CurveBasis g) :
    diagPullback b a hba (single c x) = single (mergeIdx b a hba c) x := by
  rw [single_eq, single_eq, diagPullback_basis]
  set b' : Fin n := ⟨b.1, by omega⟩
  have hb' : a.succAbove b' = b := by
    rw [Fin.succAbove_of_castSucc_lt a b' hba]; exact Fin.ext rfl
  have hps : pullSign b a (insTuple c x) = 1 := by
    rw [pullSign_eq]
    have hempty : (Finset.univ.filter fun d : Fin (n + 1) =>
        b < d ∧ d < a ∧ (insTuple c x d).isOdd ∧ (insTuple c x a).isOdd) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro d _ hd
      by_cases hca : c = a
      · subst c
        have hda : d ≠ a := ne_of_lt hd.2.1
        simp [insTuple_eq, Function.update_of_ne hda] at hd
      · simp [insTuple_eq, Function.update_of_ne (Ne.symm hca)] at hd
    rw [hempty, Finset.card_empty, pow_zero]
  have hba_ne : b ≠ a := ne_of_lt hba
  have hpc : pullCoeff b a (insTuple c x) = 1 := by
    rw [pullCoeff_eq, hps, one_mul]
    by_cases hca : c = a
    · subst c; simp [insTuple_eq, Function.update_of_ne hba_ne]
    · by_cases hcb : c = b
      · subst c; simp [insTuple_eq, Function.update_of_ne hba_ne.symm]
      · simp [insTuple_eq, Function.update_of_ne (Ne.symm hca),
          Function.update_of_ne (Ne.symm hcb)]
  have hpt : pullTarget b a hba (insTuple c x) = insTuple (mergeIdx b a hba c) x := by
    funext k
    rw [pullTarget_eq]
    by_cases hca : c = a
    · subst c
      rw [mergeIdx_right]
      by_cases hkb : k = b'
      · subst hkb; simp [b', insTuple_eq, Function.update_of_ne hba_ne]
      · simp [b', insTuple_eq, Function.update_of_ne hkb]
    · by_cases hcb : c = b
      · subst c
        rw [mergeIdx_left]
        by_cases hkb : k = b'
        · subst hkb; simp [b', insTuple_eq, Function.update_of_ne hba_ne.symm]
        · have hne : a.succAbove k ≠ b := fun h =>
            hkb (Fin.succAbove_right_injective (h.trans hb'.symm))
          simp [b', insTuple_eq, Function.update_of_ne hkb, Function.update_of_ne hne]
      · have hm_ne : mergeIdx b a hba c ≠ b' := by
          intro h
          have h1 := congrArg a.succAbove h
          rw [succAbove_mergeIdx b a hba hca, hb'] at h1
          exact hcb h1
        by_cases hkb : k = b'
        · subst hkb
          simp [b', insTuple_eq, Function.update_of_ne (Ne.symm hca),
            Function.update_of_ne (Ne.symm hcb), Function.update_of_ne hm_ne.symm]
        · simp only [b', Function.update_of_ne hkb, Function.comp_apply]
          by_cases hkm : k = mergeIdx b a hba c
          · subst hkm; rw [succAbove_mergeIdx b a hba hca]; simp [insTuple_eq]
          · have hne : a.succAbove k ≠ c := by
              intro h; apply hkm
              have := congrArg (mergeIdx b a hba) h
              rwa [mergeIdx_succAbove] at this
            simp [insTuple_eq, Function.update_of_ne hne, Function.update_of_ne hkm]
  rw [hpc, one_smul, hpt]

lemma diagPullback_pt (b a : Fin (n + 1)) (hba : b < a) (c : Fin (n + 1)) :
    diagPullback b a hba (pt (g := g) c) = pt (mergeIdx b a hba c) :=
  diagPullback_single b a hba c .pt

lemma diagPullback_gamma_ne (b a : Fin (n + 1)) (hba : b < a) {c d : Fin (n + 1)}
    (_hcd : mergeIdx b a hba c ≠ mergeIdx b a hba d) :
    diagPullback b a hba (gamma (g := g) c d) =
      gamma (mergeIdx b a hba c) (mergeIdx b a hba d) := by
  rw [gamma_eq, gamma_eq, diagPullback_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [diagPullback_sub, diagPullback_mul, diagPullback_mul,
    diagPullback_single, diagPullback_single, diagPullback_single, diagPullback_single]

lemma diagPullback_gamma_self (b a : Fin (n + 1)) (hba : b < a) :
    diagPullback b a hba (gamma (g := g) b a) =
      (-2 * (g : ℚ)) • pt ⟨b.1, by omega⟩ := by
  rw [gamma_eq, diagPullback_sum]
  have hterm : ∀ i : Fin g,
      diagPullback b a hba
        (single b (.beta i) * single a (.alpha i) -
          single b (.alpha i) * single a (.beta i)) =
      (-2 : ℚ) • pt ⟨b.1, by omega⟩ := by
    intro i
    rw [diagPullback_sub, diagPullback_mul, diagPullback_mul,
      diagPullback_single, diagPullback_single, diagPullback_single, diagPullback_single,
      mergeIdx_left, mergeIdx_right,
      single_mul_single_same, single_mul_single_same, pt_eq]
    simp only [CurveBasis.mulOne_beta_alpha, CurveBasis.mulOne_alpha_beta, ↓reduceIte]
    rw [← sub_smul]
    norm_num
  rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
  congr 1; ring

lemma diagPullback_delta_ne (b a : Fin (n + 1)) (hba : b < a) {c d : Fin (n + 1)}
    (hcd : mergeIdx b a hba c ≠ mergeIdx b a hba d) :
    diagPullback b a hba (delta (g := g) c d) =
      delta (mergeIdx b a hba c) (mergeIdx b a hba d) := by
  rw [delta_eq, delta_eq, diagPullback_add, diagPullback_add, diagPullback_pt, diagPullback_pt,
    diagPullback_gamma_ne b a hba hcd]

lemma diagPullback_delta_self (b a : Fin (n + 1)) (hba : b < a) :
    diagPullback b a hba (delta (g := g) b a) =
      (2 - 2 * (g : ℚ)) • pt ⟨b.1, by omega⟩ := by
  rw [delta_eq, diagPullback_add, diagPullback_add, diagPullback_pt, diagPullback_pt,
    mergeIdx_left, mergeIdx_right, diagPullback_gamma_self]
  have h2 : pt (g := g) (⟨b.1, by omega⟩ : Fin n) + pt ⟨b.1, by omega⟩ =
      (2 : ℚ) • pt ⟨b.1, by omega⟩ := by
    rw [two_smul]
  rw [h2, ← add_smul]
  congr 1; ring

private lemma pt_eq_update_left (b a : Fin (n + 1)) :
    pt (g := g) b =
      basis (Function.update (Function.update (oneTuple g (n + 1)) a .one) b .pt) := by
  rw [pt_eq, single_eq, insTuple_eq]
  congr 1; funext c
  by_cases hcb : c = b
  · subst hcb; simp
  · by_cases hca : c = a
    · subst hca; simp [Function.update_of_ne hcb]
    · simp [Function.update_of_ne hcb, Function.update_of_ne hca]

private lemma pt_eq_update_right {b a : Fin (n + 1)} (hba : b ≠ a) :
    pt (g := g) a =
      basis (Function.update (Function.update (oneTuple g (n + 1)) a .pt) b .one) := by
  rw [pt_eq, single_eq, insTuple_eq]
  congr 1; funext c
  by_cases hcb : c = b
  · subst hcb; simp [Function.update_of_ne hba]
  · by_cases hca : c = a
    · subst hca; simp [Function.update_of_ne hcb]
    · simp [Function.update_of_ne hcb, Function.update_of_ne hca]

private lemma single_mul_single_of_lt {b a : Fin (n + 1)} (hba : b < a)
    (x y : CurveBasis g) :
    single b x * single a y =
      basis (Function.update (Function.update (oneTuple g (n + 1)) a y) b x) := by
  rw [single_eq, single_eq, basis_mul_basis]
  have hba_ne : b ≠ a := ne_of_lt hba
  have hks : koszulSign (insTuple b x) (insTuple a y) = 1 := by
    rw [koszulSign_eq]
    have hempty : (Finset.univ.filter fun p : Fin (n + 1) × Fin (n + 1) =>
        p.1 < p.2 ∧ (insTuple b x p.2).isOdd ∧ (insTuple a y p.1).isOdd) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro p _ hp
      have hp2 : p.2 = b := by
        by_contra h; simp [insTuple_eq, Function.update_of_ne h] at hp
      have hp1 : p.1 = a := by
        by_contra h; simp [insTuple_eq, Function.update_of_ne h] at hp
      subst hp1 hp2
      exact absurd (lt_trans hp.1 hba) (lt_irrefl _)
    rw [hempty, Finset.card_empty, pow_zero]
  have hmc : mulTupleCoeff (insTuple b x) (insTuple a y) = 1 := by
    rw [mulTupleCoeff_eq, hks, one_mul]
    refine Finset.prod_eq_one fun c _ => ?_
    by_cases hcb : c = b
    · subst hcb; simp [insTuple_eq, Function.update_of_ne hba_ne]
    · by_cases hca : c = a
      · subst hca; simp [insTuple_eq, Function.update_of_ne hba_ne.symm]
      · simp [insTuple_eq, Function.update_of_ne hcb, Function.update_of_ne hca]
  have ht : mulTupleTarget (insTuple b x) (insTuple a y) =
      Function.update (Function.update (oneTuple g (n + 1)) a y) b x := by
    funext c
    rw [mulTupleTarget_apply]
    by_cases hcb : c = b
    · subst hcb; simp [insTuple_eq, Function.update_of_ne hba_ne]
    · by_cases hca : c = a
      · subst hca; simp [insTuple_eq, Function.update_of_ne hba_ne.symm]
      · simp [insTuple_eq, Function.update_of_ne hcb, Function.update_of_ne hca]
  rw [hmc, one_smul, ht]

private lemma basis_mul_basis_integral_two {b a : Fin (n + 1)} (hba : b < a)
    (x y : CurveBasis g) (u : BasisTuple g (n + 1))
    (hrest : ∀ c : Fin (n + 1), c ≠ b → c ≠ a → u c = .pt) :
    (basis (Function.update (Function.update (oneTuple g (n + 1)) a y) b x) *
      basis u).integral =
    (if y.isOdd && (u b).isOdd then (-1 : ℚ) else 1) *
      (CurveBasis.mulOne x (u b)).1 * (CurveBasis.mulOne y (u a)).1 *
      (if (CurveBasis.mulOne x (u b)).2 = .pt ∧ (CurveBasis.mulOne y (u a)).2 = .pt
        then 1 else 0) := by
  set v : BasisTuple g (n + 1) :=
    Function.update (Function.update (oneTuple g (n + 1)) a y) b x
  have hba_ne : b ≠ a := ne_of_lt hba
  rw [basis_mul_basis, integral_smul]
  have hp_mem : ∀ p : Fin (n + 1) × Fin (n + 1),
      p.1 < p.2 → (v p.2).isOdd = true → (u p.1).isOdd = true → p = (b, a) := by
    intro p hlt hv2 hu1
    have hp2 : p.2 = b ∨ p.2 = a := by
      by_contra h; push Not at h
      simp [v, Function.update_of_ne h.1, Function.update_of_ne h.2] at hv2
    have hp1 : p.1 = b ∨ p.1 = a := by
      by_contra h; push Not at h
      rw [hrest p.1 h.1 h.2] at hu1; simp at hu1
    rcases hp1 with h1 | h1 <;> rcases hp2 with h2 | h2
    · rw [h1, h2] at hlt; exact absurd hlt (lt_irrefl _)
    · exact Prod.ext h1 h2
    · rw [h1, h2] at hlt; exact absurd (lt_trans hba hlt) (lt_irrefl _)
    · rw [h1, h2] at hlt; exact absurd hlt (lt_irrefl _)
  have hks : koszulSign v u = if y.isOdd && (u b).isOdd then -1 else 1 := by
    rw [koszulSign_eq]
    have hfilt : (Finset.univ.filter fun p : Fin (n + 1) × Fin (n + 1) =>
        p.1 < p.2 ∧ (v p.2).isOdd ∧ (u p.1).isOdd) =
        if y.isOdd && (u b).isOdd then {(b, a)} else ∅ := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hyb : y.isOdd && (u b).isOdd
      · rw [ite_eq_left_iff.mpr fun h => (h hyb).elim, Finset.mem_singleton]
        constructor
        · rintro ⟨hlt, hv2, hu1⟩; exact hp_mem p hlt hv2 hu1
        · rintro rfl
          simp only [Bool.and_eq_true] at hyb
          exact ⟨hba, by simp [v, Function.update_of_ne hba_ne.symm, hyb.1], hyb.2⟩
      · rw [ite_eq_right_iff.mpr fun h => (hyb h).elim]
        simp only [Finset.notMem_empty, iff_false]
        rintro ⟨hlt, hv2, hu1⟩
        have hpeq := hp_mem p hlt hv2 hu1
        subst hpeq
        have hv2' : y.isOdd = true := by
          simpa [v, Function.update_of_ne hba_ne.symm] using hv2
        exact hyb (by simp [hv2', hu1])
    rw [hfilt]
    split_ifs <;> simp
  have hmc : mulTupleCoeff v u =
      (if y.isOdd && (u b).isOdd then (-1 : ℚ) else 1) *
        (CurveBasis.mulOne x (u b)).1 * (CurveBasis.mulOne y (u a)).1 := by
    rw [mulTupleCoeff_eq, hks, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b),
      ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hba_ne.symm, Finset.mem_univ a⟩)]
    have hrest_prod :
        ∏ c ∈ (Finset.univ.erase b).erase a, (CurveBasis.mulOne (v c) (u c)).1 = 1 := by
      refine Finset.prod_eq_one fun c hc => ?_
      have hca : c ≠ a := (Finset.mem_erase.mp hc).1
      have hcb : c ≠ b := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
      simp [v, Function.update_of_ne hcb, Function.update_of_ne hca]
    rw [hrest_prod, mul_one]
    simp [v, Function.update_of_ne hba_ne.symm]
  have hint : (basis (mulTupleTarget v u)).integral =
      if (CurveBasis.mulOne x (u b)).2 = .pt ∧ (CurveBasis.mulOne y (u a)).2 = .pt
      then 1 else 0 := by
    rw [integral_eq, basis_coeff]
    have heq : ptTuple g (n + 1) = mulTupleTarget v u ↔
        (CurveBasis.mulOne x (u b)).2 = .pt ∧ (CurveBasis.mulOne y (u a)).2 = .pt := by
      constructor
      · intro h
        have hb := congrFun h b
        have ha := congrFun h a
        simp [v, Function.update_of_ne hba_ne.symm] at hb ha
        exact ⟨hb.symm, ha.symm⟩
      · rintro ⟨hb, ha⟩
        funext c
        by_cases hcb : c = b
        · subst hcb; simp [v, hb]
        · by_cases hca : c = a
          · subst hca; simp [v, Function.update_of_ne hba_ne.symm, ha]
          · simp [v, Function.update_of_ne hcb, Function.update_of_ne hca, hrest c hcb hca]
    by_cases h : (CurveBasis.mulOne x (u b)).2 = .pt ∧ (CurveBasis.mulOne y (u a)).2 = .pt
    · rw [ite_eq_left_iff.mpr fun h' => (h' (heq.mpr h)).elim,
        ite_eq_left_iff.mpr fun h' => (h' h).elim]
    · rw [ite_eq_right_iff.mpr fun h' => (h (heq.mp h')).elim,
        ite_eq_right_iff.mpr fun h' => (h h').elim]
  rw [hmc, hint]

lemma integral_delta_mul_basis (b a : Fin (n + 1)) (hba : b < a) (u : BasisTuple g (n + 1)) :
    (delta b a * basis u).integral = (diagPullback b a hba (basis u)).integral := by
  have hba_ne : b ≠ a := ne_of_lt hba
  set b' : Fin n := ⟨b.1, by omega⟩
  have hb' : a.succAbove b' = b := by
    rw [Fin.succAbove_of_castSucc_lt a b' hba]; exact Fin.ext rfl
  by_cases hrest : ∀ c : Fin (n + 1), c ≠ b → c ≠ a → u c = .pt
  · have hps : pullSign b a u = 1 := by
      rw [pullSign_eq]
      have hempty : (Finset.univ.filter fun c : Fin (n + 1) =>
          b < c ∧ c < a ∧ (u c).isOdd ∧ (u a).isOdd) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro c _ hc
        rw [hrest c (ne_of_gt hc.1) (ne_of_lt hc.2.1)] at hc
        simp at hc
      rw [hempty, Finset.card_empty, pow_zero]
    have hrhs : (diagPullback b a hba (basis u)).integral =
        (CurveBasis.mulOne (u b) (u a)).1 *
          (if (CurveBasis.mulOne (u b) (u a)).2 = .pt then 1 else 0) := by
      rw [diagPullback_basis, integral_smul, pullCoeff_eq, integral_eq, hps, one_mul, basis_coeff]
      congr 1
      have heq : ptTuple g n = pullTarget b a hba u ↔
          (CurveBasis.mulOne (u b) (u a)).2 = .pt := by
        constructor
        · intro h
          have := congrFun h b'
          simp [pullTarget_eq, b'] at this
          exact this.symm
        · intro h
          funext k
          by_cases hkb : k = b'
          · subst hkb; simp [pullTarget_eq, b', h]
          · have hne1 : a.succAbove k ≠ a := Fin.succAbove_ne a k
            have hne2 : a.succAbove k ≠ b := fun he =>
              hkb (Fin.succAbove_right_injective (he.trans hb'.symm))
            simp [pullTarget_eq, b', Function.update_of_ne hkb, hrest _ hne2 hne1]
      by_cases h : (CurveBasis.mulOne (u b) (u a)).2 = .pt
      · rw [ite_eq_left_iff.mpr fun h' => (h' (heq.mpr h)).elim,
          ite_eq_left_iff.mpr fun h' => (h' h).elim]
      · rw [ite_eq_right_iff.mpr fun h' => (h (heq.mp h')).elim,
          ite_eq_right_iff.mpr fun h' => (h h').elim]
    rw [hrhs, delta_eq, gamma_eq, add_mul, add_mul, integral_add, integral_add, Finset.sum_mul,
      integral_sum, pt_eq_update_left b a, pt_eq_update_right hba_ne,
      basis_mul_basis_integral_two hba .pt .one u hrest,
      basis_mul_basis_integral_two hba .one .pt u hrest]
    have hgam : ∑ i : Fin g,
        ((single b (.beta i) * single a (.alpha i) -
          single b (.alpha i) * single a (.beta i)) * basis u).integral =
        ∑ i : Fin g,
          ((if (CurveBasis.alpha i).isOdd && (u b).isOdd then (-1 : ℚ) else 1) *
              (CurveBasis.mulOne (.beta i) (u b)).1 * (CurveBasis.mulOne (.alpha i) (u a)).1 *
              (if (CurveBasis.mulOne (.beta i) (u b)).2 = .pt ∧
                  (CurveBasis.mulOne (.alpha i) (u a)).2 = .pt then 1 else 0) -
            (if (CurveBasis.beta i).isOdd && (u b).isOdd then (-1 : ℚ) else 1) *
              (CurveBasis.mulOne (.alpha i) (u b)).1 * (CurveBasis.mulOne (.beta i) (u a)).1 *
              (if (CurveBasis.mulOne (.alpha i) (u b)).2 = .pt ∧
                  (CurveBasis.mulOne (.beta i) (u a)).2 = .pt then 1 else 0)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [sub_mul, integral_sub,
        single_mul_single_of_lt hba (.beta i) (.alpha i),
        single_mul_single_of_lt hba (.alpha i) (.beta i),
        basis_mul_basis_integral_two hba (.beta i) (.alpha i) u hrest,
        basis_mul_basis_integral_two hba (.alpha i) (.beta i) u hrest]
    rw [hgam]
    cases hub : u b <;> cases hua : u a
    all_goals first
      | (simp; done)
      | (rename_i i j
         by_cases hij : i = j
         · subst hij
           simp only [CurveBasis.isOdd_one, CurveBasis.isOdd_alpha, CurveBasis.isOdd_beta,
             CurveBasis.isOdd_pt, Bool.and_true, Bool.false_eq_true, Bool.and_self, ↓reduceIte,
             CurveBasis.mulOne_pt_alpha, CurveBasis.mulOne_pt_beta, CurveBasis.mulOne_one_left_simp,
             CurveBasis.mulOne_beta_alpha, CurveBasis.mulOne_alpha_beta,
             CurveBasis.mulOne_alpha_alpha, CurveBasis.mulOne_beta_beta, mul_zero, mul_one,
             one_mul, neg_mul, add_zero, zero_add, sub_zero, sub_neg_eq_add,
             reduceCtorEq, and_self, Finset.sum_neg_distrib]
           rw [Finset.sum_eq_single i]
           · simp
           · intro k _ hki; simp [hki]
           · intro hi; exact (hi (Finset.mem_univ i)).elim
         · simp only [CurveBasis.isOdd_one, CurveBasis.isOdd_alpha, CurveBasis.isOdd_beta,
             CurveBasis.isOdd_pt, Bool.and_true, Bool.false_eq_true, Bool.and_self, ↓reduceIte,
             CurveBasis.mulOne_pt_alpha, CurveBasis.mulOne_pt_beta, CurveBasis.mulOne_one_left_simp,
             CurveBasis.mulOne_beta_alpha, CurveBasis.mulOne_alpha_beta,
             CurveBasis.mulOne_alpha_alpha, CurveBasis.mulOne_beta_beta, mul_zero, mul_one,
             one_mul, neg_mul, add_zero, zero_add, sub_zero, sub_neg_eq_add,
             reduceCtorEq, and_self, Finset.sum_neg_distrib, hij, neg_eq_zero]
           refine Finset.sum_eq_zero fun k _ => ?_
           by_cases hki : k = i
           · subst hki; simp [hij]
           · simp [hki])
  · push Not at hrest
    obtain ⟨c₀, hc0b, hc0a, hc0ne⟩ := hrest
    have hzero_two : ∀ x y : CurveBasis g,
        (basis (Function.update (Function.update (oneTuple g (n + 1)) a y) b x) *
          basis u).integral = 0 := by
      intro x y
      rw [basis_mul_basis, integral_smul, integral_eq, basis_coeff]
      have hne : ptTuple g (n + 1) ≠
          mulTupleTarget (Function.update (Function.update (oneTuple g (n + 1)) a y) b x) u := by
        intro h
        have hc := congrFun h c₀
        simp [Function.update_of_ne hc0b, Function.update_of_ne hc0a] at hc
        exact hc0ne hc.symm
      rw [ite_eq_right_iff.mpr fun h => (hne h).elim, mul_zero]
    have hlhs : (delta b a * basis u).integral = 0 := by
      rw [delta_eq, gamma_eq, add_mul, add_mul, integral_add, integral_add, Finset.sum_mul,
        integral_sum, pt_eq_update_left b a, pt_eq_update_right hba_ne,
        hzero_two, hzero_two, zero_add, zero_add]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [sub_mul, integral_sub, single_mul_single_of_lt hba, single_mul_single_of_lt hba,
        hzero_two, hzero_two, sub_self]
    have hrhs : (diagPullback b a hba (basis u)).integral = 0 := by
      rw [diagPullback_basis, integral_smul, integral_eq, basis_coeff]
      set k₀ : Fin n := mergeIdx b a hba c₀
      have hk0_ne : k₀ ≠ b' := by
        intro h
        have h1 := congrArg a.succAbove h
        rw [succAbove_mergeIdx b a hba hc0a, hb'] at h1
        exact hc0b h1
      have hne : ptTuple g n ≠ pullTarget b a hba u := by
        intro h
        have hc := congrFun h k₀
        simp only [ptTuple_apply, pullTarget_eq, b', Function.update_of_ne hk0_ne,
          Function.comp_apply, k₀, succAbove_mergeIdx b a hba hc0a] at hc
        exact hc0ne hc.symm
      rw [ite_eq_right_iff.mpr fun h => (hne h).elim, mul_zero]
    rw [hlhs, hrhs]

lemma integral_delta_mul (b a : Fin (n + 1)) (hba : b < a) (f : CurveCohomAlg g (n + 1)) :
    (delta b a * f).integral = (diagPullback b a hba f).integral := by
  have hf : f = ∑ u : BasisTuple g (n + 1), f.coeff u • basis u := by
    ext w
    rw [sum_coeff, Finset.sum_eq_single w]
    · simp [smul_coeff, basis_coeff]
    · intro u _ hu; simp [smul_coeff, basis_coeff, hu.symm]
    · intro hm; exact (hm (Finset.mem_univ w)).elim
  conv_lhs => rw [hf]
  conv_rhs => rw [hf]
  rw [Finset.mul_sum, integral_sum, diagPullback_sum, integral_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [mul_smul_comm, integral_smul, diagPullback_smul, integral_smul,
    integral_delta_mul_basis b a hba u]

end CurveCohomAlg

/-! ### 3. Even Diagonal Pullback `EvenCohom.eDiagPullback` -/

namespace EvenCohom

/-- Ring homomorphism `EvenCohom g (n + 1) →+* EvenCohom g n` induced by `diagPullback`. -/
def eDiagPullback (b a : Fin (n + 1)) (hba : b < a) :
    EvenCohom g (n + 1) →+* EvenCohom g n where
  toFun x := ⟨CurveCohomAlg.diagPullback b a hba x.val,
    CurveCohomAlg.diagPullback_isEven b a hba x.isEven⟩
  map_one' := ext (CurveCohomAlg.diagPullback_one b a hba)
  map_mul' x y := ext (CurveCohomAlg.diagPullback_mul b a hba x.val y.val)
  map_zero' := ext (CurveCohomAlg.diagPullback_zero b a hba)
  map_add' x y := ext (CurveCohomAlg.diagPullback_add b a hba x.val y.val)

@[simp]
lemma eDiagPullback_val (b a : Fin (n + 1)) (hba : b < a) (x : EvenCohom g (n + 1)) :
    (eDiagPullback b a hba x).val = CurveCohomAlg.diagPullback b a hba x.val := rfl

@[simp]
lemma eDiagPullback_smul (b a : Fin (n + 1)) (hba : b < a) (q : ℚ) (x : EvenCohom g (n + 1)) :
    eDiagPullback b a hba (q • x) = q • eDiagPullback b a hba x :=
  ext (CurveCohomAlg.diagPullback_smul b a hba q x.val)

lemma eDiagPullback_hasMinDeg (b a : Fin (n + 1)) (hba : b < a) {d : ℕ}
    {x : EvenCohom g (n + 1)} (hx : x.HasMinDeg d) :
    (eDiagPullback b a hba x).HasMinDeg d :=
  CurveCohomAlg.diagPullback_hasMinDeg b a hba hx

@[simp]
lemma eDiagPullback_ePt (b a : Fin (n + 1)) (hba : b < a) (c : Fin (n + 1)) :
    eDiagPullback b a hba (ePt (g := g) c) = ePt (mergeIdx b a hba c) :=
  ext (CurveCohomAlg.diagPullback_pt b a hba c)

lemma eDiagPullback_eDelta_ne (b a : Fin (n + 1)) (hba : b < a) {c d : Fin (n + 1)}
    (hcd : mergeIdx b a hba c ≠ mergeIdx b a hba d) :
    eDiagPullback b a hba (eDelta (g := g) c d) =
      eDelta (mergeIdx b a hba c) (mergeIdx b a hba d) :=
  ext (CurveCohomAlg.diagPullback_delta_ne b a hba hcd)

@[simp]
lemma eDiagPullback_eDelta_self (b a : Fin (n + 1)) (hba : b < a) :
    eDiagPullback b a hba (eDelta (g := g) b a) =
      (2 - 2 * (g : ℚ)) • ePt ⟨b.1, by omega⟩ :=
  ext (CurveCohomAlg.diagPullback_delta_self b a hba)

lemma eDiagPullback_expNilp (b a : Fin (n + 1)) (hba : b < a) {x : EvenCohom g (n + 1)}
    (hx : x.HasMinDeg 2) :
    eDiagPullback b a hba (expNilp x) = expNilp (eDiagPullback b a hba x) := by
  rw [expNilp_eq, expNilp_eq, map_sum, Finset.sum_range_succ]
  have htop : eDiagPullback b a hba ((((n + 1).factorial : ℚ)⁻¹) • x ^ (n + 1)) = 0 := by
    rw [eDiagPullback_smul, map_pow]
    have hdeg : (eDiagPullback b a hba x ^ (n + 1)).HasMinDeg ((n + 1) * 2) :=
      (eDiagPullback_hasMinDeg b a hba hx).pow (n + 1)
    rw [eq_zero_of_hasMinDeg_gt (by omega) hdeg, smul_zero]
  rw [htop, add_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [eDiagPullback_smul, map_pow]

lemma eDiagPullback_todd_erase (b a : Fin (n + 1)) (hba : b < a) :
    eDiagPullback b a hba
      (∏ c ∈ Finset.univ.erase a, (1 + (1 - (g : ℚ)) • ePt c)) = todd g n := by
  rw [map_prod, todd_eq]
  refine Finset.prod_bij (fun c _ => mergeIdx b a hba c) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro c₁ hc₁ c₂ hc₂ heq
    have h1 : c₁ ≠ a := (Finset.mem_erase.mp hc₁).1
    have h2 : c₂ ≠ a := (Finset.mem_erase.mp hc₂).1
    have h := congrArg a.succAbove heq
    rwa [succAbove_mergeIdx b a hba h1, succAbove_mergeIdx b a hba h2] at h
  · intro k _
    refine ⟨a.succAbove k, Finset.mem_erase.mpr ⟨Fin.succAbove_ne a k, Finset.mem_univ _⟩,
      mergeIdx_succAbove b a hba k⟩
  · intro c _
    rw [map_add, map_one, eDiagPullback_smul, eDiagPullback_ePt]

lemma integral_eDelta_mul (b a : Fin (n + 1)) (hba : b < a) (x : EvenCohom g (n + 1)) :
    integral (eDelta b a * x) = integral (eDiagPullback b a hba x) := by
  rw [integral_eq, integral_eq, mul_val, eDelta_val, eDiagPullback_val]
  exact CurveCohomAlg.integral_delta_mul b a hba x.val

/-! ### 4. Diagonal Line-Bundle Integral and Exact Recursion -/

/-- First Chern class `∑_a (deg a) pt_a - ∑_{b < a} t(b, a) Δ_{b, a}` in `EvenCohom g n`. -/
def diagClass (g n : ℕ) (deg : Fin n → ℤ) (t : Fin n → Fin n → ℕ) : EvenCohom g n :=
  ∑ a : Fin n, (deg a : ℚ) • ePt a -
    ∑ b : Fin n, ∑ a : Fin n, if b < a then (t b a : ℚ) • eDelta b a else 0

lemma diagClass_eq (g n : ℕ) (deg : Fin n → ℤ) (t : Fin n → Fin n → ℕ) :
    diagClass g n deg t =
      ∑ a : Fin n, (deg a : ℚ) • ePt a -
        ∑ b : Fin n, ∑ a : Fin n, if b < a then (t b a : ℚ) • eDelta b a else 0 := rfl

lemma diagClass_hasMinDeg (g n : ℕ) (deg : Fin n → ℤ) (t : Fin n → Fin n → ℕ) :
    (diagClass g n deg t).HasMinDeg 2 := by
  unfold diagClass
  refine HasMinDeg.sub ?_ ?_
  · exact HasMinDeg.sum fun a _ => (hasMinDeg_ePt a).smul _
  · refine HasMinDeg.sum fun b _ => HasMinDeg.sum fun a _ => ?_
    split_ifs
    · exact (hasMinDeg_eDelta b a).smul _
    · exact HasMinDeg.zero 2

/-- Cohomological Euler characteristic `∫_{C^n} exp(diagClass g n deg t) · td(C^n)`. -/
def diagIntegral (g n : ℕ) (deg : Fin n → ℤ) (t : Fin n → Fin n → ℕ) : ℚ :=
  integral (expNilp (diagClass g n deg t) * todd g n)

lemma diagIntegral_eq (g n : ℕ) (deg : Fin n → ℤ) (t : Fin n → Fin n → ℕ) :
    diagIntegral g n deg t = integral (expNilp (diagClass g n deg t) * todd g n) := rfl

/-- Restricted factor degrees on `Δ_{b₀, a₀} ≅ C^n` for `L(deg, t')|_{Δ_{b₀, a₀}}`. -/
def restrictDeg (g : ℕ) (b₀ a₀ : Fin (n + 1)) (hba : b₀ < a₀)
    (deg : Fin (n + 1) → ℤ) (t' : Fin (n + 1) → Fin (n + 1) → ℕ) (k : Fin n) : ℤ :=
  if k = ⟨b₀.1, by omega⟩ then
    deg b₀ + deg a₀ + (t' b₀ a₀ : ℤ) * (2 * (g : ℤ) - 2)
  else
    deg (a₀.succAbove k)

lemma restrictDeg_eq (g : ℕ) (b₀ a₀ : Fin (n + 1)) (hba : b₀ < a₀)
    (deg : Fin (n + 1) → ℤ) (t' : Fin (n + 1) → Fin (n + 1) → ℕ) (k : Fin n) :
    restrictDeg g b₀ a₀ hba deg t' k =
      if k = ⟨b₀.1, by omega⟩ then
        deg b₀ + deg a₀ + (t' b₀ a₀ : ℤ) * (2 * (g : ℤ) - 2)
      else
        deg (a₀.succAbove k) := rfl

/-- Restricted diagonal multiplicities on `Δ_{b₀, a₀} ≅ C^n` for `L(deg, t')`. -/
def restrictMult (b₀ a₀ : Fin (n + 1)) (hba : b₀ < a₀)
    (t' : Fin (n + 1) → Fin (n + 1) → ℕ) (i j : Fin n) : ℕ :=
  ∑ b : Fin (n + 1), ∑ a : Fin (n + 1),
    if b < a ∧ min (mergeIdx b₀ a₀ hba b) (mergeIdx b₀ a₀ hba a) = i ∧
        max (mergeIdx b₀ a₀ hba b) (mergeIdx b₀ a₀ hba a) = j
    then t' b a else 0

lemma restrictMult_eq (b₀ a₀ : Fin (n + 1)) (hba : b₀ < a₀)
    (t' : Fin (n + 1) → Fin (n + 1) → ℕ) (i j : Fin n) :
    restrictMult b₀ a₀ hba t' i j =
      ∑ b : Fin (n + 1), ∑ a : Fin (n + 1),
        if b < a ∧ min (mergeIdx b₀ a₀ hba b) (mergeIdx b₀ a₀ hba a) = i ∧
            max (mergeIdx b₀ a₀ hba b) (mergeIdx b₀ a₀ hba a) = j
        then t' b a else 0 := rfl

lemma diagIntegral_zero_t (g n : ℕ) (deg : Fin n → ℤ) :
    diagIntegral g n deg (fun _ _ => 0) =
      ∏ a : Fin n, ((deg a : ℚ) + 1 - (g : ℚ)) := by
  unfold diagIntegral diagClass
  have hzero : ∑ b : Fin n, ∑ a : Fin n,
      (if b < a then ((0 : ℕ) : ℚ) • eDelta (g := g) b a else 0) = 0 := by
    refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun a _ => ?_
    split_ifs <;> simp
  rw [hzero, sub_zero, expNilp_sum Finset.univ _ (fun a _ => (hasMinDeg_ePt a).smul _),
    todd_eq, ← Finset.prod_mul_distrib]
  have hfac : ∀ a : Fin n,
      expNilp ((deg a : ℚ) • ePt (g := g) a) * (1 + (1 - (g : ℚ)) • ePt a) =
        1 + ((deg a : ℚ) + 1 - (g : ℚ)) • ePt a := by
    intro a
    rw [expNilp_smul_ePt]
    calc
      (1 + (deg a : ℚ) • ePt a) * (1 + (1 - (g : ℚ)) • ePt a)
          = 1 + (deg a : ℚ) • ePt a + (1 - (g : ℚ)) • ePt a +
              ((deg a : ℚ) * (1 - (g : ℚ))) • (ePt a * ePt a) := by
            rw [add_mul, mul_add, mul_add, one_mul, mul_one, smul_mul_smul_comm]
            ring
      _ = 1 + ((deg a : ℚ) + 1 - (g : ℚ)) • ePt a := by
            rw [ePt_sq, smul_zero, add_zero, add_assoc, ← add_smul]
            congr 2; ring
  rw [Finset.prod_congr rfl fun a _ => hfac a]
  exact integral_prod_one_add_ePt (fun a => (deg a : ℚ) + 1 - (g : ℚ))

private lemma eDiagPullback_diagClass (g : ℕ) (b₀ a₀ : Fin (n + 1)) (hba : b₀ < a₀)
    (deg : Fin (n + 1) → ℤ) (t' : Fin (n + 1) → Fin (n + 1) → ℕ) :
    eDiagPullback b₀ a₀ hba (diagClass g (n + 1) deg t') =
      diagClass g n (restrictDeg g b₀ a₀ hba deg t') (restrictMult b₀ a₀ hba t') := by
  set b' : Fin n := ⟨b₀.1, by omega⟩
  have hb' : a₀.succAbove b' = b₀ := by
    rw [Fin.succAbove_of_castSucc_lt a₀ b' hba]; exact Fin.ext rfl
  unfold diagClass
  rw [map_sub, map_sum, map_sum]
  -- Pull back the `pt` sum.
  have hpt_sum : ∑ a : Fin (n + 1), eDiagPullback b₀ a₀ hba ((deg a : ℚ) • ePt (g := g) a) =
      ((deg b₀ : ℚ) + (deg a₀ : ℚ)) • ePt b' +
        ∑ k ∈ Finset.univ.erase b', (deg (a₀.succAbove k) : ℚ) • ePt k := by
    rw [Fin.sum_univ_succAbove _ a₀, eDiagPullback_smul, eDiagPullback_ePt, mergeIdx_right,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ b')]
    have hrest : ∑ k ∈ Finset.univ.erase b',
        eDiagPullback b₀ a₀ hba ((deg (a₀.succAbove k) : ℚ) • ePt (g := g) (a₀.succAbove k)) =
        ∑ k ∈ Finset.univ.erase b', (deg (a₀.succAbove k) : ℚ) • ePt k := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [eDiagPullback_smul, eDiagPullback_ePt, mergeIdx_succAbove]
    rw [hrest, eDiagPullback_smul, eDiagPullback_ePt, mergeIdx_succAbove, hb', ← add_assoc,
      ← add_smul, add_comm (deg a₀ : ℚ)]
  -- Split the `delta` double sum into `(b₀, a₀)` and `(b, a) ≠ (b₀, a₀)`.
  have hdel_split :
      ∑ b : Fin (n + 1), eDiagPullback b₀ a₀ hba
        (∑ a : Fin (n + 1), if b < a then (t' b a : ℚ) • eDelta (g := g) b a else 0) =
      ((t' b₀ a₀ : ℚ) * (2 - 2 * (g : ℚ))) • ePt b' +
        ∑ b : Fin (n + 1), ∑ a : Fin (n + 1),
          if b < a ∧ (b, a) ≠ (b₀, a₀) then
            (t' b a : ℚ) • eDelta (mergeIdx b₀ a₀ hba b) (mergeIdx b₀ a₀ hba a)
          else 0 := by
    have hrewrite : ∀ b : Fin (n + 1),
        eDiagPullback b₀ a₀ hba
          (∑ a : Fin (n + 1), if b < a then (t' b a : ℚ) • eDelta (g := g) b a else 0) =
        ∑ a : Fin (n + 1),
          (if b = b₀ ∧ a = a₀ then
            ((t' b₀ a₀ : ℚ) * (2 - 2 * (g : ℚ))) • ePt b' else 0) +
          ∑ a : Fin (n + 1),
            if b < a ∧ (b, a) ≠ (b₀, a₀) then
              (t' b a : ℚ) • eDelta (mergeIdx b₀ a₀ hba b) (mergeIdx b₀ a₀ hba a)
            else 0 := by
      intro b
      rw [map_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases hpair : b = b₀ ∧ a = a₀
      · rcases hpair with ⟨rfl, rfl⟩
        simp only [hba, and_self, ne_eq, not_true_eq_false, and_false, ↓reduceIte, add_zero,
          eDiagPullback_smul, eDiagPullback_eDelta_self, smul_smul, b']
      · have hne_pair : (b, a) ≠ (b₀, a₀) := fun h =>
          hpair ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
        rw [ite_eq_right_iff.mpr fun h => (hpair h).elim, zero_add]
        by_cases hlt : b < a
        · simp only [hlt, hne_pair, ne_eq, not_false_eq_true, and_self, ↓reduceIte,
            eDiagPullback_smul,
            eDiagPullback_eDelta_ne b₀ a₀ hba (mergeIdx_ne_of_lt_of_ne hba hlt hne_pair)]
        · rw [ite_eq_right_iff.mpr fun h => (hlt h).elim,
            ite_eq_right_iff.mpr fun h => (hlt h.1).elim, map_zero]
    rw [Finset.sum_congr rfl fun b _ => hrewrite b, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single b₀]
    · rw [Finset.sum_eq_single a₀]
      · simp
      · intro a _ ha; simp [ha]
      · intro ha; exact (ha (Finset.mem_univ a₀)).elim
    · intro b _ hb
      refine Finset.sum_eq_zero fun a _ => ?_
      simp [hb]
    · intro hb; exact (hb (Finset.mem_univ b₀)).elim
  -- Regroup the off-diagonal sum by `(min (merge b) (merge a), max (merge b) (merge a))`.
  have hdel_regroup :
      ∑ b : Fin (n + 1), ∑ a : Fin (n + 1),
        (if b < a ∧ (b, a) ≠ (b₀, a₀) then
          (t' b a : ℚ) • eDelta (g := g) (mergeIdx b₀ a₀ hba b) (mergeIdx b₀ a₀ hba a)
        else 0) =
      ∑ i : Fin n, ∑ j : Fin n,
        if i < j then (restrictMult b₀ a₀ hba t' i j : ℚ) • eDelta i j else 0 := by
    have hrhs_expand : ∀ i j : Fin n,
        (if i < j then (restrictMult b₀ a₀ hba t' i j : ℚ) • eDelta (g := g) i j else 0) =
        ∑ b : Fin (n + 1), ∑ a : Fin (n + 1),
          if i < j ∧ b < a ∧ min (mergeIdx b₀ a₀ hba b) (mergeIdx b₀ a₀ hba a) = i ∧
              max (mergeIdx b₀ a₀ hba b) (mergeIdx b₀ a₀ hba a) = j
          then (t' b a : ℚ) • eDelta i j else 0 := by
      intro i j
      by_cases hij : i < j
      · simp only [hij, true_and, ↓reduceIte, restrictMult, Nat.cast_sum, Finset.sum_smul]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
        split_ifs <;> simp
      · rw [ite_eq_right_iff.mpr fun h => (hij h).elim]
        symm
        refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun a _ => ?_
        rw [ite_eq_right_iff.mpr fun h => (hij h.1).elim]
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hrhs_expand i j]
    -- Swap `(i, j)` with `(b, a)` sums on the RHS.
    conv_rhs =>
      arg 2; ext i; rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    conv_rhs =>
      arg 2; ext b; arg 2; ext i; rw [Finset.sum_comm]
    conv_rhs =>
      arg 2; ext b; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
    set m₁ : Fin n := mergeIdx b₀ a₀ hba b
    set m₂ : Fin n := mergeIdx b₀ a₀ hba a
    by_cases hcond : b < a ∧ (b, a) ≠ (b₀, a₀)
    · have hne : m₁ ≠ m₂ := mergeIdx_ne_of_lt_of_ne hba hcond.1 hcond.2
      have hlt_mm : min m₁ m₂ < max m₁ m₂ := lt_of_le_of_ne min_le_max (by
        intro h
        have h1 : m₁ ≤ m₂ := le_trans (h.symm ▸ le_max_left m₁ m₂) (min_le_right m₁ m₂)
        have h2 : m₂ ≤ m₁ := le_trans (h.symm ▸ le_max_right m₁ m₂) (min_le_left m₁ m₂)
        exact hne (le_antisymm h1 h2))
      have hdel_mm : eDelta (g := g) m₁ m₂ = eDelta (min m₁ m₂) (max m₁ m₂) := by
        rcases le_total m₁ m₂ with hle | hle
        · rw [min_eq_left hle, max_eq_right hle]
        · rw [min_eq_right hle, max_eq_left hle, eDelta_symm hne]
      rw [ite_eq_left_iff.mpr fun h => (h hcond).elim, hdel_mm]
      symm
      rw [Finset.sum_eq_single (min m₁ m₂)]
      · rw [Finset.sum_eq_single (max m₁ m₂)]
        · simp [hlt_mm, hcond.1]
        · intro j _ hj; rw [ite_eq_right_iff.mpr fun h => (hj h.2.2.2.symm).elim]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro i _ hi
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [ite_eq_right_iff.mpr fun h => (hi h.2.2.1.symm).elim]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · rw [ite_eq_right_iff.mpr fun h => (hcond h).elim]
      symm
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      refine ite_eq_right_iff.mpr fun h => False.elim ?_
      rcases h with ⟨hij, hlt, hmin, hmax⟩
      have heq_pair : (b, a) = (b₀, a₀) := by
        by_contra hne_p; exact hcond ⟨hlt, hne_p⟩
      rcases Prod.mk.inj heq_pair with ⟨rfl, rfl⟩
      have hm : m₁ = m₂ := by simp [m₁, m₂, mergeIdx_left, mergeIdx_right]
      rw [hm, min_self] at hmin
      rw [hm, max_self] at hmax
      rw [← hmin, ← hmax] at hij
      exact lt_irrefl _ hij
  -- Assemble the `pt` sum and `delta` sum to match `diagClass`.
  rw [hpt_sum, hdel_split, hdel_regroup]
  have hpt_rhs : ∑ k : Fin n, (restrictDeg g b₀ a₀ hba deg t' k : ℚ) • ePt (g := g) k =
      ((deg b₀ : ℚ) + (deg a₀ : ℚ) -
        (t' b₀ a₀ : ℚ) * (2 - 2 * (g : ℚ))) • ePt b' +
        ∑ k ∈ Finset.univ.erase b', (deg (a₀.succAbove k) : ℚ) • ePt k := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ b')]
    congr 1
    · simp only [restrictDeg, b', ↓reduceIte, Int.cast_add, Int.cast_mul, Int.cast_natCast,
        Int.cast_sub, Int.cast_ofNat]
      congr 1; ring
    · refine Finset.sum_congr rfl fun k hk => ?_
      have hne : k ≠ b' := (Finset.mem_erase.mp hk).1
      simp [restrictDeg, b', hne]
  rw [hpt_rhs, sub_smul]
  ring

lemma diagIntegral_step (g : ℕ) (b₀ a₀ : Fin (n + 1)) (hba : b₀ < a₀)
    (deg : Fin (n + 1) → ℤ) (t t' : Fin (n + 1) → Fin (n + 1) → ℕ)
    (hstep : t b₀ a₀ = t' b₀ a₀ + 1)
    (hother : ∀ b a : Fin (n + 1), (b, a) ≠ (b₀, a₀) → t b a = t' b a) :
    diagIntegral g (n + 1) deg t =
      diagIntegral g (n + 1) deg t' -
        diagIntegral g n (restrictDeg g b₀ a₀ hba deg t') (restrictMult b₀ a₀ hba t') := by
  have hba_ne : b₀ ≠ a₀ := ne_of_lt hba
  have hclass : diagClass g (n + 1) deg t =
      diagClass g (n + 1) deg t' + (-1 : ℚ) • eDelta b₀ a₀ := by
    unfold diagClass
    have hdiff :
        (∑ b : Fin (n + 1), ∑ a : Fin (n + 1),
          if b < a then (t b a : ℚ) • eDelta (g := g) b a else 0) =
        (∑ b : Fin (n + 1), ∑ a : Fin (n + 1),
          if b < a then (t' b a : ℚ) • eDelta (g := g) b a else 0) +
        eDelta b₀ a₀ := by
      have hterm : ∀ b a : Fin (n + 1),
          (if b < a then (t b a : ℚ) • eDelta (g := g) b a else 0) =
          (if b < a then (t' b a : ℚ) • eDelta (g := g) b a else 0) +
          (if b = b₀ ∧ a = a₀ then eDelta (g := g) b₀ a₀ else 0) := by
        intro b a
        by_cases hpair : b = b₀ ∧ a = a₀
        · rcases hpair with ⟨rfl, rfl⟩
          simp only [hba, and_self, ↓reduceIte, hstep, Nat.cast_add, Nat.cast_one, add_smul,
            one_smul]
        · have hne : (b, a) ≠ (b₀, a₀) := fun h =>
            hpair ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
          rw [ite_eq_right_iff.mpr fun h => (hpair h).elim, add_zero, hother b a hne]
      simp_rw [hterm, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single b₀]
      · rw [Finset.sum_eq_single a₀]
        · simp
        · intro a _ ha; simp [ha]
        · intro ha; exact (ha (Finset.mem_univ a₀)).elim
      · intro b _ hb
        refine Finset.sum_eq_zero fun a _ => ?_
        simp [hb]
      · intro hb; exact (hb (Finset.mem_univ b₀)).elim
    rw [hdiff, neg_one_smul]
    ring
  -- Core identity: `(exp(-Δ_{b₀, a₀}) - 1) · (1 + (1 - g) pt_{a₀}) = -Δ_{b₀, a₀}`.
  have hfactor : (expNilp ((-1 : ℚ) • eDelta (g := g) b₀ a₀) - 1) *
      (1 + (1 - (g : ℚ)) • ePt a₀) = -eDelta b₀ a₀ := by
    rw [expNilp_smul_eDelta (-1) hba_ne]
    have hsub : 1 + (-1 : ℚ) • eDelta (g := g) b₀ a₀ +
        ((-1 : ℚ) ^ 2 * (1 - (g : ℚ))) • (ePt b₀ * ePt a₀) - 1 =
        -eDelta b₀ a₀ + (1 - (g : ℚ)) • (ePt b₀ * ePt a₀) := by
      have hsq : (-1 : ℚ) ^ 2 * (1 - (g : ℚ)) = 1 - (g : ℚ) := by ring
      rw [hsq, neg_one_smul]
      ring
    rw [hsub, add_mul, mul_add, mul_add, mul_one, mul_one, neg_mul, smul_mul_smul_comm,
      mul_smul_comm, eDelta_mul_ePt_right hba_ne, mul_assoc (ePt b₀), ePt_sq, mul_zero,
      smul_zero, add_zero]
    ring
  have htodd_split : todd g (n + 1) =
      (1 + (1 - (g : ℚ)) • ePt a₀) *
        ∏ c ∈ Finset.univ.erase a₀, (1 + (1 - (g : ℚ)) • ePt c) := by
    rw [todd_eq, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a₀)]
  have hdiff_int : diagIntegral g (n + 1) deg t - diagIntegral g (n + 1) deg t' =
      -diagIntegral g n (restrictDeg g b₀ a₀ hba deg t') (restrictMult b₀ a₀ hba t') := by
    unfold diagIntegral
    rw [← integral_sub, ← sub_mul, hclass,
      expNilp_add (diagClass_hasMinDeg g (n + 1) deg t')
        ((hasMinDeg_eDelta b₀ a₀).smul (-1))]
    have hmul_eq :
        (expNilp (diagClass g (n + 1) deg t') * expNilp ((-1 : ℚ) • eDelta b₀ a₀) -
          expNilp (diagClass g (n + 1) deg t')) * todd g (n + 1) =
        -(eDelta b₀ a₀ * (expNilp (diagClass g (n + 1) deg t') *
          ∏ c ∈ Finset.univ.erase a₀, (1 + (1 - (g : ℚ)) • ePt c))) := by
      calc
        _ = expNilp (diagClass g (n + 1) deg t') *
              ((expNilp ((-1 : ℚ) • eDelta b₀ a₀) - 1) * todd g (n + 1)) := by ring
        _ = expNilp (diagClass g (n + 1) deg t') *
              (((expNilp ((-1 : ℚ) • eDelta b₀ a₀) - 1) *
                (1 + (1 - (g : ℚ)) • ePt a₀)) *
                ∏ c ∈ Finset.univ.erase a₀, (1 + (1 - (g : ℚ)) • ePt c)) := by
              rw [htodd_split, mul_assoc]
        _ = -(eDelta b₀ a₀ * (expNilp (diagClass g (n + 1) deg t') *
              ∏ c ∈ Finset.univ.erase a₀, (1 + (1 - (g : ℚ)) • ePt c))) := by
              rw [hfactor]; ring
    rw [hmul_eq, integral_neg, integral_eDelta_mul b₀ a₀ hba, map_mul,
      eDiagPullback_expNilp b₀ a₀ hba (diagClass_hasMinDeg g (n + 1) deg t'),
      eDiagPullback_diagClass g b₀ a₀ hba deg t', eDiagPullback_todd_erase b₀ a₀ hba]
  linarith

end EvenCohom

end

end AlgebraicGeometry.BrillNoetherFormula
