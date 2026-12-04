module

public import PaperLib.AlgebraicGeometry.Singularity.Surface.StarShaped

/-!
# Central-Weight Cycle Euler Differences on Seifert Star-Shaped Resolution Graphs

Pure (standard Lean axioms) computation of the cycle Euler difference
$\chi(L(c_\ell)) - \chi(L(c_\ell) - D_{c_\ell})$ on any negative-definite Seifert star-shaped
resolution graph $S = (b_0, g; \{(\alpha_j, \omega_j)\}_{j=1}^\nu)$ at the central-cycle
threshold $c_\ell = (\ell - \mathfrak{r}) / \alpha$ ($\ell \in \mathbb{Z}$):
\[
  \chi(L(c_\ell)) - \chi(L(c_\ell) - D_{c_\ell})
  = 1 - g + \ell b_0 - \sum_{j=1}^\nu \left\lceil \frac{\ell \omega_j}{\alpha_j} \right\rceil.
\]

## Main declarations

* `PaperLib.SurfaceSingularity.SeifertStarGraph.centralWeightCycle`: rational cycle
  $Z_K + c_\ell F$ with $c_\ell = (\ell - \mathfrak{r}) / \alpha$.
* `PaperLib.SurfaceSingularity.SeifertStarGraph.centralWeightJumpDivisor`: integral jumping divisor
  $D_{c_\ell}$ supported where $(Z_K + c_\ell F)_v \in \mathbb{Z}$.
* `PaperLib.SurfaceSingularity.SeifertStarGraph.centralWeightCycleEuler_sub`: exact closed form
  $\chi(\lfloor Z_K + c_\ell F \rfloor) - \chi(\lfloor Z_K + c_\ell F \rfloor - D_{c_\ell})
  = 1 - g + \ell b_0 - \sum_{j=1}^\nu \lceil \ell \omega_j / \alpha_j \rceil$ for all
  $\ell \in \mathbb{Z}$.
* `PaperLib.SurfaceSingularity.exists_centralWeightCycleEuler_witnesses`: concrete evaluations on
  the Brieskorn $E_8$ ($g = 0$) and Laufer ($g = 1$) star-shaped graphs.
-/

public section

open AlgebraicGeometry

namespace PaperLib.SurfaceSingularity

namespace SeifertStarGraph

section CentralWeightCycle

variable {ν : ℕ} (S : SeifertStarGraph ν)

/-- The rational threshold cycle `Z_K + c_ℓ F` on `S.resolutionGraph`, where
`c_ℓ = (ℓ - 𝔯) / α` and `F = S.centralCycle`. -/
noncomputable def centralWeightCycle (ℓ : ℤ) : SeifertStarVertex S.legLen → ℚ :=
  S.resolutionGraph.canonicalCycle +
    (((ℓ : ℚ) - S.logDiscrepancyNeg) / (S.alphaLcm : ℚ)) • ofCycle S.centralCycle

theorem centralWeightCycle_def (ℓ : ℤ) :
    centralWeightCycle S ℓ =
      S.resolutionGraph.canonicalCycle +
        (((ℓ : ℚ) - S.logDiscrepancyNeg) / (S.alphaLcm : ℚ)) • ofCycle S.centralCycle := by rfl

/-- At the central vertex `v₀`, `(Z_K + c_ℓ F)_{v₀} = 1 + ℓ`. -/
@[simp] theorem centralWeightCycle_apply_central (ℓ : ℤ) :
    centralWeightCycle S ℓ S.centralVertex = 1 + (ℓ : ℚ) := by
  rw [centralWeightCycle_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    S.canonicalCycle_apply_central, ofCycle_apply, S.centralCycle_apply_central,
    Int.cast_natCast]
  have hα : (S.alphaLcm : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr S.alphaLcm_pos.ne'
  rw [div_mul_cancel₀ _ hα]
  ring

/-- On leg `j` at position `k`, `(Z_K + c_ℓ F)_{j, k} = 1 + (ℓ q_{k+1} - p_k) / α_j`. -/
theorem centralWeightCycle_apply_leg (ℓ : ℤ) (j : Fin ν) (k : Fin (S.legLen j)) :
    centralWeightCycle S ℓ (some ⟨j, k⟩) =
      1 + ((ℓ : ℚ) * (TauCeti.minusContinuant ((S.legExpand j).drop (k.1 + 1)) : ℚ) -
          (TauCeti.minusContinuant ((S.legExpand j).take k.1) : ℚ)) / (S.α j : ℚ) := by
  rw [centralWeightCycle_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    S.canonicalCycle_apply_leg j k, ofCycle_apply, S.centralCycle_apply_leg j k,
    Int.cast_mul, Int.cast_natCast]
  have hαL : (S.alphaLcm : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr S.alphaLcm_pos.ne'
  have hαj : (S.α j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (S.α_pos j).ne'
  rw [Nat.cast_div (S.dvd_alphaLcm j) hαj]
  field_simp
  ring

/-- The integral jumping divisor `D_{c_ℓ}` supported where `(Z_K + c_ℓ F)_v ∈ ℤ`. -/
noncomputable def centralWeightJumpDivisor (ℓ : ℤ) :
    ExceptionalCycle (SeifertStarVertex S.legLen) := by
  classical
  exact reducedCycle (Finset.univ.filter fun v ↦ ∃ m : ℤ, centralWeightCycle S ℓ v = m)

theorem centralWeightJumpDivisor_def (ℓ : ℤ) :
    centralWeightJumpDivisor S ℓ =
      @reducedCycle (SeifertStarVertex S.legLen) _
        (@Finset.filter (SeifertStarVertex S.legLen)
          (fun v ↦ ∃ m : ℤ, centralWeightCycle S ℓ v = m)
          (Classical.decPred _) Finset.univ) := by rfl

/-- Membership characterization for `centralWeightJumpDivisor S ℓ`: coordinate is `1` iff
`(Z_K + c_ℓ F)_v ∈ ℤ`, and `0` otherwise. -/
theorem centralWeightJumpDivisor_apply (ℓ : ℤ) (v : SeifertStarVertex S.legLen) :
    centralWeightJumpDivisor S ℓ v =
      @ite ℤ (∃ m : ℤ, centralWeightCycle S ℓ v = m) (Classical.propDecidable _) 1 0 := by
  classical
  rw [centralWeightJumpDivisor_def, reducedCycle_apply]
  by_cases h : ∃ m : ℤ, centralWeightCycle S ℓ v = m
  · have hm : v ∈ @Finset.filter (SeifertStarVertex S.legLen)
        (fun v ↦ ∃ m : ℤ, centralWeightCycle S ℓ v = m)
        (Classical.decPred _) Finset.univ := by
      rw [@Finset.mem_filter]
      exact ⟨Finset.mem_univ v, h⟩
    rw [@ite_eq_left (hc := hm),
      @ite_eq_left (h := Classical.propDecidable _) (hc := h)]
  · have hm : v ∉ @Finset.filter (SeifertStarVertex S.legLen)
        (fun v ↦ ∃ m : ℤ, centralWeightCycle S ℓ v = m)
        (Classical.decPred _) Finset.univ := by
      rw [@Finset.mem_filter]
      exact fun ⟨_, hh⟩ ↦ h hh
    rw [@ite_eq_right (hnc := hm),
      @ite_eq_right (h := Classical.propDecidable _) (hnc := h)]

@[simp] theorem centralWeightJumpDivisor_apply_central (ℓ : ℤ) :
    centralWeightJumpDivisor S ℓ S.centralVertex = 1 := by
  classical
  rw [centralWeightJumpDivisor_apply]
  have h : ∃ m : ℤ, centralWeightCycle S ℓ S.centralVertex = m :=
    ⟨1 + ℓ, by rw [centralWeightCycle_apply_central S]; push_cast; rfl⟩
  rw [@ite_eq_left (h := Classical.propDecidable _) (hc := h)]

end CentralWeightCycle

section LegHelpers

private lemma minusContinuant_drop_recurrence (l : List ℤ) {k : ℕ} (hk : k < l.length) :
    TauCeti.minusContinuant (l.drop k) -
        l[k] * TauCeti.minusContinuant (l.drop (k + 1)) +
        (if k + 1 < l.length then TauCeti.minusContinuant (l.drop (k + 2)) else 0) = 0 := by
  by_cases h1 : k + 1 < l.length
  · rw [ite_eq_left h1, List.drop_eq_getElem_cons hk, List.drop_eq_getElem_cons h1,
      TauCeti.minusContinuant_cons_cons]
    ring
  · rw [ite_eq_right h1]
    have hdrop1 : l.drop (k + 1) = [] := List.drop_eq_nil_of_le (by omega)
    have hdrop0 : l.drop k = [l[k]] := by rw [List.drop_eq_getElem_cons hk, hdrop1]
    rw [hdrop0, hdrop1, TauCeti.minusContinuant_singleton, TauCeti.minusContinuant_nil]
    ring

private lemma minusContinuant_take_recurrence (l : List ℤ) {k : ℕ} (hk : k < l.length) :
    (if k = 0 then 0 else TauCeti.minusContinuant (l.take (k - 1))) -
        l[k] * TauCeti.minusContinuant (l.take k) +
        TauCeti.minusContinuant (l.take (k + 1)) = 0 := by
  by_cases h0 : k = 0
  · subst h0
    have htake1 : l.take 1 = [l[0]] := by
      cases l with
      | nil => simp at hk
      | cons a rest => simp
    simp [htake1]
  · rw [ite_eq_right h0]
    have hrev1 : (l.take (k + 1)).reverse = l[k] :: (l.take k).reverse := by
      rw [List.take_succ_eq_append_getElem hk, List.reverse_append, List.reverse_singleton,
        List.singleton_append]
    have hk1 : k - 1 < l.length := by omega
    have htakek : l.take k = l.take (k - 1) ++ [l[k - 1]] := by
      have heq : k = (k - 1) + 1 := by omega
      conv_lhs => rw [heq]
      exact List.take_succ_eq_append_getElem hk1
    have hrev0 : (l.take k).reverse = l[k - 1] :: (l.take (k - 1)).reverse := by
      rw [htakek, List.reverse_append, List.reverse_singleton, List.singleton_append]
    rw [← TauCeti.minusContinuant_reverse (l.take (k + 1)), hrev1,
      ← TauCeti.minusContinuant_reverse (l.take k), hrev0,
      TauCeti.minusContinuant_cons_cons, TauCeti.minusContinuant_reverse]
    ring

private noncomputable def legRatio {ν : ℕ} (S : SeifertStarGraph ν) (ℓ : ℤ) (j : Fin ν)
    (k : ℕ) : ℚ :=
  ((ℓ : ℚ) * (TauCeti.minusContinuant ((S.legExpand j).drop (k + 1)) : ℚ) -
    (TauCeti.minusContinuant ((S.legExpand j).take k) : ℚ)) / (S.α j : ℚ)

private lemma legRatio_zero {ν : ℕ} (S : SeifertStarGraph ν) (ℓ : ℤ) (j : Fin ν) :
    legRatio S ℓ j 0 = ((ℓ : ℚ) * (S.ω j : ℚ) - 1) / (S.α j : ℚ) := by
  simp only [legRatio, zero_add, List.drop_one, List.take_zero, TauCeti.minusContinuant_nil,
    Int.cast_one]
  rw [S.minusContinuant_tail_legExpand j, Int.cast_natCast]

private lemma legRatio_recurrence {ν : ℕ} (S : SeifertStarGraph ν) (ℓ : ℤ) (j : Fin ν)
    {k : ℕ} (hk : k < S.legLen j) :
    (if k = 0 then (ℓ : ℚ) else legRatio S ℓ j (k - 1)) -
        ((S.legExpand j)[k]'(S.length_legExpand j ▸ hk) : ℚ) * legRatio S ℓ j k +
        (if k + 1 < S.legLen j then legRatio S ℓ j (k + 1) else -1) = 0 := by
  have hαj : (S.α j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (S.α_pos j).ne'
  have hk' : k < (S.legExpand j).length := S.length_legExpand j ▸ hk
  have hdrop := congrArg (Int.cast : ℤ → ℚ) (minusContinuant_drop_recurrence (S.legExpand j) hk')
  have htake := congrArg (Int.cast : ℤ → ℚ) (minusContinuant_take_recurrence (S.legExpand j) hk')
  simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, apply_ite (Int.cast : ℤ → ℚ),
    Int.cast_zero] at hdrop htake
  rw [S.length_legExpand j] at hdrop
  have hleft :
      (if k = 0 then (ℓ : ℚ) else legRatio S ℓ j (k - 1)) =
      ((ℓ : ℚ) * (TauCeti.minusContinuant ((S.legExpand j).drop k) : ℚ) -
        (if k = 0 then 0 else
          (TauCeti.minusContinuant ((S.legExpand j).take (k - 1)) : ℚ))) / (S.α j : ℚ) := by
    by_cases h0 : k = 0
    · subst h0
      rw [ite_eq_left rfl, ite_eq_left rfl, List.drop_zero, S.minusContinuant_legExpand j,
        Int.cast_natCast, sub_zero, mul_div_cancel_right₀ _ hαj]
    · rw [ite_eq_right h0, ite_eq_right h0, legRatio, Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)]
  have hright :
      (if k + 1 < S.legLen j then legRatio S ℓ j (k + 1) else -1) =
      ((ℓ : ℚ) * (if k + 1 < S.legLen j then
          (TauCeti.minusContinuant ((S.legExpand j).drop (k + 2)) : ℚ) else 0) -
        (TauCeti.minusContinuant ((S.legExpand j).take (k + 1)) : ℚ)) / (S.α j : ℚ) := by
    by_cases h1 : k + 1 < S.legLen j
    · rw [ite_eq_left h1, ite_eq_left h1, legRatio]
    · rw [ite_eq_right h1, ite_eq_right h1,
        List.take_of_length_le (by rw [S.length_legExpand j]; omega),
        S.minusContinuant_legExpand j, Int.cast_natCast]
      field_simp
      ring
  rw [hleft, hright, legRatio]
  set q0 : ℚ := (TauCeti.minusContinuant ((S.legExpand j).drop k) : ℚ)
  set q1 : ℚ := (TauCeti.minusContinuant ((S.legExpand j).drop (k + 1)) : ℚ)
  set q2 : ℚ :=
    if k + 1 < S.legLen j then (TauCeti.minusContinuant ((S.legExpand j).drop (k + 2)) : ℚ)
    else 0
  set p0 : ℚ :=
    if k = 0 then 0 else (TauCeti.minusContinuant ((S.legExpand j).take (k - 1)) : ℚ)
  set p1 : ℚ := (TauCeti.minusContinuant ((S.legExpand j).take k) : ℚ)
  set p2 : ℚ := (TauCeti.minusContinuant ((S.legExpand j).take (k + 1)) : ℚ)
  set bk : ℚ := ((S.legExpand j)[k]'hk' : ℚ)
  have hnum : (ℓ : ℚ) * q0 - p0 - bk * ((ℓ : ℚ) * q1 - p1) + ((ℓ : ℚ) * q2 - p2) =
      (ℓ : ℚ) * (q0 - bk * q1 + q2) - (p0 - bk * p1 + p2) := by ring
  calc ((ℓ : ℚ) * q0 - p0) / (S.α j : ℚ) - bk * (((ℓ : ℚ) * q1 - p1) / (S.α j : ℚ)) +
        ((ℓ : ℚ) * q2 - p2) / (S.α j : ℚ)
      = ((ℓ : ℚ) * q0 - p0 - bk * ((ℓ : ℚ) * q1 - p1) + ((ℓ : ℚ) * q2 - p2)) /
          (S.α j : ℚ) := by field_simp
    _ = ((ℓ : ℚ) * (q0 - bk * q1 + q2) - (p0 - bk * p1 + p2)) / (S.α j : ℚ) := by rw [hnum]
    _ = 0 := by rw [hdrop, htake, mul_zero, sub_zero, zero_div]

private lemma legRatio_forall_int_of_zero_int {ν : ℕ} (S : SeifertStarGraph ν) (ℓ : ℤ)
    (j : Fin ν) (h0 : ∃ m : ℤ, legRatio S ℓ j 0 = m) :
    ∀ k : ℕ, k < S.legLen j → ∃ m : ℤ, legRatio S ℓ j k = m := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases k with _ | k'
    · intro _; exact h0
    · intro hk1
      have hk : k' < S.legLen j := Nat.lt_of_succ_lt hk1
      obtain ⟨m1, hm1⟩ := ih k' (Nat.lt_succ_self k') hk
      have hrec := legRatio_recurrence S ℓ j hk
      rw [ite_eq_left hk1] at hrec
      have hmprev : ∃ m0 : ℤ, (if k' = 0 then (ℓ : ℚ) else legRatio S ℓ j (k' - 1)) = m0 := by
        by_cases hkz : k' = 0
        · exact ⟨ℓ, by simp [hkz]⟩
        · rw [ite_eq_right hkz]
          exact ih (k' - 1) (by omega) (by omega)
      obtain ⟨m0, hm0⟩ := hmprev
      refine ⟨(S.legExpand j)[k']'(S.length_legExpand j ▸ hk) * m1 - m0, ?_⟩
      push_cast
      rw [hm0, hm1] at hrec
      linarith

private lemma not_consecutive_int_of_zero_not_int {ν : ℕ} (S : SeifertStarGraph ν) (ℓ : ℤ)
    (j : Fin ν) (h0 : ¬ ∃ m : ℤ, legRatio S ℓ j 0 = m) :
    ∀ k : ℕ, k < S.legLen j →
      (∃ m1 : ℤ, legRatio S ℓ j k = m1) →
      (∃ m2 : ℤ, (if k + 1 < S.legLen j then legRatio S ℓ j (k + 1) else -1) = m2) → False := by
  intro k
  induction k with
  | zero =>
    intro _ hk _
    exact h0 hk
  | succ k ih =>
    intro hk1 ⟨m1, hm1⟩ ⟨m2, hm2⟩
    have hrec := legRatio_recurrence S ℓ j hk1
    rw [ite_eq_right (Nat.succ_ne_zero k), Nat.add_sub_cancel] at hrec
    have hprev : ∃ m0 : ℤ, legRatio S ℓ j k = m0 := by
      refine ⟨(S.legExpand j)[k + 1]'(S.length_legExpand j ▸ hk1) * m1 - m2, ?_⟩
      push_cast
      rw [hm1, hm2] at hrec
      linarith
    exact ih (Nat.lt_of_succ_lt hk1) hprev ⟨m1, by rw [ite_eq_left hk1]; exact hm1⟩

private lemma fract_sub_term_eq_neg_ceil {ℓ : ℤ} {ω α : ℕ} (hα : 0 < α) :
    -((ℓ : ℚ) * (ω : ℚ) + (α : ℚ) - 1) / (α : ℚ) +
        Int.fract (((ℓ : ℚ) * (ω : ℚ) - 1) / (α : ℚ)) =
      -⌈((ℓ : ℚ) * (ω : ℚ)) / (α : ℚ)⌉ := by
  set m : ℤ := ⌈((ℓ : ℚ) * (ω : ℚ)) / (α : ℚ)⌉
  have hα_pos : (0 : ℚ) < (α : ℚ) := Nat.cast_pos.mpr hα
  have hm_bounds := Int.ceil_lt_add_one (((ℓ : ℚ) * (ω : ℚ)) / (α : ℚ))
  have hm_le : ((ℓ : ℚ) * (ω : ℚ)) / (α : ℚ) ≤ (m : ℚ) := Int.le_ceil _
  have hltZ : (m - 1) * (α : ℤ) < ℓ * (ω : ℤ) := by
    have hq : ((m - 1 : ℤ) : ℚ) < ((ℓ : ℚ) * (ω : ℚ)) / (α : ℚ) := by
      push_cast; linarith
    have hmul : ((m - 1 : ℤ) : ℚ) * (α : ℚ) < (ℓ : ℚ) * (ω : ℚ) :=
      (lt_div_iff₀ hα_pos).mp hq
    exact_mod_cast hmul
  have hleZ : ℓ * (ω : ℤ) ≤ m * (α : ℤ) := by
    have hmul : (ℓ : ℚ) * (ω : ℚ) ≤ (m : ℚ) * (α : ℚ) := (div_le_iff₀ hα_pos).mp hm_le
    exact_mod_cast hmul
  have hloQ : ((m - 1 : ℤ) : ℚ) ≤ ((ℓ : ℚ) * (ω : ℚ) - 1) / (α : ℚ) := by
    rw [le_div_iff₀ hα_pos]
    have hleZ' : (m - 1) * (α : ℤ) ≤ ℓ * (ω : ℤ) - 1 := by omega
    exact_mod_cast hleZ'
  have hhiQ : ((ℓ : ℚ) * (ω : ℚ) - 1) / (α : ℚ) < ((m - 1 : ℤ) : ℚ) + 1 := by
    rw [div_lt_iff₀ hα_pos]
    have hmul_eq : ((m - 1 : ℤ) + 1) * (α : ℤ) = m * (α : ℤ) := by ring
    have hltZ' : ℓ * (ω : ℤ) - 1 < ((m - 1) + 1) * (α : ℤ) := by rw [hmul_eq]; omega
    exact_mod_cast hltZ'
  have hfl : ⌊((ℓ : ℚ) * (ω : ℚ) - 1) / (α : ℚ)⌋ = m - 1 :=
    Int.floor_eq_iff.mpr ⟨hloQ, hhiQ⟩
  rw [Int.fract, hfl]
  have hα_ne : (α : ℚ) ≠ 0 := hα_pos.ne'
  push_cast
  field_simp
  ring

private lemma fract_add_fract_eq_one_of_add_int {a b : ℚ} (ha : ¬ ∃ m : ℤ, a = m)
    (hab : ∃ m : ℤ, a + b = m) : Int.fract a + Int.fract b = 1 := by
  obtain ⟨m, hm⟩ := hab
  have ha0 : 0 < Int.fract a := by
    refine lt_of_le_of_ne (Int.fract_nonneg a) fun h0 ↦ ha ⟨⌊a⌋, ?_⟩
    have hfr := Int.floor_add_fract a
    linarith
  have hb_eq : b = (m : ℚ) - a := by linarith
  have hfl_b : ⌊b⌋ = m - ⌊a⌋ - 1 := by
    rw [hb_eq]
    refine Int.floor_eq_iff.mpr ⟨?_, ?_⟩
    · push_cast; linarith [Int.lt_floor_add_one a]
    · push_cast; linarith [Int.floor_add_fract a]
  rw [Int.fract, Int.fract, hfl_b]
  push_cast
  linarith

end LegHelpers

section EulerDifference

variable {ν : ℕ}

private noncomputable def legComponent {ν : ℕ} (S : SeifertStarGraph ν)
    (D : ExceptionalCycle (SeifertStarVertex S.legLen)) (j : Fin ν) :
    ExceptionalCycle (SeifertStarVertex S.legLen)
  | none => 0
  | some ⟨j', k⟩ => if j' = j then D (some ⟨j', k⟩) else 0

private lemma legComponent_apply_none {S : SeifertStarGraph ν}
    (D : ExceptionalCycle (SeifertStarVertex S.legLen)) (j : Fin ν) :
    legComponent S D j none = 0 := rfl

private lemma legComponent_apply_some {S : SeifertStarGraph ν}
    (D : ExceptionalCycle (SeifertStarVertex S.legLen)) (j j' : Fin ν) (k : Fin (S.legLen j')) :
    legComponent S D j (some ⟨j', k⟩) = if j' = j then D (some ⟨j', k⟩) else 0 := rfl

private lemma centralWeightJumpDivisor_eq_central_add_sum (S : SeifertStarGraph ν) (ℓ : ℤ) :
    centralWeightJumpDivisor S ℓ =
      basisCycle S.centralVertex +
        ∑ j : Fin ν, legComponent S (centralWeightJumpDivisor S ℓ) j := by
  ext v
  simp only [Pi.add_apply, Finset.sum_apply]
  cases v with
  | none =>
    rw [← S.centralVertex_def, centralWeightJumpDivisor_apply_central S, basisCycle_apply,
      ite_eq_left rfl]
    simp [S.centralVertex_def, legComponent]
  | some p =>
    rcases p with ⟨j, k⟩
    rw [basisCycle_apply, ite_eq_right (by simp [S.centralVertex_def]), zero_add,
      Finset.sum_eq_single j]
    · simp [legComponent]
    · intro j' _ hj'
      simp [legComponent, Ne.symm hj']
    · intro hmem; exact absurd (Finset.mem_univ j) hmem

private lemma inter_legComponent_legComponent {S : SeifertStarGraph ν}
    (D : ExceptionalCycle (SeifertStarVertex S.legLen)) {j₁ j₂ : Fin ν} (hne : j₁ ≠ j₂) :
    S.resolutionGraph.inter (legComponent S D j₁) (legComponent S D j₂) = 0 := by
  rw [ResolutionGraph.inter_def]
  refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v _ ↦ ?_
  cases u with
  | none => simp [legComponent]
  | some p =>
    rcases p with ⟨ju, ku⟩
    by_cases h1 : ju = j₁
    · subst h1
      cases v with
      | none => simp [legComponent]
      | some q =>
        rcases q with ⟨jv, kv⟩
        by_cases h2 : jv = j₂
        · subst h2
          have hne_pair : (⟨ju, ku⟩ : Σ j : Fin ν, Fin (S.legLen j)) ≠ ⟨jv, kv⟩ := fun h ↦
            hne (congrArg Sigma.fst h)
          have hne_v : (some ⟨ju, ku⟩ : SeifertStarVertex S.legLen) ≠ some ⟨jv, kv⟩ :=
            fun h ↦ hne_pair (Option.some.inj h)
          have hm : S.resolutionGraph.interMatrix (some ⟨ju, ku⟩) (some ⟨jv, kv⟩) = 0 := by
            rw [S.resolutionGraph_interMatrix_leg_ne]
            · simp [hne]
            · assumption
          simp [hm]
        · simp [legComponent, h2]
    · simp [legComponent, h1]

private lemma resolutionGraph_inter_sum_right {α ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : ResolutionGraph ι) (x : ExceptionalCycle ι) (s : Finset α)
    (f : α → ExceptionalCycle ι) :
    G.inter x (∑ a ∈ s, f a) = ∑ a ∈ s, G.inter x (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, G.inter_add_right, ih, Finset.sum_insert ha]

private lemma cycleEuler_sum_legComponent (S : SeifertStarGraph ν)
    (D : ExceptionalCycle (SeifertStarVertex S.legLen)) (s : Finset (Fin ν)) :
    S.resolutionGraph.cycleEuler (∑ j ∈ s, legComponent S D j) =
      ∑ j ∈ s, S.resolutionGraph.cycleEuler (legComponent S D j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, S.resolutionGraph.cycleEuler_add, Finset.sum_insert hj, ih,
      resolutionGraph_inter_sum_right]
    have hzero :
        ∑ j' ∈ s, S.resolutionGraph.inter (legComponent S D j) (legComponent S D j') = 0 :=
      Finset.sum_eq_zero fun j' hj' ↦
        inter_legComponent_legComponent D (fun h ↦ hj (h ▸ hj'))
    rw [hzero, sub_zero]

private lemma inter_basisCycle_central_legComponent (S : SeifertStarGraph ν)
    (D : ExceptionalCycle (SeifertStarVertex S.legLen)) (j : Fin ν) :
    S.resolutionGraph.inter (basisCycle S.centralVertex) (legComponent S D j) =
      D (some ⟨j, ⟨0, S.legLen_pos j⟩⟩) := by
  have hq :
      ((S.resolutionGraph.inter (basisCycle S.centralVertex) (legComponent S D j) : ℤ) : ℚ) =
        ((D (some ⟨j, ⟨0, S.legLen_pos j⟩⟩) : ℤ) : ℚ) := by
    rw [← S.resolutionGraph.interQ_ofCycle, S.resolutionGraph.interQ_symm,
      S.interQ_basisCycle_central, ofCycle_apply, legComponent_apply_none, Int.cast_zero,
      mul_zero, zero_add, Finset.sum_eq_single j]
    · simp [legComponent]
    · intro j' _ hj'
      rw [ofCycle_apply, legComponent_apply_some, ite_eq_right hj', Int.cast_zero]
    · intro hmem; exact absurd (Finset.mem_univ j) hmem
  exact Int.cast_injective hq

private lemma prefixLegSum_apply {S : SeifertStarGraph ν} {j : Fin ν} (m : ℕ)
    (k₀ : Fin (S.legLen j)) :
    (∑ k ∈ Finset.univ.filter (fun k : Fin (S.legLen j) ↦ k.1 < m),
        (basisCycle (some (⟨j, k⟩ : Σ j, Fin (S.legLen j))))) (some ⟨j, k₀⟩) =
      if k₀.1 < m then 1 else 0 := by
  rw [Finset.sum_apply]
  by_cases hk : k₀.1 < m
  · rw [ite_eq_left hk, Finset.sum_eq_single k₀]
    · simp
    · intro k' _ hk'
      rw [basisCycle_apply, ite_eq_right]
      intro heq
      exact hk' (eq_of_heq (Sigma.mk.inj_iff.mp (Option.some.inj heq)).2).symm
    · intro hmem
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ k₀, hk⟩) hmem
  · rw [ite_eq_right hk]
    refine Finset.sum_eq_zero fun k' hk' ↦ ?_
    rw [basisCycle_apply, ite_eq_right]
    intro heq
    have hk_eq : k₀ = k' := eq_of_heq (Sigma.mk.inj_iff.mp (Option.some.inj heq)).2
    exact hk (hk_eq ▸ (Finset.mem_filter.mp hk').2)

private lemma inter_basisCycle_leg_eq_of_prefix {S : SeifertStarGraph ν} {j : Fin ν} {m : ℕ}
    (hm_pos : 0 < m) (hm_lt : m < S.legLen j) :
    S.resolutionGraph.inter
        (∑ k ∈ Finset.univ.filter (fun k : Fin (S.legLen j) ↦ k.1 < m),
          basisCycle (some ⟨j, k⟩))
        (basisCycle (some ⟨j, ⟨m, hm_lt⟩⟩)) = 1 := by
  have hq : ((S.resolutionGraph.inter
        (∑ k ∈ Finset.univ.filter (fun k : Fin (S.legLen j) ↦ k.1 < m),
          basisCycle (some ⟨j, k⟩))
        (basisCycle (some ⟨j, ⟨m, hm_lt⟩⟩)) : ℤ) : ℚ) = 1 := by
    rw [← S.resolutionGraph.interQ_ofCycle, S.interQ_basisCycle_leg]
    let pref : ExceptionalCycle (SeifertStarVertex S.legLen) :=
      ∑ k ∈ Finset.univ.filter (fun k : Fin (S.legLen j) ↦ k.1 < m),
        basisCycle (some (⟨j, k⟩ : Σ j, Fin (S.legLen j)))
    change (if m = 0 then ofCycle pref none else
          ofCycle pref (some ⟨j, ⟨m - 1, by omega⟩⟩)) -
        ((S.legExpand j)[m]'(S.length_legExpand j ▸ hm_lt) : ℚ) *
          ofCycle pref (some ⟨j, ⟨m, hm_lt⟩⟩) +
        (if h1 : m + 1 < S.legLen j then ofCycle pref (some ⟨j, ⟨m + 1, h1⟩⟩) else 0) = 1
    have hnone :
        (if m = 0 then ofCycle pref none else ofCycle pref (some ⟨j, ⟨m - 1, by omega⟩⟩)) = 1 := by
      rw [ite_eq_right hm_pos.ne', ofCycle_apply]
      dsimp only [pref]
      rw [prefixLegSum_apply,
        ite_eq_left (by simp; omega : (⟨m - 1, by omega⟩ : Fin (S.legLen j)).1 < m), Int.cast_one]
    have hself : ofCycle pref (some ⟨j, ⟨m, hm_lt⟩⟩) = 0 := by
      rw [ofCycle_apply]
      dsimp only [pref]
      rw [prefixLegSum_apply, ite_eq_right (by simp : ¬ m < m), Int.cast_zero]
    have hnext :
        (if h1 : m + 1 < S.legLen j then ofCycle pref (some ⟨j, ⟨m + 1, h1⟩⟩) else 0) = 0 := by
      by_cases h1 : m + 1 < S.legLen j
      · rw [dite_eq_left h1, ofCycle_apply]
        dsimp only [pref]
        rw [prefixLegSum_apply, ite_eq_right (by simp), Int.cast_zero]
      · rw [dite_eq_right h1]
    rw [hnone, hself, hnext, mul_zero, sub_zero, add_zero]
  exact Int.cast_injective hq

private lemma cycleEuler_leg_full (S : SeifertStarGraph ν) (j : Fin ν) :
    S.resolutionGraph.cycleEuler
      (∑ k : Fin (S.legLen j), basisCycle (some ⟨j, k⟩)) = 1 := by
  have hprefix : ∀ m : ℕ, 0 < m → m ≤ S.legLen j →
      S.resolutionGraph.cycleEuler
        (∑ k ∈ Finset.univ.filter (fun k : Fin (S.legLen j) ↦ k.1 < m),
          basisCycle (some ⟨j, k⟩)) = 1 := by
    intro m
    induction m with
    | zero => intro hm0; omega
    | succ m ih =>
      intro _ hm_le
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · have hfilt : Finset.univ.filter (fun k : Fin (S.legLen j) ↦ k.1 < 1) =
            {⟨0, S.legLen_pos j⟩} := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Fin.ext_iff]
          omega
        rw [hfilt, Finset.sum_singleton, S.resolutionGraph.cycleEuler_basisCycle,
          S.resolutionGraph_genus_some]
        ring
      · let km : Fin (S.legLen j) := ⟨m, hm_le⟩
        have hk_not : km ∉ Finset.univ.filter (fun k : Fin (S.legLen j) ↦ k.1 < m) := by
          simp [km]
        have hfilt : Finset.univ.filter (fun k : Fin (S.legLen j) ↦ k.1 < m + 1) =
            insert km (Finset.univ.filter (fun k : Fin (S.legLen j) ↦ k.1 < m)) := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, km]
          omega
        rw [hfilt, Finset.sum_insert hk_not, S.resolutionGraph.cycleEuler_add,
          S.resolutionGraph.cycleEuler_basisCycle, S.resolutionGraph_genus_some,
          ih hm_pos (Nat.le_of_lt hm_le), S.resolutionGraph.inter_symm,
          inter_basisCycle_leg_eq_of_prefix hm_pos hm_le]
        ring
  have hall : Finset.univ.filter (fun k : Fin (S.legLen j) ↦ k.1 < S.legLen j) = Finset.univ := by
    ext k; simp
  rw [← hall]
  exact hprefix (S.legLen j) (S.legLen_pos j) le_rfl

private lemma legContribution_eq_zero (S : SeifertStarGraph ν) (ℓ : ℤ) (j : Fin ν) :
    -(S.resolutionGraph.cycleEuler (legComponent S (centralWeightJumpDivisor S ℓ) j) : ℚ) +
        (centralWeightJumpDivisor S ℓ (some ⟨j, ⟨0, S.legLen_pos j⟩⟩) : ℚ) +
        S.resolutionGraph.interQ (fractCycle (centralWeightCycle S ℓ))
          (ofCycle (legComponent S (centralWeightJumpDivisor S ℓ) j)) = 0 := by
  let D := centralWeightJumpDivisor S ℓ
  let u := fractCycle (centralWeightCycle S ℓ)
  have hu_none : u none = 0 := by
    change fractCycle (centralWeightCycle S ℓ) none = 0
    rw [fractCycle_apply, ← S.centralVertex_def, centralWeightCycle_apply_central S]
    have hcast : 1 + (ℓ : ℚ) = ((1 + ℓ : ℤ) : ℚ) := by push_cast; ring
    rw [hcast, Int.fract_intCast]
  have hu_leg : ∀ k : Fin (S.legLen j),
      u (some ⟨j, k⟩) = Int.fract (legRatio S ℓ j k.1) := fun k ↦ by
    change fractCycle (centralWeightCycle S ℓ) (some ⟨j, k⟩) = _
    rw [fractCycle_apply, centralWeightCycle_apply_leg S ℓ j k]
    change Int.fract (1 + legRatio S ℓ j k.1) = _
    rw [add_comm (1 : ℚ), ← Int.cast_one, Int.fract_add_intCast]
  have hD_leg_iff : ∀ k : Fin (S.legLen j),
      D (some ⟨j, k⟩) = 1 ↔ ∃ m : ℤ, legRatio S ℓ j k.1 = m := fun k ↦ by
    change centralWeightJumpDivisor S ℓ (some ⟨j, k⟩) = 1 ↔ _
    rw [centralWeightJumpDivisor_apply S]
    have hint_iff : (∃ m : ℤ, centralWeightCycle S ℓ (some ⟨j, k⟩) = m) ↔
        ∃ m : ℤ, legRatio S ℓ j k.1 = m := by
      rw [centralWeightCycle_apply_leg S ℓ j k]
      change (∃ m : ℤ, 1 + legRatio S ℓ j k.1 = m) ↔ _
      exact ⟨fun ⟨m, hm⟩ ↦ ⟨m - 1, by push_cast; linarith⟩,
        fun ⟨m, hm⟩ ↦ ⟨m + 1, by push_cast; linarith⟩⟩
    split_ifs with h
    · exact ⟨fun _ ↦ hint_iff.mp h, fun _ ↦ rfl⟩
    · exact ⟨fun h0 ↦ absurd h0 (by norm_num), fun hm ↦ absurd (hint_iff.mpr hm) h⟩
  change -(S.resolutionGraph.cycleEuler (legComponent S D j) : ℚ) +
      (D (some ⟨j, ⟨0, S.legLen_pos j⟩⟩) : ℚ) +
      S.resolutionGraph.interQ u (ofCycle (legComponent S D j)) = 0
  by_cases h0 : ∃ m : ℤ, legRatio S ℓ j 0 = m
  · have hall_int : ∀ k : Fin (S.legLen j), ∃ m : ℤ, legRatio S ℓ j k.1 = m := fun k ↦
      legRatio_forall_int_of_zero_int S ℓ j h0 k.1 k.2
    have hDj_eq : legComponent S D j = ∑ k : Fin (S.legLen j), basisCycle (some ⟨j, k⟩) := by
      ext v
      simp only [Finset.sum_apply]
      cases v with
      | none => simp [legComponent]
      | some p =>
        rcases p with ⟨j', k⟩
        by_cases hj : j' = j
        · subst hj
          rw [legComponent_apply_some, ite_eq_left rfl, Finset.sum_eq_single k]
          · simp [(hD_leg_iff k).mpr (hall_int k)]
          · intro k' _ hk'
            rw [basisCycle_apply, ite_eq_right]
            intro heq
            exact hk' (eq_of_heq (Sigma.mk.inj_iff.mp (Option.some.inj heq)).2).symm
          · intro hm; exact absurd (Finset.mem_univ k) hm
        · rw [legComponent_apply_some, ite_eq_right hj, Finset.sum_eq_zero]
          intro k' _
          rw [basisCycle_apply, ite_eq_right]
          intro heq
          exact hj (congrArg Sigma.fst (Option.some.inj heq))
    have heuler : S.resolutionGraph.cycleEuler (legComponent S D j) = 1 := by
      rw [hDj_eq]; exact cycleEuler_leg_full S j
    have hD0 : D (some ⟨j, ⟨0, S.legLen_pos j⟩⟩) = 1 :=
      (hD_leg_iff ⟨0, S.legLen_pos j⟩).mpr (hall_int ⟨0, S.legLen_pos j⟩)
    have hinter_u : S.resolutionGraph.interQ u (ofCycle (legComponent S D j)) = 0 := by
      rw [hDj_eq]
      have hsum :
          ofCycle (∑ k : Fin (S.legLen j),
              (basisCycle (some ⟨j, k⟩) : ExceptionalCycle (SeifertStarVertex S.legLen))) =
            ∑ k : Fin (S.legLen j),
              ofCycle (basisCycle (some ⟨j, k⟩) : ExceptionalCycle (SeifertStarVertex S.legLen)) :=
        by ext v; simp [Finset.sum_apply]
      rw [hsum, S.resolutionGraph.interQ_sum_right]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [S.interQ_basisCycle_leg]
      have hleft0 : (if k.1 = 0 then u none else u (some ⟨j, ⟨k.1 - 1, by omega⟩⟩)) = 0 := by
        by_cases hk0 : k.1 = 0
        · simp [hk0, hu_none]
        · obtain ⟨m, hm⟩ := hall_int ⟨k.1 - 1, by omega⟩
          simp [hk0, hu_leg, hm]
      have hmid0 : u (some ⟨j, k⟩) = 0 := by
        obtain ⟨m, hm⟩ := hall_int k
        simp [hu_leg, hm]
      have hright0 : (if h1 : k.1 + 1 < S.legLen j then u (some ⟨j, ⟨k.1 + 1, h1⟩⟩) else 0) =
          0 := by
        by_cases h1 : k.1 + 1 < S.legLen j
        · obtain ⟨m, hm⟩ := hall_int ⟨k.1 + 1, h1⟩
          simp [h1, hu_leg, hm]
        · simp [h1]
      rw [hleft0, hmid0, hright0, mul_zero, sub_zero, zero_add]
    rw [heuler, hD0, hinter_u]
    norm_num
  · classical
    let supp : Finset (Fin (S.legLen j)) :=
      Finset.univ.filter fun k ↦ ∃ m : ℤ, legRatio S ℓ j k.1 = m
    have hD_supp : ∀ k : Fin (S.legLen j), D (some ⟨j, k⟩) = if k ∈ supp then 1 else 0 := by
      intro k
      by_cases hk : k ∈ supp
      · rw [ite_eq_left hk]
        exact (hD_leg_iff k).mpr (Finset.mem_filter.mp hk).2
      · rw [ite_eq_right hk]
        change centralWeightJumpDivisor S ℓ (some ⟨j, k⟩) = 0
        rw [centralWeightJumpDivisor_apply S]
        have hnot : ¬ ∃ m : ℤ, centralWeightCycle S ℓ (some ⟨j, k⟩) = m := fun hm ↦ by
          apply hk
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ k, ?_⟩
          obtain ⟨m, hm⟩ := hm
          have hlr : (1 : ℚ) + legRatio S ℓ j k.1 = m := by
            simpa [centralWeightCycle_apply_leg S ℓ j k, legRatio] using hm
          exact ⟨m - 1, by push_cast; linarith⟩
        rw [ite_eq_right hnot]
    have hDj_eq : legComponent S D j = ∑ k ∈ supp, basisCycle (some ⟨j, k⟩) := by
      ext v
      simp only [Finset.sum_apply]
      cases v with
      | none => simp [legComponent]
      | some p =>
        rcases p with ⟨j', k⟩
        by_cases hj : j' = j
        · subst hj
          rw [legComponent_apply_some, ite_eq_left rfl, hD_supp k]
          by_cases hk : k ∈ supp
          · rw [ite_eq_left hk, Finset.sum_eq_single k]
            · simp
            · intro k' _ hk'
              rw [basisCycle_apply, ite_eq_right]
              intro heq
              exact hk' (eq_of_heq (Sigma.mk.inj_iff.mp (Option.some.inj heq)).2).symm
            · intro hm; exact absurd hk hm
          · rw [ite_eq_right hk, Finset.sum_eq_zero]
            intro k' hk'
            rw [basisCycle_apply, ite_eq_right]
            intro heq
            apply hk
            have hk_eq : k = k' := eq_of_heq (Sigma.mk.inj_iff.mp (Option.some.inj heq)).2
            exact hk_eq ▸ hk'
        · rw [legComponent_apply_some, ite_eq_right hj, Finset.sum_eq_zero]
          intro k' _
          rw [basisCycle_apply, ite_eq_right]
          intro heq
          exact hj (congrArg Sigma.fst (Option.some.inj heq))
    have hD0 : D (some ⟨j, ⟨0, S.legLen_pos j⟩⟩) = 0 := by
      rw [hD_supp, ite_eq_right]
      intro hm
      exact h0 (Finset.mem_filter.mp hm).2
    have hnonadj : ∀ k₁ ∈ supp, ∀ k₂ ∈ supp, k₁ ≠ k₂ →
        S.resolutionGraph.inter (basisCycle (some ⟨j, k₁⟩)) (basisCycle (some ⟨j, k₂⟩)) = 0 := by
      intro k₁ hk₁ k₂ hk₂ hne
      have hlt_false :
          ∀ a b : Fin (S.legLen j), a ∈ supp → b ∈ supp → a.1 + 1 = b.1 → False := by
        intro a b ha hb hab
        apply not_consecutive_int_of_zero_not_int S ℓ j h0 a.1 a.2 (Finset.mem_filter.mp ha).2
        have hlt : a.1 + 1 < S.legLen j := hab ▸ b.2
        rw [ite_eq_left hlt]
        have hbm := (Finset.mem_filter.mp hb).2
        rwa [← hab] at hbm
      have hne_pair : (⟨j, k₁⟩ : Σ i : Fin ν, Fin (S.legLen i)) ≠ ⟨j, k₂⟩ := fun h ↦
        hne (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
      have hne_v : (some ⟨j, k₁⟩ : SeifertStarVertex S.legLen) ≠ some ⟨j, k₂⟩ := fun h ↦
        hne_pair (Option.some.inj h)
      rw [ResolutionGraph.inter_basisCycle_basisCycle, S.resolutionGraph_interMatrix_leg_ne]
      · rw [ite_eq_right]
        rintro ⟨_, h1 | h2⟩
        · exact hlt_false k₁ k₂ hk₁ hk₂ h1
        · exact hlt_false k₂ k₁ hk₂ hk₁ h2
      · assumption
    have heuler_sum : ∀ s : Finset (Fin (S.legLen j)), s ⊆ supp →
        S.resolutionGraph.cycleEuler (∑ k ∈ s, basisCycle (some ⟨j, k⟩)) = s.card := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | @insert k s hk ih =>
        intro hs
        have hk_supp : k ∈ supp := hs (Finset.mem_insert_self k s)
        have hs_supp : s ⊆ supp := fun a ha ↦ hs (Finset.mem_insert_of_mem ha)
        rw [Finset.sum_insert hk, S.resolutionGraph.cycleEuler_add,
          S.resolutionGraph.cycleEuler_basisCycle, S.resolutionGraph_genus_some, ih hs_supp,
          resolutionGraph_inter_sum_right, Finset.card_insert_of_notMem hk]
        have hinter0 : ∑ a ∈ s,
            S.resolutionGraph.inter (basisCycle (some ⟨j, k⟩)) (basisCycle (some ⟨j, a⟩)) = 0 :=
          Finset.sum_eq_zero fun a ha ↦
            hnonadj k hk_supp a (hs_supp ha) (fun h ↦ hk (h ▸ ha))
        rw [hinter0]
        push_cast
        ring
    have heuler : S.resolutionGraph.cycleEuler (legComponent S D j) = supp.card := by
      rw [hDj_eq]; exact heuler_sum supp Finset.Subset.rfl
    have hinter_k : ∀ k ∈ supp,
        S.resolutionGraph.interQ u (ofCycle (basisCycle (some ⟨j, k⟩))) = 1 := by
      intro k hk
      have hk_int := (Finset.mem_filter.mp hk).2
      have hk0 : k.1 ≠ 0 := fun hkz ↦ by
        obtain ⟨m, hm⟩ := hk_int
        exact h0 ⟨m, by rwa [← hkz]⟩
      have hk1 : k.1 + 1 < S.legLen j := by
        by_contra hnot
        exact not_consecutive_int_of_zero_not_int S ℓ j h0 k.1 k.2 hk_int
          ⟨-1, by simp [hnot]⟩
      have hleft_not : ¬ ∃ m : ℤ, legRatio S ℓ j (k.1 - 1) = m := fun hm ↦ by
        apply not_consecutive_int_of_zero_not_int S ℓ j h0 (k.1 - 1) (by omega) hm
        have hsucc : (k.1 - 1) + 1 = k.1 := by omega
        rw [hsucc, ite_eq_left k.2]
        exact hk_int
      have hrec := legRatio_recurrence S ℓ j k.2
      rw [ite_eq_right hk0, ite_eq_left hk1] at hrec
      obtain ⟨mk, hmk⟩ := hk_int
      have hsum_int : ∃ m : ℤ, legRatio S ℓ j (k.1 - 1) + legRatio S ℓ j (k.1 + 1) = m := by
        refine ⟨(S.legExpand j)[k.1]'(Nat.lt_of_lt_of_eq k.2 (S.length_legExpand j).symm) * mk, ?_⟩
        push_cast
        rw [hmk] at hrec
        linarith
      rw [S.interQ_basisCycle_leg, ite_eq_right hk0, dite_eq_left hk1,
        hu_leg ⟨k.1 - 1, by omega⟩, hu_leg k, hu_leg ⟨k.1 + 1, hk1⟩,
        hmk, Int.fract_intCast, mul_zero, sub_zero]
      exact fract_add_fract_eq_one_of_add_int hleft_not hsum_int
    have hinter_u : S.resolutionGraph.interQ u (ofCycle (legComponent S D j)) = supp.card := by
      rw [hDj_eq]
      have hsum :
          ofCycle (∑ k ∈ supp,
              (basisCycle (some ⟨j, k⟩) : ExceptionalCycle (SeifertStarVertex S.legLen))) =
            ∑ k ∈ supp,
              ofCycle (basisCycle (some ⟨j, k⟩) : ExceptionalCycle (SeifertStarVertex S.legLen)) :=
        by ext v; simp [Finset.sum_apply]
      rw [hsum, S.resolutionGraph.interQ_sum_right]
      calc ∑ k ∈ supp, S.resolutionGraph.interQ u (ofCycle (basisCycle (some ⟨j, k⟩)))
          = ∑ _k ∈ supp, (1 : ℚ) := Finset.sum_congr rfl fun k hk ↦ hinter_k k hk
        _ = (supp.card : ℚ) := by simp
    rw [heuler, hD0, hinter_u]
    norm_num

/-- **Central-weight Pinkham cycle Euler difference identity**: for any Seifert star-shaped
resolution graph `S` and any integer `ℓ : ℤ`, writing `c_ℓ = (ℓ - 𝔯) / α`,
`L(c_ℓ) = ⌊Z_K + c_ℓ F⌋`, and `D_{c_ℓ}` for the jumping divisor where `(Z_K + c_ℓ F)_v ∈ ℤ`,
`χ(L(c_ℓ)) - χ(L(c_ℓ) - D_{c_ℓ}) = 1 - g + ℓ b₀ - ∑_j ⌈ℓ ω_j / α_j⌉`. -/
theorem centralWeightCycleEuler_sub (S : SeifertStarGraph ν) (ℓ : ℤ) :
    S.resolutionGraph.cycleEuler (floorCycle (centralWeightCycle S ℓ)) -
      S.resolutionGraph.cycleEuler
        (floorCycle (centralWeightCycle S ℓ) - centralWeightJumpDivisor S ℓ) =
      1 - (S.centralGenus : ℤ) + ℓ * (S.b₀ : ℤ) -
        ∑ j : Fin ν, ⌈((ℓ : ℚ) * (S.ω j : ℚ)) / (S.α j : ℚ)⌉ := by
  let L := floorCycle (centralWeightCycle S ℓ)
  let D := centralWeightJumpDivisor S ℓ
  let u := fractCycle (centralWeightCycle S ℓ)
  let cQ : ℚ := ((ℓ : ℚ) - S.logDiscrepancyNeg) / (S.alphaLcm : ℚ)
  have hu_def : S.resolutionGraph.canonicalCycle - ofCycle L = u - cQ • ofCycle S.centralCycle := by
    have hfl := ofCycle_floorCycle_add_fractCycle (centralWeightCycle S ℓ)
    have hcw : centralWeightCycle S ℓ =
        S.resolutionGraph.canonicalCycle + cQ • ofCycle S.centralCycle := rfl
    have hu_eq : centralWeightCycle S ℓ - ofCycle L = u :=
      sub_eq_iff_eq_add'.mpr hfl.symm
    rw [← hu_eq, hcw]
    abel
  have hinter_FD : S.resolutionGraph.interQ (ofCycle S.centralCycle) (ofCycle D) =
      -(S.centralOrderNat : ℚ) := by
    rw [S.resolutionGraph.interQ_eq_sum_interQ_basisCycle, Fintype.sum_option,
      ← S.centralVertex_def, ofCycle_apply]
    have hD0 : D S.centralVertex = 1 := centralWeightJumpDivisor_apply_central S ℓ
    rw [hD0, Int.cast_one,
      one_mul, S.interQ_centralCycle_basisCycle, ite_eq_left rfl, Fintype.sum_sigma]
    have hzero : ∑ j : Fin ν, ∑ k : Fin (S.legLen j),
        ofCycle D (some ⟨j, k⟩) *
          S.resolutionGraph.interQ (ofCycle S.centralCycle) (ofCycle (basisCycle (some ⟨j, k⟩))) =
        0 := by
      refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
      rw [S.interQ_centralCycle_basisCycle, ite_eq_right (by simp [S.centralVertex_def]), mul_zero]
    rw [hzero, add_zero]
  have hcQ_ord : cQ * (S.centralOrderNat : ℚ) =
      (2 - 2 * (S.centralGenus : ℚ)) + (ℓ : ℚ) * (S.b₀ : ℚ) -
        ∑ j : Fin ν, ((ℓ : ℚ) * (S.ω j : ℚ) + (S.α j : ℚ) - 1) / (S.α j : ℚ) := by
    dsimp [cQ]
    rw [S.centralOrderNat_cast_eq, S.centralOrder_def]
    have hαL : (S.alphaLcm : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr S.alphaLcm_pos.ne'
    have he_ne : S.orbifoldEuler ≠ 0 := S.orbifoldEuler_ne_zero
    have hprod : ((ℓ : ℚ) - S.logDiscrepancyNeg) / (S.alphaLcm : ℚ) *
        ((-S.orbifoldEuler) * (S.alphaLcm : ℚ)) =
        -(ℓ : ℚ) * S.orbifoldEuler + S.orbifoldChi := by
      rw [S.logDiscrepancyNeg_def]
      field_simp
      ring
    rw [hprod, S.orbifoldEuler_def, S.orbifoldChi_def]
    have hsplit : ∑ j : Fin ν, ((ℓ : ℚ) * (S.ω j : ℚ) + (S.α j : ℚ) - 1) / (S.α j : ℚ) =
        (ℓ : ℚ) * (∑ j : Fin ν, (S.ω j : ℚ) / (S.α j : ℚ)) +
          ∑ j : Fin ν, ((S.α j : ℚ) - 1) / (S.α j : ℚ) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hαj : (S.α j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (S.α_pos j).ne'
      field_simp
      ring
    rw [hsplit]
    push_cast
    ring
  have hD_split : D = basisCycle S.centralVertex + ∑ j : Fin ν, legComponent S D j :=
    centralWeightJumpDivisor_eq_central_add_sum S ℓ
  have hD_euler : (S.resolutionGraph.cycleEuler D : ℚ) =
      1 - (S.centralGenus : ℚ) +
        (∑ j : Fin ν, (S.resolutionGraph.cycleEuler (legComponent S D j) : ℚ)) -
        ∑ j : Fin ν, (D (some ⟨j, ⟨0, S.legLen_pos j⟩⟩) : ℚ) := by
    conv_lhs => rw [hD_split]
    rw [S.resolutionGraph.cycleEuler_add, S.resolutionGraph.cycleEuler_basisCycle,
      S.centralVertex_def, S.resolutionGraph_genus_none, cycleEuler_sum_legComponent,
      resolutionGraph_inter_sum_right]
    have hinter : ∑ j : Fin ν,
        S.resolutionGraph.inter (basisCycle S.centralVertex) (legComponent S D j) =
        ∑ j : Fin ν, D (some ⟨j, ⟨0, S.legLen_pos j⟩⟩) :=
      Finset.sum_congr rfl fun j _ ↦ inter_basisCycle_central_legComponent S D j
    rw [← S.centralVertex_def, hinter]
    push_cast
    ring
  have hu_split : S.resolutionGraph.interQ u (ofCycle D) =
      (∑ j : Fin ν, Int.fract (((ℓ : ℚ) * (S.ω j : ℚ) - 1) / (S.α j : ℚ))) +
        ∑ j : Fin ν, S.resolutionGraph.interQ u (ofCycle (legComponent S D j)) := by
    have hD_of : ofCycle D =
        ofCycle (basisCycle S.centralVertex) + ∑ j : Fin ν, ofCycle (legComponent S D j) := by
      ext v
      have hv := congrFun (congrArg ofCycle hD_split) v
      simpa [Finset.sum_apply] using hv
    rw [hD_of, S.resolutionGraph.interQ_add_right, S.resolutionGraph.interQ_sum_right,
      S.interQ_basisCycle_central]
    have hu_none : u none = 0 := by
      change fractCycle (centralWeightCycle S ℓ) none = 0
      rw [fractCycle_apply, ← S.centralVertex_def, centralWeightCycle_apply_central S]
      have hcast : 1 + (ℓ : ℚ) = ((1 + ℓ : ℤ) : ℚ) := by push_cast; ring
      rw [hcast, Int.fract_intCast]
    have hu_leg0 : ∀ j : Fin ν,
        u (some ⟨j, ⟨0, S.legLen_pos j⟩⟩) =
          Int.fract (((ℓ : ℚ) * (S.ω j : ℚ) - 1) / (S.α j : ℚ)) :=
      fun j ↦ by
      change fractCycle (centralWeightCycle S ℓ) (some ⟨j, ⟨0, S.legLen_pos j⟩⟩) = _
      rw [fractCycle_apply, centralWeightCycle_apply_leg S ℓ j ⟨0, S.legLen_pos j⟩]
      have hlr : ((ℓ : ℚ) *
          (TauCeti.minusContinuant ((S.legExpand j).drop (0 + 1)) : ℚ) -
          (TauCeti.minusContinuant ((S.legExpand j).take 0) : ℚ)) / (S.α j : ℚ) =
          ((ℓ : ℚ) * (S.ω j : ℚ) - 1) / (S.α j : ℚ) := by
        rw [← legRatio]
        exact legRatio_zero S ℓ j
      rw [hlr, show (1 : ℚ) + ((ℓ : ℚ) * (S.ω j : ℚ) - 1) / (S.α j : ℚ) =
        ((ℓ : ℚ) * (S.ω j : ℚ) - 1) / (S.α j : ℚ) + ((1 : ℤ) : ℚ) by push_cast; ring,
        Int.fract_add_intCast]
    rw [hu_none, mul_zero, zero_add]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ hu_leg0 j
  have hdiffQ : ((S.resolutionGraph.cycleEuler L - S.resolutionGraph.cycleEuler (L - D) : ℤ) : ℚ) =
      ((1 - (S.centralGenus : ℤ) + ℓ * (S.b₀ : ℤ) -
        ∑ j : Fin ν, ⌈((ℓ : ℚ) * (S.ω j : ℚ)) / (S.α j : ℚ)⌉ : ℤ) : ℚ) := by
    rw [Int.cast_sub, ← S.resolutionGraph.cycleEulerQ_ofCycle L,
      ← S.resolutionGraph.cycleEulerQ_ofCycle (L - D), ofCycle_sub,
      S.resolutionGraph.cycleEulerQ_sub, S.resolutionGraph.cycleEulerQ_ofCycle D]
    have hcomb : S.resolutionGraph.cycleEulerQ (ofCycle L) -
        (S.resolutionGraph.cycleEulerQ (ofCycle L) + (S.resolutionGraph.cycleEuler D : ℚ) +
          S.resolutionGraph.interQ (ofCycle L) (ofCycle D) -
          S.resolutionGraph.interQ S.resolutionGraph.canonicalCycle (ofCycle D)) =
        -(S.resolutionGraph.cycleEuler D : ℚ) +
          S.resolutionGraph.interQ (S.resolutionGraph.canonicalCycle - ofCycle L) (ofCycle D) := by
      rw [S.resolutionGraph.interQ_sub_left]; ring
    rw [hcomb, hu_def, S.resolutionGraph.interQ_sub_left, S.resolutionGraph.interQ_smul_left,
      hinter_FD, hD_euler, hu_split]
    have hleg_zero : ∑ j : Fin ν,
        (-(S.resolutionGraph.cycleEuler (legComponent S D j) : ℚ) +
          (D (some ⟨j, ⟨0, S.legLen_pos j⟩⟩) : ℚ) +
          S.resolutionGraph.interQ u (ofCycle (legComponent S D j))) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ legContribution_eq_zero S ℓ j
    have hceil_sum :
        -(∑ j : Fin ν, ((ℓ : ℚ) * (S.ω j : ℚ) + (S.α j : ℚ) - 1) / (S.α j : ℚ)) +
          ∑ j : Fin ν, Int.fract (((ℓ : ℚ) * (S.ω j : ℚ) - 1) / (S.α j : ℚ)) =
        -∑ j : Fin ν, (⌈((ℓ : ℚ) * (S.ω j : ℚ)) / (S.α j : ℚ)⌉ : ℚ) := by
      rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have h1 := fract_sub_term_eq_neg_ceil (ℓ := ℓ) (ω := S.ω j) (S.α_pos j)
      have hneg :
          -(((ℓ : ℚ) * (S.ω j : ℚ) + (S.α j : ℚ) - 1) / (S.α j : ℚ)) =
            -((ℓ : ℚ) * (S.ω j : ℚ) + (S.α j : ℚ) - 1) / (S.α j : ℚ) := by ring
      linarith [h1, hneg]
    push_cast
    rw [mul_neg, sub_neg_eq_add, hcQ_ord]
    have hsum_rearrange :
        -(∑ j : Fin ν, (S.resolutionGraph.cycleEuler (legComponent S D j) : ℚ)) +
          (∑ j : Fin ν, (D (some ⟨j, ⟨0, S.legLen_pos j⟩⟩) : ℚ)) +
          ∑ j : Fin ν, S.resolutionGraph.interQ u (ofCycle (legComponent S D j)) = 0 := by
      rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact hleg_zero
    linarith [hceil_sum, hsum_rearrange]
  exact Int.cast_injective hdiffQ

end EulerDifference

end SeifertStarGraph

section NonvacuityWitnesses

/-- Concrete witnesses of `SeifertStarGraph.centralWeightCycleEuler_sub`:
* On `brieskornE8SeifertStarGraph` (`g = 0`), `ℓ = 1` gives `0` and `ℓ = 6` gives `1`.
* On `lauferSeifertStarGraph` (`g = 1`), `ℓ = 3` gives `1`. -/
theorem exists_centralWeightCycleEuler_witnesses :
    (brieskornE8SeifertStarGraph.resolutionGraph.cycleEuler
        (floorCycle (SeifertStarGraph.centralWeightCycle brieskornE8SeifertStarGraph 1)) -
      brieskornE8SeifertStarGraph.resolutionGraph.cycleEuler
        (floorCycle (SeifertStarGraph.centralWeightCycle brieskornE8SeifertStarGraph 1) -
          SeifertStarGraph.centralWeightJumpDivisor brieskornE8SeifertStarGraph 1) = 0) ∧
    (brieskornE8SeifertStarGraph.resolutionGraph.cycleEuler
        (floorCycle (SeifertStarGraph.centralWeightCycle brieskornE8SeifertStarGraph 6)) -
      brieskornE8SeifertStarGraph.resolutionGraph.cycleEuler
        (floorCycle (SeifertStarGraph.centralWeightCycle brieskornE8SeifertStarGraph 6) -
          SeifertStarGraph.centralWeightJumpDivisor brieskornE8SeifertStarGraph 6) = 1) ∧
    (lauferSeifertStarGraph.resolutionGraph.cycleEuler
        (floorCycle (SeifertStarGraph.centralWeightCycle lauferSeifertStarGraph 3)) -
      lauferSeifertStarGraph.resolutionGraph.cycleEuler
        (floorCycle (SeifertStarGraph.centralWeightCycle lauferSeifertStarGraph 3) -
          SeifertStarGraph.centralWeightJumpDivisor lauferSeifertStarGraph 3) = 1) := by
  have hceil : ∀ {q : ℚ} {k : ℤ}, (k : ℚ) - 1 < q → q ≤ k → ⌈q⌉ = k :=
    fun h1 h2 ↦ Int.ceil_eq_iff.mpr ⟨h1, h2⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [SeifertStarGraph.centralWeightCycleEuler_sub brieskornE8SeifertStarGraph 1,
      Fin.sum_univ_three]
    change 1 - (0 : ℤ) + 1 * 2 - (⌈((1 : ℚ) * 1) / 2⌉ + ⌈((1 : ℚ) * 2) / 3⌉ +
      ⌈((1 : ℚ) * 4) / 5⌉) = 0
    rw [hceil (k := 1) (by norm_num) (by norm_num),
      hceil (k := 1) (by norm_num) (by norm_num),
      hceil (k := 1) (by norm_num) (by norm_num)]
    norm_num
  · rw [SeifertStarGraph.centralWeightCycleEuler_sub brieskornE8SeifertStarGraph 6,
      Fin.sum_univ_three]
    change 1 - (0 : ℤ) + 6 * 2 - (⌈((6 : ℚ) * 1) / 2⌉ + ⌈((6 : ℚ) * 2) / 3⌉ +
      ⌈((6 : ℚ) * 4) / 5⌉) = 1
    rw [hceil (k := 3) (by norm_num) (by norm_num),
      hceil (k := 4) (by norm_num) (by norm_num),
      hceil (k := 5) (by norm_num) (by norm_num)]
    norm_num
  · rw [SeifertStarGraph.centralWeightCycleEuler_sub lauferSeifertStarGraph 3, Fin.sum_univ_one]
    change 1 - (1 : ℤ) + 3 * 1 - ⌈((3 : ℚ) * 2) / 3⌉ = 1
    rw [hceil (k := 2) (by norm_num) (by norm_num)]
    norm_num

end NonvacuityWitnesses

end PaperLib.SurfaceSingularity
