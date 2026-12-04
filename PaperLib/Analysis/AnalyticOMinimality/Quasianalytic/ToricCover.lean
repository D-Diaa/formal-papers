module

public import PaperLib.Analysis.AnalyticOMinimality.Quasianalytic.Factoring
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Toric Blowup Coverings, Fiber-Zero Compactness, and Polynomial Multiplicity Bounds

This module supplies the geometric and algebraic covering primitives required by the
Rolin–Speissegger–Wilkie local monomialization induction:

1. **Toric blowup coverings** (`exists_toric_cover_pair`, `exists_toric_cover_fin`): finite
   coverings of `Real.unitCube m` by monomial-preserving quasianalytic cube maps fixing `0` that
   totally order any finite list of multi-indices `α : Fin s → (Fin m →₀ ℕ)`.
2. **Power-sign coverings** (`powerSignMap_cover`): finite coverings of `Real.unitCube m` by
   coordinatewise signed `D`-th powers `x_i ↦ ± x_i^D` for making fractional exponents integral.
3. **Fiber-zero compactness and overconvergent translate-scale** (`exists_finite_fiber_zero_cover`,
   `exists_translate_scale_map_zero`): covering a ball around `0` by finitely many local charts
   centered at points `a ∈ unitCube m` in the zero fiber `ψ_r a = 0`, preserving `ψ_{r, a} 0 = 0`
   and monomializations of finitely many functions.
4. **One-dimensional polynomial multiplicity bounds**
   (`exists_deriv_ne_zero_of_monic_vanish_subtop`, `exists_deriv_ne_zero_of_const_vanish_linear`):
   excluding roots of full multiplicity `d` in Charts A and B after Tschirnhausen translation.
-/

@[expose] public section

namespace Real

namespace IsQuasianalyticClass

variable {C : Real.FunctionFamily}

/-! ### 1. Toric blowup maps and finite exponent-ordering coverings -/

/-- The coordinate blowup map replacing coordinate `j` by `x i * x j`. -/
def blowupMap {m : ℕ} (i j : Fin m) (x : Fin m → ℝ) : Fin m → ℝ :=
  Function.update x j (x i * x j)

/-- The additive action of `blowupMap i j` on monomial multi-indices (`i ≠ j`):
`α ↦ α + single i (α j)`. -/
noncomputable def blowupExp {m : ℕ} (i j : Fin m) : (Fin m →₀ ℕ) →+ (Fin m →₀ ℕ) where
  toFun α := α + Finsupp.single i (α j)
  map_zero' := by simp
  map_add' α β := by
    ext k
    simp [Finsupp.single_apply]
    split_ifs <;> ring

@[simp] theorem blowupMap_zero {m : ℕ} (i j : Fin m) : blowupMap i j 0 = 0 := by
  ext k
  by_cases hkj : k = j
  · subst hkj; simp [blowupMap]
  · simp [blowupMap, Function.update_of_ne hkj]

theorem isQuasianalyticMap_blowupMap (hC : IsQuasianalyticClass C) {m : ℕ} (i j : Fin m) :
    IsQuasianalyticMap C (blowupMap i j) :=
  IsQuasianalyticMap.blowup hC i j

theorem blowupExp_mono {m : ℕ} (i j : Fin m) {α β : Fin m →₀ ℕ} (h : α ≤ β) :
    blowupExp i j α ≤ blowupExp i j β := by
  intro k
  simp only [blowupExp, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Finsupp.add_apply,
    Finsupp.single_apply]
  split_ifs
  · exact Nat.add_le_add (h k) (h j)
  · exact h k

theorem prod_pow_blowupMap {m : ℕ} {i j : Fin m} (hij : i ≠ j) (α : Fin m →₀ ℕ)
    (x : Fin m → ℝ) :
    ∏ k : Fin m, (blowupMap i j x k) ^ (α k) = ∏ k : Fin m, (x k) ^ (blowupExp i j α k) := by
  have h1 : ∏ k : Fin m, (blowupMap i j x k) ^ (α k) =
      (x i * x j) ^ (α j) * ((x i) ^ (α i) *
        ∏ k ∈ (Finset.univ.erase j).erase i, (x k) ^ (α k)) := by
    rw [← Finset.mul_prod_erase Finset.univ (fun k ↦ (blowupMap i j x k) ^ (α k))
      (Finset.mem_univ j)]
    have hi_mem : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
    rw [← Finset.mul_prod_erase (Finset.univ.erase j) (fun k ↦ (blowupMap i j x k) ^ (α k)) hi_mem]
    simp only [blowupMap, Function.update_self, Function.update_of_ne hij]
    congr 2
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    have hkj : k ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    rw [Function.update_of_ne hkj]
  have h2 : ∏ k : Fin m, (x k) ^ (blowupExp i j α k) =
      (x j) ^ (α j) * ((x i) ^ (α i + α j) *
        ∏ k ∈ (Finset.univ.erase j).erase i, (x k) ^ (α k)) := by
    rw [← Finset.mul_prod_erase Finset.univ (fun k ↦ (x k) ^ (blowupExp i j α k))
      (Finset.mem_univ j)]
    have hi_mem : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
    rw [← Finset.mul_prod_erase (Finset.univ.erase j) (fun k ↦ (x k) ^ (blowupExp i j α k)) hi_mem]
    have hj_val : blowupExp i j α j = α j := by
      simp [blowupExp, Finsupp.single_eq_of_ne hij.symm]
    have hi_val : blowupExp i j α i = α i + α j := by
      simp [blowupExp]
    rw [hj_val, hi_val]
    congr 2
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    have hki : k ≠ i := (Finset.mem_erase.mp hk).1
    simp [blowupExp, Finsupp.single_eq_of_ne hki]
  rw [h1, h2, mul_pow, pow_add]
  ring

theorem blowupMap_cover {m : ℕ} {i j : Fin m} (hij : i ≠ j) {x : Fin m → ℝ}
    (hx : x ∈ Real.unitCube m) :
    (∃ y ∈ Real.unitCube m, blowupMap i j y = x) ∨
      (∃ y ∈ Real.unitCube m, blowupMap j i y = x) := by
  by_cases hle : |x j| ≤ |x i|
  · left
    by_cases hxi : x i = 0
    · have hxj : x j = 0 := abs_eq_zero.mp (le_antisymm (by simpa [hxi] using hle) (abs_nonneg _))
      refine ⟨x, hx, ?_⟩
      ext k
      by_cases hkj : k = j
      · subst hkj; simp [blowupMap, hxi, hxj]
      · simp [blowupMap, Function.update_of_ne hkj]
    · let y := Function.update x j (x j / x i)
      refine ⟨y, Real.mem_unitCube_iff.mpr fun k ↦ ?_, ?_⟩
      · by_cases hkj : k = j
        · subst hkj
          simp only [y, Function.update_self]
          exact abs_le.mp (by rw [abs_div]; exact (div_le_one (abs_pos.mpr hxi)).mpr hle)
        · simpa [y, Function.update_of_ne hkj] using Real.mem_unitCube_iff.mp hx k
      · ext k
        by_cases hkj : k = j
        · subst hkj
          simp [blowupMap, y, Function.update_of_ne hij, mul_div_cancel₀ _ hxi]
        · simp [blowupMap, y, Function.update_of_ne hkj]
  · right
    have hle' : |x i| ≤ |x j| := le_of_not_ge hle
    have hxj : x j ≠ 0 := fun h0 ↦ hle (by simp [h0])
    let y := Function.update x i (x i / x j)
    refine ⟨y, Real.mem_unitCube_iff.mpr fun k ↦ ?_, ?_⟩
    · by_cases hki : k = i
      · subst hki
        simp only [y, Function.update_self]
        exact abs_le.mp (by rw [abs_div]; exact (div_le_one (abs_pos.mpr hxj)).mpr hle')
      · simpa [y, Function.update_of_ne hki] using Real.mem_unitCube_iff.mp hx k
    · ext k
      by_cases hki : k = i
      · subst hki
        simp [blowupMap, y, Function.update_of_ne hij.symm, mul_div_cancel₀ _ hxj]
      · simp [blowupMap, y, Function.update_of_ne hki]

private def toricMax {m : ℕ} (γ : Fin m →₀ ℕ) : ℕ :=
  Finset.univ.sup γ

private def toricCountMax {m : ℕ} (γ : Fin m →₀ ℕ) : ℕ :=
  (Finset.univ.filter fun k : Fin m ↦ γ k = toricMax γ).card

private def toricMeasure {m : ℕ} (γ : Fin m →₀ ℕ) : ℕ :=
  (m + 1) * toricMax γ + toricCountMax γ

private lemma le_toricMax {m : ℕ} (γ : Fin m →₀ ℕ) (k : Fin m) : γ k ≤ toricMax γ :=
  Finset.le_sup (f := γ) (Finset.mem_univ k)

private lemma toricCountMax_le {m : ℕ} (γ : Fin m →₀ ℕ) : toricCountMax γ ≤ m := by
  calc toricCountMax γ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_filter_le _ _
    _ = m := by simp

private lemma exists_eq_toricMax_of_pos {m : ℕ} {γ : Fin m →₀ ℕ} (hpos : 0 < toricMax γ) :
    ∃ i : Fin m, γ i = toricMax γ := by
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    simp [toricMax, hempty] at hpos
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ hne γ
  exact ⟨i, hi.symm⟩

private lemma toricMax_eq_zero_iff {m : ℕ} (γ : Fin m →₀ ℕ) : toricMax γ = 0 ↔ γ = 0 := by
  constructor
  · intro h
    ext k
    have := le_toricMax γ k
    simp only [Finsupp.coe_zero, Pi.zero_apply]
    omega
  · rintro rfl
    simp [toricMax]

private lemma toricMeasure_lt_of_drop {m : ℕ} {γ γ' : Fin m →₀ ℕ} {i : Fin m}
    (hi : γ i = toricMax γ) (hdrop : γ' i < γ i) (hother : ∀ k ≠ i, γ' k = γ k) :
    toricMeasure γ' < toricMeasure γ := by
  have hle_max : toricMax γ' ≤ toricMax γ := by
    refine Finset.sup_le fun k _ ↦ ?_
    by_cases hki : k = i
    · subst hki; omega
    · rw [hother k hki]; exact le_toricMax γ k
  rcases lt_or_eq_of_le hle_max with hlt | heq
  · have h1 : toricCountMax γ' ≤ m := toricCountMax_le γ'
    have h2 : toricMax γ' + 1 ≤ toricMax γ := hlt
    unfold toricMeasure
    nlinarith
  · have hssub : (Finset.univ.filter fun k : Fin m ↦ γ' k = toricMax γ') ⊂
        (Finset.univ.filter fun k : Fin m ↦ γ k = toricMax γ) := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun k hk ↦ ?_, fun hEq ↦ ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        by_cases hki : k = i
        · subst hki; omega
        · rw [← hother k hki, hk, heq]
      · have hi_mem : i ∈ Finset.univ.filter (fun k : Fin m ↦ γ k = toricMax γ) := by
          simp [hi]
        rw [← hEq] at hi_mem
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi_mem
        omega
    have hcard : toricCountMax γ' < toricCountMax γ := Finset.card_lt_card hssub
    unfold toricMeasure
    rw [heq]
    omega

private lemma toricMeasure_eq_of_submax {m : ℕ} {γ γ' : Fin m →₀ ℕ} {i j : Fin m}
    (hij : i ≠ j) (hj : γ j = toricMax γ) (hi_old : γ i < toricMax γ)
    (hi_new : γ' i < toricMax γ) (hother : ∀ k ≠ i, γ' k = γ k) :
    toricMeasure γ' = toricMeasure γ := by
  have hmax : toricMax γ' = toricMax γ := by
    apply le_antisymm
    · refine Finset.sup_le fun k _ ↦ ?_
      by_cases hki : k = i
      · subst hki; exact le_of_lt hi_new
      · rw [hother k hki]; exact le_toricMax γ k
    · rw [← hj, ← hother j hij.symm]
      exact le_toricMax γ' j
  have hfilter : (Finset.univ.filter fun k : Fin m ↦ γ' k = toricMax γ') =
      (Finset.univ.filter fun k : Fin m ↦ γ k = toricMax γ) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmax]
    by_cases hki : k = i
    · subst hki; constructor <;> intro h <;> omega
    · rw [hother k hki]
  unfold toricMeasure toricCountMax
  rw [hfilter, hmax]

private lemma toricPairMeasure_blowup_lt {m : ℕ} {α β : Fin m →₀ ℕ} {i j : Fin m}
    (ha_pos : 0 < (α - β) i) (hb_pos : 0 < (β - α) j)
    (hi_max : (α - β) i = toricMax (α - β)) (hj_max : (β - α) j = toricMax (β - α)) :
    toricMeasure (blowupExp i j α - blowupExp i j β) +
      toricMeasure (blowupExp i j β - blowupExp i j α) <
      toricMeasure (α - β) + toricMeasure (β - α) := by
  have hij : i ≠ j := by
    intro h; subst h
    simp only [Finsupp.tsub_apply] at ha_pos hb_pos
    omega
  have hα_i : (blowupExp i j α - blowupExp i j β) i = (α - β) i - (β - α) j := by
    simp only [Finsupp.tsub_apply, blowupExp, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      Finsupp.add_apply, Finsupp.single_eq_same] at ha_pos hb_pos ⊢
    omega
  have hβ_i : (blowupExp i j β - blowupExp i j α) i = (β - α) j - (α - β) i := by
    simp only [Finsupp.tsub_apply, blowupExp, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      Finsupp.add_apply, Finsupp.single_eq_same] at ha_pos hb_pos ⊢
    omega
  have hα_other : ∀ k ≠ i, (blowupExp i j α - blowupExp i j β) k = (α - β) k := fun k hki ↦ by
    simp [Finsupp.tsub_apply, blowupExp, Finsupp.single_eq_of_ne hki]
  have hβ_other : ∀ k ≠ i, (blowupExp i j β - blowupExp i j α) k = (β - α) k := fun k hki ↦ by
    simp [Finsupp.tsub_apply, blowupExp, Finsupp.single_eq_of_ne hki]
  have hlt1 : toricMeasure (blowupExp i j α - blowupExp i j β) < toricMeasure (α - β) :=
    toricMeasure_lt_of_drop hi_max (by omega) hα_other
  have hβ_old_i : (β - α) i = 0 := by
    simp only [Finsupp.tsub_apply] at ha_pos ⊢; omega
  have heq2 : toricMeasure (blowupExp i j β - blowupExp i j α) = toricMeasure (β - α) :=
    toricMeasure_eq_of_submax hij hj_max (by omega) (by omega) hβ_other
  omega

/-- Composition helper for toric coverings: flattening a cover of `unitCube m` with a subcover on
each chart into a single `Fin`-indexed cover. -/
theorem toric_cover_comp (hC : IsQuasianalyticClass C) {m R : ℕ}
    (ψ : Fin R → (Fin m → ℝ) → (Fin m → ℝ))
    (L : Fin R → (Fin m →₀ ℕ) →+ (Fin m →₀ ℕ))
    (hψ : ∀ r, IsQuasianalyticMap C (ψ r)) (hψ0 : ∀ r, ψ r 0 = 0)
    (hL_mono : ∀ r {γ₁ γ₂}, γ₁ ≤ γ₂ → L r γ₁ ≤ L r γ₂)
    (hprod : ∀ r (γ : Fin m →₀ ℕ) x,
      ∏ k : Fin m, (ψ r x k) ^ (γ k) = ∏ k : Fin m, (x k) ^ (L r γ k))
    (hcov : ∀ x ∈ Real.unitCube m, ∃ r, ∃ y ∈ Real.unitCube m, ψ r y = x)
    (S : Fin R → ℕ)
    (φ : ∀ r, Fin (S r) → (Fin m → ℝ) → (Fin m → ℝ))
    (M : ∀ r, Fin (S r) → (Fin m →₀ ℕ) →+ (Fin m →₀ ℕ))
    (hφ : ∀ r l, IsQuasianalyticMap C (φ r l)) (hφ0 : ∀ r l, φ r l 0 = 0)
    (hM_mono : ∀ r l {γ₁ γ₂}, γ₁ ≤ γ₂ → M r l γ₁ ≤ M r l γ₂)
    (hprod' : ∀ r l (γ : Fin m →₀ ℕ) x,
      ∏ k : Fin m, (φ r l x k) ^ (γ k) = ∏ k : Fin m, (x k) ^ (M r l γ k))
    (hcov' : ∀ r, ∀ x ∈ Real.unitCube m, ∃ l, ∃ y ∈ Real.unitCube m, φ r l y = x) :
    ∃ (T : ℕ) (e : Fin T ≃ Σ r : Fin R, Fin (S r)),
      let Ψ : Fin T → (Fin m → ℝ) → (Fin m → ℝ) := fun t x ↦ ψ (e t).1 (φ (e t).1 (e t).2 x)
      let N : Fin T → (Fin m →₀ ℕ) →+ (Fin m →₀ ℕ) := fun t ↦ (M (e t).1 (e t).2).comp (L (e t).1)
      (∀ t, IsQuasianalyticMap C (Ψ t)) ∧ (∀ t, Ψ t 0 = 0) ∧
      (∀ t {γ₁ γ₂}, γ₁ ≤ γ₂ → N t γ₁ ≤ N t γ₂) ∧
      (∀ t (γ : Fin m →₀ ℕ) x, ∏ k : Fin m, (Ψ t x k) ^ (γ k) = ∏ k : Fin m, (x k) ^ (N t γ k)) ∧
      (∀ x ∈ Real.unitCube m, ∃ t, ∃ y ∈ Real.unitCube m, Ψ t y = x) := by
  let e : Fin (Fintype.card (Σ r : Fin R, Fin (S r))) ≃ Σ r : Fin R, Fin (S r) :=
    (Fintype.equivFin (Σ r : Fin R, Fin (S r))).symm
  refine ⟨Fintype.card (Σ r : Fin R, Fin (S r)), e, ?_, ?_, ?_, ?_, ?_⟩
  · intro t; exact (hψ (e t).1).comp hC (hφ (e t).1 (e t).2)
  · intro t; simp [hφ0, hψ0]
  · intro t γ₁ γ₂ hle; exact hM_mono (e t).1 (e t).2 (hL_mono (e t).1 hle)
  · intro t γ x; simp [hprod, hprod']
  · intro x hx
    obtain ⟨r, y, hy, rfl⟩ := hcov x hx
    obtain ⟨l, z, hz, rfl⟩ := hcov' r y hy
    refine ⟨e.symm ⟨r, l⟩, z, hz, ?_⟩
    dsimp only
    generalize h : e (e.symm ⟨r, l⟩) = p
    rw [e.apply_symm_apply] at h
    subst h
    rfl

/-- **Pairwise toric blowup covering.** Given two multi-indices `α, β : Fin m →₀ ℕ`, there is a
finite covering of `Real.unitCube m` by monomial-preserving quasianalytic maps fixing `0` on each
chart of which `α` and `β` become comparable. -/
theorem exists_toric_cover_pair (hC : IsQuasianalyticClass C) {m : ℕ} (α β : Fin m →₀ ℕ) :
    ∃ (R : ℕ) (ψ : Fin R → (Fin m → ℝ) → (Fin m → ℝ))
      (L : Fin R → (Fin m →₀ ℕ) →+ (Fin m →₀ ℕ)),
      (∀ r, IsQuasianalyticMap C (ψ r)) ∧ (∀ r, ψ r 0 = 0) ∧
      (∀ r {γ₁ γ₂}, γ₁ ≤ γ₂ → L r γ₁ ≤ L r γ₂) ∧
      (∀ r (γ : Fin m →₀ ℕ) x,
        ∏ k : Fin m, (ψ r x k) ^ (γ k) = ∏ k : Fin m, (x k) ^ (L r γ k)) ∧
      (∀ x ∈ Real.unitCube m, ∃ r, ∃ y ∈ Real.unitCube m, ψ r y = x) ∧
      (∀ r, L r α ≤ L r β ∨ L r β ≤ L r α) := by
  suffices h : ∀ M : ℕ, ∀ α β : Fin m →₀ ℕ,
      toricMeasure (α - β) + toricMeasure (β - α) = M →
      ∃ (R : ℕ) (ψ : Fin R → (Fin m → ℝ) → (Fin m → ℝ))
        (L : Fin R → (Fin m →₀ ℕ) →+ (Fin m →₀ ℕ)),
        (∀ r, IsQuasianalyticMap C (ψ r)) ∧ (∀ r, ψ r 0 = 0) ∧
        (∀ r {γ₁ γ₂}, γ₁ ≤ γ₂ → L r γ₁ ≤ L r γ₂) ∧
        (∀ r (γ : Fin m →₀ ℕ) x,
          ∏ k : Fin m, (ψ r x k) ^ (γ k) = ∏ k : Fin m, (x k) ^ (L r γ k)) ∧
        (∀ x ∈ Real.unitCube m, ∃ r, ∃ y ∈ Real.unitCube m, ψ r y = x) ∧
        (∀ r, L r α ≤ L r β ∨ L r β ≤ L r α) from
    h _ α β rfl
  intro M
  induction M using Nat.strongRecOn with
  | ind M ih =>
    intro α β hM
    by_cases hcmp : α ≤ β ∨ β ≤ α
    · refine ⟨1, fun _ ↦ id, fun _ ↦ AddMonoidHom.id _, fun _ ↦ IsQuasianalyticMap.id hC m,
        fun _ ↦ rfl, fun _ _ _ h ↦ h, fun _ _ _ ↦ rfl,
        fun x hx ↦ ⟨0, x, hx, rfl⟩, fun _ ↦ hcmp⟩
    · have ha_ne : α - β ≠ 0 := fun h0 ↦ hcmp (Or.inl (tsub_eq_zero_iff_le.mp h0))
      have hb_ne : β - α ≠ 0 := fun h0 ↦ hcmp (Or.inr (tsub_eq_zero_iff_le.mp h0))
      have ha_pos : 0 < toricMax (α - β) :=
        Nat.pos_of_ne_zero (mt (toricMax_eq_zero_iff (α - β)).mp ha_ne)
      have hb_pos : 0 < toricMax (β - α) :=
        Nat.pos_of_ne_zero (mt (toricMax_eq_zero_iff (β - α)).mp hb_ne)
      obtain ⟨i, hi_max⟩ := exists_eq_toricMax_of_pos ha_pos
      obtain ⟨j, hj_max⟩ := exists_eq_toricMax_of_pos hb_pos
      have hij : i ≠ j := by
        intro h; subst h
        have h1 : 0 < (α - β) i := by omega
        have h2 : 0 < (β - α) i := by omega
        simp only [Finsupp.tsub_apply] at h1 h2; omega
      have hlt1 : toricMeasure (blowupExp i j α - blowupExp i j β) +
          toricMeasure (blowupExp i j β - blowupExp i j α) < M := by
        rw [← hM]
        exact toricPairMeasure_blowup_lt (by omega) (by omega) hi_max hj_max
      have hlt2 : toricMeasure (blowupExp j i α - blowupExp j i β) +
          toricMeasure (blowupExp j i β - blowupExp j i α) < M := by
        rw [← hM, add_comm (toricMeasure (α - β)),
          add_comm (toricMeasure (blowupExp j i α - blowupExp j i β))]
        exact toricPairMeasure_blowup_lt (by omega) (by omega) hj_max hi_max
      obtain ⟨R₁, ψ₁, L₁, hψ₁, hψ₁0, hL₁, hprod₁, hcov₁, hcmp₁⟩ :=
        ih _ hlt1 (blowupExp i j α) (blowupExp i j β) rfl
      obtain ⟨R₂, ψ₂, L₂, hψ₂, hψ₂0, hL₂, hprod₂, hcov₂, hcmp₂⟩ :=
        ih _ hlt2 (blowupExp j i α) (blowupExp j i β) rfl
      let ψ₀ : Fin 2 → (Fin m → ℝ) → (Fin m → ℝ) :=
        Fin.cases (blowupMap i j) (fun _ ↦ blowupMap j i)
      let L₀ : Fin 2 → (Fin m →₀ ℕ) →+ (Fin m →₀ ℕ) :=
        Fin.cases (blowupExp i j) (fun _ ↦ blowupExp j i)
      let S : Fin 2 → ℕ := Fin.cases R₁ (fun _ ↦ R₂)
      let φ : ∀ r : Fin 2, Fin (S r) → (Fin m → ℝ) → (Fin m → ℝ) :=
        Fin.cases ψ₁ (fun _ ↦ ψ₂)
      let Mhom : ∀ r : Fin 2, Fin (S r) → (Fin m →₀ ℕ) →+ (Fin m →₀ ℕ) :=
        Fin.cases L₁ (fun _ ↦ L₂)
      obtain ⟨T, e, hΨ, hΨ0, hN_mono, hprodT, hcovT⟩ :=
        toric_cover_comp hC ψ₀ L₀
          (fun r ↦ Fin.cases (isQuasianalyticMap_blowupMap hC i j)
            (fun _ ↦ isQuasianalyticMap_blowupMap hC j i) r)
          (fun r ↦ Fin.cases (blowupMap_zero i j) (fun _ ↦ blowupMap_zero j i) r)
          (fun r _ _ h ↦ Fin.cases (blowupExp_mono i j h) (fun _ ↦ blowupExp_mono j i h) r)
          (fun r γ x ↦ Fin.cases (prod_pow_blowupMap hij γ x)
            (fun _ ↦ prod_pow_blowupMap hij.symm γ x) r)
          (fun x hx ↦ by
            rcases blowupMap_cover hij hx with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
            · exact ⟨0, y, hy, rfl⟩
            · exact ⟨1, y, hy, rfl⟩)
          S φ Mhom
          (fun r ↦ Fin.cases hψ₁ (fun _ ↦ hψ₂) r)
          (fun r ↦ Fin.cases hψ₁0 (fun _ ↦ hψ₂0) r)
          (fun r ↦ Fin.cases (fun l _ _ h ↦ hL₁ l h) (fun _ l _ _ h ↦ hL₂ l h) r)
          (fun r ↦ Fin.cases hprod₁ (fun _ ↦ hprod₂) r)
          (fun r ↦ Fin.cases hcov₁ (fun _ ↦ hcov₂) r)
      refine ⟨T, fun t x ↦ ψ₀ (e t).1 (φ (e t).1 (e t).2 x),
        fun t ↦ (Mhom (e t).1 (e t).2).comp (L₀ (e t).1),
        hΨ, hΨ0, hN_mono, hprodT, hcovT, fun t ↦ ?_⟩
      dsimp only
      rcases e t with ⟨r, l⟩
      exact Fin.cases (motive := fun r ↦ ∀ l : Fin (S r),
        ((Mhom r l).comp (L₀ r)) α ≤ ((Mhom r l).comp (L₀ r)) β ∨
        ((Mhom r l).comp (L₀ r)) β ≤ ((Mhom r l).comp (L₀ r)) α)
        (fun l ↦ hcmp₁ l) (fun _ l ↦ hcmp₂ l) r l

private theorem exists_toric_cover_insert (hC : IsQuasianalyticClass C) {m : ℕ} :
    ∀ (s : ℕ) (α₀ : Fin m →₀ ℕ) (α : Fin s → (Fin m →₀ ℕ)),
      ∃ (R : ℕ) (ψ : Fin R → (Fin m → ℝ) → (Fin m → ℝ))
        (L : Fin R → (Fin m →₀ ℕ) →+ (Fin m →₀ ℕ)),
        (∀ r, IsQuasianalyticMap C (ψ r)) ∧ (∀ r, ψ r 0 = 0) ∧
        (∀ r {γ₁ γ₂}, γ₁ ≤ γ₂ → L r γ₁ ≤ L r γ₂) ∧
        (∀ r (γ : Fin m →₀ ℕ) x,
          ∏ k : Fin m, (ψ r x k) ^ (γ k) = ∏ k : Fin m, (x k) ^ (L r γ k)) ∧
        (∀ x ∈ Real.unitCube m, ∃ r, ∃ y ∈ Real.unitCube m, ψ r y = x) ∧
        (∀ r (k : Fin s), L r α₀ ≤ L r (α k) ∨ L r (α k) ≤ L r α₀)
  | 0, _, _ =>
    ⟨1, fun _ ↦ id, fun _ ↦ AddMonoidHom.id _, fun _ ↦ IsQuasianalyticMap.id hC m,
      fun _ ↦ rfl, fun _ _ _ h ↦ h, fun _ _ _ ↦ rfl,
      fun x hx ↦ ⟨0, x, hx, rfl⟩, fun _ k ↦ k.elim0⟩
  | s + 1, α₀, α => by
    obtain ⟨R₁, ψ₁, L₁, hψ₁, hψ₁0, hL₁, hprod₁, hcov₁, hcmp₁⟩ :=
      hC.exists_toric_cover_pair α₀ (α 0)
    have hsub : ∀ r : Fin R₁,
        ∃ (S : ℕ) (φ : Fin S → (Fin m → ℝ) → (Fin m → ℝ))
          (M : Fin S → (Fin m →₀ ℕ) →+ (Fin m →₀ ℕ)),
          (∀ l, IsQuasianalyticMap C (φ l)) ∧ (∀ l, φ l 0 = 0) ∧
          (∀ l {γ₁ γ₂}, γ₁ ≤ γ₂ → M l γ₁ ≤ M l γ₂) ∧
          (∀ l (γ : Fin m →₀ ℕ) x,
            ∏ k : Fin m, (φ l x k) ^ (γ k) = ∏ k : Fin m, (x k) ^ (M l γ k)) ∧
          (∀ x ∈ Real.unitCube m, ∃ l, ∃ y ∈ Real.unitCube m, φ l y = x) ∧
          (∀ l (k : Fin s), M l (L₁ r α₀) ≤ M l (L₁ r (α k.succ)) ∨
            M l (L₁ r (α k.succ)) ≤ M l (L₁ r α₀)) := fun r ↦
      hC.exists_toric_cover_insert s (L₁ r α₀) (fun k ↦ L₁ r (α k.succ))
    choose S φ M hφ hφ0 hM hprod₂ hcov₂ hcmp₂ using hsub
    obtain ⟨T, e, hΨ, hΨ0, hN_mono, hprodT, hcovT⟩ :=
      toric_cover_comp hC ψ₁ L₁ hψ₁ hψ₁0 hL₁ hprod₁ hcov₁ S φ M hφ hφ0 hM hprod₂ hcov₂
    refine ⟨T, fun t x ↦ ψ₁ (e t).1 (φ (e t).1 (e t).2 x),
      fun t ↦ (M (e t).1 (e t).2).comp (L₁ (e t).1),
      hΨ, hΨ0, hN_mono, hprodT, hcovT, fun t k ↦ ?_⟩
    refine Fin.cases ?_ (fun j ↦ ?_) k
    · rcases hcmp₁ (e t).1 with hle | hle
      · exact Or.inl (hM (e t).1 (e t).2 hle)
      · exact Or.inr (hM (e t).1 (e t).2 hle)
    · exact hcmp₂ (e t).1 (e t).2 j

/-- **Finite toric blowup covering.** Given any finite tuple `α : Fin s → (Fin m →₀ ℕ)`, there is
a finite covering of `Real.unitCube m` by monomial-preserving quasianalytic cube maps fixing `0`
such that on every chart, the pulled-back exponents `L r (α k)` are pairwise comparable. -/
theorem exists_toric_cover_fin (hC : IsQuasianalyticClass C) {m : ℕ} :
    ∀ (s : ℕ) (α : Fin s → (Fin m →₀ ℕ)),
      ∃ (R : ℕ) (ψ : Fin R → (Fin m → ℝ) → (Fin m → ℝ))
        (L : Fin R → (Fin m →₀ ℕ) →+ (Fin m →₀ ℕ)),
        (∀ r, IsQuasianalyticMap C (ψ r)) ∧ (∀ r, ψ r 0 = 0) ∧
        (∀ r {γ₁ γ₂}, γ₁ ≤ γ₂ → L r γ₁ ≤ L r γ₂) ∧
        (∀ r (γ : Fin m →₀ ℕ) x,
          ∏ k : Fin m, (ψ r x k) ^ (γ k) = ∏ k : Fin m, (x k) ^ (L r γ k)) ∧
        (∀ x ∈ Real.unitCube m, ∃ r, ∃ y ∈ Real.unitCube m, ψ r y = x) ∧
        (∀ r (a b : Fin s), L r (α a) ≤ L r (α b) ∨ L r (α b) ≤ L r (α a))
  | 0, _ =>
    ⟨1, fun _ ↦ id, fun _ ↦ AddMonoidHom.id _, fun _ ↦ IsQuasianalyticMap.id hC m,
      fun _ ↦ rfl, fun _ _ _ h ↦ h, fun _ _ _ ↦ rfl,
      fun x hx ↦ ⟨0, x, hx, rfl⟩, fun _ a _ ↦ a.elim0⟩
  | s + 1, α => by
    obtain ⟨R₁, ψ₁, L₁, hψ₁, hψ₁0, hL₁, hprod₁, hcov₁, hcmp₁⟩ :=
      hC.exists_toric_cover_fin s (fun k ↦ α k.succ)
    have hsub : ∀ r : Fin R₁,
        ∃ (S : ℕ) (φ : Fin S → (Fin m → ℝ) → (Fin m → ℝ))
          (M : Fin S → (Fin m →₀ ℕ) →+ (Fin m →₀ ℕ)),
          (∀ l, IsQuasianalyticMap C (φ l)) ∧ (∀ l, φ l 0 = 0) ∧
          (∀ l {γ₁ γ₂}, γ₁ ≤ γ₂ → M l γ₁ ≤ M l γ₂) ∧
          (∀ l (γ : Fin m →₀ ℕ) x,
            ∏ k : Fin m, (φ l x k) ^ (γ k) = ∏ k : Fin m, (x k) ^ (M l γ k)) ∧
          (∀ x ∈ Real.unitCube m, ∃ l, ∃ y ∈ Real.unitCube m, φ l y = x) ∧
          (∀ l (k : Fin s), M l (L₁ r (α 0)) ≤ M l (L₁ r (α k.succ)) ∨
            M l (L₁ r (α k.succ)) ≤ M l (L₁ r (α 0))) := fun r ↦
      hC.exists_toric_cover_insert s (L₁ r (α 0)) (fun k ↦ L₁ r (α k.succ))
    choose S φ M hφ hφ0 hM hprod₂ hcov₂ hcmp₂ using hsub
    obtain ⟨T, e, hΨ, hΨ0, hN_mono, hprodT, hcovT⟩ :=
      toric_cover_comp hC ψ₁ L₁ hψ₁ hψ₁0 hL₁ hprod₁ hcov₁ S φ M hφ hφ0 hM hprod₂ hcov₂
    refine ⟨T, fun t x ↦ ψ₁ (e t).1 (φ (e t).1 (e t).2 x),
      fun t ↦ (M (e t).1 (e t).2).comp (L₁ (e t).1),
      hΨ, hΨ0, hN_mono, hprodT, hcovT, fun t a b ↦ ?_⟩
    refine Fin.cases ?_ (fun a' ↦ ?_) a
    · refine Fin.cases (Or.inl le_rfl) (fun b' ↦ hcmp₂ (e t).1 (e t).2 b') b
    · refine Fin.cases (Or.symm (hcmp₂ (e t).1 (e t).2 a')) (fun b' ↦ ?_) b
      rcases hcmp₁ (e t).1 a' b' with hle | hle
      · exact Or.inl (hM (e t).1 (e t).2 hle)
      · exact Or.inr (hM (e t).1 (e t).2 hle)

/-- Any non-empty finite totally preordered family of multi-indices has a minimum element. -/
theorem exists_min_of_total_le {m : ℕ} :
    ∀ {s : ℕ}, 0 < s → ∀ (γ : Fin s → (Fin m →₀ ℕ)),
      (∀ a b : Fin s, γ a ≤ γ b ∨ γ b ≤ γ a) →
      ∃ k₀ : Fin s, ∀ k : Fin s, γ k₀ ≤ γ k
  | 0, hs, _, _ => absurd hs (Nat.lt_irrefl 0)
  | 1, _, _, _ => ⟨0, fun k ↦ by fin_cases k; exact le_rfl⟩
  | s + 2, _, γ, htot => by
    obtain ⟨k₁, hk₁⟩ := exists_min_of_total_le (Nat.succ_pos s) (fun k ↦ γ k.succ)
      (fun a b ↦ htot a.succ b.succ)
    rcases htot 0 k₁.succ with hle | hle
    · refine ⟨0, fun k ↦ Fin.cases le_rfl (fun j ↦ le_trans hle (hk₁ j)) k⟩
    · refine ⟨k₁.succ, fun k ↦ Fin.cases hle (fun j ↦ hk₁ j) k⟩

/-! ### 2. Coordinatewise power-sign coverings -/

/-- The signed power map `x ↦ (fun i ↦ (±1) * (x i)^D)` for `D : ℕ` and `σ : Fin m → Bool`. -/
def powerSignMap {m : ℕ} (D : ℕ) (σ : Fin m → Bool) (x : Fin m → ℝ) : Fin m → ℝ :=
  fun i ↦ (if σ i then (1 : ℝ) else -1) * (x i) ^ D

theorem powerSignMap_zero {m D : ℕ} (hD : 0 < D) (σ : Fin m → Bool) :
    powerSignMap D σ 0 = 0 := by
  ext i
  simp [powerSignMap, zero_pow (Nat.ne_of_gt hD)]

theorem isQuasianalyticMap_powerSignMap (hC : IsQuasianalyticClass C) {m : ℕ}
    (D : ℕ) (σ : Fin m → Bool) :
    IsQuasianalyticMap C (powerSignMap D σ) :=
  IsQuasianalyticMap.powerSign hC D σ

theorem prod_pow_powerSignMap {m : ℕ} (D : ℕ) (σ : Fin m → Bool) (γ : Fin m →₀ ℕ)
    (x : Fin m → ℝ) :
    ∏ i : Fin m, (powerSignMap D σ x i) ^ (γ i) =
      (∏ i : Fin m, (if σ i then (1 : ℝ) else -1) ^ (γ i)) *
        ∏ i : Fin m, (x i) ^ ((D • γ) i) := by
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp only [powerSignMap, mul_pow, ← pow_mul, Finsupp.smul_apply, smul_eq_mul]

theorem powerSignMap_sign_ne_zero {m : ℕ} (σ : Fin m → Bool) (γ : Fin m →₀ ℕ) :
    (∏ i : Fin m, (if σ i then (1 : ℝ) else -1) ^ (γ i)) ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ ?_
  cases σ i <;> norm_num

/-- For `D ≥ 1`, the `2^m` maps `powerSignMap D σ` cover `Real.unitCube m`. -/
theorem powerSignMap_cover {m D : ℕ} (hD : 0 < D) {x : Fin m → ℝ} (hx : x ∈ Real.unitCube m) :
    ∃ σ : Fin m → Bool, ∃ y ∈ Real.unitCube m, powerSignMap D σ y = x := by
  classical
  let σ : Fin m → Bool := fun i ↦ decide (0 ≤ x i)
  let y : Fin m → ℝ := fun i ↦ |x i| ^ ((D : ℝ)⁻¹)
  refine ⟨σ, y, Real.mem_unitCube_iff.mpr fun i ↦ ?_, ?_⟩
  · have hxi : |x i| ≤ 1 := abs_le.mpr (Real.mem_unitCube_iff.mp hx i)
    have hy0 : 0 ≤ y i := Real.rpow_nonneg (abs_nonneg _) _
    have hy1 : y i ≤ 1 := Real.rpow_le_one (abs_nonneg _) hxi (by positivity)
    exact ⟨by linarith, hy1⟩
  · ext i
    dsimp only [powerSignMap, y]
    have hD_ne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hD)
    have hpow : (|x i| ^ ((D : ℝ)⁻¹)) ^ D = |x i| := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _), inv_mul_cancel₀ hD_ne,
        Real.rpow_one]
    rw [hpow]
    by_cases h0 : 0 ≤ x i
    · simp [σ, h0, abs_of_nonneg h0]
    · have hlt : x i < 0 := lt_of_not_ge h0
      simp [σ, h0, abs_of_neg hlt]

/-! ### 3. Fiber-zero compactness covering and overconvergent translate-scale -/

/-- **Fiber-zero compactness covering lemma.** If continuous maps `ψ r : unitCube m → ℝ^m`
(`r : Fin R`) cover `Metric.ball 0 δ₀`, and at every point `a ∈ unitCube m` in the zero fiber
`ψ r a = 0` we are given positive scales `ε r a` and ball radii `δ r a`, then finitely many such
centered charts cover a smaller ball `Metric.ball 0 ρ` via points `w ∈ Metric.ball 0 (δ r a)`. -/
theorem exists_finite_fiber_zero_cover {m R : ℕ}
    (ψ : Fin R → (Fin m → ℝ) → (Fin m → ℝ))
    (hcont : ∀ r, ContinuousOn (ψ r) (Real.unitCube m))
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hcov : Metric.ball (0 : Fin m → ℝ) δ₀ ⊆ ⋃ r : Fin R, ψ r '' Real.unitCube m)
    (ε δ : (r : Fin R) → (a : Fin m → ℝ) → a ∈ Real.unitCube m → ψ r a = 0 → ℝ)
    (hε : ∀ r a ha h0, 0 < ε r a ha h0)
    (hδ : ∀ r a ha h0, 0 < δ r a ha h0) :
    ∃ (S : Finset (Σ r : Fin R, {a : Fin m → ℝ // a ∈ Real.unitCube m ∧ ψ r a = 0}))
      (ρ : ℝ), 0 < ρ ∧
      ∀ x ∈ Metric.ball (0 : Fin m → ℝ) ρ,
        ∃ p ∈ S, ∃ w ∈ Metric.ball (0 : Fin m → ℝ) (δ p.1 p.2.1 p.2.2.1 p.2.2.2),
          ψ p.1 (p.2.1 + ε p.1 p.2.1 p.2.2.1 p.2.2.2 • w) = x := by
  classical
  have hcube_compact : IsCompact (Real.unitCube m) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hper_r : ∀ r : Fin R,
      ∃ (Fr : Finset {a : Fin m → ℝ // a ∈ Real.unitCube m ∧ ψ r a = 0}) (ρr : ℝ),
        0 < ρr ∧
        ∀ x ∈ Metric.ball (0 : Fin m → ℝ) ρr,
          ∀ y ∈ Real.unitCube m, ψ r y = x →
            ∃ a ∈ Fr, ∃ w ∈ Metric.ball (0 : Fin m → ℝ) (δ r a.1 a.2.1 a.2.2),
              a.1 + ε r a.1 a.2.1 a.2.2 • w = y := by
    intro r
    let Kr : Set (Fin m → ℝ) := {a ∈ Real.unitCube m | ψ r a = 0}
    have hKr_closed : IsClosed Kr := by
      have hpre := (hcont r).preimage_isClosed_of_isClosed hcube_compact.isClosed
        (isClosed_singleton (x := (0 : Fin m → ℝ)))
      have hEq : Kr = Real.unitCube m ∩ ψ r ⁻¹' {(0 : Fin m → ℝ)} := rfl
      rw [hEq]
      exact hpre
    have hKr_compact : IsCompact Kr :=
      hcube_compact.of_isClosed_subset hKr_closed (fun _ ha ↦ ha.1)
    let rad : {a : Fin m → ℝ // a ∈ Real.unitCube m ∧ ψ r a = 0} → ℝ :=
      fun a ↦ ε r a.1 a.2.1 a.2.2 * δ r a.1 a.2.1 a.2.2
    have hrad_pos : ∀ a, 0 < rad a := fun a ↦ mul_pos (hε r a.1 a.2.1 a.2.2) (hδ r a.1 a.2.1 a.2.2)
    have hopen_cov : Kr ⊆ ⋃ a : {a : Fin m → ℝ // a ∈ Real.unitCube m ∧ ψ r a = 0},
        Metric.ball a.1 (rad a) := fun a ha ↦
      Set.mem_iUnion.mpr ⟨⟨a, ha⟩, Metric.mem_ball_self (hrad_pos ⟨a, ha⟩)⟩
    obtain ⟨Fr, hFr_cov⟩ := hKr_compact.elim_finite_subcover
      (fun a : {a : Fin m → ℝ // a ∈ Real.unitCube m ∧ ψ r a = 0} ↦ Metric.ball a.1 (rad a))
      (fun _ ↦ Metric.isOpen_ball) hopen_cov
    let Ur : Set (Fin m → ℝ) := ⋃ a ∈ Fr, Metric.ball a.1 (rad a)
    have hUr_open : IsOpen Ur := isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball
    let Cr : Set (Fin m → ℝ) := Real.unitCube m \ Ur
    have hCr_compact : IsCompact Cr := hcube_compact.diff hUr_open
    have himg_closed : IsClosed (ψ r '' Cr) :=
      (hCr_compact.image_of_continuousOn ((hcont r).mono (fun _ h ↦ h.1))).isClosed
    have h0_notMem : (0 : Fin m → ℝ) ∉ ψ r '' Cr := by
      rintro ⟨y, ⟨hy_cube, hy_notU⟩, hy0⟩
      exact hy_notU (hFr_cov ⟨hy_cube, hy0⟩)
    obtain ⟨ρr, hρr_pos, hball_sub⟩ :=
      Metric.isOpen_iff.mp himg_closed.isOpen_compl 0 h0_notMem
    refine ⟨Fr, ρr, hρr_pos, fun x hx y hy hxy ↦ ?_⟩
    have hy_in_U : y ∈ Ur := by
      by_contra hy_notU
      have : x ∈ ψ r '' Cr := ⟨y, ⟨hy, hy_notU⟩, hxy⟩
      exact hball_sub hx this
    rcases Set.mem_iUnion₂.mp hy_in_U with ⟨a, haFr, hya⟩
    let w : Fin m → ℝ := (ε r a.1 a.2.1 a.2.2)⁻¹ • (y - a.1)
    have hεa : 0 < ε r a.1 a.2.1 a.2.2 := hε r a.1 a.2.1 a.2.2
    have hw_ball : w ∈ Metric.ball (0 : Fin m → ℝ) (δ r a.1 a.2.1 a.2.2) := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_of_pos hεa]
      rw [Metric.mem_ball, dist_eq_norm] at hya
      have hdiv : (ε r a.1 a.2.1 a.2.2)⁻¹ * ‖y - a.1‖ <
          (ε r a.1 a.2.1 a.2.2)⁻¹ * rad a :=
        mul_lt_mul_of_pos_left hya (inv_pos.mpr hεa)
      simpa [rad, inv_mul_cancel_left₀ (ne_of_gt hεa)] using hdiv
    refine ⟨a, haFr, w, hw_ball, ?_⟩
    dsimp only [w]
    rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hεa), one_smul, add_sub_cancel]
  choose Fr ρr hρr_pos hFr_spec using hper_r
  let S : Finset (Σ r : Fin R, {a : Fin m → ℝ // a ∈ Real.unitCube m ∧ ψ r a = 0}) :=
    Finset.univ.sigma Fr
  have hρ_ex : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ δ₀ ∧ ∀ r : Fin R, ρ ≤ ρr r := by
    by_cases hR : R = 0
    · subst hR; exact ⟨δ₀, hδ₀, le_rfl, fun r ↦ r.elim0⟩
    · have hne : (Finset.univ : Finset (Fin R)).Nonempty :=
        ⟨⟨0, Nat.pos_of_ne_zero hR⟩, Finset.mem_univ _⟩
      let ρ_min := Finset.univ.inf' hne ρr
      have hρ_min_pos : 0 < ρ_min := (Finset.lt_inf'_iff hne).mpr fun r _ ↦ hρr_pos r
      refine ⟨min δ₀ ρ_min, lt_min hδ₀ hρ_min_pos, min_le_left _ _, fun r ↦
        le_trans (min_le_right _ _) (Finset.inf'_le ρr (Finset.mem_univ r))⟩
  obtain ⟨ρ, hρ_pos, hρ_le0, hρ_ler⟩ := hρ_ex
  refine ⟨S, ρ, hρ_pos, fun x hx ↦ ?_⟩
  have hx0 : x ∈ Metric.ball (0 : Fin m → ℝ) δ₀ :=
    Metric.ball_subset_ball hρ_le0 hx
  rcases Set.mem_iUnion.mp (hcov hx0) with ⟨r, y, hy, hxy⟩
  have hxr : x ∈ Metric.ball (0 : Fin m → ℝ) (ρr r) :=
    Metric.ball_subset_ball (hρ_ler r) hx
  obtain ⟨a, haFr, w, hw_ball, hwy⟩ := hFr_spec r x hxr y hy hxy
  refine ⟨⟨r, a⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ r, haFr⟩, w, hw_ball, ?_⟩
  rw [hwy, hxy]

/-- **Overconvergent translate-scale at a zero-fiber point `a` preserving monomializations.**
Given `ψ : IsQuasianalyticMap C` and `a ∈ unitCube m` with `ψ a = 0`, together with finitely many
functions `h k ∈ C m` already monomialized as `h k (ψ y) = (∏ i, y_i^{γ k i}) * u k y` with
nonvanishing `u k ∈ C m` on `unitCube m`, there exists `ε > 0` such that `ψ_a(w) = ψ (a + ε • w)`
is STILL an `IsQuasianalyticMap C` fixing `0`, and each `h k ∘ ψ_a` is monomialized on `unitCube m`
with reduced exponent `γ' k i = if a i = 0 then γ k i else 0`. -/
theorem exists_translate_scale_map_zero (hC : IsQuasianalyticClass C) {m s : ℕ}
    {ψ : (Fin m → ℝ) → (Fin m → ℝ)} (hψ : IsQuasianalyticMap C ψ)
    {a : Fin m → ℝ} (ha : a ∈ Real.unitCube m) (hψa : ψ a = 0)
    (h : Fin s → (Fin m → ℝ) → ℝ) (hh : ∀ k, h k ∈ C m)
    (γ : Fin s → (Fin m →₀ ℕ)) (u : Fin s → (Fin m → ℝ) → ℝ)
    (hu : ∀ k, u k ∈ C m) (hu_ne : ∀ k, ∀ y ∈ Real.unitCube m, u k y ≠ 0)
    (hmon : ∀ k, ∀ y ∈ Real.unitCube m,
      h k (ψ y) = (∏ i : Fin m, (y i) ^ (γ k i)) * u k y) :
    ∃ (ε : ℝ) (v : Fin s → (Fin m → ℝ) → ℝ),
      0 < ε ∧ ε ≤ 1 ∧
      IsQuasianalyticMap C (fun w ↦ ψ (a + ε • w)) ∧
      ψ (a + ε • (0 : Fin m → ℝ)) = 0 ∧
      (∀ k, v k ∈ C m) ∧
      (∀ k, ∀ w ∈ Real.unitCube m, v k w ≠ 0) ∧
      (∀ k, ∀ w ∈ Real.unitCube m,
        h k (ψ (a + ε • w)) =
          (∏ i : Fin m, (w i) ^ (if a i = 0 then γ k i else 0)) * v k w) := by
  classical
  -- Step 1: common overconvergent translate-scale radius for all components of ψ and u.
  let allF : Fin (m + s) → (Fin m → ℝ) → ℝ := Fin.addCases (fun i y ↦ ψ y i) u
  have hallF : ∀ t : Fin (m + s), allF t ∈ C m := fun t ↦
    Fin.addCases (motive := fun t ↦ allF t ∈ C m)
      (fun i ↦ by simpa [allF] using hψ.1 i)
      (fun k ↦ by simpa [allF] using hu k) t
  obtain ⟨ρ₁, hρ₁_pos, _, hρ₁_mem⟩ := hC.exists_common_translate_scale hallF ha
  -- Step 2: open neighborhood of `a` where `ψ y ∈ unitCube m`, `u k y ≠ 0`, and `hmon` hold.
  obtain ⟨Uψ, hUψ_open, hUψ_sub, hUψ_cd⟩ := hψ.smooth hC
  have hψ_contAt : ContinuousAt ψ a :=
    hUψ_cd.continuousOn.continuousAt (hUψ_open.mem_nhds (hUψ_sub ha))
  obtain ⟨ρ₂, hρ₂_pos, hρ₂_ball⟩ :=
    Metric.continuousAt_iff.mp hψ_contAt (1 : ℝ) zero_lt_one
  have hu_open : ∀ k : Fin s, ∃ ρ : ℝ, 0 < ρ ∧
      ∀ y ∈ Metric.ball a ρ, u k y ≠ 0 := fun k ↦ by
    obtain ⟨Uk, hUk_open, hUk_sub, hUk_cd⟩ := hC.smooth (hu k)
    have hcont : ContinuousAt (u k) a :=
      hUk_cd.continuousOn.continuousAt (hUk_open.mem_nhds (hUk_sub ha))
    have hne : u k a ≠ 0 := hu_ne k a ha
    have hev : ∀ᶠ y in nhds a, u k y ≠ 0 := hcont.eventually_ne hne
    obtain ⟨ρ, hρ_pos, hsub⟩ := Metric.eventually_nhds_iff_ball.mp hev
    exact ⟨ρ, hρ_pos, hsub⟩
  choose ρu hρu_pos hρu_ne using hu_open
  have hmon_open : ∀ k : Fin s, ∃ ρ : ℝ, 0 < ρ ∧
      ∀ y ∈ Metric.ball a ρ, h k (ψ y) = (∏ i : Fin m, (y i) ^ (γ k i)) * u k y := fun k ↦ by
    have hF1 : (fun y ↦ h k (ψ y)) ∈ C m := hψ.pullback hC (hh k)
    have hF2 : (fun y ↦ (∏ i : Fin m, (y i) ^ (γ k i)) * u k y) ∈ C m :=
      hC.mul (hC.monomial (γ k)) (hu k)
    obtain ⟨V, hV_open, hV_sub, hV_eq⟩ :=
      hC.exists_open_eqOn_of_eqOn_unitCube hF1 hF2 (hmon k)
    obtain ⟨ρ, hρ_pos, hsub⟩ := Metric.isOpen_iff.mp hV_open a (hV_sub ha)
    exact ⟨ρ, hρ_pos, fun y hy ↦ hV_eq (hsub hy)⟩
  choose ρm hρm_pos hρm_eq using hmon_open
  -- Step 3: positive bound keeping non-zero coordinates `a i ≠ 0` away from `0`.
  have ha_coord_pos : ∀ i : Fin m, 0 < (if a i = 0 then (1 : ℝ) else |a i| / 2) := fun i ↦ by
    split_ifs with h0
    · norm_num
    · exact half_pos (abs_pos.mpr h0)
  -- Take ε smaller than all bounds.
  let bounds : List ℝ :=
    [1, ρ₁, ρ₂ / 2] ++
    (List.finRange s).map (fun k ↦ ρu k / 2) ++
    (List.finRange s).map (fun k ↦ ρm k / 2) ++
    (List.finRange m).map (fun i ↦ if a i = 0 then (1 : ℝ) else |a i| / 2)
  have hbounds_pos : ∀ r ∈ bounds, 0 < r := by
    intro r hr
    simp only [bounds, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map, List.mem_finRange, true_and] at hr
    rcases hr with (((rfl | rfl | rfl) | ⟨k, rfl⟩) | ⟨k, rfl⟩) | ⟨i, rfl⟩
    · norm_num
    · exact hρ₁_pos
    · exact half_pos hρ₂_pos
    · exact half_pos (hρu_pos k)
    · exact half_pos (hρm_pos k)
    · exact ha_coord_pos i
  let ε : ℝ := bounds.foldr min 1
  have hε_pos : 0 < ε := by
    have hfold : ∀ l : List ℝ, (∀ r ∈ l, 0 < r) → 0 < l.foldr min 1 := by
      intro l hl
      induction l with
      | nil => norm_num
      | cons x xs ih =>
        exact lt_min (hl x (List.mem_cons_self ..))
          (ih fun y hy ↦ hl y (List.mem_cons_of_mem x hy))
    exact hfold bounds hbounds_pos
  have hε_le : ∀ r ∈ bounds, ε ≤ r := by
    have hfold : ∀ (l : List ℝ) (r : ℝ), r ∈ l → l.foldr min 1 ≤ r := by
      intro l r hr
      induction l with
      | nil => cases hr
      | cons x xs ih =>
        rcases List.mem_cons.mp hr with rfl | hmem
        · exact min_le_left _ _
        · exact le_trans (min_le_right _ _) (ih hmem)
    exact hfold bounds
  have hε_le_one : ε ≤ 1 := hε_le 1 (by simp [bounds])
  have hε_le_ρ₁ : ε ≤ ρ₁ := hε_le ρ₁ (by simp [bounds])
  have hε_le_ρ₂ : ε ≤ ρ₂ / 2 := hε_le (ρ₂ / 2) (by simp [bounds])
  have hε_le_ρu : ∀ k, ε ≤ ρu k / 2 := fun k ↦
    hε_le (ρu k / 2) (by simp [bounds])
  have hε_le_ρm : ∀ k, ε ≤ ρm k / 2 := fun k ↦
    hε_le (ρm k / 2) (by simp [bounds])
  have hε_le_a : ∀ i, a i ≠ 0 → ε ≤ |a i| / 2 := fun i hi ↦ by
    have h := hε_le (if a i = 0 then (1 : ℝ) else |a i| / 2)
      (by simp only [bounds, List.mem_append, List.mem_map, List.mem_finRange, true_and];
          right; exact ⟨i, rfl⟩)
    simpa [hi] using h
  -- Show `a + ε • w ∈ Metric.ball a (2 * ε)` for `w ∈ unitCube m`.
  have hdist_le : ∀ w ∈ Real.unitCube m, dist (a + ε • w) a ≤ ε := fun w hw ↦ by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hε_pos]
    have hw_le : ‖w‖ ≤ 1 := by
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      rw [Real.norm_eq_abs]
      exact abs_le.mpr (Real.mem_unitCube_iff.mp hw i)
    nlinarith
  have hmem_scale : ∀ t : Fin (m + s), (fun w : Fin m → ℝ ↦ allF t (a + ε • w)) ∈ C m := by
    intro t
    have hratio : |ε / ρ₁| ≤ 1 := by
      rw [abs_of_pos (div_pos hε_pos hρ₁_pos)]
      exact (div_le_one hρ₁_pos).mpr hε_le_ρ₁
    have hcomp := hC.comp_scale (hρ₁_mem t) hratio
    convert hcomp using 1
    ext w
    congr 1; ext i
    have hρ₁_ne : ρ₁ ≠ 0 := ne_of_gt hρ₁_pos
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [hρ₁_ne]
  have hψa_map : IsQuasianalyticMap C (fun w ↦ ψ (a + ε • w)) := by
    refine ⟨fun i ↦ by simpa [allF] using hmem_scale (Fin.castAdd s i), fun w hw ↦ ?_⟩
    have hball : dist (a + ε • w) a < ρ₂ := by
      have := hdist_le w hw; linarith
    have hψ_lt : dist (ψ (a + ε • w)) (ψ a) < 1 := hρ₂_ball hball
    rw [hψa, dist_zero_right] at hψ_lt
    rw [Real.mem_unitCube_iff]
    intro i
    have hi : |ψ (a + ε • w) i| < 1 := by
      rw [← Real.norm_eq_abs]
      exact lt_of_le_of_lt (norm_le_pi_norm _ i) hψ_lt
    exact abs_le.mp (le_of_lt hi)
  -- Build the nonvanishing unit functions `v k`.
  let v : Fin s → (Fin m → ℝ) → ℝ := fun k w ↦
    (∏ i : Fin m, (if a i = 0 then ε else a i + ε * w i) ^ (γ k i)) * u k (a + ε • w)
  have hv_mem : ∀ k, v k ∈ C m := fun k ↦ by
    refine hC.mul (hC.finset_prod Finset.univ fun i _ ↦ ?_)
      (by simpa [allF] using hmem_scale (Fin.natAdd m k))
    by_cases h0 : a i = 0
    · simpa [h0] using hC.const m (ε ^ (γ k i))
    · simpa [h0] using hC.pow (hC.add (hC.const m (a i)) (hC.smul ε (hC.proj i))) (γ k i)
  have hv_ne : ∀ k, ∀ w ∈ Real.unitCube m, v k w ≠ 0 := fun k w hw ↦ by
    refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ ?_) ?_
    · split_ifs with h0
      · exact ne_of_gt hε_pos
      · have hwi : |w i| ≤ 1 := abs_le.mpr (Real.mem_unitCube_iff.mp hw i)
        have hεi : ε ≤ |a i| / 2 := hε_le_a i h0
        have hmul : |ε * w i| ≤ |a i| / 2 := by
          rw [abs_mul, abs_of_pos hε_pos]
          nlinarith [abs_nonneg (w i)]
        intro heq
        have habs : |a i| = |ε * w i| := by
          have : a i = -(ε * w i) := by linarith
          rw [this, abs_neg]
        have : 0 < |a i| := abs_pos.mpr h0
        linarith
    · refine hρu_ne k (a + ε • w) ?_
      rw [Metric.mem_ball]
      have := hdist_le w hw
      linarith [hε_le_ρu k]
  have hv_eq : ∀ k, ∀ w ∈ Real.unitCube m,
      h k (ψ (a + ε • w)) =
        (∏ i : Fin m, (w i) ^ (if a i = 0 then γ k i else 0)) * v k w := fun k w hw ↦ by
    have hball : a + ε • w ∈ Metric.ball a (ρm k) := by
      rw [Metric.mem_ball]; have := hdist_le w hw; linarith [hε_le_ρm k]
    rw [hρm_eq k (a + ε • w) hball]
    dsimp only [v]
    rw [← mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs with h0
    · rw [h0, zero_add, mul_pow, mul_comm]
    · simp
  refine ⟨ε, v, hε_pos, hε_le_one, hψa_map, by simpa using hψa, hv_mem, hv_ne, hv_eq⟩

/-! ### 4. One-dimensional polynomial multiplicity bounds for Charts A and B -/

private lemma eval_iterate_derivative_eq_iterate_deriv (p : Polynomial ℝ) :
    ∀ r : ℕ, ∀ t : ℝ, (Polynomial.derivative^[r] p).eval t = (deriv^[r] (fun s ↦ p.eval s)) t
  | 0, _ => rfl
  | r + 1, t => by
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have hderiv : deriv (fun s ↦ p.eval s) = fun s ↦ (Polynomial.derivative p).eval s := by
      ext s
      exact (Polynomial.hasDerivAt p s).deriv
    rw [hderiv]
    exact eval_iterate_derivative_eq_iterate_deriv (Polynomial.derivative p) r t

private lemma eval_iterate_derivative_pow_sub_mul (t₀ : ℝ) :
    ∀ (r : ℕ) (q : Polynomial ℝ),
      (Polynomial.derivative^[r] ((Polynomial.X - Polynomial.C t₀) ^ r * q)).eval t₀ =
        (r.factorial : ℝ) * q.eval t₀
  | 0, q => by simp
  | r + 1, q => by
    rw [Function.iterate_succ_apply]
    have hder : Polynomial.derivative ((Polynomial.X - Polynomial.C t₀) ^ (r + 1) * q) =
        (Polynomial.X - Polynomial.C t₀) ^ r *
          (Polynomial.C ((r + 1 : ℕ) : ℝ) * q +
            (Polynomial.X - Polynomial.C t₀) * Polynomial.derivative q) := by
      rw [Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_sub,
        Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, mul_one, pow_succ]
      simp only [Nat.add_sub_cancel, Polynomial.C_eq_natCast]
      ring
    rw [hder, eval_iterate_derivative_pow_sub_mul t₀ r]
    simp [Nat.factorial_succ]
    ring

private lemma pow_sub_dvd_of_iterate_derivative_eval_zero (p : Polynomial ℝ) (t₀ : ℝ) :
    ∀ r : ℕ, (∀ j < r, (Polynomial.derivative^[j] p).eval t₀ = 0) →
      (Polynomial.X - Polynomial.C t₀) ^ r ∣ p
  | 0, _ => by simp
  | r + 1, hvan => by
    obtain ⟨q, hq⟩ := pow_sub_dvd_of_iterate_derivative_eval_zero p t₀ r
      (fun j hj ↦ hvan j (Nat.lt_succ_of_lt hj))
    have hr := hvan r (Nat.lt_succ_self r)
    rw [hq, eval_iterate_derivative_pow_sub_mul t₀ r q] at hr
    have hq0 : q.eval t₀ = 0 :=
      (mul_eq_zero.mp hr).resolve_left (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r))
    obtain ⟨q', hq'⟩ := Polynomial.dvd_iff_isRoot.mpr hq0
    refine ⟨q', ?_⟩
    rw [hq, hq', pow_succ, mul_assoc]

private lemma coeff_sub_top_pow_sub (t₀ : ℝ) :
    ∀ d : ℕ, 1 ≤ d →
      ((Polynomial.X - Polynomial.C t₀) ^ d).coeff (d - 1) = -((d : ℝ) * t₀)
  | 0, hd => absurd hd (by omega)
  | 1, _ => by simp
  | d + 2, _ => by
    have hprev := coeff_sub_top_pow_sub t₀ (d + 1) (by omega)
    rw [pow_succ, mul_sub, Polynomial.coeff_sub, Polynomial.coeff_mul_C]
    have hsub1 : d + 2 - 1 = d + 1 := Nat.add_sub_cancel (d + 1) 1
    rw [hsub1, Polynomial.coeff_mul_X]
    have hlead : ((Polynomial.X - Polynomial.C t₀) ^ (d + 1)).coeff (d + 1) = 1 := by
      have hm : ((Polynomial.X - Polynomial.C t₀) ^ (d + 1)).Monic :=
        (Polynomial.monic_X_sub_C t₀).pow (d + 1)
      have hdeg : ((Polynomial.X - Polynomial.C t₀) ^ (d + 1)).natDegree = d + 1 := by
        rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
      have := hm.leadingCoeff
      rw [Polynomial.leadingCoeff, hdeg] at this
      exact this
    simp only [Nat.add_sub_cancel] at hprev
    rw [hprev, hlead]
    push_cast
    ring

/-- **Chart A multiplicity bound.** For `d ≥ 1`, `b₀ ≠ 0`, `c_{d-1} = 0`, and some `c_{k₀} ≠ 0`,
the polynomial `P(t) = b₀ t^d + ∑_{k < d} c_k t^k` has no root of multiplicity `d` on `ℝ`. -/
theorem exists_deriv_ne_zero_of_monic_vanish_subtop {d : ℕ} (hd : 1 ≤ d) {b₀ : ℝ} (hb₀ : b₀ ≠ 0)
    (c : Fin d → ℝ) (hsub : c ⟨d - 1, by omega⟩ = 0) (hne : ∃ k : Fin d, c k ≠ 0) (t₀ : ℝ) :
    ∃ r < d, (deriv^[r] (fun t : ℝ ↦ b₀ * t ^ d + ∑ k : Fin d, c k * t ^ (k : ℕ))) t₀ ≠ 0 := by
  let p : Polynomial ℝ :=
    Polynomial.C b₀ * Polynomial.X ^ d + ∑ k : Fin d, Polynomial.C (c k) * Polynomial.X ^ (k : ℕ)
  have heval : (fun t : ℝ ↦ p.eval t) =
      fun t : ℝ ↦ b₀ * t ^ d + ∑ k : Fin d, c k * t ^ (k : ℕ) := by
    ext t
    dsimp only [p]
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
    congr 1
    change (Polynomial.evalRingHom t)
      (∑ k : Fin d, Polynomial.C (c k) * Polynomial.X ^ (k : ℕ)) = _
    rw [map_sum]
    simp
  rw [← heval]
  by_contra hall
  push Not at hall
  have hvan : ∀ j < d, (Polynomial.derivative^[j] p).eval t₀ = 0 := fun j hj ↦ by
    rw [eval_iterate_derivative_eq_iterate_deriv]; exact hall j hj
  obtain ⟨q, hq⟩ := pow_sub_dvd_of_iterate_derivative_eval_zero p t₀ d hvan
  have hp_coeff : ∀ n : ℕ, p.coeff n =
      (if n = d then b₀ else 0) +
      if h : n < d then c ⟨n, h⟩ else 0 := fun n ↦ by
    dsimp only [p]
    rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    have hsum : (∑ k : Fin d, Polynomial.C (c k) * Polynomial.X ^ (k : ℕ)).coeff n =
        ∑ k : Fin d, (Polynomial.C (c k) * Polynomial.X ^ (k : ℕ)).coeff n :=
      map_sum (Polynomial.lcoeff ℝ n) _ _
    rw [hsum]
    congr 1
    · split_ifs <;> simp
    · by_cases hnd : n < d
      · simp only [hnd, ↓reduceDIte]
        rw [Finset.sum_eq_single ⟨n, hnd⟩]
        · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        · intro k _ hk
          have hne' : (k : ℕ) ≠ n := fun h ↦ hk (Fin.ext h)
          simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne'.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [hnd, ↓reduceDIte]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hne' : n ≠ (k : ℕ) := by omega
        simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne']
  have hp_deg_le : p.natDegree ≤ d := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ ?_
    rw [hp_coeff n]
    have h1 : n ≠ d := by omega
    have h2 : ¬ n < d := by omega
    simp [h1, h2]
  have hp_ne : p ≠ 0 := fun h0 ↦ by
    have hcd := congrArg (fun f : Polynomial ℝ ↦ f.coeff d) h0
    rw [hp_coeff d, Polynomial.coeff_zero] at hcd
    simp only [↓reduceIte, lt_irrefl, ↓reduceDIte, add_zero] at hcd
    exact hb₀ hcd
  have hq_ne : q ≠ 0 := fun h0 ↦ hp_ne (by rw [hq, h0, mul_zero])
  have hpow_ne : (Polynomial.X - Polynomial.C t₀) ^ d ≠ 0 :=
    pow_ne_zero d (Polynomial.X_sub_C_ne_zero t₀)
  have hpow_deg : ((Polynomial.X - Polynomial.C t₀) ^ d).natDegree = d := by
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
  have hq_deg : q.natDegree = 0 := by
    have hmul := Polynomial.natDegree_mul hpow_ne hq_ne
    rw [← hq, hpow_deg] at hmul
    omega
  have hq_eq : q = Polynomial.C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hq_deg
  have hq0_eq : q.coeff 0 = b₀ := by
    have hcd := congrArg (fun f : Polynomial ℝ ↦ f.coeff d) hq
    rw [hq_eq, Polynomial.coeff_mul_C, hp_coeff d] at hcd
    simp only [↓reduceIte, lt_irrefl, ↓reduceDIte, add_zero] at hcd
    have hlead : ((Polynomial.X - Polynomial.C t₀) ^ d).coeff d = 1 := by
      have hm := (Polynomial.monic_X_sub_C t₀).pow d
      have := hm.leadingCoeff
      rw [Polynomial.leadingCoeff, hpow_deg] at this
      exact this
    rw [hlead, one_mul] at hcd
    exact hcd.symm
  have hp_form : p = (Polynomial.X - Polynomial.C t₀) ^ d * Polynomial.C b₀ := by
    rw [hq, hq_eq, hq0_eq]
  have ht₀ : t₀ = 0 := by
    have hcd1 := congrArg (fun f : Polynomial ℝ ↦ f.coeff (d - 1)) hp_form
    rw [Polynomial.coeff_mul_C, coeff_sub_top_pow_sub t₀ d hd, hp_coeff (d - 1)] at hcd1
    have h1 : d - 1 ≠ d := by omega
    have h2 : d - 1 < d := by omega
    simp only [h1, ↓reduceIte, zero_add, h2, ↓reduceDIte, hsub] at hcd1
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hmul0 : (d : ℝ) * t₀ * b₀ = 0 := by linarith
    rcases mul_eq_zero.mp hmul0 with h1 | h2
    · exact (mul_eq_zero.mp h1).resolve_left hd_ne
    · exact absurd h2 hb₀
  obtain ⟨k₀, hk₀⟩ := hne
  have hck₀ := congrArg (fun f : Polynomial ℝ ↦ f.coeff (k₀ : ℕ)) hp_form
  rw [ht₀, map_zero, sub_zero, Polynomial.coeff_mul_C, Polynomial.coeff_X_pow,
    hp_coeff (k₀ : ℕ)] at hck₀
  have hne_k₀ : (k₀ : ℕ) ≠ d := Nat.ne_of_lt k₀.isLt
  simp only [hne_k₀, ↓reduceIte, zero_mul, zero_add, k₀.isLt, ↓reduceDIte] at hck₀
  exact hk₀ hck₀

/-- **Chart B multiplicity bound.** For `d ≥ 2`, `b₀ ≠ 0`, `c_{d-1} = 0`, and some `c_{k₀} ≠ 0`,
the reversed polynomial `Q(t) = b₀ + ∑_{k < d} c_k t^{d - k}` has no root of multiplicity `d`. -/
theorem exists_deriv_ne_zero_of_const_vanish_linear {d : ℕ} (hd : 2 ≤ d) {b₀ : ℝ} (hb₀ : b₀ ≠ 0)
    (c : Fin d → ℝ) (hsub : c ⟨d - 1, by omega⟩ = 0) (t₀ : ℝ) :
    ∃ r < d, (deriv^[r] (fun t : ℝ ↦ b₀ + ∑ k : Fin d, c k * t ^ (d - (k : ℕ)))) t₀ ≠ 0 := by
  let p : Polynomial ℝ :=
    Polynomial.C b₀ + ∑ k : Fin d, Polynomial.C (c k) * Polynomial.X ^ (d - (k : ℕ))
  have heval : (fun t : ℝ ↦ p.eval t) =
      fun t : ℝ ↦ b₀ + ∑ k : Fin d, c k * t ^ (d - (k : ℕ)) := by
    ext t
    dsimp only [p]
    rw [Polynomial.eval_add, Polynomial.eval_C]
    congr 1
    change (Polynomial.evalRingHom t)
      (∑ k : Fin d, Polynomial.C (c k) * Polynomial.X ^ (d - (k : ℕ))) = _
    rw [map_sum]
    simp
  rw [← heval]
  by_contra hall
  push Not at hall
  have hvan : ∀ j < d, (Polynomial.derivative^[j] p).eval t₀ = 0 := fun j hj ↦ by
    rw [eval_iterate_derivative_eq_iterate_deriv]; exact hall j hj
  obtain ⟨q, hq⟩ := pow_sub_dvd_of_iterate_derivative_eval_zero p t₀ d hvan
  have hp_deg_le : p.natDegree ≤ d := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ ?_
    dsimp only [p]
    have hn0 : n ≠ 0 := by omega
    rw [Polynomial.coeff_add, Polynomial.coeff_C]
    simp only [hn0, ↓reduceIte, zero_add]
    have hsum : (∑ k : Fin d, Polynomial.C (c k) * Polynomial.X ^ (d - (k : ℕ))).coeff n =
        ∑ k : Fin d, (Polynomial.C (c k) * Polynomial.X ^ (d - (k : ℕ))).coeff n :=
      map_sum (Polynomial.lcoeff ℝ n) _ _
    rw [hsum]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hnk : n ≠ d - (k : ℕ) := by omega
    simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hnk]
  have hp_coeff0 : p.coeff 0 = b₀ := by
    dsimp only [p]
    rw [Polynomial.coeff_add, Polynomial.coeff_C_zero]
    have hsum : (∑ k : Fin d, Polynomial.C (c k) * Polynomial.X ^ (d - (k : ℕ))).coeff 0 =
        ∑ k : Fin d, (Polynomial.C (c k) * Polynomial.X ^ (d - (k : ℕ))).coeff 0 :=
      map_sum (Polynomial.lcoeff ℝ 0) _ _
    rw [hsum]
    have hsum0 : ∑ k : Fin d, (Polynomial.C (c k) * Polynomial.X ^ (d - (k : ℕ))).coeff 0 = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        have hklt := k.isLt
        have hne : (0 : ℕ) ≠ d - (k : ℕ) := by omega
        simp [Polynomial.coeff_X_pow, hne]
    rw [hsum0, add_zero]
  have hp_ne : p ≠ 0 := fun h0 ↦ hb₀ (by rw [← hp_coeff0, h0, Polynomial.coeff_zero])
  have hq_ne : q ≠ 0 := fun h0 ↦ hp_ne (by rw [hq, h0, mul_zero])
  have hpow_ne : (Polynomial.X - Polynomial.C t₀) ^ d ≠ 0 :=
    pow_ne_zero d (Polynomial.X_sub_C_ne_zero t₀)
  have hpow_deg : ((Polynomial.X - Polynomial.C t₀) ^ d).natDegree = d := by
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
  have hq_deg : q.natDegree = 0 := by
    have hmul := Polynomial.natDegree_mul hpow_ne hq_ne
    rw [← hq, hpow_deg] at hmul
    omega
  have hq_eq : q = Polynomial.C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hq_deg
  have hp_form : p = (Polynomial.X - Polynomial.C t₀) ^ d * Polynomial.C (q.coeff 0) := by
    conv_lhs => rw [hq, hq_eq]
  have hp_eval0 : p.eval 0 = b₀ := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, hp_coeff0]
  have ha_t0 : (-t₀) ^ d * q.coeff 0 = b₀ := by
    have h0 := congrArg (fun f : Polynomial ℝ ↦ f.eval 0) hp_form
    simpa [hp_eval0] using h0.symm
  have ht₀_ne : t₀ ≠ 0 := fun h0 ↦ by
    rw [h0, neg_zero, zero_pow (by omega), zero_mul] at ha_t0
    exact hb₀ ha_t0.symm
  have hq0_ne : q.coeff 0 ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at ha_t0
    exact hb₀ ha_t0.symm
  have hp_coeff1 : p.coeff 1 = 0 := by
    dsimp only [p]
    rw [Polynomial.coeff_add, Polynomial.coeff_C]
    simp only [one_ne_zero, ↓reduceIte, zero_add]
    have hsum : (∑ k : Fin d, Polynomial.C (c k) * Polynomial.X ^ (d - (k : ℕ))).coeff 1 =
        ∑ k : Fin d, (Polynomial.C (c k) * Polynomial.X ^ (d - (k : ℕ))).coeff 1 :=
      map_sum (Polynomial.lcoeff ℝ 1) _ _
    rw [hsum, Finset.sum_eq_single ⟨d - 1, by omega⟩]
    · simp [hsub]
    · intro k _ hk
      have hklt := k.isLt
      have hne' : 1 ≠ d - (k : ℕ) := by
        intro heq
        apply hk
        exact Fin.ext (by dsimp only; omega)
      simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne']
    · intro h; exact absurd (Finset.mem_univ _) h
  have hder0 : (Polynomial.derivative p).eval 0 = 0 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]
    simp [hp_coeff1]
  have hder_form : (Polynomial.derivative p).eval 0 =
      (d : ℝ) * (-t₀) ^ (d - 1) * q.coeff 0 := by
    rw [hp_form, Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_sub,
      Polynomial.derivative_X, Polynomial.derivative_C, Polynomial.derivative_C]
    simp
  rw [hder0] at hder_form
  have hrhs_ne : (d : ℝ) * (-t₀) ^ (d - 1) * q.coeff 0 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega))
      (pow_ne_zero _ (neg_ne_zero.mpr ht₀_ne))) hq0_ne
  exact hrhs_ne hder_form.symm

end IsQuasianalyticClass

end Real
