module

public import PaperLib.Geometry.SpherePacking.DelsarteBound

import PaperLib.Geometry.SpherePacking.ClosePackingLattice

/-!
# Exact Kissing Numbers in Dimensions 2 and 8 and Barnes--Wall Bound in Dimension 16

Applies `card_le_of_delsarte_poly` from `DelsarteBound` and explicit root-system / Reed--Muller
constructions to establish exact kissing numbers in dimensions `2` and `8` and the Barnes--Wall
lower bound in dimension `16`:
- `kissingNumber 2 = 6` via the degree-4 Delsarte polynomial and `planarHexLattice`.
- `kissingNumber 8 = 240` via the degree-6 Levenshtein polynomial and the `240` minimal vectors
  of `E_8`.
- `4320 ≤ kissingNumber 16` via the `480` Type-A and `3840` Type-B minimal vectors of the
  Barnes--Wall lattice `BW_{16}` constructed from affine hyperplanes in `𝔽₂⁴` and even-weight
  codes.

## Main declarations

- **Exact dimensions 2 and 8**: `kissingNumber_two`, `kissingNumber_eight_le`,
  `le_kissingNumber_eight`, `kissingNumber_eight`.
- **Barnes--Wall 4320 bound in dimension 16**: `le_kissingNumber_sixteen`.
-/

@[expose] public section

namespace EuclideanGeometry

open scoped InnerProductSpace

/-! ### Exact kissing numbers in dimensions 2 and 8 -/

section ExactDimTwoAndEight

private theorem traceFreePoly_eval_eq (d k : ℕ) (t : ℝ) :
    (traceFreePoly d k).eval t = ∑ r ∈ Finset.range (k / 2 + 1),
      traceFreeCoeff d k r * ((Nat.factorial k : ℝ) /
        ((2 ^ r * Nat.factorial r * Nat.factorial (k - 2 * r) : ℕ) : ℝ)) * t ^ (k - 2 * r) := by
  rw [traceFreePoly_def, ← Polynomial.coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hr_le : 2 * r ≤ (Finset.univ : Finset (Fin k)).card := by
    rw [Finset.card_univ, Fintype.card_fin]; have := Finset.mem_range.mp hr; omega
  have hmul := mul_card_partialMatchings r (Finset.univ : Finset (Fin k)) hr_le
  rw [Finset.card_univ, Fintype.card_fin] at hmul
  have hmul_r : ((2 ^ r * Nat.factorial r * Nat.factorial (k - 2 * r) : ℕ) : ℝ) *
      ((partialMatchings (Finset.univ : Finset (Fin k)) r).card : ℝ) = (Nat.factorial k : ℝ) := by
    exact_mod_cast hmul
  have hcard : ((partialMatchings (Finset.univ : Finset (Fin k)) r).card : ℝ) =
      (Nat.factorial k : ℝ) / ((2 ^ r * Nat.factorial r * Nat.factorial (k - 2 * r) : ℕ) : ℝ) :=
    eq_div_of_mul_eq (by positivity) (by linarith)
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, hcard]

/-- In dimension `2`, the kissing number is `6`. -/
@[simp]
theorem kissingNumber_two : kissingNumber 2 = 6 := by
  refine le_antisymm ?_ ?_
  · refine kissingNumber_le_of_unitSphere fun F hnorm hinner ↦ ?_
    let c : Fin 5 → ℝ := ![3 / 8, 3 / 4, 5 / 8, 3 / 8, 1 / 8]
    let f : ℝ → ℝ := fun t ↦ (t + 1) * (t + 1 / 2) ^ 2 * (t - 1 / 2)
    have hle := card_le_of_delsarte_poly (d := 2) (m := 4) (by norm_num) c
      (by norm_num [c]) (fun k ↦ by fin_cases k <;> norm_num [c]) f (fun t ↦ by
        rw [Fin.sum_univ_five]
        simp only [normalizedTraceFreePoly_def, Polynomial.eval_mul, Polynomial.eval_C,
          traceFreePoly_eval_eq, traceFreeCoeff_def, c, f]
        norm_num [Finset.sum_range_succ, Finset.prod_range_succ, Nat.factorial]; ring)
      (fun t ht ↦ mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (by linarith [ht.1]) (sq_nonneg _)) (by linarith [ht.2]))
      F hnorm hinner
    have hval : f 1 / c 0 = 6 := by norm_num [f, c]
    rw [hval] at hle; exact_mod_cast hle
  · let S := contactNeighbors 1 planarHexLattice 0
    have hS_kiss : IsKissingConfiguration 1 0 S :=
      ⟨isSpherePacking_planarHexLattice.mono (contactNeighbors_subset 1 planarHexLattice 0),
        fun y hy ↦ (mem_contactNeighbors_iff.mp hy).2.2⟩
    have hS_card : S.ncard = 6 := by
      have hz : (0 : EuclideanSpace ℝ (Fin 2)) ∈ planarHexLattice := by
        rw [planarHexLattice_def]; exact zero_mem_euclideanLatticeOfMatrix planarHexMatrix
      exact ncard_contactNeighbors_planarHexLattice hz
    exact hS_card ▸ hS_kiss.ncard_le_kissingNumber

/-- **Odlyzko--Sloane / Levenshtein Upper Bound in Dimension 8**: `kissingNumber 8 ≤ 240`. -/
theorem kissingNumber_eight_le : kissingNumber 8 ≤ 240 := by
  refine kissingNumber_le_of_unitSphere fun F hnorm hinner ↦ ?_
  let c : Fin 7 → ℝ := ![3 / 320, 3 / 40, 15 / 64, 39 / 80, 399 / 640, 9 / 16, 33 / 128]
  let f : ℝ → ℝ := fun t ↦ (t + 1) * (t + 1 / 2) ^ 2 * t ^ 2 * (t - 1 / 2)
  have hle := card_le_of_delsarte_poly (d := 8) (m := 6) (by norm_num) c
    (by norm_num [c]) (fun k ↦ by fin_cases k <;> norm_num [c]) f (fun t ↦ by
      rw [Fin.sum_univ_seven]
      simp only [normalizedTraceFreePoly_def, Polynomial.eval_mul, Polynomial.eval_C,
        traceFreePoly_eval_eq, traceFreeCoeff_def, c, f]
      norm_num [Finset.sum_range_succ, Finset.prod_range_succ, Nat.factorial]; ring)
    (fun t ht ↦ mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (mul_nonneg (by linarith [ht.1]) (sq_nonneg _)) (sq_nonneg _))
      (by linarith [ht.2]))
    F hnorm hinner
  have hval : f 1 / c 0 = 240 := by norm_num [f, c]
  rw [hval] at hle; exact_mod_cast hle

private theorem le_kissingNumber_of_intVec {d : ℕ} {ι : Type*} [Fintype ι]
    (g : ι → Fin d → ℤ)
    (hnorm : ∀ i, ∑ k : Fin d, (g i k) ^ 2 = 8)
    (hinner : ∀ i j, i ≠ j → ∑ k : Fin d, g i k * g j k ≤ 4) :
    Fintype.card ι ≤ kissingNumber d := by
  let f : ι → EuclideanSpace ℝ (Fin d) :=
    fun i ↦ (Real.sqrt 8)⁻¹ • WithLp.toLp 2 (fun k ↦ (g i k : ℝ))
  have h8 : (0 : ℝ) < Real.sqrt 8 := Real.sqrt_pos.mpr (by norm_num)
  have hsq8 : Real.sqrt 8 ^ 2 = 8 := Real.sq_sqrt (by norm_num)
  refine le_kissingNumber_of_unitSphere f (fun i ↦ ?_) (fun i j hij ↦ ?_)
  · have hnsq : ‖f i‖ ^ 2 = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h8.le), mul_pow, inv_pow, hsq8,
        EuclideanSpace.real_norm_sq_eq]
      have hcast : ∑ k : Fin d, (g i k : ℝ) ^ 2 = 8 := by exact_mod_cast hnorm i
      change _ * ∑ k : Fin d, (g i k : ℝ) ^ 2 = 1; rw [hcast]; norm_num
    nlinarith [norm_nonneg (f i)]
  · rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, PiLp.inner_apply]
    have hle : ∑ k : Fin d, (g i k : ℝ) * (g j k : ℝ) ≤ 4 := by exact_mod_cast hinner i j hij
    have hmul : (Real.sqrt 8)⁻¹ * (Real.sqrt 8)⁻¹ = 1 / 8 := by
      rw [← mul_inv, ← sq, hsq8]; norm_num
    have hinner_eq : ∑ k : Fin d, ⟪(g i k : ℝ), (g j k : ℝ)⟫_ℝ =
        ∑ k : Fin d, (g i k : ℝ) * (g j k : ℝ) :=
      Finset.sum_congr rfl fun _ _ ↦ by simp [RCLike.inner_apply, mul_comm]
    change _ * (_ * ∑ k : Fin d, ⟪(g i k : ℝ), (g j k : ℝ)⟫_ℝ) ≤ 1 / 2
    rw [hinner_eq]; nlinarith

private def twoSignVec {d : ℕ} (p : {p : Fin d × Fin d // p.1 < p.2}) (s : Bool × Bool) :
    Fin d → ℤ :=
  fun k ↦ if k = p.1.1 then (if s.1 then 2 else -2)
          else if k = p.1.2 then (if s.2 then 2 else -2) else 0

private theorem twoSignVec_norm_sq {d : ℕ} (p : {p : Fin d × Fin d // p.1 < p.2})
    (s : Bool × Bool) : ∑ k : Fin d, (twoSignVec p s k) ^ 2 = 8 := by
  have hne : p.1.1 ≠ p.1.2 := ne_of_lt p.2
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p.1.1),
    ← Finset.add_sum_erase (Finset.univ.erase p.1.1) _
      (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ p.1.2⟩)]
  have hrest : ∑ k ∈ (Finset.univ.erase p.1.1).erase p.1.2, (twoSignVec p s k) ^ 2 = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      simp [twoSignVec, (Finset.mem_erase.mp hk).1,
        (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1]
  rw [hrest, add_zero]; cases s.1 <;> cases s.2 <;> simp [twoSignVec, hne.symm]

private theorem twoSignVec_val {d : ℕ} (p : {p : Fin d × Fin d // p.1 < p.2}) (s : Bool × Bool)
    (k : Fin d) : twoSignVec p s k = 0 ∨ twoSignVec p s k = 2 ∨ twoSignVec p s k = -2 := by
  rcases s with ⟨b₁, b₂⟩
  cases b₁ <;> cases b₂ <;> dsimp only [twoSignVec] <;> split_ifs <;> simp

private theorem twoSignVec_injective {d : ℕ} :
    Function.Injective (fun x : {p : Fin d × Fin d // p.1 < p.2} × Bool × Bool ↦
      twoSignVec x.1 x.2) := by
  rintro ⟨p₁, b₁, b₂⟩ ⟨p₂, c₁, c₂⟩ h
  have hp1 : p₁.1.1 ≠ p₁.1.2 := ne_of_lt p₁.2
  have hmem : ∀ a ∈ ({p₁.1.1, p₁.1.2} : Finset (Fin d)), a = p₂.1.1 ∨ a = p₂.1.2 := by
    intro a ha; by_contra hno; push Not at hno
    have hv := congrFun h a
    have hnz : twoSignVec p₁ (b₁, b₂) a ≠ 0 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · cases b₁ <;> simp [twoSignVec]
      · cases b₂ <;> simp [twoSignVec, hp1.symm]
    exact hnz (hv.trans (by simp [twoSignVec, hno.1, hno.2]))
  have h1 := hmem p₁.1.1 (Finset.mem_insert_self _ _)
  have h2 := hmem p₁.1.2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hp_eq : p₁ = p₂ := Subtype.ext (Prod.ext (by
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> have := p₁.2 <;> have := p₂.2 <;>
      first | exact h1 | exact absurd (h1.trans h2.symm) hp1 | omega) (by
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> have := p₁.2 <;> have := p₂.2 <;>
      first | exact h2 | exact absurd (h1.trans h2.symm) hp1 | omega))
  subst hp_eq
  have hfa := congrFun h p₁.1.1; have hfb := congrFun h p₁.1.2
  simp only [twoSignVec, ↓reduceIte, hp1.symm] at hfa hfb
  cases b₁ <;> cases c₁ <;> simp at hfa <;> cases b₂ <;> cases c₂ <;> simp at hfb <;> rfl

private theorem twoSignVec_inner_le {d : ℕ} (p₁ p₂ : {p : Fin d × Fin d // p.1 < p.2})
    (s₁ s₂ : Bool × Bool) (hne : (p₁, s₁) ≠ (p₂, s₂)) :
    ∑ k : Fin d, twoSignVec p₁ s₁ k * twoSignVec p₂ s₂ k ≤ 4 := by
  let u := twoSignVec p₁ s₁; let v := twoSignVec p₂ s₂
  have hp1 : p₁.1.1 ≠ p₁.1.2 := ne_of_lt p₁.2
  have hsum : ∑ k : Fin d, u k * v k = u p₁.1.1 * v p₁.1.1 + u p₁.1.2 * v p₁.1.2 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p₁.1.1),
      ← Finset.add_sum_erase (Finset.univ.erase p₁.1.1) _
        (Finset.mem_erase.mpr ⟨hp1.symm, Finset.mem_univ p₁.1.2⟩)]
    have hrest : ∑ k ∈ (Finset.univ.erase p₁.1.1).erase p₁.1.2, u k * v k = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        simp [u, twoSignVec, (Finset.mem_erase.mp hk).1,
          (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1]
    rw [hrest, add_zero]
  have hterm : ∀ k : Fin d, (u k * v k ≤ 0 ∨ u k * v k = 4) ∧
      (u k * v k = 4 → u k = v k ∧ u k ≠ 0) := fun k ↦ by
    rcases twoSignVec_val p₁ s₁ k with hu | hu | hu <;>
      rcases twoSignVec_val p₂ s₂ k with hv | hv | hv <;>
      simp only [u, v, hu, hv] <;> decide
  by_contra hgt; push Not at hgt
  have hgt' : 4 < u p₁.1.1 * v p₁.1.1 + u p₁.1.2 * v p₁.1.2 := hsum ▸ hgt
  have h1 : u p₁.1.1 * v p₁.1.1 = 4 := by
    rcases (hterm p₁.1.1).1 with h | h <;> rcases (hterm p₁.1.2).1 with h' | h' <;> omega
  have h2 : u p₁.1.2 * v p₁.1.2 = 4 := by
    rcases (hterm p₁.1.1).1 with h | h <;> rcases (hterm p₁.1.2).1 with h' | h' <;> omega
  have heq1 := (hterm p₁.1.1).2 h1; have heq2 := (hterm p₁.1.2).2 h2
  have hv_norm : v p₁.1.1 ^ 2 + (v p₁.1.2 ^ 2 +
      ∑ k ∈ (Finset.univ.erase p₁.1.1).erase p₁.1.2, v k ^ 2) = 8 := by
    have hv0 := twoSignVec_norm_sq p₂ s₂
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p₁.1.1),
      ← Finset.add_sum_erase (Finset.univ.erase p₁.1.1) _
        (Finset.mem_erase.mpr ⟨hp1.symm, Finset.mem_univ p₁.1.2⟩)] at hv0
    exact hv0
  have hsq1 : v p₁.1.1 ^ 2 = 4 := by
    rw [← heq1.1]
    rcases twoSignVec_val p₁ s₁ p₁.1.1 with hu | hu | hu
    · exact absurd hu heq1.2
    · change twoSignVec p₁ s₁ p₁.1.1 ^ 2 = 4; rw [hu]; norm_num
    · change twoSignVec p₁ s₁ p₁.1.1 ^ 2 = 4; rw [hu]; norm_num
  have hsq2 : v p₁.1.2 ^ 2 = 4 := by
    rw [← heq2.1]
    rcases twoSignVec_val p₁ s₁ p₁.1.2 with hu | hu | hu
    · exact absurd hu heq2.2
    · change twoSignVec p₁ s₁ p₁.1.2 ^ 2 = 4; rw [hu]; norm_num
    · change twoSignVec p₁ s₁ p₁.1.2 ^ 2 = 4; rw [hu]; norm_num
  have hzero : ∑ k ∈ (Finset.univ.erase p₁.1.1).erase p₁.1.2, v k ^ 2 = 0 := by
    have hnn : 0 ≤ ∑ k ∈ (Finset.univ.erase p₁.1.1).erase p₁.1.2, v k ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    omega
  have huv_eq : u = v := by
    funext k; by_cases hk1 : k = p₁.1.1
    · exact hk1 ▸ heq1.1
    · by_cases hk2 : k = p₁.1.2
      · exact hk2 ▸ heq2.1
      · have hv0 : v k ^ 2 = 0 := le_antisymm (hzero ▸ Finset.single_le_sum
          (fun j _ ↦ sq_nonneg (v j)) (Finset.mem_erase.mpr ⟨hk2, Finset.mem_erase.mpr
            ⟨hk1, Finset.mem_univ k⟩⟩)) (sq_nonneg _)
        have hu0 : u k = 0 := by simp [u, twoSignVec, hk1, hk2]
        exact hu0.trans (sq_eq_zero_iff.mp hv0).symm
  exact hne (twoSignVec_injective huv_eq)

private theorem twoSignVec_inner_abs_one_le {d : ℕ} (p : {p : Fin d × Fin d // p.1 < p.2})
    (s : Bool × Bool) (v : Fin d → ℤ) (hv : ∀ k, |v k| ≤ 1) :
    ∑ k : Fin d, twoSignVec p s k * v k ≤ 4 := by
  have hp : p.1.1 ≠ p.1.2 := ne_of_lt p.2
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p.1.1),
    ← Finset.add_sum_erase (Finset.univ.erase p.1.1) _
      (Finset.mem_erase.mpr ⟨hp.symm, Finset.mem_univ p.1.2⟩)]
  have hrest : ∑ k ∈ (Finset.univ.erase p.1.1).erase p.1.2, twoSignVec p s k * v k = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      simp [twoSignVec, (Finset.mem_erase.mp hk).1,
        (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1]
  rw [hrest, add_zero]
  have h1 := abs_le.mp (hv p.1.1); have h2 := abs_le.mp (hv p.1.2)
  cases s.1 <;> cases s.2 <;> simp [twoSignVec, hp.symm] <;> omega

private theorem card_fin_pair_lt (d : ℕ) :
    2 * Fintype.card {p : Fin d × Fin d // p.1 < p.2} + d = d ^ 2 := by
  have hpart : (Finset.univ : Finset (Fin d × Fin d)) =
      (Finset.univ.filter fun p : Fin d × Fin d ↦ p.1 < p.2) ∪
      ((Finset.univ.filter fun p : Fin d × Fin d ↦ p.1 = p.2) ∪
        Finset.univ.filter fun p : Fin d × Fin d ↦ p.2 < p.1) := by
    ext ⟨i, j⟩; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    exact lt_trichotomy i j
  have hd1 : Disjoint (Finset.univ.filter fun p : Fin d × Fin d ↦ p.1 < p.2)
      ((Finset.univ.filter fun p : Fin d × Fin d ↦ p.1 = p.2) ∪
        Finset.univ.filter fun p : Fin d × Fin d ↦ p.2 < p.1) :=
    Finset.disjoint_left.mpr fun p h1 h2 ↦ by
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      rcases h2 with h2 | h2 <;> omega
  have hd2 : Disjoint (Finset.univ.filter fun p : Fin d × Fin d ↦ p.1 = p.2)
      (Finset.univ.filter fun p : Fin d × Fin d ↦ p.2 < p.1) :=
    Finset.disjoint_left.mpr fun p h1 h2 ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
  have hswap : (Finset.univ.filter fun p : Fin d × Fin d ↦ p.2 < p.1).card =
      (Finset.univ.filter fun p : Fin d × Fin d ↦ p.1 < p.2).card :=
    Finset.card_bij (fun p _ ↦ (p.2, p.1))
      (fun p hp ↦ by simpa using hp) (fun _ _ _ _ h ↦ Prod.ext (congrArg Prod.snd h)
        (congrArg Prod.fst h)) (fun p hp ↦ ⟨(p.2, p.1), by simpa using hp, rfl⟩)
  have heq : (Finset.univ.filter fun p : Fin d × Fin d ↦ p.1 = p.2).card = d := by
    conv_rhs => rw [← Fintype.card_fin d, ← Finset.card_univ]
    exact Finset.card_bij (fun p _ ↦ p.1) (fun _ _ ↦ Finset.mem_univ _)
      (fun p₁ h1 p₂ h2 h ↦ Prod.ext h (by
        have e1 := (Finset.mem_filter.mp h1).2; have e2 := (Finset.mem_filter.mp h2).2
        exact e1.symm.trans (h.trans e2))) (fun i _ ↦ ⟨(i, i), by simp, rfl⟩)
  have hcard := congrArg Finset.card hpart
  rw [Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2, hswap, heq,
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin, ← sq, ← Fintype.card_subtype] at hcard
  linarith

private def evenSign8 (f : Fin 7 → Bool) : Fin 8 → ℤ :=
  Fin.snoc (fun i ↦ if f i then -1 else 1) (∏ i : Fin 7, if f i then -1 else 1)

private theorem evenSign8_abs (f : Fin 7 → Bool) (k : Fin 8) :
    evenSign8 f k = 1 ∨ evenSign8 f k = -1 := by
  induction k using Fin.lastCases with
  | last =>
    simp only [evenSign8, Fin.snoc_last]
    have hprod : ∀ s : Finset (Fin 7),
        (∏ i ∈ s, (if f i then (-1 : ℤ) else 1)) = 1 ∨
        (∏ i ∈ s, (if f i then (-1 : ℤ) else 1)) = -1 := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a t ha ih =>
        rw [Finset.prod_insert ha]; rcases ih with h | h <;> cases f a <;> simp [h]
    exact hprod Finset.univ
  | cast j => simp only [evenSign8, Fin.snoc_castSucc]; cases f j <;> simp

private theorem evenSign8_prod (f : Fin 7 → Bool) : ∏ k : Fin 8, evenSign8 f k = 1 := by
  rw [Fin.prod_univ_castSucc]
  simp only [evenSign8, Fin.snoc_castSucc, Fin.snoc_last, ← sq]
  have h1 : ∀ s : Finset (Fin 7), (∏ i ∈ s, (if f i then (-1 : ℤ) else 1)) ^ 2 = 1 := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a t ha ih => rw [Finset.prod_insert ha, mul_pow, ih, mul_one]; cases f a <;> simp
  exact h1 Finset.univ

private theorem evenSign8_inner_le (f₁ f₂ : Fin 7 → Bool) (hne : f₁ ≠ f₂) :
    ∑ k : Fin 8, evenSign8 f₁ k * evenSign8 f₂ k ≤ 4 := by
  let w : Fin 8 → ℤ := fun k ↦ evenSign8 f₁ k * evenSign8 f₂ k
  have hw_pm : ∀ k, w k = 1 ∨ w k = -1 := fun k ↦ by
    rcases evenSign8_abs f₁ k with h1 | h1 <;> rcases evenSign8_abs f₂ k with h2 | h2 <;>
      simp [w, h1, h2]
  let D : Finset (Fin 8) := Finset.univ.filter fun k ↦ w k = -1
  have hprod : ∏ k : Fin 8, w k = 1 := by
    simpa [w, Finset.prod_mul_distrib] using
      congrArg₂ (· * ·) (evenSign8_prod f₁) (evenSign8_prod f₂)
  have hprod_D : ∏ k : Fin 8, w k = (-1 : ℤ) ^ D.card := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun k ↦ w k = -1) w]
    have hD1 : ∏ k ∈ D, w k = (-1 : ℤ) ^ D.card := by
      rw [Finset.prod_congr rfl (fun k hk ↦ (Finset.mem_filter.mp hk).2), Finset.prod_const]
    have hD2 : ∏ k ∈ Finset.univ.filter (fun k ↦ ¬ w k = -1), w k = 1 :=
      Finset.prod_eq_one fun k hk ↦ (hw_pm k).resolve_right (Finset.mem_filter.mp hk).2
    rw [show Finset.univ.filter (fun k ↦ w k = -1) = D from rfl, hD1, hD2, mul_one]
  have hD_even : Even D.card := by
    rw [hprod] at hprod_D
    exact Nat.even_iff.mpr (by
      rcases Nat.even_or_odd' D.card with ⟨m, hm | hm⟩
      · omega
      · exfalso; rw [hm, pow_add, pow_mul] at hprod_D; norm_num at hprod_D)
  have hD_pos : 1 ≤ D.card := by
    by_contra h0; have hDe : D = ∅ := Finset.card_eq_zero.mp (by omega)
    apply hne; ext i
    have hni : i.castSucc ∉ D := hDe ▸ Finset.notMem_empty _
    have hw1 : w i.castSucc = 1 := (hw_pm i.castSucc).resolve_right (by
      intro h; exact hni (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    simp only [w, evenSign8, Fin.snoc_castSucc] at hw1
    cases h1 : f₁ i <;> cases h2 : f₂ i <;> simp [h1, h2] at hw1 <;> rfl
  have hD2 : 2 ≤ D.card := by rcases hD_even with ⟨m, hm⟩; omega
  have hsum : ∑ k : Fin 8, w k = (8 : ℤ) - 2 * (D.card : ℤ) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k ↦ w k = -1) w]
    have hs1 : ∑ k ∈ D, w k = - (D.card : ℤ) := by
      rw [Finset.sum_congr rfl (fun k hk ↦ (Finset.mem_filter.mp hk).2), Finset.sum_const,
        nsmul_eq_mul]; ring
    have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 8)))
      (p := fun k ↦ w k = -1)
    simp only [Finset.card_univ, Fintype.card_fin] at hpart
    have hcard_c : (Finset.univ.filter fun k ↦ ¬ w k = -1).card = 8 - D.card := by
      change (Finset.univ.filter fun k ↦ ¬ w k = -1).card =
        8 - (Finset.univ.filter fun k ↦ w k = -1).card
      omega
    have hs2 :
        ∑ k ∈ Finset.univ.filter (fun k ↦ ¬ w k = -1), w k = ((8 - D.card : ℕ) : ℤ) := by
      rw [Finset.sum_congr rfl (fun k hk ↦ (hw_pm k).resolve_right (Finset.mem_filter.mp hk).2),
        Finset.sum_const, hcard_c, nsmul_eq_mul, mul_one]
    have hle8 : D.card ≤ 8 := (Finset.card_le_univ D).trans (by simp)
    rw [show Finset.univ.filter (fun k ↦ w k = -1) = D from rfl, hs1, hs2, Nat.cast_sub hle8]
    ring
  change ∑ k : Fin 8, w k ≤ 4; omega

/-- Lower bound `240 ≤ kissingNumber 8` via the `240` minimal vectors of the `E_8` root lattice. -/
theorem le_kissingNumber_eight : 240 ≤ kissingNumber 8 := by
  let ι := Sum ({p : Fin 8 × Fin 8 // p.1 < p.2} × Bool × Bool) (Fin 7 → Bool)
  let g : ι → Fin 8 → ℤ := fun x ↦ match x with
    | Sum.inl (p, s) => twoSignVec p s
    | Sum.inr f => evenSign8 f
  have hnorm : ∀ i, ∑ k : Fin 8, (g i k) ^ 2 = 8 := by
    rintro (⟨p, s⟩ | f)
    · exact twoSignVec_norm_sq p s
    · have h1 : ∀ k : Fin 8, (evenSign8 f k) ^ 2 = 1 := fun k ↦ by
        rcases evenSign8_abs f k with h | h <;> simp [h]
      simp [g, h1]
  have hinner : ∀ i j, i ≠ j → ∑ k : Fin 8, g i k * g j k ≤ 4 := by
    rintro (⟨p₁, s₁⟩ | f₁) (⟨p₂, s₂⟩ | f₂) hij
    · exact twoSignVec_inner_le p₁ p₂ s₁ s₂ (fun h ↦ hij (congrArg Sum.inl h))
    · exact twoSignVec_inner_abs_one_le p₁ s₁ (evenSign8 f₂) fun k ↦ by
        rcases evenSign8_abs f₂ k with h | h <;> simp [h]
    · simp_rw [g, mul_comm (evenSign8 f₁ _) _]
      exact twoSignVec_inner_abs_one_le p₂ s₂ (evenSign8 f₁) fun k ↦ by
        rcases evenSign8_abs f₁ k with h | h <;> simp [h]
    · exact evenSign8_inner_le f₁ f₂ (fun h ↦ hij (congrArg Sum.inr h))
  have hcard : Fintype.card ι = 240 := by
    have hpair := card_fin_pair_lt 8
    simp only [ι, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fun,
      Fintype.card_fin]
    omega
  exact hcard ▸ le_kissingNumber_of_intVec g hnorm hinner

/-- **Exact Kissing Number in Dimension 8**: `kissingNumber 8 = 240`. -/
@[simp]
theorem kissingNumber_eight : kissingNumber 8 = 240 :=
  le_antisymm kissingNumber_eight_le le_kissingNumber_eight

end ExactDimTwoAndEight

/-! ### Barnes--Wall 4320 lower bound in dimension 16 -/

section BarnesWallSixteen

private def f2Hyperplane (a : Fin 4 → ZMod 2) (c : ZMod 2) : Finset (Fin 4 → ZMod 2) :=
  Finset.univ.filter fun x ↦ (∑ i : Fin 4, a i * x i) = c

private theorem card_fiber_addMonoidHom {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    [Fintype G] [Fintype H] [DecidableEq H] (φ : G →+ H) (hφ : Function.Surjective φ) (h : H) :
    Fintype.card H * (Finset.univ.filter fun g ↦ φ g = h).card = Fintype.card G := by
  have heq : ∀ h' : H, (Finset.univ.filter fun g ↦ φ g = h').card =
      (Finset.univ.filter fun g ↦ φ g = h).card := fun h' ↦ by
    obtain ⟨g₀, hg₀⟩ := hφ (h' - h)
    refine Finset.card_bij (fun g _ ↦ g - g₀)
      (fun g hg ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [map_sub, (Finset.mem_filter.mp hg).2, hg₀]; abel⟩)
      (fun a₁ _ a₂ _ h1 ↦ by simpa using congrArg (· + g₀) h1)
      (fun g hg ↦ ⟨g + g₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [map_add, (Finset.mem_filter.mp hg).2, hg₀]; abel⟩, add_sub_cancel_right g g₀⟩)
  have hsum := Finset.card_eq_sum_card_fiberwise (f := φ) (s := (Finset.univ : Finset G))
    (t := (Finset.univ : Finset H)) (fun _ _ ↦ Finset.mem_univ _)
  rw [Finset.card_univ] at hsum
  rw [hsum, Finset.sum_congr rfl (fun h' _ ↦ heq h'), Finset.sum_const, Finset.card_univ,
    smul_eq_mul]

private theorem zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  have hlt := ZMod.val_lt x
  rcases (by omega : x.val = 0 ∨ x.val = 1) with h0 | h1
  · left; exact (ZMod.val_eq_zero x).mp h0
  · right; rw [← ZMod.natCast_zmod_val x, h1]; rfl

private theorem sum_mul_pi_single_zmod2 (u : Fin 4 → ZMod 2) (i : Fin 4) (c : ZMod 2) :
    ∑ j : Fin 4, u j * (Pi.single i c : Fin 4 → ZMod 2) j = u i * c := by
  rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj])
    (fun h ↦ absurd (Finset.mem_univ _) h), Pi.single_eq_same]

private theorem card_f2Hyperplane {a : Fin 4 → ZMod 2} (ha : a ≠ 0) (c : ZMod 2) :
    (f2Hyperplane a c).card = 8 := by
  let φ : (Fin 4 → ZMod 2) →+ ZMod 2 :=
    { toFun := fun x ↦ ∑ i : Fin 4, a i * x i
      map_zero' := by simp
      map_add' := fun x y ↦ by simp [mul_add, Finset.sum_add_distrib] }
  have hφ : Function.Surjective φ := fun c' ↦ by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp ha
    have hai : a i₀ = 1 := (zmod2_cases (a i₀)).resolve_left hi₀
    exact ⟨Pi.single i₀ c', by simp [φ, sum_mul_pi_single_zmod2, hai]⟩
  have hmul := card_fiber_addMonoidHom φ hφ c
  have hcG : Fintype.card (Fin 4 → ZMod 2) = 16 := by simp [ZMod.card]
  have hcH : Fintype.card (ZMod 2) = 2 := ZMod.card 2
  rw [hcG, hcH] at hmul; change 2 * (f2Hyperplane a c).card = 16 at hmul; omega

private theorem card_inter_f2Hyperplane_le {a₁ a₂ : Fin 4 → ZMod 2} (ha₁ : a₁ ≠ 0)
    (ha₂ : a₂ ≠ 0) (c₁ c₂ : ZMod 2) (hne : (a₁, c₁) ≠ (a₂, c₂)) :
    (f2Hyperplane a₁ c₁ ∩ f2Hyperplane a₂ c₂).card ≤ 4 := by
  by_cases ha : a₁ = a₂
  · subst ha
    have hc : c₁ ≠ c₂ := fun h ↦ hne (Prod.ext rfl h)
    have hempty : f2Hyperplane a₁ c₁ ∩ f2Hyperplane a₁ c₂ = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro x hx
      simp only [Finset.mem_inter, f2Hyperplane, Finset.mem_filter] at hx
      exact hc (hx.1.2.symm.trans hx.2.2)
    simp [hempty]
  · let φ : (Fin 4 → ZMod 2) →+ (ZMod 2 × ZMod 2) :=
      { toFun := fun x ↦ (∑ i : Fin 4, a₁ i * x i, ∑ i : Fin 4, a₂ i * x i)
        map_zero' := by simp
        map_add' := fun x y ↦ by ext <;> simp [mul_add, Finset.sum_add_distrib] }
    have hbasis : (∃ x : Fin 4 → ZMod 2, φ x = (1, 0)) ∧
        (∃ y : Fin 4 → ZMod 2, φ y = (0, 1)) := by
      have hex : ∀ (u v : Fin 4 → ZMod 2), u ≠ 0 → v ≠ 0 → u ≠ v →
          ∃ x : Fin 4 → ZMod 2, (∑ i, u i * x i, ∑ i, v i * x i) = (1, 0) :=
        fun u v hu _ huv ↦ by
          by_cases hdiff : ∃ i : Fin 4, u i = 1 ∧ v i = 0
          · obtain ⟨i, hui, hvi⟩ := hdiff
            refine ⟨Pi.single i 1, Prod.ext ?_ ?_⟩
            · change ∑ j : Fin 4, u j * (Pi.single i (1 : ZMod 2) : Fin 4 → ZMod 2) j = 1
              rw [sum_mul_pi_single_zmod2, hui, mul_one]
            · change ∑ j : Fin 4, v j * (Pi.single i (1 : ZMod 2) : Fin 4 → ZMod 2) j = 0
              rw [sum_mul_pi_single_zmod2, hvi, mul_one]
          · push Not at hdiff
            have hsub : ∀ i, u i = 1 → v i = 1 :=
              fun i hi ↦ (zmod2_cases (v i)).resolve_left (hdiff i hi)
            obtain ⟨i, hui⟩ := Function.ne_iff.mp hu
            have hui1 : u i = 1 := (zmod2_cases (u i)).resolve_left hui
            have hvi1 : v i = 1 := hsub i hui1
            have hj_ex : ∃ j : Fin 4, u j = 0 ∧ v j = 1 := by
              by_contra hnone; push Not at hnone; apply huv; ext k
              rcases zmod2_cases (u k) with huk | huk
              · exact huk.trans ((zmod2_cases (v k)).resolve_right fun hv1 ↦ hnone k huk hv1).symm
              · exact huk.trans (hsub k huk).symm
            obtain ⟨j, huj, hvj⟩ := hj_ex
            refine ⟨Pi.single i 1 + Pi.single j 1, Prod.ext ?_ ?_⟩
            · simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, sum_mul_pi_single_zmod2,
                hui1, huj, mul_one, add_zero]
            · simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, sum_mul_pi_single_zmod2,
                hvi1, hvj, mul_one]; decide
      refine ⟨hex a₁ a₂ ha₁ ha₂ ha, ?_⟩
      obtain ⟨y, hy⟩ := hex a₂ a₁ ha₂ ha₁ (Ne.symm ha)
      exact ⟨y, Prod.ext (congrArg Prod.snd hy) (congrArg Prod.fst hy)⟩
    have hφ : Function.Surjective φ := fun ⟨y₁, y₂⟩ ↦ by
      obtain ⟨x₁, hx₁⟩ := hbasis.1; obtain ⟨x₂, hx₂⟩ := hbasis.2
      refine ⟨y₁ • x₁ + y₂ • x₂, ?_⟩
      have hsm : ∀ (s : ZMod 2) (x : Fin 4 → ZMod 2), φ (s • x) = s • φ x := fun s x ↦ by
        rcases zmod2_cases s with rfl | rfl <;> simp
      rw [map_add, hsm, hsm, hx₁, hx₂]
      rcases zmod2_cases y₁ with rfl | rfl <;> rcases zmod2_cases y₂ with rfl | rfl <;>
        ext <;> simp
    have hmul := card_fiber_addMonoidHom φ hφ (c₁, c₂)
    have hcG : Fintype.card (Fin 4 → ZMod 2) = 16 := by simp [ZMod.card]
    have hcH : Fintype.card (ZMod 2 × ZMod 2) = 4 := by simp [ZMod.card]
    rw [hcG, hcH] at hmul
    have hinter : f2Hyperplane a₁ c₁ ∩ f2Hyperplane a₂ c₂ =
        Finset.univ.filter fun g ↦ φ g = (c₁, c₂) := by
      ext x; simp [f2Hyperplane, φ, Prod.ext_iff]
    rw [hinter]; omega

/-- **Barnes--Wall 4320 Kissing Lower Bound in Dimension 16**: `4320 ≤ kissingNumber 16`. -/
theorem le_kissingNumber_sixteen : 4320 ≤ kissingNumber 16 := by
  let e16 : (Fin 4 → ZMod 2) ≃ Fin 16 := Fintype.equivFinOfCardEq (by simp [ZMod.card])
  let HType := { p : (Fin 4 → ZMod 2) × ZMod 2 // p.1 ≠ 0 }
  let Hset (h : HType) : Finset (Fin 16) := (f2Hyperplane h.1.1 h.1.2).map e16.toEmbedding
  have hHcard : ∀ h : HType, (Hset h).card = 8 := fun h ↦ by
    rw [Finset.card_map]; exact card_f2Hyperplane h.2 h.1.2
  let bwTypeB (h : HType) (f : Fin 7 → Bool) : Fin 16 → ℤ := fun x ↦
    if hx : x ∈ Hset h then evenSign8 f (((Hset h).orderIsoOfFin (hHcard h)).symm ⟨x, hx⟩) else 0
  let ι := Sum ({p : Fin 16 × Fin 16 // p.1 < p.2} × Bool × Bool) (HType × (Fin 7 → Bool))
  let g : ι → Fin 16 → ℤ := fun x ↦ match x with
    | Sum.inl (p, s) => twoSignVec p s
    | Sum.inr (h, f) => bwTypeB h f
  have hnorm : ∀ i, ∑ k : Fin 16, (g i k) ^ 2 = 8 := by
    rintro (⟨p, s⟩ | ⟨h, f⟩)
    · exact twoSignVec_norm_sq p s
    · simp only [g, bwTypeB]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x ↦ x ∈ Hset h)]
      have hzero : ∑ x ∈ Finset.univ.filter (fun x ↦ ¬ x ∈ Hset h),
          (if hx : x ∈ Hset h then evenSign8 f (((Hset h).orderIsoOfFin (hHcard h)).symm ⟨x, hx⟩)
            else 0) ^ 2 = 0 :=
        Finset.sum_eq_zero fun x hx ↦ by
          have hx' := (Finset.mem_filter.mp hx).2; simp only [hx', ↓reduceDIte]; norm_num
      rw [hzero, add_zero, show Finset.univ.filter (fun x ↦ x ∈ Hset h) = Hset h by ext x; simp]
      have h1 : ∀ x ∈ Hset h,
          (if hx : x ∈ Hset h then evenSign8 f (((Hset h).orderIsoOfFin (hHcard h)).symm ⟨x, hx⟩)
            else 0) ^ 2 = 1 := fun x hx ↦ by
        simp only [hx, ↓reduceDIte]
        rcases evenSign8_abs f (((Hset h).orderIsoOfFin (hHcard h)).symm ⟨x, hx⟩) with h' | h' <;>
          rw [h'] <;> norm_num
      rw [Finset.sum_congr rfl h1, Finset.sum_const, hHcard h]; norm_num
  have hB_abs : ∀ h f k, |bwTypeB h f k| ≤ 1 := fun h f k ↦ by
    dsimp only [bwTypeB]; split_ifs with hk
    · rcases evenSign8_abs f (((Hset h).orderIsoOfFin (hHcard h)).symm ⟨k, hk⟩) with h' | h' <;>
        simp [h']
    · norm_num
  have hinner : ∀ i j, i ≠ j → ∑ k : Fin 16, g i k * g j k ≤ 4 := by
    rintro (⟨p₁, s₁⟩ | ⟨h₁, f₁⟩) (⟨p₂, s₂⟩ | ⟨h₂, f₂⟩) hij
    · exact twoSignVec_inner_le p₁ p₂ s₁ s₂ (fun h ↦ hij (congrArg Sum.inl h))
    · exact twoSignVec_inner_abs_one_le p₁ s₁ (bwTypeB h₂ f₂) (hB_abs h₂ f₂)
    · simp_rw [g, mul_comm (bwTypeB h₁ f₁ _) _]
      exact twoSignVec_inner_abs_one_le p₂ s₂ (bwTypeB h₁ f₁) (hB_abs h₁ f₁)
    · by_cases hh : h₁ = h₂
      · subst hh
        have hf : f₁ ≠ f₂ := fun h ↦ hij (congrArg (fun x ↦ Sum.inr (h₁, x)) h)
        simp only [g]
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x ↦ x ∈ Hset h₁)]
        have hzero : ∑ x ∈ Finset.univ.filter (fun x ↦ ¬ x ∈ Hset h₁),
            bwTypeB h₁ f₁ x * bwTypeB h₁ f₂ x = 0 :=
          Finset.sum_eq_zero fun x hx ↦ by simp [bwTypeB, (Finset.mem_filter.mp hx).2]
        rw [hzero, add_zero, show Finset.univ.filter (fun x ↦ x ∈ Hset h₁) = Hset h₁ by ext x; simp]
        have hbij : ∑ x ∈ Hset h₁, bwTypeB h₁ f₁ x * bwTypeB h₁ f₂ x =
            ∑ m : Fin 8, evenSign8 f₁ m * evenSign8 f₂ m := by
          let σ := ((Hset h₁).orderIsoOfFin (hHcard h₁)).toEquiv
          refine Finset.sum_bij (fun x hx ↦ σ.symm ⟨x, hx⟩)
            (fun _ _ ↦ Finset.mem_univ _)
            (fun x₁ hx₁ x₂ hx₂ h ↦ congrArg Subtype.val (σ.symm.injective h))
            (fun m _ ↦ ⟨(σ m).1, (σ m).2, by simp⟩)
            (fun x hx ↦ by simp only [bwTypeB, hx, ↓reduceDIte]; rfl)
        rw [hbij]; exact evenSign8_inner_le f₁ f₂ hf
      · simp only [g]
        have hinter_eq : Hset h₁ ∩ Hset h₂ =
            (f2Hyperplane h₁.1.1 h₁.1.2 ∩ f2Hyperplane h₂.1.1 h₂.1.2).map e16.toEmbedding := by
          ext y; simp only [Hset, Finset.mem_inter, Finset.mem_map, Equiv.coe_toEmbedding]
          exact ⟨fun ⟨⟨x₁, hx₁, hy₁⟩, ⟨x₂, hx₂, hy₂⟩⟩ ↦
              ⟨x₁, ⟨hx₁, e16.injective (hy₁.trans hy₂.symm) ▸ hx₂⟩, hy₁⟩,
            fun ⟨x, ⟨hx₁, hx₂⟩, hy⟩ ↦ ⟨⟨x, hx₁, hy⟩, ⟨x, hx₂, hy⟩⟩⟩
        have hinter_le : (Hset h₁ ∩ Hset h₂).card ≤ 4 := by
          rw [hinter_eq, Finset.card_map]
          exact card_inter_f2Hyperplane_le h₁.2 h₂.2 h₁.1.2 h₂.1.2 (fun h ↦ hh (Subtype.ext h))
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x ↦ x ∈ Hset h₁ ∩ Hset h₂)]
        have hzero : ∑ x ∈ Finset.univ.filter (fun x ↦ ¬ x ∈ Hset h₁ ∩ Hset h₂),
            bwTypeB h₁ f₁ x * bwTypeB h₂ f₂ x = 0 :=
          Finset.sum_eq_zero fun x hx ↦ by
            have hnot := (Finset.mem_filter.mp hx).2
            rw [Finset.mem_inter, not_and] at hnot
            by_cases hx1 : x ∈ Hset h₁
            · simp [bwTypeB, hnot hx1]
            · simp [bwTypeB, hx1]
        rw [hzero, add_zero, show Finset.univ.filter (fun x ↦ x ∈ Hset h₁ ∩ Hset h₂) =
            Hset h₁ ∩ Hset h₂ by ext x; simp]
        calc ∑ x ∈ Hset h₁ ∩ Hset h₂, _ ≤ ∑ _x ∈ Hset h₁ ∩ Hset h₂, (1 : ℤ) :=
              Finset.sum_le_sum fun x _ ↦ by
                have hb1 := abs_le.mp (hB_abs h₁ f₁ x); have hb2 := abs_le.mp (hB_abs h₂ f₂ x)
                nlinarith
          _ = ((Hset h₁ ∩ Hset h₂).card : ℤ) := by simp
          _ ≤ 4 := by exact_mod_cast hinter_le
  have hH_card : Fintype.card HType = 30 := by
    rw [Fintype.card_subtype]
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset ((Fin 4 → ZMod 2) × ZMod 2))) (p := fun p ↦ p.1 = 0)
    have hzero : (Finset.univ.filter fun p : (Fin 4 → ZMod 2) × ZMod 2 ↦ p.1 = 0).card = 2 := by
      have h2 : (Finset.univ : Finset (ZMod 2)).card = 2 := by
        rw [Finset.card_univ, ZMod.card 2]
      refine Eq.trans ?_ h2
      exact Finset.card_bij (fun p _ ↦ p.2) (fun _ _ ↦ Finset.mem_univ _)
        (fun p₁ h1 p₂ h2 h ↦ Prod.ext
          ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm) h)
        (fun c _ ↦ ⟨(0, c), by simp⟩)
    have htot : (Finset.univ : Finset ((Fin 4 → ZMod 2) × ZMod 2)).card = 32 := by
      simp [ZMod.card]
    change (Finset.univ.filter fun p : (Fin 4 → ZMod 2) × ZMod 2 ↦ ¬ p.1 = 0).card = 30
    omega
  have hcard : Fintype.card ι = 4320 := by
    have hpair := card_fin_pair_lt 16
    simp only [ι, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, hH_card,
      Fintype.card_fun, Fintype.card_fin]
    norm_num at hpair ⊢; omega
  exact hcard ▸ le_kissingNumber_of_intVec g hnorm hinner

end BarnesWallSixteen

end EuclideanGeometry
