module

public import PaperLib.Analysis.Interlacing.Wagner
public import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Zhang's Veronese / $k$-Dilation Real-Rootedness Theorem

Pure-proof under standard Lean axioms of Zhang's real-rootedness preservation theorem for Veronese
/ $k$-dilation
$h^*$-operators (`Polynomial.isNonposRealRooted_veroneseHStar`), together with its formal power
series bridge (`Polynomial.one_sub_X_pow_mul_subseq_eq_veroneseHStar`), via Brändén interlacing
tuples.

## Main declarations

- `Polynomial.modSlice`, `Polynomial.coeff_modSlice`, `Polynomial.geomPoly`,
  `Polynomial.one_sub_X_mul_geomPoly`
- `Polynomial.veroneseHStar`, `Polynomial.natDegree_veroneseHStar_le`
- `Polynomial.one_sub_X_pow_mul_subseq_eq_veroneseHStar`
- `Polynomial.isNonposRealRooted_veroneseHStar`
-/

@[expose] public section

open Finset

namespace Polynomial

section VeroneseDilation

/-- Modular slice operator extracting coefficients in residue class `r` modulo `k`:
`(modSlice k r p).coeff m = p.coeff (m * k + r)` for `k > 0`. -/
noncomputable def modSlice (k r : ℕ) (p : ℝ[X]) : ℝ[X] :=
  ∑ m ∈ Finset.range (p.natDegree / k + 1), C (p.coeff (m * k + r)) * X ^ m

lemma modSlice_def (k r : ℕ) (p : ℝ[X]) :
    modSlice k r p = ∑ m ∈ Finset.range (p.natDegree / k + 1), C (p.coeff (m * k + r)) * X ^ m :=
  rfl

@[simp]
lemma coeff_modSlice {k : ℕ} (hk : 0 < k) (r : ℕ) (p : ℝ[X]) (m : ℕ) :
    (modSlice k r p).coeff m = p.coeff (m * k + r) := by
  rw [modSlice, ← lcoeff_apply, map_sum]
  simp only [lcoeff_apply, coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with hm
  · rfl
  · refine (coeff_eq_zero_of_natDegree_lt ?_).symm
    have hdiv : p.natDegree < (p.natDegree / k + 1) * k := by
      have := Nat.div_add_mod p.natDegree k
      have := Nat.mod_lt p.natDegree hk
      nlinarith
    have hle : (p.natDegree / k + 1) * k ≤ m * k := Nat.mul_le_mul_right k (by omega)
    omega

@[simp]
lemma modSlice_zero (k r : ℕ) : modSlice k r 0 = 0 := by simp [modSlice]

lemma modSlice_add {k : ℕ} (hk : 0 < k) (r : ℕ) (p q : ℝ[X]) :
    modSlice k r (p + q) = modSlice k r p + modSlice k r q := by
  ext m; simp [coeff_modSlice hk]

lemma modSlice_C_mul {k : ℕ} (hk : 0 < k) (r : ℕ) (a : ℝ) (p : ℝ[X]) :
    modSlice k r (C a * p) = C a * modSlice k r p := by
  ext m; simp [coeff_modSlice hk]

lemma modSlice_sum {ι : Type*} {k : ℕ} (hk : 0 < k) (r : ℕ) (s : Finset ι) (f : ι → ℝ[X]) :
    modSlice k r (∑ i ∈ s, f i) = ∑ i ∈ s, modSlice k r (f i) := by
  ext m; simp [coeff_modSlice hk]

private lemma modSlice_X_mul_zero {k : ℕ} (hk : 0 < k) (p : ℝ[X]) :
    modSlice k 0 (X * p) = X * modSlice k (k - 1) p := by
  ext m; rw [coeff_modSlice hk]
  cases m with
  | zero => simp
  | succ m =>
    rw [coeff_X_mul, coeff_modSlice hk, show (m + 1) * k + 0 = m * k + (k - 1) + 1 by
      have : 1 ≤ k := hk; nlinarith [Nat.sub_add_cancel this], coeff_X_mul]

private lemma modSlice_X_mul_succ {k : ℕ} (hk : 0 < k) (r : ℕ) (p : ℝ[X]) :
    modSlice k (r + 1) (X * p) = modSlice k r p := by
  ext m; rw [coeff_modSlice hk, coeff_modSlice hk, show m * k + (r + 1) = (m * k + r) + 1 by omega,
    coeff_X_mul]

private lemma modSlice_X_pow_mul_of_le {k j r : ℕ} (hk : 0 < k) (hjr : j ≤ r) (p : ℝ[X]) :
    modSlice k r (X ^ j * p) = modSlice k (r - j) p := by
  ext m; rw [coeff_modSlice hk, coeff_modSlice hk, coeff_X_pow_mul']
  rw [ite_eq_left (by omega), show m * k + r - j = m * k + (r - j) by omega]

private lemma modSlice_X_pow_mul_of_lt {k j r : ℕ} (hk : 0 < k) (hrj : r < j) (hjk : j < k)
    (p : ℝ[X]) : modSlice k r (X ^ j * p) = X * modSlice k (k + r - j) p := by
  ext m; rw [coeff_modSlice hk, coeff_X_pow_mul']
  cases m with
  | zero => rw [Nat.zero_mul, Nat.zero_add, ite_eq_right (by omega), coeff_X_mul_zero]
  | succ m =>
    have hge : j ≤ (m + 1) * k + r := by nlinarith
    rw [coeff_X_mul, coeff_modSlice hk, ite_eq_left hge]
    congr 1
    have hadd : (m + 1) * k + r = m * k + (k + r) := by ring
    rw [hadd]; omega

/-- The geometric polynomial `1 + X + ⋯ + X ^ (k - 1)`. -/
noncomputable def geomPoly (k : ℕ) : ℝ[X] := ∑ j ∈ Finset.range k, X ^ j

lemma geomPoly_def (k : ℕ) : geomPoly k = ∑ j ∈ Finset.range k, X ^ j := rfl

lemma one_sub_X_mul_geomPoly (k : ℕ) : (1 - X) * geomPoly k = 1 - X ^ k := by
  induction k with
  | zero => simp [geomPoly]
  | succ n ih =>
    rw [geomPoly, Finset.sum_range_succ, mul_add, ← geomPoly_def, ih]; ring

lemma natDegree_geomPoly_le (k : ℕ) : (geomPoly k).natDegree ≤ k - 1 := by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ ?_
  rw [geomPoly, ← lcoeff_apply, map_sum]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  rw [lcoeff_apply, coeff_X_pow, ite_eq_right (by omega)]

lemma coeff_geomPoly_nonneg (k n : ℕ) : 0 ≤ (geomPoly k).coeff n := by
  rw [geomPoly, ← lcoeff_apply, map_sum]
  exact Finset.sum_nonneg fun j _ ↦ by rw [lcoeff_apply, coeff_X_pow]; split_ifs <;> norm_num

private lemma modSlice_geomPoly_mul {k r : ℕ} (hk : 0 < k) (hr : r < k) (p : ℝ[X]) :
    modSlice k r (geomPoly k * p) =
      (∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ j.val ≤ r), modSlice k j.val p) +
        X * (∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ r < j.val), modSlice k j.val p) := by
  rw [geomPoly, Finset.sum_mul, modSlice_sum hk,
    ← Finset.sum_filter_add_sum_filter_not (Finset.range k) (· ≤ r)]
  congr 1
  · refine Finset.sum_bij (fun j hj ↦ (⟨r - j, by
        have := (Finset.mem_filter.mp hj).2; omega⟩ : Fin k))
      (fun j hj ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega)
      (fun a ha b hb hab ↦ by
        have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2
        have := Fin.mk.inj hab; omega)
      (fun s hs ↦ ⟨r - s.val, by
        have hs' := (Finset.mem_filter.mp hs).2
        simp only [Finset.mem_filter, Finset.mem_range]; omega,
        Fin.ext (by have hs' := (Finset.mem_filter.mp hs).2; dsimp; omega)⟩)
      (fun j hj ↦ modSlice_X_pow_mul_of_le hk (Finset.mem_filter.mp hj).2 p)
  · rw [Finset.mul_sum]
    refine Finset.sum_bij (fun j hj ↦ (⟨k + r - j, by
        have hj1 := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
        have hj2 := (Finset.mem_filter.mp hj).2; omega⟩ : Fin k))
      (fun j hj ↦ by
        have hj1 := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
        have hj2 := (Finset.mem_filter.mp hj).2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega)
      (fun a ha b hb hab ↦ by
        have ha1 := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
        have hb1 := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
        have := Fin.mk.inj hab; omega)
      (fun s hs ↦ ⟨k + r - s.val, by
        have hs' := (Finset.mem_filter.mp hs).2
        simp only [Finset.mem_filter, Finset.mem_range]; omega,
        Fin.ext (by have hs' := (Finset.mem_filter.mp hs).2; dsimp; omega)⟩)
      (fun j hj ↦ modSlice_X_pow_mul_of_lt hk (by
        have := (Finset.mem_filter.mp hj).2; omega)
        (Finset.mem_range.mp (Finset.mem_filter.mp hj).1) p)

/-- The $k$-th Veronese / dilation $h^*$-operator:
`veroneseHStar k d h = modSlice k 0 ((geomPoly k) ^ (d + 1) * h)`. -/
noncomputable def veroneseHStar (k d : ℕ) (h : ℝ[X]) : ℝ[X] :=
  modSlice k 0 ((geomPoly k) ^ (d + 1) * h)

lemma veroneseHStar_def (k d : ℕ) (h : ℝ[X]) :
    veroneseHStar k d h = modSlice k 0 ((geomPoly k) ^ (d + 1) * h) := rfl

/-- Degree bound for the Veronese operator: if `k > 0` and `h.natDegree ≤ d`, then
`(veroneseHStar k d h).natDegree ≤ d`. -/
theorem natDegree_veroneseHStar_le {k d : ℕ} (hk : 0 < k) {h : ℝ[X]} (hd : h.natDegree ≤ d) :
    (veroneseHStar k d h).natDegree ≤ d := by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ ?_
  rw [veroneseHStar, coeff_modSlice hk]
  refine coeff_eq_zero_of_natDegree_lt ?_
  have h1 : ((geomPoly k) ^ (d + 1) * h).natDegree ≤
      ((geomPoly k) ^ (d + 1)).natDegree + h.natDegree := natDegree_mul_le
  have h2 : ((geomPoly k) ^ (d + 1)).natDegree ≤ (d + 1) * (k - 1) :=
    (natDegree_pow_le).trans (Nat.mul_le_mul_left _ (natDegree_geomPoly_le k))
  have h3 : (d + 1) * (k - 1) + d < (d + 1) * k := by
    have : 1 ≤ k := hk
    nlinarith [Nat.sub_add_cancel this]
  have h4 : (d + 1) * k ≤ m * k := Nat.mul_le_mul_right k (by omega)
  omega

/-- **Formal Power Series Bridge for Veronese Dilations**: if
`(1 - X) ^ (d + 1) * F = h` in `PowerSeries ℝ` and `k > 0`, then the $k$-subsequence
`F_k(X) = ∑ q, F_{k q} X ^ q` satisfies `(1 - X) ^ (d + 1) * F_k = veroneseHStar k d h`. -/
theorem one_sub_X_pow_mul_subseq_eq_veroneseHStar {k d : ℕ} (hk : 0 < k) {h : ℝ[X]}
    {F : PowerSeries ℝ}
    (hF : (1 - PowerSeries.X) ^ (d + 1) * F = (h : PowerSeries ℝ)) :
    (1 - PowerSeries.X) ^ (d + 1) * PowerSeries.mk (fun q ↦ PowerSeries.coeff (k * q) F) =
      (veroneseHStar k d h : PowerSeries ℝ) := by
  have hgeom : (1 - PowerSeries.X) * (geomPoly k : PowerSeries ℝ) = 1 - PowerSeries.X ^ k := by
    have := congrArg (Polynomial.coeToPowerSeries.ringHom (R := ℝ)) (one_sub_X_mul_geomPoly k)
    simpa [Polynomial.coeToPowerSeries] using this
  have hmul : (1 - PowerSeries.X ^ k) ^ (d + 1) * F =
      (((geomPoly k) ^ (d + 1) * h : ℝ[X]) : PowerSeries ℝ) := by
    calc (1 - PowerSeries.X ^ k) ^ (d + 1) * F
        = ((geomPoly k : PowerSeries ℝ) ^ (d + 1)) * ((1 - PowerSeries.X) ^ (d + 1) * F) := by
          rw [← hgeom, mul_pow]; ring
      _ = ((geomPoly k : PowerSeries ℝ) ^ (d + 1)) * (h : PowerSeries ℝ) := by rw [hF]
      _ = (((geomPoly k) ^ (d + 1) * h : ℝ[X]) : PowerSeries ℝ) := by
          simp [Polynomial.coe_mul, Polynomial.coe_pow]
  set Fk : PowerSeries ℝ := PowerSeries.mk (fun q ↦ PowerSeries.coeff (k * q) F)
  ext q
  have hq := congrArg (PowerSeries.coeff (k * q)) hmul
  rw [Polynomial.coeff_coe] at hq
  have hvr : (veroneseHStar k d h).coeff q = ((geomPoly k) ^ (d + 1) * h).coeff (k * q) := by
    rw [veroneseHStar, coeff_modSlice hk, show q * k + 0 = k * q by ring]
  rw [Polynomial.coeff_coe, hvr, ← hq]
  have hexp : ∀ (T : PowerSeries ℝ), (1 - T) ^ (d + 1) =
      ∑ j ∈ Finset.range (d + 2),
        PowerSeries.C (((-1 : ℝ) ^ j) * ((d + 1).choose j : ℝ)) * T ^ j := fun T ↦ by
    rw [sub_eq_add_neg, add_comm, add_pow]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow, map_mul, map_pow, map_neg, map_one,
      map_natCast]; ring
  rw [hexp PowerSeries.X, hexp (PowerSeries.X ^ k), Finset.sum_mul, Finset.sum_mul,
    map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_assoc, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, ← pow_mul,
    PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul']
  congr 1
  have hiff : k * j ≤ k * q ↔ j ≤ q := Nat.mul_le_mul_left_iff hk
  split_ifs with h1 h2 h2
  · rw [PowerSeries.coeff_mk, Nat.mul_sub]
  · exact (h2 (hiff.mpr h1)).elim
  · exact (h1 (hiff.mp h2)).elim
  · rfl

private def IsRevInterlacingTuple (k : ℕ) (P : Fin k → ℝ[X]) : Prop :=
  (∀ r, P r = 0 ∨ (P r).IsNonposRealRooted) ∧
    ∀ ⦃r s : Fin k⦄, r < s → (P s).BrandenInterlaces (P r)

private lemma brandenInterlaces_self_zero {f : ℝ[X]} (hf : f = 0 ∨ f.IsNonposRealRooted) :
    f.BrandenInterlaces f :=
  hf.elim (fun h0 ↦ h0 ▸ brandenInterlaces_zero_zero) (fun h ↦ brandenInterlaces_self h.1)

private lemma brandenInterlaces_X_mul_right_zero {f g : ℝ[X]}
    (hf : f = 0 ∨ f.IsNonposRealRooted) (hg : g = 0 ∨ g.IsNonposRealRooted)
    (h : f.BrandenInterlaces g) : g.BrandenInterlaces (X * f) := by
  rcases hf with rfl | hf
  · rw [mul_zero]
    exact hg.elim (fun h0 ↦ h0 ▸ brandenInterlaces_zero_zero)
      (fun h1 ↦ brandenInterlaces_zero_right h1.1)
  · rcases hg with rfl | hg
    · exact brandenInterlaces_zero_left (isNonposRealRooted_X_mul hf).1
    · exact h.X_mul_right hf hg

private lemma linearCombination_zero {f g : ℝ[X]}
    (hf : f = 0 ∨ f.IsNonposRealRooted) (hg : g = 0 ∨ g.IsNonposRealRooted)
    (hfg : f.BrandenInterlaces g) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    C α * f + C β * g = 0 ∨ (C α * f + C β * g).IsNonposRealRooted := by
  rcases eq_or_lt_of_le hα with rfl | hαp
  · rcases eq_or_lt_of_le hβ with rfl | hβp
    · left; simp
    · rcases hg with rfl | hg
      · left; simp
      · right; simpa using isNonposRealRooted_mul (isNonposRealRooted_C_of_pos hβp) hg
  · rcases eq_or_lt_of_le hβ with rfl | hβp
    · rcases hf with rfl | hf
      · left; simp
      · right; simpa using isNonposRealRooted_mul (isNonposRealRooted_C_of_pos hαp) hf
    · rcases hf with rfl | hf
      · rcases hg with rfl | hg
        · left; simp
        · right; simpa using isNonposRealRooted_mul (isNonposRealRooted_C_of_pos hβp) hg
      · rcases hg with rfl | hg
        · right; simpa using isNonposRealRooted_mul (isNonposRealRooted_C_of_pos hαp) hf
        · right; exact isNonposRealRooted_linearCombination_of_brandenInterlaces hf hg hfg
            hαp.le hβp.le (by linarith)

private lemma brandenInterlaces_linearCombination_right_zero {f g h : ℝ[X]} {α β : ℝ}
    (hf : f = 0 ∨ f.IsNonposRealRooted) (hg : g = 0 ∨ g.IsNonposRealRooted)
    (hh : h = 0 ∨ h.IsNonposRealRooted)
    (hcomb : C α * f + C β * g = 0 ∨ (C α * f + C β * g).IsNonposRealRooted)
    (h1 : h.BrandenInterlaces f) (h2 : h.BrandenInterlaces g)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) : h.BrandenInterlaces (C α * f + C β * g) := by
  rcases hh with rfl | hh
  · exact hcomb.elim (fun h0 ↦ h0 ▸ brandenInterlaces_zero_zero)
      (fun h1 ↦ brandenInterlaces_zero_left h1.1)
  · rcases hf with rfl | hf
    · rw [mul_zero, zero_add]
      rcases eq_or_lt_of_le hβ with rfl | hβp
      · simpa using brandenInterlaces_zero_right hh.1
      · exact h2.mul_C_right hβp
    · rcases hg with rfl | hg
      · rw [mul_zero, add_zero]
        rcases eq_or_lt_of_le hα with rfl | hαp
        · simpa using brandenInterlaces_zero_right hh.1
        · exact h1.mul_C_right hαp
      · exact BrandenInterlaces.linearCombination_right hf.1 hg.1 hh.1 h1 h2 hα hβ

private lemma brandenInterlaces_linearCombination_left_zero {f g h : ℝ[X]} {α β : ℝ}
    (hf : f = 0 ∨ f.IsNonposRealRooted) (hg : g = 0 ∨ g.IsNonposRealRooted)
    (hh : h = 0 ∨ h.IsNonposRealRooted)
    (hcomb : C α * f + C β * g = 0 ∨ (C α * f + C β * g).IsNonposRealRooted)
    (h1 : f.BrandenInterlaces h) (h2 : g.BrandenInterlaces h)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) : (C α * f + C β * g).BrandenInterlaces h := by
  rcases hh with rfl | hh
  · exact hcomb.elim (fun h0 ↦ h0 ▸ brandenInterlaces_zero_zero)
      (fun h1 ↦ brandenInterlaces_zero_right h1.1)
  · rcases hf with rfl | hf
    · rw [mul_zero, zero_add]
      rcases eq_or_lt_of_le hβ with rfl | hβp
      · simpa using brandenInterlaces_zero_left hh.1
      · exact h2.mul_C_left hβp
    · rcases hg with rfl | hg
      · rw [mul_zero, add_zero]
        rcases eq_or_lt_of_le hα with rfl | hαp
        · simpa using brandenInterlaces_zero_left hh.1
        · exact h1.mul_C_left hαp
      · exact BrandenInterlaces.linearCombination_left hf.1 hg.1 hh.1 h1 h2 hα hβ

private lemma sum_isRevInterlacingTuple {k : ℕ} {P : Fin k → ℝ[X]}
    (hP : IsRevInterlacingTuple k P) (S : Finset (Fin k)) :
    ((∑ j ∈ S, P j) = 0 ∨ (∑ j ∈ S, P j).IsNonposRealRooted) ∧
      (∀ q : ℝ[X], (q = 0 ∨ q.IsNonposRealRooted) → (∀ j ∈ S, q.BrandenInterlaces (P j)) →
        q.BrandenInterlaces (∑ j ∈ S, P j)) ∧
      (∀ q : ℝ[X], (q = 0 ∨ q.IsNonposRealRooted) → (∀ j ∈ S, (P j).BrandenInterlaces q) →
        (∑ j ∈ S, P j).BrandenInterlaces q) := by
  induction S using Finset.strongInduction with
  | H S ih =>
    by_cases hne : S.Nonempty
    · set m := S.min' hne
      have hm : m ∈ S := Finset.min'_mem S hne
      set T := S.erase m
      have hT_ss : T ⊂ S := Finset.erase_ssubset hm
      obtain ⟨hT_rr, hT_left, hT_right⟩ := ih T hT_ss
      have hsum_eq : ∑ j ∈ S, P j = C 1 * (∑ j ∈ T, P j) + C 1 * P m := by
        rw [C_1, one_mul, one_mul, add_comm, Finset.add_sum_erase _ _ hm]
      have hTm : (∑ j ∈ T, P j).BrandenInterlaces (P m) :=
        hT_right (P m) (hP.1 m) fun j hj ↦
          hP.2 (lt_of_le_of_ne (Finset.min'_le S j (Finset.mem_of_mem_erase hj))
            (Ne.symm (Finset.ne_of_mem_erase hj)))
      have hS_rr : (∑ j ∈ S, P j) = 0 ∨ (∑ j ∈ S, P j).IsNonposRealRooted := by
        rw [hsum_eq]; exact linearCombination_zero hT_rr (hP.1 m) hTm zero_le_one zero_le_one
      refine ⟨hS_rr, fun q hq hqS ↦ ?_, fun q hq hSq ↦ ?_⟩
      · rw [hsum_eq]
        exact brandenInterlaces_linearCombination_right_zero hT_rr (hP.1 m) hq
          (hsum_eq ▸ hS_rr) (hT_left q hq fun j hj ↦ hqS j (Finset.mem_of_mem_erase hj))
          (hqS m hm) zero_le_one zero_le_one
      · rw [hsum_eq]
        exact brandenInterlaces_linearCombination_left_zero hT_rr (hP.1 m) hq
          (hsum_eq ▸ hS_rr) (hT_right q hq fun j hj ↦ hSq j (Finset.mem_of_mem_erase hj))
          (hSq m hm) zero_le_one zero_le_one
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
      exact ⟨Or.inl rfl,
        fun _ hq _ ↦ hq.elim (fun h0 ↦ h0 ▸ brandenInterlaces_zero_zero)
          (fun h ↦ brandenInterlaces_zero_right h.1),
        fun _ hq _ ↦ hq.elim (fun h0 ↦ h0 ▸ brandenInterlaces_zero_zero)
          (fun h ↦ brandenInterlaces_zero_left h.1)⟩

private lemma isRevInterlacingTuple_X_add_C_mul {k : ℕ} (hk : 0 < k) {a : ℝ} (ha : 0 ≤ a)
    {p : ℝ[X]} (hp : IsRevInterlacingTuple k (fun r : Fin k ↦ modSlice k r.val p)) :
    IsRevInterlacingTuple k (fun r : Fin k ↦ modSlice k r.val ((X + C a) * p)) := by
  set P : Fin k → ℝ[X] := fun r ↦ modSlice k r.val p
  set Q : Fin k → ℝ[X] := fun r ↦ modSlice k r.val ((X + C a) * p)
  have hQ0 : Q ⟨0, hk⟩ = C a * P ⟨0, hk⟩ + C 1 * (X * P ⟨k - 1, by omega⟩) := by
    simp only [Q, P, add_mul, modSlice_add hk, modSlice_C_mul hk, modSlice_X_mul_zero hk,
      C_1, one_mul, add_comm]
  have hQr : ∀ (r : Fin k) (hr : 0 < r.val),
      Q r = C a * P r + C 1 * P ⟨r.val - 1, by omega⟩ := fun r hr ↦ by
    have hsucc : r.val = (r.val - 1) + 1 := by omega
    simp only [Q, P, add_mul, modSlice_add hk, modSlice_C_mul hk, C_1, one_mul]
    rw [show modSlice k r.val (X * p) = modSlice k (r.val - 1) p by
      conv_lhs => rw [hsucc]; exact modSlice_X_mul_succ hk (r.val - 1) p]
    ring
  have hXlast : (X * P ⟨k - 1, by omega⟩) = 0 ∨ (X * P ⟨k - 1, by omega⟩).IsNonposRealRooted :=
    (hp.1 ⟨k - 1, by omega⟩).elim (fun h0 ↦ Or.inl (by simp [h0]))
      (fun h1 ↦ Or.inr (isNonposRealRooted_X_mul h1))
  have hP_ord : ∀ u v : Fin k, u ≤ v → (P v).BrandenInterlaces (P u) := fun u v huv ↦
    (eq_or_lt_of_le huv).elim (fun h ↦ h ▸ brandenInterlaces_self_zero (hp.1 u)) (fun h ↦ hp.2 h)
  have hQ_rr : ∀ r : Fin k, Q r = 0 ∨ (Q r).IsNonposRealRooted := fun r ↦ by
    rcases Nat.eq_zero_or_pos r.val with hr0 | hrpos
    · have hr_eq : r = ⟨0, hk⟩ := Fin.ext hr0
      rw [hr_eq, hQ0]
      exact linearCombination_zero (hp.1 ⟨0, hk⟩) hXlast
        (brandenInterlaces_X_mul_right_zero (hp.1 ⟨k - 1, by omega⟩) (hp.1 ⟨0, hk⟩)
          (hP_ord ⟨0, hk⟩ ⟨k - 1, by omega⟩ (Fin.mk_le_mk.mpr (Nat.zero_le _)))) ha zero_le_one
    · rw [hQr r hrpos]
      exact linearCombination_zero (hp.1 r) (hp.1 ⟨r.val - 1, by omega⟩)
        (hp.2 (Fin.mk_lt_mk.mpr (by omega))) ha zero_le_one
  refine ⟨hQ_rr, fun r s hrs ↦ ?_⟩
  have hlt : r.val < s.val := Fin.lt_def.mp hrs
  have hspos : 0 < s.val := by omega
  have hPs_Qr : (P s).BrandenInterlaces (Q r) := by
    rcases Nat.eq_zero_or_pos r.val with hr0 | hrpos
    · have hr_eq : r = ⟨0, hk⟩ := Fin.ext hr0
      rw [hr_eq, hQ0]
      exact brandenInterlaces_linearCombination_right_zero (hp.1 ⟨0, hk⟩) hXlast (hp.1 s)
        (hQ0 ▸ hQ_rr ⟨0, hk⟩) (hp.2 (hr_eq ▸ hrs))
        (brandenInterlaces_X_mul_right_zero (hp.1 ⟨k - 1, by omega⟩) (hp.1 s)
          (hP_ord s ⟨k - 1, by omega⟩ (Fin.mk_le_mk.mpr (by omega)))) ha zero_le_one
    · rw [hQr r hrpos]
      exact brandenInterlaces_linearCombination_right_zero (hp.1 r) (hp.1 ⟨r.val - 1, by omega⟩)
        (hp.1 s) (hQr r hrpos ▸ hQ_rr r) (hp.2 hrs)
        (hp.2 (Fin.mk_lt_mk.mpr (by omega))) ha zero_le_one
  have hPs1_Qr : (P ⟨s.val - 1, by omega⟩).BrandenInterlaces (Q r) := by
    rcases Nat.eq_zero_or_pos r.val with hr0 | hrpos
    · have hr_eq : r = ⟨0, hk⟩ := Fin.ext hr0
      rw [hr_eq, hQ0]
      exact brandenInterlaces_linearCombination_right_zero (hp.1 ⟨0, hk⟩) hXlast
        (hp.1 ⟨s.val - 1, by omega⟩) (hQ0 ▸ hQ_rr ⟨0, hk⟩)
        (hP_ord ⟨0, hk⟩ ⟨s.val - 1, by omega⟩ (Fin.mk_le_mk.mpr (Nat.zero_le _)))
        (brandenInterlaces_X_mul_right_zero (hp.1 ⟨k - 1, by omega⟩) (hp.1 ⟨s.val - 1, by omega⟩)
          (hP_ord ⟨s.val - 1, by omega⟩ ⟨k - 1, by omega⟩ (Fin.mk_le_mk.mpr (by omega))))
        ha zero_le_one
    · rw [hQr r hrpos]
      exact brandenInterlaces_linearCombination_right_zero (hp.1 r) (hp.1 ⟨r.val - 1, by omega⟩)
        (hp.1 ⟨s.val - 1, by omega⟩) (hQr r hrpos ▸ hQ_rr r)
        (hP_ord r ⟨s.val - 1, by omega⟩ (Fin.mk_le_mk.mpr (by omega)))
        (hp.2 (Fin.mk_lt_mk.mpr (by omega))) ha zero_le_one
  rw [hQr s hspos]
  exact brandenInterlaces_linearCombination_left_zero (hp.1 s) (hp.1 ⟨s.val - 1, by omega⟩)
    (hQ_rr r) (hQr s hspos ▸ hQ_rr s) hPs_Qr hPs1_Qr ha zero_le_one

private lemma isRevInterlacingTuple_geomPoly_mul {k : ℕ} (hk : 0 < k) {p : ℝ[X]}
    (hp : IsRevInterlacingTuple k (fun r : Fin k ↦ modSlice k r.val p)) :
    IsRevInterlacingTuple k (fun r : Fin k ↦ modSlice k r.val (geomPoly k * p)) := by
  set P : Fin k → ℝ[X] := fun r ↦ modSlice k r.val p
  set Q : Fin k → ℝ[X] := fun r ↦ modSlice k r.val (geomPoly k * p)
  have hQ_rr : ∀ r : Fin k, Q r = 0 ∨ (Q r).IsNonposRealRooted := fun r ↦ by
    have hsplit := modSlice_geomPoly_mul hk r.isLt p
    set SL := Finset.univ.filter (fun j : Fin k ↦ j.val ≤ r.val)
    set SR := Finset.univ.filter (fun j : Fin k ↦ r.val < j.val)
    obtain ⟨hL_rr, hL_left, _⟩ := sum_isRevInterlacingTuple hp SL
    obtain ⟨hR_rr, _, hR_right⟩ := sum_isRevInterlacingTuple hp SR
    set L := ∑ j ∈ SL, P j
    set R := ∑ j ∈ SR, P j
    have hXR_rr : X * R = 0 ∨ (X * R).IsNonposRealRooted :=
      hR_rr.elim (fun h0 ↦ Or.inl (by rw [show R = 0 from h0, mul_zero]))
        (fun h1 ↦ Or.inr (isNonposRealRooted_X_mul h1))
    have hRL : R.BrandenInterlaces L := hR_right L hL_rr fun j hj ↦
      hL_left (P j) (hp.1 j) fun i hi ↦ hp.2 (Fin.mk_lt_mk.mpr (by
        have hi' := (Finset.mem_filter.mp hi).2; have hj' := (Finset.mem_filter.mp hj).2; omega))
    have hEq : Q r = C 1 * L + C 1 * (X * R) := by rw [C_1, one_mul, one_mul]; exact hsplit
    rw [hEq]
    exact linearCombination_zero hL_rr hXR_rr (brandenInterlaces_X_mul_right_zero hR_rr hL_rr hRL)
      zero_le_one zero_le_one
  refine ⟨hQ_rr, fun r s hrs ↦ ?_⟩
  have hlt : r.val < s.val := Fin.lt_def.mp hrs
  set SA := Finset.univ.filter (fun j : Fin k ↦ j.val ≤ r.val)
  set SB := Finset.univ.filter (fun j : Fin k ↦ r.val < j.val ∧ j.val ≤ s.val)
  set SC := Finset.univ.filter (fun j : Fin k ↦ s.val < j.val)
  obtain ⟨hA_rr, hA_left, _⟩ := sum_isRevInterlacingTuple hp SA
  obtain ⟨hB_rr, hB_left, hB_right⟩ := sum_isRevInterlacingTuple hp SB
  obtain ⟨hD_rr, _, hD_right⟩ := sum_isRevInterlacingTuple hp SC
  set A := ∑ j ∈ SA, P j
  set B := ∑ j ∈ SB, P j
  set D := ∑ j ∈ SC, P j
  have hBA : B.BrandenInterlaces A := hB_right A hA_rr fun j hj ↦
    hA_left (P j) (hp.1 j) fun i hi ↦ hp.2 (Fin.mk_lt_mk.mpr (by
      have hi' := (Finset.mem_filter.mp hi).2; have hj' := (Finset.mem_filter.mp hj).2; omega))
  have hDA : D.BrandenInterlaces A := hD_right A hA_rr fun j hj ↦
    hA_left (P j) (hp.1 j) fun i hi ↦ hp.2 (Fin.mk_lt_mk.mpr (by
      have hi' := (Finset.mem_filter.mp hi).2; have hj' := (Finset.mem_filter.mp hj).2; omega))
  have hDB : D.BrandenInterlaces B := hD_right B hB_rr fun j hj ↦
    hB_left (P j) (hp.1 j) fun i hi ↦ hp.2 (Fin.mk_lt_mk.mpr (by
      have hi' := (Finset.mem_filter.mp hi).2; have hj' := (Finset.mem_filter.mp hj).2; omega))
  have hXD_rr : X * D = 0 ∨ (X * D).IsNonposRealRooted :=
    hD_rr.elim (fun h0 ↦ Or.inl (by rw [show D = 0 from h0, mul_zero]))
      (fun h1 ↦ Or.inr (isNonposRealRooted_X_mul h1))
  have hXB_rr : X * B = 0 ∨ (X * B).IsNonposRealRooted :=
    hB_rr.elim (fun h0 ↦ Or.inl (by rw [show B = 0 from h0, mul_zero]))
      (fun h1 ↦ Or.inr (isNonposRealRooted_X_mul h1))
  set U := A + X * D
  have hU_eq : U = C 1 * A + C 1 * (X * D) := by simp [U]
  have hU_rr : U = 0 ∨ U.IsNonposRealRooted := by
    rw [hU_eq]
    exact linearCombination_zero hA_rr hXD_rr (brandenInterlaces_X_mul_right_zero hD_rr hA_rr hDA)
      zero_le_one zero_le_one
  have hBU : B.BrandenInterlaces U := by
    rw [hU_eq]
    exact brandenInterlaces_linearCombination_right_zero hA_rr hXD_rr hB_rr (hU_eq ▸ hU_rr)
      hBA (brandenInterlaces_X_mul_right_zero hD_rr hB_rr hDB) zero_le_one zero_le_one
  have hUXB : U.BrandenInterlaces (X * B) := brandenInterlaces_X_mul_right_zero hB_rr hU_rr hBU
  have hQs_eq : Q s = C 1 * U + C 1 * B := by
    have hsplit := modSlice_geomPoly_mul hk s.isLt p
    have hunion : Finset.univ.filter (fun j : Fin k ↦ j.val ≤ s.val) = SA ∪ SB := by
      ext j; simp only [SA, SB, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    have hdisj : Disjoint SA SB := Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
      have h1 := (Finset.mem_filter.mp hj1).2; have h2 := (Finset.mem_filter.mp hj2).2; omega
    calc Q s = (∑ j ∈ SA ∪ SB, P j) + X * D := by rw [← hunion]; exact hsplit
      _ = (A + B) + X * D := by rw [Finset.sum_union hdisj]
      _ = C 1 * U + C 1 * B := by simp only [U, C_1, one_mul]; ring
  have hQr_eq : Q r = C 1 * U + C 1 * (X * B) := by
    have hsplit := modSlice_geomPoly_mul hk r.isLt p
    have hunion : Finset.univ.filter (fun j : Fin k ↦ r.val < j.val) = SB ∪ SC := by
      ext j; simp only [SB, SC, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    have hdisj : Disjoint SB SC := Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
      have h1 := (Finset.mem_filter.mp hj1).2; have h2 := (Finset.mem_filter.mp hj2).2; omega
    calc Q r = A + X * (∑ j ∈ SB ∪ SC, P j) := by rw [← hunion]; exact hsplit
      _ = A + X * (B + D) := by rw [Finset.sum_union hdisj]
      _ = C 1 * U + C 1 * (X * B) := by simp only [U, C_1, one_mul]; ring
  have hQs_U : (Q s).BrandenInterlaces U := by
    rw [hQs_eq]
    exact brandenInterlaces_linearCombination_left_zero hU_rr hB_rr hU_rr (hQs_eq ▸ hQ_rr s)
      (brandenInterlaces_self_zero hU_rr) hBU zero_le_one zero_le_one
  have hQs_XB : (Q s).BrandenInterlaces (X * B) := by
    rw [hQs_eq]
    exact brandenInterlaces_linearCombination_left_zero hU_rr hB_rr hXB_rr (hQs_eq ▸ hQ_rr s)
      hUXB (brandenInterlaces_X_mul_right_zero hB_rr hB_rr (brandenInterlaces_self_zero hB_rr))
      zero_le_one zero_le_one
  rw [hQr_eq]
  exact brandenInterlaces_linearCombination_right_zero hU_rr hXB_rr (hQ_rr s) (hQr_eq ▸ hQ_rr r)
    hQs_U hQs_XB zero_le_one zero_le_one

private lemma isRevInterlacingTuple_of_isNonposRealRooted {k : ℕ} (hk : 0 < k) {h : ℝ[X]}
    (hh : h.IsNonposRealRooted) :
    IsRevInterlacingTuple k (fun r : Fin k ↦ modSlice k r.val h) := by
  have hprod : ∀ (s : Multiset ℝ) (c : ℝ), 0 < c → (∀ r ∈ s, r ≤ 0) →
      IsRevInterlacingTuple k
        (fun r : Fin k ↦ modSlice k r.val (C c * (s.map fun a ↦ X - C a).prod)) := by
    intro s c hc hs
    induction s using Multiset.induction_on with
    | empty =>
      simp only [Multiset.map_zero, Multiset.prod_zero, mul_one]
      have hC : ∀ r : Fin k, modSlice k r.val (C c) = if r.val = 0 then C c else 0 := fun r ↦ by
        ext m; rw [coeff_modSlice hk]
        split_ifs with hr
        · simp [hr, coeff_C, hk.ne']
        · rw [coeff_zero, coeff_C, ite_eq_right (by omega)]
      refine ⟨fun r ↦ ?_, fun r s hrs ↦ ?_⟩
      · dsimp only; rw [hC r]; split_ifs
        · exact Or.inr (isNonposRealRooted_C_of_pos hc)
        · exact Or.inl rfl
      · have hs0 : s.val ≠ 0 := by have := Fin.lt_def.mp hrs; omega
        dsimp only; rw [hC s, ite_eq_right hs0, hC r]
        split_ifs
        · exact brandenInterlaces_zero_left (isPosLeadRealRooted_C_of_pos hc)
        · exact brandenInterlaces_zero_zero
    | cons a t ih =>
      have ha : 0 ≤ -a := neg_nonneg.mpr (hs a (Multiset.mem_cons_self a t))
      have heq : C c * ((a ::ₘ t).map fun b ↦ X - C b).prod =
          (X + C (-a)) * (C c * (t.map fun b ↦ X - C b).prod) := by
        rw [Multiset.map_cons, Multiset.prod_cons, map_neg]; ring
      rw [heq]
      exact isRevInterlacingTuple_X_add_C_mul hk ha
        (ih fun b hb ↦ hs b (Multiset.mem_cons_of_mem hb))
  rw [hh.splits.eq_prod_roots]
  exact hprod h.roots h.leadingCoeff hh.leadingCoeff_pos fun r hr ↦ hh.root_le_zero hr

/-- **Zhang's Veronese Real-Rootedness Theorem**: for every `k > 0`, `d : ℕ`, and nonpositive
real-rooted polynomial `h`, the $k$-th Veronese polynomial `veroneseHStar k d h` is nonpositive
real-rooted. -/
theorem isNonposRealRooted_veroneseHStar {k : ℕ} (hk : 0 < k) (d : ℕ) {h : ℝ[X]}
    (hh : h.IsNonposRealRooted) : (veroneseHStar k d h).IsNonposRealRooted := by
  have htup : ∀ m : ℕ, IsRevInterlacingTuple k
      (fun r : Fin k ↦ modSlice k r.val ((geomPoly k) ^ m * h)) := fun m ↦ by
    induction m with
    | zero => simpa using isRevInterlacingTuple_of_isNonposRealRooted hk hh
    | succ n ih =>
      rw [pow_succ', mul_assoc]
      exact isRevInterlacingTuple_geomPoly_mul hk ih
  have hne : veroneseHStar k d h ≠ 0 := by
    have hcoeff_pow_nonneg : ∀ m n, 0 ≤ ((geomPoly k) ^ m).coeff n := fun m ↦ by
      induction m with
      | zero => intro n; rw [pow_zero, coeff_one]; split_ifs <;> norm_num
      | succ m ih => rw [pow_succ]; exact coeff_mul_nonneg ih (coeff_geomPoly_nonneg k)
    have hcoeff_pow_zero : ∀ m, ((geomPoly k) ^ m).coeff 0 = 1 := fun m ↦ by
      rw [coeff_zero_eq_eval_zero, eval_pow, geomPoly]
      have hev : (∑ j ∈ Finset.range k, (X : ℝ[X]) ^ j).eval 0 = 1 := by
        rw [← coe_evalRingHom, map_sum]
        have h0 : (0 : ℕ) ∈ Finset.range k := Finset.mem_range.mpr hk
        rw [← Finset.add_sum_erase _ _ h0]
        have hrest : ∑ x ∈ (Finset.range k).erase 0, evalRingHom (0 : ℝ) ((X : ℝ[X]) ^ x) = 0 :=
          Finset.sum_eq_zero fun x hx ↦ by
            simp [zero_pow (Finset.ne_of_mem_erase hx)]
        rw [hrest, add_zero]; simp
      rw [hev, one_pow]
    set n := h.natDegree
    set q := (n + k - 1) / k
    have hdiv_eq : k * q + (n + k - 1) % k = n + k - 1 := Nat.div_add_mod (n + k - 1) k
    have hmod_lt : (n + k - 1) % k < k := Nat.mod_lt (n + k - 1) hk
    have hle : n ≤ q * k := by
      have : 1 ≤ k := hk
      have : n + k - 1 + 1 = n + k := by omega
      nlinarith
    have hlt : q * k - n < k := by
      have hup : q * k ≤ n + k - 1 := by rw [mul_comm]; exact Nat.mul_div_le (n + k - 1) k
      omega
    have hpos1 : 0 < (geomPoly k * h).coeff (q * k) := by
      rw [coeff_mul]
      have hmem : (q * k - n, n) ∈ Finset.antidiagonal (q * k) :=
        Finset.mem_antidiagonal.mpr (by omega)
      have hterm : 0 < (geomPoly k).coeff (q * k - n) * h.coeff n := by
        have hgc : (geomPoly k).coeff (q * k - n) = 1 := by
          rw [geomPoly, ← lcoeff_apply, map_sum]
          simp [lcoeff_apply, coeff_X_pow, Finset.mem_range.mpr hlt]
        rw [hgc, one_mul]; exact hh.leadingCoeff_pos
      have hle_sum := Finset.single_le_sum
        (fun x _ ↦ mul_nonneg (coeff_geomPoly_nonneg k x.1) (hh.coeff_nonneg x.2)) hmem
      linarith
    have hpos2 : 0 < ((geomPoly k) ^ (d + 1) * h).coeff (q * k) := by
      rw [pow_succ, mul_assoc, coeff_mul]
      have hmem : (0, q * k) ∈ Finset.antidiagonal (q * k) := Finset.mem_antidiagonal.mpr (by omega)
      have hle_sum := Finset.single_le_sum
        (fun x _ ↦ mul_nonneg (hcoeff_pow_nonneg d x.1)
          (coeff_mul_nonneg (coeff_geomPoly_nonneg k) hh.coeff_nonneg x.2)) hmem
      rw [hcoeff_pow_zero d, one_mul] at hle_sum
      linarith
    intro h0
    have hq0 := congrArg (fun p : ℝ[X] ↦ p.coeff q) h0
    rw [veroneseHStar, coeff_modSlice hk, show q * k + 0 = q * k from Nat.add_zero _,
      coeff_zero] at hq0
    linarith
  exact ((htup (d + 1)).1 ⟨0, hk⟩).resolve_left hne

end VeroneseDilation

end Polynomial
