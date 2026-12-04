module

public import PaperLib.Combinatorics.Additive.Rectification

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Nonsingular
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Bipartite Signed-Edge Matrices and Unique-Sum Rectification

This module extends `PaperLib.Combinatorics.Additive.Rectification` with two-set (bipartite)
and sharp unary rectification bounds for finite subsets of finite abelian groups:

1. **Bipartite signed-edge determinant bound
   (`Matrix.abs_det_le_choose_of_bipartite_isSignedEdgeVec`,
   `Matrix.abs_det_bipartite_sharp_two`)**: if each row of an `m × m` integer matrix `A` is
   `u i + v i` with `u i` and `v i` signed edge vectors supported respectively on `T` and `Tᶜ`,
   then expanding rowwise yields zero determinants outside `#S = #T` and hence
   `|A.det| ≤ m.choose #T`.
2. **Sharp unary rectification (`Finset.exists_isAddFreimanIso_int_of_two_pow_pred_lt_minFac`,
   `Finset.exists_isAddFreimanIso_nat_of_two_pow_pred_lt_minFac`,
   `Finset.exists_unique_diff_and_sum_of_two_pow_pred_lt_minFac`,
   `ZMod.exists_isAddFreimanIso_int_of_two_pow_pred_lt`)**: any subset `Z ⊆ G` with
   `2 ^ (#Z - 1) < Nat.minFac (Fintype.card G)` rectifies into `ℤ` (and `ℕ`), yielding both a
   unique difference and an ordered unique sum when `Z.Nonempty`, together with the base witness
   `ZMod.isAddFreimanIso_int_triple_zmod_five` (`{0, 1, 3} ⊆ ZMod 5` where `2 ^ (3 - 1) = 4 < 5`)
   and sharpness counterexample `ZMod.not_unique_diff_pair_zmod_two`.
3. **Bipartite unique-sum rectification (`Finset.exists_unique_add_of_bipartite_choose_lt_minFac`,
   `Finset.exists_unique_add_of_bipartite_min_lt_minFac`,
   `Finset.exists_unique_add_of_bipartite_two_pow_lt_minFac`,
   `ZMod.exists_unique_add_of_bipartite_min_lt`)**: for nonempty `A, B ⊆ G`, under binomial,
   exponent `2 ^ (#A + #B - 3)`, or Browkin–Diviš–Schinzel `min` hypotheses relative to
   `Nat.minFac (Fintype.card G)`, there exist `a ∈ A`, `b ∈ B` whose sum `a + b` has `(a, b)` as
   its unique representation in `A × B`.

## Main declarations

* `Matrix.abs_det_le_choose_of_bipartite_isSignedEdgeVec`, `Matrix.abs_det_bipartite_sharp_two`.
* `Finset.exists_isAddFreimanIso_int_of_two_pow_pred_lt_minFac`,
  `Finset.exists_isAddFreimanIso_nat_of_two_pow_pred_lt_minFac`,
  `Finset.exists_unique_diff_and_sum_of_two_pow_pred_lt_minFac`,
  `ZMod.exists_isAddFreimanIso_int_of_two_pow_pred_lt`,
  `ZMod.isAddFreimanIso_int_triple_zmod_five`, `ZMod.not_unique_diff_pair_zmod_two`.
* `Finset.exists_unique_add_of_bipartite_choose_lt_minFac`,
  `Finset.exists_unique_add_of_bipartite_min_lt_minFac`,
  `Finset.exists_unique_add_of_bipartite_two_pow_lt_minFac`,
  `ZMod.exists_unique_add_of_bipartite_min_lt`.
-/

open Finset

public section

namespace Matrix

private lemma det_of_add_rows_subset {m : ℕ} (f g : Fin m → Fin m → ℤ)
    (s : Finset (Fin m)) :
    ∀ W : Fin m → Fin m → ℤ,
      (Matrix.of fun i ↦ if i ∈ s then f i + g i else W i).det =
        ∑ t ∈ s.powerset,
          (Matrix.of fun i ↦ if i ∈ s then (if i ∈ t then f i else g i) else W i).det := by
  classical
  induction s using Finset.induction with
  | empty => intro W; simp
  | @insert a s ha ih =>
    intro W
    have hsplit : (Matrix.of fun i ↦ if i ∈ insert a s then f i + g i else W i) =
        (Matrix.of fun i ↦ if i ∈ s then f i + g i else W i).updateRow a (f a + g a) := by
      ext i j; by_cases hi : i = a <;> simp [hi]
    have hupd (h : Fin m → Fin m → ℤ) :
        (Matrix.of fun i ↦ if i ∈ s then f i + g i else W i).updateRow a (h a) =
          Matrix.of fun i ↦ if i ∈ s then f i + g i else (if i = a then h a else W i) := by
      ext i j; by_cases hi : i = a; · subst hi; simp [ha]
      · simp [hi]
    rw [hsplit, Matrix.det_updateRow_add, hupd f, hupd g,
      ih (fun i ↦ if i = a then f a else W i), ih (fun i ↦ if i = a then g a else W i),
      Finset.powerset_insert s a, Finset.sum_union]
    · rw [Finset.sum_image]
      · rw [add_comm]
        congr 1
        · refine Finset.sum_congr rfl fun t ht ↦ congrArg Matrix.det ?_
          have hat : a ∉ t := fun h ↦ ha (Finset.mem_powerset.mp ht h)
          ext i j; by_cases hi : i = a; · subst hi; simp [ha, hat]
          · simp [hi]
        · refine Finset.sum_congr rfl fun t _ ↦ congrArg Matrix.det ?_
          ext i j; by_cases hi : i = a; · subst hi; simp [ha]
          · simp [hi]
      · intro t₁ ht₁ t₂ ht₂ h
        have h₁ : a ∉ t₁ := fun hmem ↦ ha (Finset.mem_powerset.mp ht₁ hmem)
        have h₂ : a ∉ t₂ := fun hmem ↦ ha (Finset.mem_powerset.mp ht₂ hmem)
        simpa [Finset.erase_insert h₁, Finset.erase_insert h₂] using
          congrArg (fun u ↦ Finset.erase u a) h
    · rw [Finset.disjoint_left]
      intro t ht hmem
      obtain ⟨t', _, rfl⟩ := Finset.mem_image.mp hmem
      exact ha (Finset.mem_powerset.mp ht (Finset.mem_insert_self a t'))

/-- Every square `m × m` integer matrix whose `i`-th row has the form `u i + v i`, where each
`u i` and `v i` is a signed edge vector supported respectively on `T` and `Tᶜ`, has determinant
of absolute value at most `m.choose #T`. -/
theorem abs_det_le_choose_of_bipartite_isSignedEdgeVec {m : ℕ}
    (A : Matrix (Fin m) (Fin m) ℤ) (u v : Fin m → Fin m → ℤ) (T : Finset (Fin m))
    (hA : ∀ i, A i = u i + v i) (hu : ∀ i, IsSignedEdgeVec (u i))
    (hv : ∀ i, IsSignedEdgeVec (v i)) (hu_supp : ∀ i j, j ∉ T → u i j = 0)
    (hv_supp : ∀ i j, j ∈ T → v i j = 0) : |A.det| ≤ (m.choose #T : ℤ) := by
  classical
  let B : Finset (Fin m) → Matrix (Fin m) (Fin m) ℤ := fun S ↦
    Matrix.of fun i ↦ if i ∈ (Finset.univ : Finset (Fin m)) then
      (if i ∈ S then u i else v i) else 0
  have hAe : A = Matrix.of fun i ↦ if i ∈ (Finset.univ : Finset (Fin m)) then u i + v i else 0 := by
    ext i j; simp [hA i]
  have hdet_eq : A.det = ∑ S ∈ (Finset.univ : Finset (Fin m)).powerset, (B S).det := by
    conv_lhs => rw [hAe]
    exact det_of_add_rows_subset u v Finset.univ 0
  have hdet_zero : ∀ S : Finset (Fin m), #S ≠ #T → (B S).det = 0 := by
    intro S hne
    rw [Matrix.det_apply]
    refine Finset.sum_eq_zero fun σ _ ↦ ?_
    by_cases hprod : (∏ i : Fin m, B S (σ i) i) = 0
    · simp only [hprod, smul_zero]
    · exfalso
      have hterm : ∀ i : Fin m, B S (σ i) i ≠ 0 := fun i hi ↦
        hprod (Finset.prod_eq_zero (Finset.mem_univ i) hi)
      have hST : S.image σ.symm ⊆ T := fun j hj ↦ by
        rcases Finset.mem_image.mp hj with ⟨i, hiS, hij⟩
        have hσj : σ j = i := by simpa using congrArg σ hij.symm
        by_contra hnotT
        have hBi : B S (σ j) j = u (σ j) j := by simp [B, hσj, hiS]
        exact hterm j (hBi ▸ hu_supp (σ j) j hnotT)
      have hScTc : Sᶜ.image σ.symm ⊆ Tᶜ := fun j hj ↦ by
        rcases Finset.mem_image.mp hj with ⟨i, hiSc, hij⟩
        have hσj : σ j = i := by simpa using congrArg σ hij.symm
        rw [Finset.mem_compl] at hiSc ⊢
        intro hT
        have hBi : B S (σ j) j = v (σ j) j := by simp [B, hσj, hiSc]
        exact hterm j (hBi ▸ hv_supp (σ j) j hT)
      have hle1 : #S ≤ #T := by
        simpa [Finset.card_image_of_injective S σ.symm.injective] using Finset.card_le_card hST
      have hle2 : m - #S ≤ m - #T := by
        simpa [Finset.card_image_of_injective Sᶜ σ.symm.injective, Finset.card_compl,
          Fintype.card_fin] using Finset.card_le_card hScTc
      have hSm : #S ≤ m := by simpa [Fintype.card_fin] using Finset.card_le_univ S
      have hTm : #T ≤ m := by simpa [Fintype.card_fin] using Finset.card_le_univ T
      omega
  have hsum_filt : (∑ S ∈ (Finset.univ : Finset (Fin m)).powerset, (B S).det) =
      ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard #T, (B S).det := by
    rw [Finset.powersetCard_eq_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    split_ifs with hcard; · rfl
    · exact hdet_zero S hcard
  rw [hdet_eq, hsum_filt]
  calc |∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard #T, (B S).det|
      ≤ ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard #T, |(B S).det| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _S ∈ (Finset.univ : Finset (Fin m)).powersetCard #T, (1 : ℤ) :=
        Finset.sum_le_sum fun S _ ↦ abs_det_le_one_of_isSignedEdgeVec (B S) fun i ↦ by
          change IsSignedEdgeVec (if i ∈ (Finset.univ : Finset (Fin m)) then
            (if i ∈ S then u i else v i) else 0)
          by_cases hi : i ∈ S <;> simp [hi, hu i, hv i]
    _ = (m.choose #T : ℤ) := by simp [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Sharpness witness for `Matrix.abs_det_le_choose_of_bipartite_isSignedEdgeVec` at
`m = 2`, `#T = 1`: the `2 × 2` matrix with rows `(1, 1)` and `(-1, 1)` attains
`|det A| = 2 = Nat.choose 2 1`. -/
theorem abs_det_bipartite_sharp_two :
    let A : Matrix (Fin 2) (Fin 2) ℤ :=
      Matrix.of fun i j ↦ if i = 0 then 1 else if j = 0 then -1 else 1
    let u : Fin 2 → Fin 2 → ℤ := fun i ↦ if i = 0 then Pi.single 0 1 else -Pi.single 0 1
    let v : Fin 2 → Fin 2 → ℤ := fun _ ↦ Pi.single 1 1
    let T : Finset (Fin 2) := {0}
    (∀ i, A i = u i + v i) ∧ (∀ i, IsSignedEdgeVec (u i)) ∧
      (∀ i, IsSignedEdgeVec (v i)) ∧ (∀ i j, j ∉ T → u i j = 0) ∧
      (∀ i j, j ∈ T → v i j = 0) ∧ |A.det| = (Nat.choose 2 #T : ℤ) := by
  intro A u v T
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> ext j <;> fin_cases j <;> decide
  · intro i; fin_cases i
    · simpa [u] using isSignedEdgeVec_single (0 : Fin 2)
    · simpa [u] using isSignedEdgeVec_neg_single (0 : Fin 2)
  · intro _; exact isSignedEdgeVec_single (1 : Fin 2)
  · intro i j hj; fin_cases i <;> fin_cases j <;> simp_all [u, T]
  · intro _ j hj; fin_cases j <;> simp_all [v, T]
  · simp [A, Matrix.det_fin_two, T]

end Matrix

end

section BipartiteRectHelpers

private lemma exists_linearMap_ker_le_and_ne_zero {E : Type*} [AddCommGroup E] [Module ℚ E]
    (W : Submodule ℚ E) (S : Finset E) (hS : ∀ v ∈ S, v ∉ W) :
    ∃ ψ : E →ₗ[ℚ] ℚ, W ≤ LinearMap.ker ψ ∧ ∀ v ∈ S, ψ v ≠ 0 := by
  classical
  induction S using Finset.induction with
  | empty => exact ⟨0, by simp, by simp⟩
  | @insert v S hvS ih =>
    have hvW : v ∉ W := hS v (Finset.mem_insert_self v S)
    obtain ⟨ψ, hψW, hψS⟩ := ih (fun u hu ↦ hS u (Finset.mem_insert_of_mem hu))
    by_cases hψv : ψ v ≠ 0
    · refine ⟨ψ, hψW, fun u hu ↦ ?_⟩
      rcases Finset.mem_insert.mp hu with rfl | huS
      · exact hψv
      · exact hψS u huS
    · push Not at hψv
      obtain ⟨η, hηv, hWη⟩ := Submodule.exists_le_ker_of_notMem hvW
      let bad : Finset ℚ := insert 0 (S.image fun u ↦ -(ψ u / η u))
      obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset bad
      have ht0 : t ≠ 0 := fun h ↦ ht (h ▸ Finset.mem_insert_self 0 _)
      refine ⟨ψ + t • η, fun w hw ↦ ?_, fun u hu ↦ ?_⟩
      · simp only [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
        rw [LinearMap.mem_ker.mp (hψW hw), LinearMap.mem_ker.mp (hWη hw), mul_zero, add_zero]
      · rcases Finset.mem_insert.mp hu with rfl | huS
        · simp [hψv, ht0, hηv]
        · intro hzero
          simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at hzero
          by_cases hηu : η u = 0
          · rw [hηu, mul_zero, add_zero] at hzero; exact hψS u huS hzero
          · have ht_eq : t = -(ψ u / η u) := by field_simp [hηu]; linarith
            exact ht (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨u, huS, ht_eq.symm⟩))

private lemma addOrderOf_ge_minFac {G : Type*} [AddCommGroup G] [Fintype G]
    {g : G} (hg : g ≠ 0) : (Fintype.card G).minFac ≤ addOrderOf g := by
  have hne1 : addOrderOf g ≠ 1 := fun h1 ↦ hg (AddMonoid.addOrderOf_eq_one_iff.mp h1)
  have hpos : 0 < addOrderOf g := addOrderOf_pos_iff.mpr (isOfFinAddOrder_of_finite g)
  exact Nat.minFac_le_of_dvd (by omega) addOrderOf_dvd_card

private lemma isAddFreimanIso_nat_of_int {G : Type*} [AddCommGroup G]
    {Z : Finset G} {Z' : Finset ℤ} {φ : G → ℤ}
    (hφ : IsAddFreimanIso 2 (Z : Set G) (Z' : Set ℤ) φ) :
    ∃ (Z'' : Finset ℕ) (ψ : G → ℕ), IsAddFreimanIso 2 (Z : Set G) (Z'' : Set ℕ) ψ := by
  classical
  by_cases hne : Z.Nonempty
  · obtain ⟨a, ha⟩ := hne
    have hZ'ne : Z'.Nonempty := ⟨φ a, hφ.bijOn.mapsTo ha⟩
    set m : ℤ := Z'.min' hZ'ne
    let ψ : G → ℕ := fun g ↦ (φ g - m).toNat
    let Z'' : Finset ℕ := Z'.image fun n ↦ (n - m).toNat
    have hψ_cast : ∀ x ∈ Z, (ψ x : ℤ) = φ x - m := fun x hx ↦
      Int.toNat_of_nonneg (sub_nonneg.mpr (Finset.min'_le Z' (φ x) (hφ.bijOn.mapsTo hx)))
    refine ⟨Z'', ψ, (isAddFreimanIso_two).mpr ⟨⟨?_, ?_, ?_⟩, ?_⟩⟩
    · intro x hx; exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨φ x, hφ.bijOn.mapsTo hx, rfl⟩)
    · intro x₁ hx₁ x₂ hx₂ hxeq
      have hcast : (ψ x₁ : ℤ) = (ψ x₂ : ℤ) := congrArg (Nat.cast : ℕ → ℤ) hxeq
      rw [hψ_cast x₁ hx₁, hψ_cast x₂ hx₂] at hcast
      exact hφ.bijOn.injOn hx₁ hx₂ (sub_left_inj.mp hcast)
    · intro y hy
      obtain ⟨n, hnZ', rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
      obtain ⟨x, hxZ, rfl⟩ := hφ.bijOn.surjOn hnZ'
      exact ⟨x, hxZ, rfl⟩
    · intro x₁ hx₁ x₂ hx₂ x₃ hx₃ x₄ hx₄
      have h12 : (ψ x₁ + ψ x₂ = ψ x₃ + ψ x₄) ↔
          ((ψ x₁ : ℤ) + (ψ x₂ : ℤ) = (ψ x₃ : ℤ) + (ψ x₄ : ℤ)) := by exact_mod_cast Iff.rfl
      rw [h12, hψ_cast x₁ hx₁, hψ_cast x₂ hx₂, hψ_cast x₃ hx₃, hψ_cast x₄ hx₄]
      exact (by omega : (φ x₁ - m) + (φ x₂ - m) = (φ x₃ - m) + (φ x₄ - m) ↔
        φ x₁ + φ x₂ = φ x₃ + φ x₄).trans (hφ.add_eq_add hx₁ hx₂ hx₃ hx₄)
  · rw [Finset.not_nonempty_iff_eq_empty] at hne; subst hne; exact ⟨∅, fun _ ↦ 0, by simp⟩

private lemma exists_weights_iff_of_disjoint_span
    {ι Q : Type*} [Fintype ι] [Fintype Q] (v : Q → ι → ℤ)
    (isRel : Q → Prop) [DecidablePred isRel]
    (hdisj : ∀ w ∈ (Finset.univ.filter (fun q ↦ ¬ isRel q)).image (fun q u ↦ (v q u : ℚ)),
      w ∉ Submodule.span ℚ
        (((Finset.univ.filter isRel).image (fun q u ↦ (v q u : ℚ))) : Set (ι → ℚ))) :
    ∃ w : ι → ℤ, ∀ q : Q, (∑ u : ι, v q u • w u = 0) ↔ isRel q := by
  classical
  let R : Finset (ι → ℚ) := (Finset.univ.filter isRel).image fun q u ↦ (v q u : ℚ)
  let nonR : Finset (ι → ℚ) :=
    (Finset.univ.filter (fun q ↦ ¬ isRel q)).image fun q u ↦ (v q u : ℚ)
  obtain ⟨ψ, hWψ, hψnonR⟩ :=
    exists_linearMap_ker_le_and_ne_zero (Submodule.span ℚ (R : Set (ι → ℚ))) nonR hdisj
  let c : ι → ℚ := fun u ↦ ψ (Pi.single u 1)
  let D : ℕ := ∏ u : ι, (c u).den
  have hD_pos : 0 < D := Finset.prod_pos fun u _ ↦ (c u).pos
  let w : ι → ℤ := fun u ↦ (c u).num * ∏ u' ∈ Finset.univ.erase u, ((c u').den : ℤ)
  have hw_cast : ∀ u : ι, (w u : ℚ) = (D : ℚ) * c u := fun u ↦ by
    have hD_eq : (D : ℚ) = ((c u).den : ℚ) * ∏ u' ∈ Finset.univ.erase u, ((c u').den : ℚ) := by
      simp only [D, Nat.cast_prod]
      rw [← Finset.mul_prod_erase Finset.univ (fun u' ↦ ((c u').den : ℚ)) (Finset.mem_univ u)]
    have hnum : c u * ((c u).den : ℚ) = ((c u).num : ℚ) := Rat.mul_den_eq_num (c u)
    rw [hD_eq, mul_comm ((c u).den : ℚ), mul_assoc, mul_comm ((c u).den : ℚ), hnum]
    simp [w, mul_comm]
  have hw_eval : ∀ x : ι → ℤ,
      ((∑ u : ι, x u • w u : ℤ) : ℚ) = (D : ℚ) * ψ (fun u ↦ (x u : ℚ)) := fun x ↦ by
    have hψ_eval : ψ (fun u ↦ (x u : ℚ)) = ∑ u : ι, (x u : ℚ) * c u := by
      have hx : (fun u : ι ↦ (x u : ℚ)) = ∑ u : ι, (x u : ℚ) • Pi.single u (1 : ℚ) := by
        ext u; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hx, map_sum]
      exact Finset.sum_congr rfl fun u _ ↦ by rw [map_smul, smul_eq_mul]
    rw [hψ_eval, Finset.mul_sum, Int.cast_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [smul_eq_mul, Int.cast_mul, hw_cast u]; ring
  refine ⟨w, fun q ↦ ⟨fun hweq ↦ ?_, fun hq ↦ ?_⟩⟩
  · by_contra hzne
    have hqnon : (fun u ↦ (v q u : ℚ)) ∈ nonR := Finset.mem_image.mpr
      ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzne⟩, rfl⟩
    have h0 : ((∑ u : ι, v q u • w u : ℤ) : ℚ) = 0 := by exact_mod_cast hweq
    rw [hw_eval (v q)] at h0
    exact hψnonR _ hqnon ((mul_eq_zero.mp h0).resolve_left (Nat.cast_ne_zero.mpr hD_pos.ne'))
  · have hqR : (fun u ↦ (v q u : ℚ)) ∈ R := Finset.mem_image.mpr
      ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩, rfl⟩
    have hcast := hw_eval (v q)
    rw [LinearMap.mem_ker.mp (hWψ (Submodule.subset_span hqR)), mul_zero] at hcast
    exact Int.cast_eq_zero.mp hcast

private lemma minFac_le_natAbs_det_of_rat_span
    {G ι : Type*} [AddCommGroup G] [Fintype G] [Fintype ι] {m : ℕ}
    (z : ι → G) (M : Matrix (Fin m) ι ℤ) (col : Fin m → ι) (w₀ : ι → ℤ) (y : Fin m → ℚ)
    (hrel_M : ∀ t, ∑ u, M t u • z u = 0)
    (hw₀ : ∑ u, w₀ u • z u ≠ 0)
    (hA_det_ne : (Matrix.of fun t j ↦ M t (col j)).det ≠ 0)
    (hy' : (fun u ↦ (w₀ u : ℚ)) = ∑ t : Fin m, y t • fun u ↦ (M t u : ℚ)) :
    Nat.minFac (Fintype.card G) ≤ (Matrix.of fun t j ↦ M t (col j)).det.natAbs := by
  let A : Matrix (Fin m) (Fin m) ℤ := Matrix.of fun t j ↦ M t (col j)
  let AQ : Matrix (Fin m) (Fin m) ℚ := A.map (Int.cast : ℤ → ℚ)
  let c_int : Fin m → ℤ := Matrix.mulVec (Matrix.adjugate A.transpose) (fun j ↦ w₀ (col j))
  have hmul_sub : Matrix.mulVec AQ.transpose y = fun j ↦ (w₀ (col j) : ℚ) := by
    ext j
    have hj := congrFun hy' (col j)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hj
    rw [Matrix.mulVec, dotProduct]
    refine (Finset.sum_congr rfl fun t _ ↦ ?_).trans hj.symm
    simp [AQ, A, mul_comm]
  have hc_eq : (fun t ↦ (c_int t : ℚ)) = (A.det : ℚ) • y := by
    have hAQ_adj :
        Matrix.adjugate AQ.transpose = (Matrix.adjugate A.transpose).map (Int.cast : ℤ → ℚ) := by
      rw [← Matrix.transpose_map]
      exact ((Int.castRingHom ℚ).map_adjugate A.transpose).symm
    have hdet_cast : AQ.transpose.det = (A.det : ℚ) := by
      rw [Matrix.det_transpose]; exact ((Int.castRingHom ℚ).map_det A).symm
    have h1 : (fun t ↦ (c_int t : ℚ)) =
        Matrix.mulVec (Matrix.adjugate AQ.transpose) (Matrix.mulVec AQ.transpose y) := by
      ext t; rw [hmul_sub, hAQ_adj]
      simp only [c_int, Matrix.mulVec, dotProduct, Matrix.map_apply, Int.cast_sum, Int.cast_mul]
    rw [h1, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
      Matrix.one_mulVec, hdet_cast]
  have hcomb_rat :
      (A.det : ℚ) • (fun u ↦ (w₀ u : ℚ)) =
        ∑ t : Fin m, (c_int t : ℚ) • fun u ↦ (M t u : ℚ) := by
    conv_lhs => rw [hy', Finset.smul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hct : (c_int t : ℚ) = (A.det : ℚ) * y t := congrFun hc_eq t
    rw [smul_smul, ← hct]
  have hcomb_int : A.det • w₀ = ∑ t : Fin m, c_int t • M t := by
    ext u; apply Int.cast_injective (α := ℚ)
    have hu := congrFun hcomb_rat u
    simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Int.cast_mul, Int.cast_sum] at hu ⊢
    exact hu
  let g : G := ∑ u : ι, w₀ u • z u
  have hdet_g : A.det • g = 0 := by
    have hlhs : ∑ u : ι, (A.det • w₀) u • z u = A.det • g := by
      calc ∑ u : ι, (A.det • w₀) u • z u
          = ∑ u : ι, A.det • (w₀ u • z u) := Finset.sum_congr rfl fun u _ ↦ by
              simp only [Pi.smul_apply, smul_eq_mul, mul_smul]
        _ = A.det • g := Finset.smul_sum.symm
    have hrhs : ∑ u : ι, (∑ t : Fin m, c_int t • M t) u • z u = 0 := by
      calc
        ∑ u : ι, (∑ t : Fin m, c_int t • M t) u • z u
          = ∑ u : ι, ∑ t : Fin m, c_int t • (M t u • z u) :=
              Finset.sum_congr rfl fun u _ ↦ by simp [Finset.sum_apply, Finset.sum_smul, mul_smul]
        _ = ∑ t : Fin m, ∑ u : ι, c_int t • (M t u • z u) := Finset.sum_comm
        _ = ∑ t : Fin m, c_int t • ∑ u : ι, M t u • z u :=
              Finset.sum_congr rfl fun t _ ↦ Finset.smul_sum.symm
        _ = ∑ t : Fin m, c_int t • (0 : G) := Finset.sum_congr rfl fun t _ ↦ by
              rw [hrel_M t]
        _ = 0 := by simp
    rw [← hlhs, hcomb_int, hrhs]
  have hdvd : addOrderOf g ∣ A.det.natAbs :=
    Int.natCast_dvd.mp (addOrderOf_dvd_iff_zsmul_eq_zero.mpr hdet_g)
  exact (addOrderOf_ge_minFac hw₀).trans (Nat.le_of_dvd (Int.natAbs_pos.mpr hA_det_ne) hdvd)

private lemma exists_fullRank_submatrix_and_minFac_le
    {G ι Q : Type*} [AddCommGroup G] [Fintype G] [Fintype ι] [Fintype Q]
    (z : ι → G) (v : Q → ι → ℤ) (isRel : Q → Prop) [DecidablePred isRel]
    (hrel : ∀ q, isRel q → ∑ u, v q u • z u = 0)
    (q₀ : Q) (hq₀ : ∑ u, v q₀ u • z u ≠ 0)
    (hv₀ : (fun u ↦ (v q₀ u : ℚ)) ∈
      Submodule.span ℚ (((Finset.univ.filter isRel).image
        (fun q u ↦ (v q u : ℚ))) : Set (ι → ℚ))) :
    ∃ (m : ℕ) (pick : Fin m → Q) (col : Fin m → ι),
      1 ≤ m ∧ Function.Injective col ∧ (∀ t, isRel (pick t)) ∧
      (Matrix.of (fun t j ↦ v (pick t) (col j))).det ≠ 0 ∧
      ((Matrix.of (fun t j ↦ v (pick t) (col j))).map (Int.cast : ℤ → ℚ)).det ≠ 0 ∧
      Nat.minFac (Fintype.card G) ≤
        (Matrix.of (fun t j ↦ v (pick t) (col j))).det.natAbs := by
  classical
  let R : Finset (ι → ℚ) := (Finset.univ.filter isRel).image fun q u ↦ (v q u : ℚ)
  let W : Submodule ℚ (ι → ℚ) := Submodule.span ℚ (R : Set (ι → ℚ))
  have hR : ∀ w ∈ R, ∃ q : Q, isRel q ∧ (fun u ↦ (v q u : ℚ)) = w := fun w hw ↦ by
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hw
    exact ⟨q, (Finset.mem_filter.mp hq).2, rfl⟩
  obtain ⟨B, hBR, hBspan, hBli⟩ := exists_linearIndependent ℚ (R : Set (ι → ℚ))
  let instFintypeB : Fintype B := (R.finite_toSet.subset hBR).fintype
  set m : ℕ := Fintype.card B
  let eB : B ≃ Fin m := Fintype.equivFin B
  let rowQ : Fin m → (ι → ℚ) := fun t ↦ (eB.symm t : ι → ℚ)
  have hrowQ_li : LinearIndependent ℚ rowQ := hBli.comp eB.symm eB.symm.injective
  have hrowQ_span : Submodule.span ℚ (Set.range rowQ) = W := by
    have hrange : Set.range rowQ = B := by
      ext x; simp only [rowQ, Set.mem_range]
      exact ⟨fun ⟨t, ht⟩ ↦ ht ▸ (eB.symm t).2, fun hx ↦ ⟨eB ⟨x, hx⟩, by simp⟩⟩
    exact hrange ▸ hBspan
  have hrowQ_memR : ∀ t : Fin m, rowQ t ∈ R := fun t ↦ hBR (eB.symm t).2
  let pick : Fin m → Q := fun t ↦ Classical.choose (hR (rowQ t) (hrowQ_memR t))
  have hpick_rel : ∀ t, isRel (pick t) := fun t ↦
    (Classical.choose_spec (hR (rowQ t) (hrowQ_memR t))).1
  have hpick_eq : ∀ t, (fun u ↦ (v (pick t) u : ℚ)) = rowQ t := fun t ↦
    (Classical.choose_spec (hR (rowQ t) (hrowQ_memR t))).2
  let M : Matrix (Fin m) ι ℤ := Matrix.of fun t u ↦ v (pick t) u
  let MQ : Matrix (Fin m) ι ℚ := Matrix.of rowQ
  have hMQ_eq : M.map (Int.cast : ℤ → ℚ) = MQ := by
    ext t u; simp only [Matrix.map_apply, M, MQ, Matrix.of_apply]; exact congrFun (hpick_eq t) u
  have hcol_span : Submodule.span ℚ (Set.range MQ.col) = ⊤ := by
    by_contra hne_top
    obtain ⟨f, hf_ne, hker⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hne_top)
    let cf : Fin m → ℚ := fun t ↦ f (Pi.single t 1)
    have hcf_ne : cf ≠ 0 := fun hcf0 ↦ hf_ne <| LinearMap.ext fun x ↦ by
      have hx : x = ∑ t : Fin m, x t • Pi.single t (1 : ℚ) := by
        ext t; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hx, map_sum]
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      have ht0 : cf t = 0 := congrFun hcf0 t
      simp only [cf] at ht0; simp [ht0]
    have hcomb : ∑ t : Fin m, cf t • rowQ t = 0 := by
      ext u
      have hfu := LinearMap.mem_ker.mp (hker (Submodule.subset_span ⟨u, rfl⟩))
      have hcol_eq : MQ.col u = ∑ t : Fin m, MQ t u • Pi.single t (1 : ℚ) := by
        ext t; simp [Matrix.col_apply, Finset.sum_apply, Pi.single_apply]
      rw [hcol_eq, map_sum] at hfu
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      simpa [cf, MQ, smul_eq_mul, mul_comm] using hfu
    exact hcf_ne (funext (Fintype.linearIndependent_iff.mp hrowQ_li cf hcomb))
  obtain ⟨Tcol, hT_sub, hT_span, hT_li⟩ := exists_linearIndependent ℚ (Set.range MQ.col)
  let instFintypeT : Fintype Tcol := ((Set.finite_range MQ.col).subset hT_sub).fintype
  have hT_card : Fintype.card Tcol = m := by
    have hsp : Submodule.span ℚ (Set.range ((↑) : Tcol → Fin m → ℚ)) = ⊤ := by
      simpa [Subtype.range_coe_subtype, hT_span] using hcol_span
    have hfr := finrank_span_eq_card hT_li
    rw [hsp, finrank_top, Module.finrank_pi, Fintype.card_fin] at hfr
    exact hfr.symm
  let eT : Tcol ≃ Fin m := Fintype.equivFinOfCardEq hT_card
  let col : Fin m → ι := fun j ↦ Classical.choose (hT_sub (eT.symm j).2)
  have hcol_spec : ∀ j : Fin m, MQ.col (col j) = (eT.symm j : Fin m → ℚ) :=
    fun j ↦ Classical.choose_spec (hT_sub (eT.symm j).2)
  have hcol_li : LinearIndependent ℚ (fun j : Fin m ↦ MQ.col (col j)) := by
    simpa [Function.comp_def, hcol_spec] using hT_li.comp eT.symm eT.symm.injective
  have hcol_inj : Function.Injective col := fun j₁ j₂ h ↦ by
    have hcol_eq : MQ.col (col j₁) = MQ.col (col j₂) := by rw [h]
    rw [hcol_spec j₁, hcol_spec j₂] at hcol_eq
    exact eT.symm.injective (Subtype.ext hcol_eq)
  let A : Matrix (Fin m) (Fin m) ℤ := Matrix.of fun t j ↦ v (pick t) (col j)
  let AQ : Matrix (Fin m) (Fin m) ℚ := A.map (Int.cast : ℤ → ℚ)
  have hAQ_eq : AQ = MQ.submatrix id col := by
    ext t j; simp only [AQ, A, Matrix.map_apply, Matrix.submatrix_apply, id_eq]
    exact congrFun (congrArg (fun X : Matrix (Fin m) ι ℚ ↦ X t) hMQ_eq) (col j)
  have hAQ_det_ne : AQ.det ≠ 0 := by
    rw [hAQ_eq]
    exact Matrix.nonsingular_iff_det_ne_zero.mp
      (Matrix.Nonsingular.of_linearIndependent_col hcol_li)
  have hA_det_ne : A.det ≠ 0 := fun h0 ↦ hAQ_det_ne <| by
    have hdet : AQ.det = ((A.det : ℤ) : ℚ) := ((Int.castRingHom ℚ).map_det A).symm
    rw [hdet, h0, Int.cast_zero]
  have hv₀_span : (fun u ↦ (v q₀ u : ℚ)) ∈ Submodule.span ℚ (Set.range rowQ) := by
    rw [hrowQ_span]; exact hv₀
  obtain ⟨y, hy⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hv₀_span
  have hy' : (fun u ↦ (v q₀ u : ℚ)) = ∑ t : Fin m, y t • fun u ↦ (M t u : ℚ) := by
    refine hy.symm.trans (Finset.sum_congr rfl fun t _ ↦ congrArg (y t • ·) ?_)
    ext u; exact congrFun (hpick_eq t).symm u
  have hm_ge1 : 1 ≤ m := by
    by_contra hm0
    have hm_zero : IsEmpty (Fin m) := ⟨fun t ↦ by have := t.isLt; omega⟩
    have hv_zero : ∀ u, v q₀ u = 0 := fun u ↦ by
      have hu := congrFun hy' u
      simp only [Fintype.sum_empty, Pi.zero_apply] at hu
      exact Int.cast_eq_zero.mp hu
    exact hq₀ (Finset.sum_eq_zero fun u _ ↦ by simp [hv_zero u])
  have hp_le : Nat.minFac (Fintype.card G) ≤ A.det.natAbs :=
    minFac_le_natAbs_det_of_rat_span z M col (v q₀) y
      (fun t ↦ hrel (pick t) (hpick_rel t)) hq₀ hA_det_ne hy'
  exact ⟨m, pick, col, hm_ge1, hcol_inj, hpick_rel, hA_det_ne, hAQ_det_ne, hp_le⟩

private def uVec {k : ℕ} (q : Fin k × Fin k × Fin k × Fin k) : Fin k → ℤ :=
  (Pi.single q.1 (1 : ℤ) + Pi.single q.2.1 1) - (Pi.single q.2.2.1 1 + Pi.single q.2.2.2 1)

private lemma sum_pi_single_smul {G α : Type*} [AddCommGroup G] [Fintype α] [DecidableEq α]
    (f : α → G) (p : α) : ∑ u : α, ((Pi.single p (1 : ℤ) : α → ℤ) u) • f u = f p := by
  rw [Finset.sum_eq_single p] <;> simp +contextual

private lemma sum_pi_single_rat {α : Type*} [Fintype α] [DecidableEq α] (p : α) :
    ∑ u : α, ((Pi.single p (1 : ℤ) : α → ℤ) u : ℚ) = 1 := by
  rw [Finset.sum_eq_single p] <;> simp +contextual

private lemma sum_smul_uVec {G : Type*} [AddCommGroup G] {k : ℕ} (z : Fin k → G)
    (q : Fin k × Fin k × Fin k × Fin k) :
    ∑ u : Fin k, uVec q u • z u = (z q.1 + z q.2.1) - (z q.2.2.1 + z q.2.2.2) := by
  simp only [uVec, Pi.sub_apply, Pi.add_apply, sub_smul, add_smul, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, sum_pi_single_smul]

private lemma sum_uVec_rat {k : ℕ} (q : Fin k × Fin k × Fin k × Fin k) :
    ∑ u : Fin k, (uVec q u : ℚ) = 0 := by
  simp only [uVec, Pi.sub_apply, Pi.add_apply, Int.cast_sub, Int.cast_add, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, sum_pi_single_rat]; ring

private lemma exists_isAddFreimanIso_int_of_two_pow_pred_lt_ge_two
    {G : Type*} [AddCommGroup G] [Fintype G] (Z : Finset G)
    (hk : 2 ≤ #Z) (hZ : 2 ^ (#Z - 1) < Nat.minFac (Fintype.card G)) :
    ∃ (Z' : Finset ℤ) (φ : G → ℤ), IsAddFreimanIso 2 (Z : Set G) (Z' : Set ℤ) φ := by
  classical
  set k : ℕ := #Z
  have hp2 : 2 < Nat.minFac (Fintype.card G) := by
    have h2 : 2 ≤ 2 ^ (k - 1) :=
      (by norm_num : 2 = 2 ^ 1).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
    omega
  let e : Z ≃ Fin k := Z.equivFin
  let z : Fin k → G := fun i ↦ (e.symm i : G)
  have hz_mem : ∀ i, z i ∈ Z := fun i ↦ (e.symm i).property
  have hz_inj : Function.Injective z := fun _ _ h ↦ e.symm.injective (Subtype.ext h)
  let isRel : Fin k × Fin k × Fin k × Fin k → Prop :=
    fun q ↦ z q.1 + z q.2.1 = z q.2.2.1 + z q.2.2.2
  let R : Finset (Fin k → ℚ) := (Finset.univ.filter isRel).image fun q u ↦ (uVec q u : ℚ)
  let nonR : Finset (Fin k → ℚ) := (Finset.univ.filter (fun q ↦ ¬ isRel q)).image
    fun q u ↦ (uVec q u : ℚ)
  let W : Submodule ℚ (Fin k → ℚ) := Submodule.span ℚ (R : Set (Fin k → ℚ))
  by_cases hcase : ∀ v ∈ nonR, v ∉ W
  · obtain ⟨w, hw_q⟩ := exists_weights_iff_of_disjoint_span uVec isRel hcase
    have hw_iff : ∀ a b c' d : Fin k, w a + w b = w c' + w d ↔ z a + z b = z c' + z d :=
      fun a b c' d ↦ by
        have h := hw_q (a, b, c', d); rw [sum_smul_uVec, sub_eq_zero] at h; exact h
    have hw_inj : Function.Injective w := fun a c' hweq ↦ by
      have hz2 : z a + z a = z c' + z c' := (hw_iff a a c' c').mp (by rw [hweq])
      have hdiff0 : (2 : ℤ) • (z a - z c') = 0 := by
        rw [two_zsmul, sub_add_sub_comm]; simpa [add_comm] using sub_eq_zero.mpr hz2
      refine hz_inj (by_contra fun hne ↦ ?_)
      have hdvd2 : addOrderOf (z a - z c') ∣ 2 :=
        Int.ofNat_dvd.mp (addOrderOf_dvd_iff_zsmul_eq_zero.mpr hdiff0)
      have hle2 : addOrderOf (z a - z c') ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd2
      have hp_le := addOrderOf_ge_minFac (sub_ne_zero.mpr hne)
      omega
    let φ : G → ℤ := fun g ↦ if hg : g ∈ Z then w (e ⟨g, hg⟩) else 0
    have hφ_z : ∀ i : Fin k, φ (z i) = w i := fun i ↦ by
      simp only [φ, hz_mem i, ↓reduceDIte]; exact congrArg w (e.apply_symm_apply i)
    let Z' : Finset ℤ := Finset.univ.image w
    refine ⟨Z', φ, (isAddFreimanIso_two).mpr ⟨⟨?_, ?_, ?_⟩, ?_⟩⟩
    · intro x hx
      simp only [Finset.mem_coe] at hx ⊢
      simp only [φ, hx, ↓reduceDIte, Z', Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨e ⟨x, hx⟩, rfl⟩
    · intro x₁ hx₁ x₂ hx₂ hxeq
      simp only [Finset.mem_coe] at hx₁ hx₂
      simp only [φ, hx₁, hx₂, ↓reduceDIte] at hxeq
      exact congrArg Subtype.val (e.injective (hw_inj hxeq))
    · intro y hy
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
      exact ⟨z i, hz_mem i, hφ_z i⟩
    · intro x₁ hx₁ x₂ hx₂ x₃ hx₃ x₄ hx₄
      simp only [Finset.mem_coe] at hx₁ hx₂ hx₃ hx₄
      obtain ⟨i₁, rfl⟩ : ∃ i₁, z i₁ = x₁ := ⟨e ⟨x₁, hx₁⟩, by simp [z]⟩
      obtain ⟨i₂, rfl⟩ : ∃ i₂, z i₂ = x₂ := ⟨e ⟨x₂, hx₂⟩, by simp [z]⟩
      obtain ⟨i₃, rfl⟩ : ∃ i₃, z i₃ = x₃ := ⟨e ⟨x₃, hx₃⟩, by simp [z]⟩
      obtain ⟨i₄, rfl⟩ : ∃ i₄, z i₄ = x₄ := ⟨e ⟨x₄, hx₄⟩, by simp [z]⟩
      rw [hφ_z i₁, hφ_z i₂, hφ_z i₃, hφ_z i₄]
      exact hw_iff i₁ i₂ i₃ i₄
  · exfalso
    push Not at hcase
    obtain ⟨v₀, hv₀_nonR, hv₀_W⟩ := hcase
    obtain ⟨q₀, hq₀_mem, rfl⟩ := Finset.mem_image.mp hv₀_nonR
    have hq₀_ne : z q₀.1 + z q₀.2.1 ≠ z q₀.2.2.1 + z q₀.2.2.2 :=
      (Finset.mem_filter.mp hq₀_mem).2
    have hrel_zero : ∀ q, isRel q → ∑ u, uVec q u • z u = 0 := fun q hq ↦ by
      rw [sum_smul_uVec, sub_eq_zero]; exact hq
    have hq₀_sum : ∑ u, uVec q₀ u • z u ≠ 0 := by
      rw [sum_smul_uVec, sub_ne_zero]; exact hq₀_ne
    obtain ⟨m, pick, col, hm1, hcol_inj, _, _, hAQ_ne, hp_le⟩ :=
      exists_fullRank_submatrix_and_minFac_le z uVec isRel hrel_zero q₀ hq₀_sum hv₀_W
    let A : Matrix (Fin m) (Fin m) ℤ := Matrix.of fun t j ↦ uVec (pick t) (col j)
    have hm_le_k : m ≤ k := by
      simpa [Fintype.card_fin] using Fintype.card_le_of_injective col hcol_inj
    have hm_ne_k : m ≠ k := fun hm_eq ↦ by
      have hcol_bij : Function.Bijective col := (Fintype.bijective_iff_injective_and_card col).mpr
        ⟨hcol_inj, by simp [Fintype.card_fin, hm_eq]⟩
      let AQ : Matrix (Fin m) (Fin m) ℚ := A.map (Int.cast : ℤ → ℚ)
      have hmul : Matrix.mulVec AQ (fun _ ↦ (1 : ℚ)) = 0 := by
        ext t
        simp only [Matrix.mulVec, dotProduct, mul_one, Pi.zero_apply, AQ, A, Matrix.map_apply,
          Matrix.of_apply]
        exact (Fintype.sum_bijective col hcol_bij _ (fun u ↦ (uVec (pick t) u : ℚ))
          (fun _ ↦ rfl)).trans (sum_uVec_rat (pick t))
      have h1_ne : (fun _ : Fin m ↦ (1 : ℚ)) ≠ 0 := fun h0 ↦ by
        have h00 := congrFun h0 ⟨0, by omega⟩; norm_num at h00
      exact hAQ_ne (Matrix.exists_mulVec_eq_zero_iff.mp ⟨_, h1_ne, hmul⟩)
    have hm_le : m ≤ k - 1 := by omega
    have hdet_le_pow : |A.det| ≤ 2 ^ m := by
      let uRow : Fin m → Fin m → ℤ :=
        fun t ↦ (Pi.single (pick t).1 (1 : ℤ) - Pi.single (pick t).2.2.1 1) ∘ col
      let vRow : Fin m → Fin m → ℤ :=
        fun t ↦ (Pi.single (pick t).2.1 (1 : ℤ) - Pi.single (pick t).2.2.2 1) ∘ col
      refine Matrix.abs_det_le_two_pow_of_add_isSignedEdgeVec A uRow vRow ?_
        (fun _ ↦ (Matrix.isSignedEdgeVec_single_sub_single _ _).comp_injective hcol_inj)
        (fun _ ↦ (Matrix.isSignedEdgeVec_single_sub_single _ _).comp_injective hcol_inj)
      intro t; ext j
      simp only [A, Matrix.of_apply, uRow, vRow, Pi.add_apply, Function.comp_apply, uVec,
        Pi.sub_apply]
      ring
    have hdet_nat : A.det.natAbs ≤ 2 ^ m :=
      Int.ofNat_le.mp (by simpa [Int.natCast_natAbs] using hdet_le_pow)
    have hpow_le : 2 ^ m ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by norm_num) hm_le
    exact absurd ((hp_le.trans hdet_nat).trans hpow_le) (not_le_of_gt hZ)

private def bvec {k₁ k₂ : ℕ} (q : (Fin k₁ × Fin k₂) × (Fin k₁ × Fin k₂)) :
    Fin k₁ ⊕ Fin k₂ → ℤ
  | Sum.inl i => (Pi.single q.1.1 (1 : ℤ) : Fin k₁ → ℤ) i -
      (Pi.single q.2.1 (1 : ℤ) : Fin k₁ → ℤ) i
  | Sum.inr j => (Pi.single q.1.2 (1 : ℤ) : Fin k₂ → ℤ) j -
      (Pi.single q.2.2 (1 : ℤ) : Fin k₂ → ℤ) j

private lemma sum_smul_bvec {G : Type*} [AddCommGroup G] {k₁ k₂ : ℕ}
    (z : Fin k₁ ⊕ Fin k₂ → G) (q : (Fin k₁ × Fin k₂) × (Fin k₁ × Fin k₂)) :
    ∑ u : Fin k₁ ⊕ Fin k₂, bvec q u • z u =
      (z (Sum.inl q.1.1) + z (Sum.inr q.1.2)) - (z (Sum.inl q.2.1) + z (Sum.inr q.2.2)) := by
  rw [Fintype.sum_sum_type]
  simp only [bvec, sub_smul, Finset.sum_sub_distrib, sum_pi_single_smul (fun i ↦ z (Sum.inl i)),
    sum_pi_single_smul (fun j ↦ z (Sum.inr j))]
  abel

private lemma sum_bvec_left_rat {k₁ k₂ : ℕ} (q : (Fin k₁ × Fin k₂) × (Fin k₁ × Fin k₂)) :
    ∑ i : Fin k₁, (bvec q (Sum.inl i) : ℚ) = 0 := by
  simp only [bvec, Int.cast_sub, Finset.sum_sub_distrib, sum_pi_single_rat, sub_self]

private lemma sum_bvec_right_rat {k₁ k₂ : ℕ} (q : (Fin k₁ × Fin k₂) × (Fin k₁ × Fin k₂)) :
    ∑ j : Fin k₂, (bvec q (Sum.inr j) : ℚ) = 0 := by
  simp only [bvec, Int.cast_sub, Finset.sum_sub_distrib, sum_pi_single_rat, sub_self]

private lemma choose_le_two_pow_pred {m t : ℕ} (ht : 1 ≤ t) (htm : t < m) :
    m.choose t ≤ 2 ^ (m - 1) := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0) with ⟨m', rfl⟩
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0) with ⟨t', rfl⟩
  rw [Nat.choose_succ_succ]
  have hsub : ({t', t' + 1} : Finset ℕ) ⊆ Finset.range (m' + 1) := fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact Finset.mem_range.mpr (by omega)
    · rw [Finset.mem_singleton.mp hx']; exact Finset.mem_range.mpr (by omega)
  calc m'.choose t' + m'.choose (t' + 1)
      = ∑ j ∈ ({t', t' + 1} : Finset ℕ), m'.choose j := (Finset.sum_pair (by omega)).symm
    _ ≤ ∑ j ∈ Finset.range (m' + 1), m'.choose j := Finset.sum_le_sum_of_subset hsub
    _ = 2 ^ m' := Nat.sum_range_choose m'
    _ = 2 ^ (m' + 1 - 1) := by simp

private lemma choose_add_le_pow : ∀ t l : ℕ, (t + l).choose t ≤ (l + 1) ^ t
  | 0, _ => by simp
  | _ + 1, 0 => by simp
  | t + 1, l + 1 => by
    have hrec : (t + 1 + (l + 1)).choose (t + 1) =
        (t + (l + 1)).choose t + (t + 1 + l).choose (t + 1) := by
      simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
        Nat.choose_succ_succ (t + l + 1) t
    have h1 : (t + (l + 1)).choose t ≤ (l + 2) ^ t := choose_add_le_pow t (l + 1)
    have h2 : (t + 1 + l).choose (t + 1) ≤ (l + 1) * (l + 2) ^ t :=
      calc (t + 1 + l).choose (t + 1) ≤ (l + 1) ^ (t + 1) := choose_add_le_pow (t + 1) l
        _ = (l + 1) * (l + 1) ^ t := pow_succ' (l + 1) t
        _ ≤ (l + 1) * (l + 2) ^ t :=
          Nat.mul_le_mul_left (l + 1) (Nat.pow_le_pow_left (Nat.le_succ (l + 1)) t)
    rw [hrec]
    calc (t + (l + 1)).choose t + (t + 1 + l).choose (t + 1)
        ≤ (l + 2) ^ t + (l + 1) * (l + 2) ^ t := Nat.add_le_add h1 h2
      _ = (l + 2) * (l + 2) ^ t := by ring
      _ = (l + 2) ^ (t + 1) := (pow_succ' (l + 2) t).symm

private lemma bipartite_not_mem_span_of_choose_lt_minFac
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {k₁ k₂ : ℕ}
    (hk1 : 2 ≤ k₁) (hk2 : 2 ≤ k₂) (aFun : Fin k₁ → G) (bFun : Fin k₂ → G)
    (hchoose : ∀ t l : ℕ, 1 ≤ t → t < k₁ → 1 ≤ l → l < k₂ →
      (t + l).choose t < Nat.minFac (Fintype.card G)) :
    let isRel : (Fin k₁ × Fin k₂) × (Fin k₁ × Fin k₂) → Prop :=
      fun q ↦ aFun q.1.1 + bFun q.1.2 = aFun q.2.1 + bFun q.2.2
    ∀ v₀ ∈ (Finset.univ.filter (fun q ↦ ¬ isRel q)).image (fun q u ↦ (bvec q u : ℚ)),
      v₀ ∉ Submodule.span ℚ
        (((Finset.univ.filter isRel).image (fun q u ↦ (bvec q u : ℚ))) :
          Set (Fin k₁ ⊕ Fin k₂ → ℚ)) := by
  classical
  intro isRel v₀ hv₀_nonR hv₀_W
  let z : Fin k₁ ⊕ Fin k₂ → G := Sum.elim aFun bFun
  obtain ⟨q₀, hq₀_mem, rfl⟩ := Finset.mem_image.mp hv₀_nonR
  have hq₀_ne : aFun q₀.1.1 + bFun q₀.1.2 ≠ aFun q₀.2.1 + bFun q₀.2.2 :=
    (Finset.mem_filter.mp hq₀_mem).2
  have hrel_zero : ∀ q, isRel q → ∑ u, bvec q u • z u = 0 := fun q hq ↦ by
    rw [sum_smul_bvec, sub_eq_zero]; exact hq
  have hq₀_sum : ∑ u, bvec q₀ u • z u ≠ 0 := by
    rw [sum_smul_bvec, sub_ne_zero]; exact hq₀_ne
  obtain ⟨m, pick, col, hm1, hcol_inj, _, _, hAQ_ne, hp_le⟩ :=
    exists_fullRank_submatrix_and_minFac_le z bvec isRel hrel_zero q₀ hq₀_sum hv₀_W
  let A : Matrix (Fin m) (Fin m) ℤ := Matrix.of fun t j ↦ bvec (pick t) (col j)
  let AQ : Matrix (Fin m) (Fin m) ℚ := A.map (Int.cast : ℤ → ℚ)
  let T : Finset (Fin m) := Finset.univ.filter fun p ↦ (col p).isLeft
  have hp2_ge : 2 ≤ Nat.minFac (Fintype.card G) := by
    have hgn : Nontrivial G := ⟨⟨∑ u, bvec q₀ u • z u, 0, hq₀_sum⟩⟩
    exact (Nat.minFac_prime Fintype.one_lt_card.ne').two_le
  have hcol_part : ∀ (S : Finset (Fin m)) (k : ℕ) (_ : 1 ≤ k) (emb : Fin k → Fin k₁ ⊕ Fin k₂),
      Function.Injective emb → S.image col ⊆ Finset.univ.image emb →
      (∀ t, ∑ i : Fin k, (bvec (pick t) (emb i) : ℚ) = 0) → #S < k := by
    intro S k hk_pos emb hemb hsub hzero
    have hce : #(Finset.univ.image emb) = k := by
      rw [Finset.card_image_of_injective _ hemb, Finset.card_univ, Fintype.card_fin]
    have hcS : #(S.image col) = #S := Finset.card_image_of_injective S hcol_inj
    refine lt_of_le_of_ne (hcS ▸ hce ▸ Finset.card_le_card hsub) fun heq ↦ ?_
    have himg_eq : S.image col = Finset.univ.image emb :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hcS, hce, heq])
    let vS : Fin m → ℚ := fun p ↦ if p ∈ S then 1 else 0
    have hvS_ne : vS ≠ 0 := by
      obtain ⟨p₀, hp₀⟩ := Finset.card_pos.mp (by omega : 0 < #S)
      intro h0; have h00 := congrFun h0 p₀; simp [vS, hp₀] at h00
    have hmul : Matrix.mulVec AQ vS = 0 := by
      ext t
      simp only [Matrix.mulVec, dotProduct, vS, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_mem, Finset.univ_inter, Pi.zero_apply, AQ, A, Matrix.map_apply,
        Matrix.of_apply]
      rw [← Finset.sum_image (f := fun u ↦ (bvec (pick t) u : ℚ))
        (fun _ _ _ _ h ↦ hcol_inj h), himg_eq,
        Finset.sum_image (fun _ _ _ _ h ↦ hemb h)]
      exact hzero t
    exact hAQ_ne (Matrix.exists_mulVec_eq_zero_iff.mp ⟨vS, hvS_ne, hmul⟩)
  have hT_lt : #T < k₁ := hcol_part T k₁ (by omega) Sum.inl Sum.inl_injective
    (fun u hu ↦ by
      obtain ⟨p, hpT, rfl⟩ := Finset.mem_image.mp hu
      have hpL := (Finset.mem_filter.mp hpT).2
      cases hc : col p with
      | inr _ => simp [hc] at hpL
      | inl i => exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
    (fun t ↦ sum_bvec_left_rat (pick t))
  have hTc_lt : m - #T < k₂ := by
    have hTc_card : #Tᶜ = m - #T := by simp [Finset.card_compl, Fintype.card_fin]
    rw [← hTc_card]
    exact hcol_part Tᶜ k₂ (by omega) Sum.inr Sum.inr_injective
      (fun u hu ↦ by
        obtain ⟨p, hpTc, rfl⟩ := Finset.mem_image.mp hu
        have hpL : ¬ (col p).isLeft = true := by
          simpa [T, Finset.mem_compl, Finset.mem_filter] using hpTc
        cases hc : col p with
        | inl _ => simp [hc] at hpL
        | inr j => exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)
      (fun t ↦ sum_bvec_right_rat (pick t))
  let uRow : Fin m → Fin m → ℤ := fun t j ↦
    ((Pi.single (Sum.inl (pick t).1.1 : Fin k₁ ⊕ Fin k₂) (1 : ℤ) -
      Pi.single (Sum.inl (pick t).2.1 : Fin k₁ ⊕ Fin k₂) (1 : ℤ)) ∘ col) j
  let vRow : Fin m → Fin m → ℤ := fun t j ↦
    ((Pi.single (Sum.inr (pick t).1.2 : Fin k₁ ⊕ Fin k₂) (1 : ℤ) -
      Pi.single (Sum.inr (pick t).2.2 : Fin k₁ ⊕ Fin k₂) (1 : ℤ)) ∘ col) j
  have hA_split : ∀ t, A t = uRow t + vRow t := fun t ↦ by
    ext j
    simp only [A, Matrix.of_apply, Pi.add_apply, uRow, vRow, Function.comp_apply, Pi.sub_apply]
    cases hcj : col j with
    | inl i => simp [bvec, Pi.single_apply, Sum.inl.injEq]
    | inr l => simp [bvec, Pi.single_apply, Sum.inr.injEq]
  have hu_supp : ∀ t j, j ∉ T → uRow t j = 0 := fun t j hj ↦ by
    have hjL : ¬ (col j).isLeft = true := by simpa [T, Finset.mem_filter] using hj
    simp only [uRow, Function.comp_apply, Pi.sub_apply]
    cases hc : col j with | inl _ => simp [hc] at hjL | inr _ => simp
  have hv_supp : ∀ t j, j ∈ T → vRow t j = 0 := fun t j hj ↦ by
    have hjL := (Finset.mem_filter.mp hj).2
    simp only [vRow, Function.comp_apply, Pi.sub_apply]
    cases hc : col j with | inr _ => simp [hc] at hjL | inl _ => simp
  have h_edge (p q : Fin k₁ ⊕ Fin k₂) :
      Matrix.IsSignedEdgeVec
        ((Pi.single p (1 : ℤ) - Pi.single q (1 : ℤ)) ∘ col) := by
    let f : Fin m → Fin (k₁ + k₂) := (finSumFinEquiv : Fin k₁ ⊕ Fin k₂ ≃ Fin (k₁ + k₂)) ∘ col
    have hvec : ((Pi.single p (1 : ℤ) - Pi.single q (1 : ℤ)) ∘ col) =
        ((Pi.single (finSumFinEquiv p) (1 : ℤ) : Fin (k₁ + k₂) → ℤ) -
          Pi.single (finSumFinEquiv q) 1) ∘ f := by
      ext j; simp [f, Function.comp_apply, Pi.sub_apply, Pi.single_apply,
        finSumFinEquiv.apply_eq_iff_eq]
    rw [hvec]
    exact (Matrix.isSignedEdgeVec_single_sub_single _ _).comp_injective
      (finSumFinEquiv.injective.comp hcol_inj)
  have hdet_choose : |A.det| ≤ (m.choose #T : ℤ) :=
    Matrix.abs_det_le_choose_of_bipartite_isSignedEdgeVec A uRow vRow T hA_split
      (fun t ↦ h_edge (Sum.inl (pick t).1.1) (Sum.inl (pick t).2.1))
      (fun t ↦ h_edge (Sum.inr (pick t).1.2) (Sum.inr (pick t).2.2)) hu_supp hv_supp
  have hp_choose : Nat.minFac (Fintype.card G) ≤ m.choose #T :=
    hp_le.trans (Int.ofNat_le.mp (by simpa [Int.natCast_natAbs] using hdet_choose))
  have hT_le_m : #T ≤ m := by simpa [Fintype.card_fin] using Finset.card_le_univ T
  by_cases hT0 : #T = 0
  · rw [hT0, Nat.choose_zero_right] at hp_choose; omega
  · by_cases hTm : #T = m
    · rw [hTm, Nat.choose_self] at hp_choose; omega
    · have hbound := hchoose #T (m - #T) (by omega) hT_lt (by omega) hTc_lt
      rw [Nat.add_sub_cancel' hT_le_m] at hbound; omega

end BipartiteRectHelpers

public section

namespace Finset

/-- **Sharp unary rectification** over `ℤ`: any finite subset `Z` of a finite abelian group `G`
satisfying `2 ^ (#Z - 1) < Nat.minFac (Fintype.card G)` is Freiman `2`-isomorphic to a finite
subset of `ℤ`. -/
theorem exists_isAddFreimanIso_int_of_two_pow_pred_lt_minFac
    {G : Type*} [AddCommGroup G] [Fintype G] (Z : Finset G)
    (hZ : 2 ^ (#Z - 1) < Nat.minFac (Fintype.card G)) :
    ∃ (Z' : Finset ℤ) (φ : G → ℤ), IsAddFreimanIso 2 (Z : Set G) (Z' : Set ℤ) φ := by
  by_cases hk : 2 ≤ #Z
  · exact exists_isAddFreimanIso_int_of_two_pow_pred_lt_ge_two Z hk hZ
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : #Z ≤ 1) with h0 | h1
    · rw [Finset.card_eq_zero.mp h0]; exact ⟨∅, fun _ ↦ 0, by simp⟩
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
      refine ⟨{0}, fun _ ↦ 0, (isAddFreimanIso_two).mpr ⟨⟨?_, ?_, ?_⟩, ?_⟩⟩
      · intro x hx; simp_all
      · intro x₁ hx₁ x₂ hx₂ _; simp_all
      · intro y hy; exact ⟨a, by simp, by simp_all⟩
      · intro x₁ hx₁ x₂ hx₂ x₃ hx₃ x₄ hx₄; simp_all

/-- **Sharp unary rectification** over `ℕ`: any finite subset `Z` of a finite abelian group `G`
satisfying `2 ^ (#Z - 1) < Nat.minFac (Fintype.card G)` is Freiman `2`-isomorphic to a finite
subset of `ℕ`. -/
theorem exists_isAddFreimanIso_nat_of_two_pow_pred_lt_minFac
    {G : Type*} [AddCommGroup G] [Fintype G] (Z : Finset G)
    (hZ : 2 ^ (#Z - 1) < Nat.minFac (Fintype.card G)) :
    ∃ (Z' : Finset ℕ) (φ : G → ℕ), IsAddFreimanIso 2 (Z : Set G) (Z' : Set ℕ) φ := by
  obtain ⟨_, _, hφ⟩ := exists_isAddFreimanIso_int_of_two_pow_pred_lt_minFac Z hZ
  exact isAddFreimanIso_nat_of_int hφ

/-- Any nonempty finite subset `Z` of a finite abelian group `G` satisfying
`2 ^ (#Z - 1) < Nat.minFac (Fintype.card G)` admits both an ordered unique difference (non-zero
whenever `2 ≤ #Z`) and an ordered unique sum in `Z × Z`. -/
theorem exists_unique_diff_and_sum_of_two_pow_pred_lt_minFac
    {G : Type*} [AddCommGroup G] [Fintype G] {Z : Finset G}
    (hZne : Z.Nonempty) (hZ : 2 ^ (#Z - 1) < Nat.minFac (Fintype.card G)) :
    (∃ a₁ ∈ Z, ∃ a₂ ∈ Z, ∀ x ∈ Z, ∀ y ∈ Z, x - y = a₁ - a₂ → x = a₁ ∧ y = a₂) ∧
      (∃ b₁ ∈ Z, ∃ b₂ ∈ Z, ∀ x ∈ Z, ∀ y ∈ Z, x + y = b₁ + b₂ → x = b₁ ∧ y = b₂) := by
  obtain ⟨Z', φ, hφ⟩ := exists_isAddFreimanIso_int_of_two_pow_pred_lt_minFac Z hZ
  obtain ⟨z₀, hz₀⟩ := hZne
  have hZ'ne : Z'.Nonempty := ⟨φ z₀, hφ.bijOn.mapsTo hz₀⟩
  obtain ⟨a₁, ha₁Z, hφa₁⟩ := hφ.bijOn.surjOn (Finset.max'_mem Z' hZ'ne)
  obtain ⟨a₂, ha₂Z, hφa₂⟩ := hφ.bijOn.surjOn (Finset.min'_mem Z' hZ'ne)
  have hle_max : ∀ x ∈ Z, φ x ≤ φ a₁ := fun x hx ↦
    hφa₁ ▸ Finset.le_max' Z' (φ x) (hφ.bijOn.mapsTo hx)
  have hmin_le : ∀ x ∈ Z, φ a₂ ≤ φ x := fun x hx ↦
    hφa₂ ▸ Finset.min'_le Z' (φ x) (hφ.bijOn.mapsTo hx)
  refine ⟨⟨a₁, ha₁Z, a₂, ha₂Z, fun x hx y hy hdiff ↦ ?_⟩,
      ⟨a₁, ha₁Z, a₁, ha₁Z, fun x hx y hy hsum ↦ ?_⟩⟩
  · have haddG : x + a₂ = a₁ + y := sub_eq_sub_iff_add_eq_add.mp hdiff
    have haddZ : φ x + φ a₂ = φ a₁ + φ y := (hφ.add_eq_add hx ha₂Z ha₁Z hy).mpr haddG
    have hxM : φ x ≤ φ a₁ := hle_max x hx
    have hmy : φ a₂ ≤ φ y := hmin_le y hy
    exact ⟨hφ.bijOn.injOn hx ha₁Z (by omega), hφ.bijOn.injOn hy ha₂Z (by omega)⟩
  · have haddZ : φ x + φ y = φ a₁ + φ a₁ := (hφ.add_eq_add hx hy ha₁Z ha₁Z).mpr hsum
    have hxM : φ x ≤ φ a₁ := hle_max x hx
    have hyM : φ y ≤ φ a₁ := hle_max y hy
    exact ⟨hφ.bijOn.injOn hx ha₁Z (by omega), hφ.bijOn.injOn hy ha₁Z (by omega)⟩

/-- **Bipartite rectification (binomial form)**: if `A, B : Finset G` are nonempty and every pair
`(t, l)` with `1 ≤ t < #A` and `1 ≤ l < #B` satisfies `(t + l).choose t < Nat.minFac |G|`, then
`A + B` contains a unique ordered sum `(a, b) ∈ A × B`. -/
theorem exists_unique_add_of_bipartite_choose_lt_minFac
    {G : Type*} [AddCommGroup G] [Fintype G] {A B : Finset G}
    (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hchoose : ∀ t l : ℕ, 1 ≤ t → t < #A → 1 ≤ l → l < #B →
      (t + l).choose t < Nat.minFac (Fintype.card G)) :
    ∃ a ∈ A, ∃ b ∈ B, ∀ x ∈ A, ∀ y ∈ B, x + y = a + b → x = a ∧ y = b := by
  classical
  by_cases h1 : #A = 1 ∨ #B = 1
  · rcases h1 with hA1 | hB1
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hA1; obtain ⟨b, hb⟩ := hBne
      refine ⟨a, Finset.mem_singleton_self a, b, hb, fun x hx _ _ hxy ↦ ?_⟩
      obtain rfl := Finset.mem_singleton.mp hx; exact ⟨rfl, add_left_cancel hxy⟩
    · obtain ⟨a, ha⟩ := hAne; obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp hB1
      refine ⟨a, ha, b, Finset.mem_singleton_self b, fun _ _ y hy hxy ↦ ?_⟩
      obtain rfl := Finset.mem_singleton.mp hy; exact ⟨add_right_cancel hxy, rfl⟩
  · push Not at h1
    have hk1 : 2 ≤ #A := by have := hAne.card_pos; omega
    have hk2 : 2 ≤ #B := by have := hBne.card_pos; omega
    set k₁ : ℕ := #A; set k₂ : ℕ := #B
    let eA : A ≃ Fin k₁ := A.equivFin; let eB : B ≃ Fin k₂ := B.equivFin
    let aFun : Fin k₁ → G := fun i ↦ (eA.symm i : G)
    let bFun : Fin k₂ → G := fun j ↦ (eB.symm j : G)
    let isRel : (Fin k₁ × Fin k₂) × (Fin k₁ × Fin k₂) → Prop :=
      fun q ↦ aFun q.1.1 + bFun q.1.2 = aFun q.2.1 + bFun q.2.2
    have hcase := bipartite_not_mem_span_of_choose_lt_minFac hk1 hk2 aFun bFun hchoose
    obtain ⟨w, hw_q⟩ := exists_weights_iff_of_disjoint_span bvec isRel hcase
    have hw_iff : ∀ i₁ i₂ j₁ j₂,
        w (Sum.inl i₁) + w (Sum.inr j₁) = w (Sum.inl i₂) + w (Sum.inr j₂) ↔
          aFun i₁ + bFun j₁ = aFun i₂ + bFun j₂ := fun i₁ i₂ j₁ j₂ ↦ by
      have h := hw_q ((i₁, j₁), (i₂, j₂))
      rw [sum_smul_bvec, sub_eq_zero] at h
      exact h
    have hFin1 : (Finset.univ : Finset (Fin k₁)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    have hFin2 : (Finset.univ : Finset (Fin k₂)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    obtain ⟨iStar, _, hiStar⟩ :=
      Finset.exists_max_image (Finset.univ : Finset (Fin k₁)) (fun i ↦ w (Sum.inl i)) hFin1
    obtain ⟨jStar, _, hjStar⟩ :=
      Finset.exists_max_image (Finset.univ : Finset (Fin k₂)) (fun j ↦ w (Sum.inr j)) hFin2
    refine ⟨aFun iStar, (eA.symm iStar).2, bFun jStar, (eB.symm jStar).2, fun x hx y hy hsum ↦ ?_⟩
    let ix : Fin k₁ := eA ⟨x, hx⟩; let jy : Fin k₂ := eB ⟨y, hy⟩
    have hix : aFun ix = x := by simp [aFun, ix]
    have hjy : bFun jy = y := by simp [bFun, jy]
    have hw_sum := (hw_iff ix iStar jy jStar).mpr (by rw [hix, hjy, hsum])
    have hi_le : w (Sum.inl ix) ≤ w (Sum.inl iStar) := hiStar ix (Finset.mem_univ ix)
    have hj_le : w (Sum.inr jy) ≤ w (Sum.inr jStar) := hjStar jy (Finset.mem_univ jy)
    have hax : aFun ix + bFun jStar = aFun iStar + bFun jStar :=
      (hw_iff ix iStar jStar jStar).mp (by omega)
    have hby : aFun iStar + bFun jy = aFun iStar + bFun jStar :=
      (hw_iff iStar iStar jy jStar).mp (by omega)
    exact ⟨hix ▸ add_right_cancel hax, hjy ▸ add_left_cancel hby⟩

/-- **Bipartite rectification (combined `min` form)**: if `A, B : Finset G` are nonempty and
`min (2 ^ (#A + #B - 3)) (min (#A ^ (#B - 1)) (#B ^ (#A - 1))) < Nat.minFac (Fintype.card G)`,
then `A + B` contains a unique ordered sum `(a, b) ∈ A × B`. -/
theorem exists_unique_add_of_bipartite_min_lt_minFac
    {G : Type*} [AddCommGroup G] [Fintype G] {A B : Finset G}
    (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hmin : min (2 ^ (#A + #B - 3)) (min (#A ^ (#B - 1)) (#B ^ (#A - 1))) <
      Nat.minFac (Fintype.card G)) :
    ∃ a ∈ A, ∃ b ∈ B, ∀ x ∈ A, ∀ y ∈ B, x + y = a + b → x = a ∧ y = b := by
  refine exists_unique_add_of_bipartite_choose_lt_minFac hAne hBne fun t l ht1 htA hl1 hlB ↦ ?_
  rcases min_lt_iff.mp hmin with hpow | hbd
  · calc (t + l).choose t ≤ 2 ^ (t + l - 1) := choose_le_two_pow_pred ht1 (by omega)
      _ ≤ 2 ^ (#A + #B - 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ < Nat.minFac (Fintype.card G) := hpow
  · rcases min_lt_iff.mp hbd with hAB | hBA
    · calc
        (t + l).choose t = (l + t).choose l := by
          rw [add_comm t l, ← Nat.choose_symm (Nat.le_add_right l t), Nat.add_sub_cancel_left]
        _ ≤ (t + 1) ^ l := choose_add_le_pow l t
        _ ≤ #A ^ l := Nat.pow_le_pow_left (by omega) l
        _ ≤ #A ^ (#B - 1) := Nat.pow_le_pow_right hAne.card_pos (by omega)
        _ < Nat.minFac (Fintype.card G) := hAB
    · calc (t + l).choose t ≤ (l + 1) ^ t := choose_add_le_pow t l
        _ ≤ #B ^ t := Nat.pow_le_pow_left (by omega) t
        _ ≤ #B ^ (#A - 1) := Nat.pow_le_pow_right hBne.card_pos (by omega)
        _ < Nat.minFac (Fintype.card G) := hBA

/-- **Lev's bipartite rectification corollary**: if `A, B : Finset G` are nonempty and
`2 ^ (#A + #B - 3) < Nat.minFac (Fintype.card G)`, then `A + B` contains a unique ordered sum
`(a, b) ∈ A × B`. -/
theorem exists_unique_add_of_bipartite_two_pow_lt_minFac
    {G : Type*} [AddCommGroup G] [Fintype G] {A B : Finset G}
    (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hpow : 2 ^ (#A + #B - 3) < Nat.minFac (Fintype.card G)) :
    ∃ a ∈ A, ∃ b ∈ B, ∀ x ∈ A, ∀ y ∈ B, x + y = a + b → x = a ∧ y = b :=
  exists_unique_add_of_bipartite_min_lt_minFac hAne hBne
    (lt_of_le_of_lt (min_le_left _ _) hpow)

end Finset

namespace ZMod

/-- **Sharp prime rectification**: any finite subset `Z ⊆ ZMod p` (`p` prime) satisfying
`2 ^ (#Z - 1) < p` is Freiman `2`-isomorphic to a finite subset of `ℤ`. -/
theorem exists_isAddFreimanIso_int_of_two_pow_pred_lt
    {p : ℕ} [Fact p.Prime] (Z : Finset (ZMod p)) (hZ : 2 ^ (#Z - 1) < p) :
    ∃ (Z' : Finset ℤ) (φ : ZMod p → ℤ), IsAddFreimanIso 2 (Z : Set (ZMod p)) (Z' : Set ℤ) φ := by
  have hp : p.Prime := Fact.out
  have hminFac : Nat.minFac (Fintype.card (ZMod p)) = p := by rw [ZMod.card p]; exact hp.minFac_eq
  exact Finset.exists_isAddFreimanIso_int_of_two_pow_pred_lt_minFac Z (hZ.trans_eq hminFac.symm)

/-- **Browkin–Diviš–Schinzel bipartite rectification** in `ZMod p` (`p` prime): if `A, B` are
nonempty and `min (2 ^ (#A + #B - 3)) (min (#A ^ (#B - 1)) (#B ^ (#A - 1))) < p`, then
`A + B` contains a unique ordered sum `(a, b) ∈ A × B`. -/
theorem exists_unique_add_of_bipartite_min_lt
    {p : ℕ} [Fact p.Prime] {A B : Finset (ZMod p)}
    (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hmin : min (2 ^ (#A + #B - 3)) (min (#A ^ (#B - 1)) (#B ^ (#A - 1))) < p) :
    ∃ a ∈ A, ∃ b ∈ B, ∀ x ∈ A, ∀ y ∈ B, x + y = a + b → x = a ∧ y = b := by
  have hp : p.Prime := Fact.out
  have hminFac : Nat.minFac (Fintype.card (ZMod p)) = p := by rw [ZMod.card p]; exact hp.minFac_eq
  exact Finset.exists_unique_add_of_bipartite_min_lt_minFac hAne hBne (hmin.trans_eq hminFac.symm)

/-- **Nontrivial base witness**: in `ZMod 5`, `Z = {0, 1, 3}` has cardinality `3`
(`2 ^ (3 - 1) = 4 < 5 < 2 ^ 3`) and rectifies Freiman `2`-isomorphically onto `{0, 1, 2} ⊆ ℤ`. -/
theorem isAddFreimanIso_int_triple_zmod_five :
    ∃ (Z' : Finset ℤ) (φ : ZMod 5 → ℤ),
      IsAddFreimanIso 2 (({0, 1, 3} : Finset (ZMod 5)) : Set (ZMod 5)) (Z' : Set ℤ) φ := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact exists_isAddFreimanIso_int_of_two_pow_pred_lt ({0, 1, 3} : Finset (ZMod 5)) (by decide)

/-- **Sharpness counterexample**: `{0, 1} ⊆ ZMod 2` fails `2 ^ (#Z - 1) < 2`, has no unique
difference, and is not Freiman `2`-isomorphic to any subset of `ℤ`. -/
theorem not_unique_diff_pair_zmod_two :
    let Z : Finset (ZMod 2) := {0, 1}
    (¬ ∃ a₁ ∈ Z, ∃ a₂ ∈ Z, ∀ x ∈ Z, ∀ y ∈ Z, x - y = a₁ - a₂ → x = a₁ ∧ y = a₂) ∧
      ¬ ∃ (Z' : Finset ℤ) (φ : ZMod 2 → ℤ),
        IsAddFreimanIso 2 (Z : Set (ZMod 2)) (Z' : Set ℤ) φ := by
  intro Z
  refine ⟨?_, ?_⟩
  · rintro ⟨a₁, _, a₂, _, h⟩
    have hcheck : ∀ a₁ a₂ : ZMod 2, ∃ x y : ZMod 2,
        x - y = a₁ - a₂ ∧ ¬ (x = a₁ ∧ y = a₂) := by decide
    obtain ⟨x, y, hdiff, hne⟩ := hcheck a₁ a₂
    have hmem : ∀ u : ZMod 2, u ∈ Z := by decide
    exact hne (h x (hmem x) y (hmem y) hdiff)
  · rintro ⟨Z', φ, hφ⟩
    have h0 : (0 : ZMod 2) ∈ Z := by decide
    have h1 : (1 : ZMod 2) ∈ Z := by decide
    have heq : φ 0 + φ 0 = φ 1 + φ 1 := (hφ.add_eq_add h0 h0 h1 h1).mpr (by decide)
    exact absurd (hφ.bijOn.injOn h0 h1 (by omega)) (by decide)

end ZMod

end
