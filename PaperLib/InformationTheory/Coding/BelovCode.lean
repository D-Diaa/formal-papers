module

public import PaperLib.Data.Nat.Popcount
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.FieldTheory.Finite.GaloisField
public import TauCeti.InformationTheory.Coding.Reindex

import PaperLib.InformationTheory.Coding.ProjectiveMultiset
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import TauCeti.InformationTheory.Coding.InformationSet

/-!
# Hyperoval Triple-Free Subspace Packings, Belov Codes, and Systematic Presentations

Develops the hyperoval subspace-packing construction over characteristic-2 finite fields,
Belov-type binary linear codes attaining the Griesmer bound in the two-copy regime, and
systematic generator presentations extracted via coordinate permutation:

1. **Dual hyperoval hyperplanes**: over any field `K`, `hyperovalSubspace K` defines `2^s + 2`
   hyperplanes in `Fin 3 → K` indexed by `Fin 3 ⊕ Kˣ` (`v 0 = 0`, `v 1 = 0`, `v 2 = 0`, and
   `a * v 0 + a^2 * v 1 + v 2 = 0`). When `CharP K 2`, every triple intersection vanishes
   (`triple_inf_hyperovalSubspace_eq_bot`), and for `K = GaloisField 2 s` (`s ≠ 0`) each subspace
   has `ZMod 2`-dimension `2 * s`.
2. **Belov triple-free subspace packing**: given `2 ≤ m`, `1 ≤ p`, and strictly decreasing
   dimensions `u : Fin p → ℕ` in `{1, ..., m - 1}` satisfying
   `∑ i, 2 ^ (u i - 1) ≤ 2 ^ ((2 / 3) * m)`, `exists_triple_disjoint_subspaces_of_rpow_le`
   constructs subspaces `B i ≤ Fin m → ZMod 2` of dimension `u i` with every nonzero vector lying
   in at most two of them.
3. **Belov binary linear codes**: applying the Solomon–Stiffler multiset construction to the
   triple-free packing yields `[2 * d - 2 + p, m, ≥ d]_2` codes
   (`exists_binary_linearCode_of_rpow_le`) and, for `t ≥ 1` with `m = Nat.clog 2 (2 * t + 1)` and
   `2 ^ m - (2 * t + 1) ≤ 2 ^ ((2 / 3) * m)`, `[4 * t + p, m, ≥ 2 * t + 1]_2` codes
   (`exists_belov_binary_linearCode`).
4. **Systematic encoding extraction**: any `[n, k, d]` linear code over a field admits a
   coordinate permutation and linear parity map `parity : (Fin k → F) →ₗ[F] (Fin (n - k) → F)`
   whose systematic encoding satisfies
   `d ≤ hammingDist (Sum.elim a (parity a)) (Sum.elim b (parity b))` for `a ≠ b`
   (`exists_systematic_perm_of_linearCode`, `exists_systematic_encoder_of_linearCode`).
5. **Non-vacuity and sharpness witnesses**: concrete `[10, 3, ≥ 5]_2` (`t = 2`) and
   `[51, 5, ≥ 25]_2` (`t = 12`, exercising `p = 3`) Belov codes, a non-existence witness for three
   `3`-dimensional triple-free subspaces in `Fin 4 → ZMod 2`, and a `ZMod 3` witness showing
   `CharP K 2` is essential for the hyperoval triple-intersection property.

## Main declarations

* `Coding.hyperovalNormal`, `Coding.hyperovalSubspace`,
  `Coding.finrank_hyperovalSubspace`, `Coding.finrank_restrictScalars_hyperovalSubspace`,
  `Coding.finrank_restrictScalars_hyperovalSubspace_galoisField`,
  `Coding.triple_inf_hyperovalSubspace_eq_bot`,
  `Coding.card_filter_mem_hyperovalSubspace_le_two`.
* `Coding.exists_triple_disjoint_subspaces_of_rpow_le`,
  `Coding.exists_binary_linearCode_of_rpow_le`,
  `Coding.exists_belov_binary_linearCode`.
* `Coding.exists_systematic_perm_of_linearCode`,
  `Coding.exists_systematic_encoder_of_linearCode`.
* `Coding.exists_belov_binary_linearCode_two`,
  `Coding.exists_belov_binary_linearCode_twelve`,
  `Coding.exists_systematic_encoder_belov_two`,
  `Coding.not_exists_triple_disjoint_fin_four_finrank_three`,
  `Coding.not_triple_inf_hyperovalSubspace_eq_bot_zmod_three`.
-/

public section

namespace Coding

open Finset Function TauCeti

/-! ### Dual hyperoval hyperplanes in `K³` -/

section Hyperoval

/-- Normal vector in `Fin 3 → K` defining the `i`-th hyperplane of the dual hyperoval in
`PG(2, K)`. -/
def hyperovalNormal (K : Type*) [Field K] : Fin 3 ⊕ Kˣ → (Fin 3 → K)
  | .inl 0 => ![1, 0, 0]
  | .inl 1 => ![0, 1, 0]
  | .inl 2 => ![0, 0, 1]
  | .inr a => ![(a : K), (a : K) ^ 2, 1]

/-- Definitional expansion of `hyperovalNormal`. -/
theorem hyperovalNormal_def (K : Type*) [Field K] (i : Fin 3 ⊕ Kˣ) :
    hyperovalNormal K i = match i with
      | .inl 0 => ![1, 0, 0]
      | .inl 1 => ![0, 1, 0]
      | .inl 2 => ![0, 0, 1]
      | .inr a => ![(a : K), (a : K) ^ 2, 1] := by rfl

@[simp, grind =]
theorem hyperovalNormal_inl_zero (K : Type*) [Field K] :
    hyperovalNormal K (.inl 0) = ![1, 0, 0] := by rfl

@[simp, grind =]
theorem hyperovalNormal_inl_one (K : Type*) [Field K] :
    hyperovalNormal K (.inl 1) = ![0, 1, 0] := by rfl

@[simp, grind =]
theorem hyperovalNormal_inl_two (K : Type*) [Field K] :
    hyperovalNormal K (.inl 2) = ![0, 0, 1] := by rfl

@[simp, grind =]
theorem hyperovalNormal_inr (K : Type*) [Field K] (a : Kˣ) :
    hyperovalNormal K (.inr a) = ![(a : K), (a : K) ^ 2, 1] := by rfl

/-- Every normal vector of the dual hyperoval family is nonzero. -/
theorem hyperovalNormal_ne_zero (K : Type*) [Field K] (i : Fin 3 ⊕ Kˣ) :
    hyperovalNormal K i ≠ 0 := by
  rcases i with k | a
  · have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
    rcases hk with rfl | rfl | rfl
    · intro h; exact (one_ne_zero : (1 : K) ≠ 0) (by simpa using congrFun h (0 : Fin 3))
    · intro h; exact (one_ne_zero : (1 : K) ≠ 0) (by simpa using congrFun h (1 : Fin 3))
    · intro h; exact (one_ne_zero : (1 : K) ≠ 0) (by simpa using congrFun h (2 : Fin 3))
  · intro h; exact (one_ne_zero : (1 : K) ≠ 0) (by simpa using congrFun h (2 : Fin 3))

/-- The `i`-th hyperplane of the dual hyperoval family in `Fin 3 → K`, indexed by
`Fin 3 ⊕ Kˣ`. -/
def hyperovalSubspace (K : Type*) [Field K] (i : Fin 3 ⊕ Kˣ) : Submodule K (Fin 3 → K) where
  carrier := {v | hyperovalNormal K i ⬝ᵥ v = 0}
  add_mem' {x y} hx hy := by
    change hyperovalNormal K i ⬝ᵥ (x + y) = 0
    rw [dotProduct_add, show hyperovalNormal K i ⬝ᵥ x = 0 from hx,
      show hyperovalNormal K i ⬝ᵥ y = 0 from hy, add_zero]
  zero_mem' := by change hyperovalNormal K i ⬝ᵥ 0 = 0; simp
  smul_mem' c {x} hx := by
    change hyperovalNormal K i ⬝ᵥ (c • x) = 0
    rw [dotProduct_smul, show hyperovalNormal K i ⬝ᵥ x = 0 from hx, smul_zero]

/-- Definitional expansion of `hyperovalSubspace` via `hyperovalNormal`. -/
theorem hyperovalSubspace_def (K : Type*) [Field K] (i : Fin 3 ⊕ Kˣ) :
    (hyperovalSubspace K i : Set (Fin 3 → K)) = {v | hyperovalNormal K i ⬝ᵥ v = 0} := by rfl

@[simp, grind =]
theorem mem_hyperovalSubspace_inl_zero {K : Type*} [Field K] {v : Fin 3 → K} :
    v ∈ hyperovalSubspace K (.inl 0) ↔ v 0 = 0 := by
  change hyperovalNormal K (.inl 0) ⬝ᵥ v = 0 ↔ v 0 = 0
  rw [hyperovalNormal_inl_zero]
  simp [dotProduct, Fin.sum_univ_three]

@[simp, grind =]
theorem mem_hyperovalSubspace_inl_one {K : Type*} [Field K] {v : Fin 3 → K} :
    v ∈ hyperovalSubspace K (.inl 1) ↔ v 1 = 0 := by
  change hyperovalNormal K (.inl 1) ⬝ᵥ v = 0 ↔ v 1 = 0
  rw [hyperovalNormal_inl_one]
  simp [dotProduct, Fin.sum_univ_three]

@[simp, grind =]
theorem mem_hyperovalSubspace_inl_two {K : Type*} [Field K] {v : Fin 3 → K} :
    v ∈ hyperovalSubspace K (.inl 2) ↔ v 2 = 0 := by
  change hyperovalNormal K (.inl 2) ⬝ᵥ v = 0 ↔ v 2 = 0
  rw [hyperovalNormal_inl_two]
  simp [dotProduct, Fin.sum_univ_three]

@[simp, grind =]
theorem mem_hyperovalSubspace_inr {K : Type*} [Field K] {a : Kˣ} {v : Fin 3 → K} :
    v ∈ hyperovalSubspace K (.inr a) ↔ (a : K) * v 0 + (a : K) ^ 2 * v 1 + v 2 = 0 := by
  change hyperovalNormal K (.inr a) ⬝ᵥ v = 0 ↔ _
  rw [hyperovalNormal_inr]
  simp [dotProduct, Fin.sum_univ_three, add_assoc]

/-- Each dual hyperoval hyperplane in `Fin 3 → K` has `K`-dimension `2`. -/
theorem finrank_hyperovalSubspace (K : Type*) [Field K] (i : Fin 3 ⊕ Kˣ) :
    Module.finrank K (hyperovalSubspace K i) = 2 := by
  have heq : hyperovalSubspace K i = orthHyperplane (hyperovalNormal K i) := by
    ext v; rw [mem_orthHyperplane]; rfl
  rw [heq]
  have h := finrank_orthHyperplane_add_one (hyperovalNormal_ne_zero K i)
  omega

private def restrictScalarsLinearEquiv (F : Type*) {K V : Type*} [Field F] [Field K]
    [Algebra F K] [AddCommGroup V] [Module K V] [Module F V] [IsScalarTower F K V]
    (S : Submodule K V) : S.restrictScalars F ≃ₗ[F] S where
  toFun x := ⟨x.1, x.2⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Over any subfield `F` with `[Algebra F K]`, each dual hyperoval hyperplane has `F`-dimension
`2 * Module.finrank F K`. -/
theorem finrank_restrictScalars_hyperovalSubspace (F K : Type*) [Field F] [Field K]
    [Algebra F K] (i : Fin 3 ⊕ Kˣ) :
    Module.finrank F ((hyperovalSubspace K i).restrictScalars F) = 2 * Module.finrank F K := by
  rw [(restrictScalarsLinearEquiv F (hyperovalSubspace K i)).finrank_eq,
    ← Module.finrank_mul_finrank F K (hyperovalSubspace K i),
    finrank_hyperovalSubspace K i, mul_comm]

/-- Over `GaloisField 2 s` (`s ≠ 0`), each dual hyperoval hyperplane has `ZMod 2`-dimension
`2 * s`. -/
theorem finrank_restrictScalars_hyperovalSubspace_galoisField {s : ℕ} (hs : s ≠ 0)
    (i : Fin 3 ⊕ (GaloisField 2 s)ˣ) :
    Module.finrank (ZMod 2)
      ((hyperovalSubspace (GaloisField 2 s) i).restrictScalars (ZMod 2)) = 2 * s := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [finrank_restrictScalars_hyperovalSubspace (ZMod 2) (GaloisField 2 s) i,
    GaloisField.finrank 2 hs]

private lemma not_mem_hyperovalSubspace_inl_of_ne {K : Type*} [Field K] {v : Fin 3 → K}
    {k : Fin 3} (hk : v k ≠ 0) : v ∉ hyperovalSubspace K (.inl k) := by
  have hcases : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
  rcases hcases with rfl | rfl | rfl
  · rw [mem_hyperovalSubspace_inl_zero]; exact hk
  · rw [mem_hyperovalSubspace_inl_one]; exact hk
  · rw [mem_hyperovalSubspace_inl_two]; exact hk

private lemma exists_two_covering_of_x_zero {K : Type*} [Field K] [CharP K 2]
    {v : Fin 3 → K} (hx : v 0 = 0) (hy : v 1 ≠ 0) :
    ∃ i₁ i₂ : Fin 3 ⊕ Kˣ, ∀ i : Fin 3 ⊕ Kˣ, v ∈ hyperovalSubspace K i → i = i₁ ∨ i = i₂ := by
  have htwo : (2 : K) = 0 := CharTwo.two_eq_zero
  by_cases hz : v 2 = 0
  · refine ⟨.inl 0, .inl 2, fun i hi ↦ ?_⟩
    rcases i with k | a
    · have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
      rcases hk with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact absurd hi (not_mem_hyperovalSubspace_inl_of_ne hy)
      · exact Or.inr rfl
    · rw [mem_hyperovalSubspace_inr, hx, hz] at hi
      simp only [mul_zero, zero_add, add_zero, mul_eq_zero, pow_eq_zero_iff,
        OfNat.ofNat_ne_zero, ne_eq, not_false_eq_true, Units.ne_zero, false_or] at hi
      exact absurd hi hy
  · by_cases hex : ∃ a : Kˣ, v ∈ hyperovalSubspace K (.inr a)
    · obtain ⟨a, ha⟩ := hex
      refine ⟨.inl 0, .inr a, fun i hi ↦ ?_⟩
      rcases i with k | b
      · exact (by fin_cases k <;> [exact Or.inl rfl;
          exact absurd hi (not_mem_hyperovalSubspace_inl_of_ne hy);
          exact absurd hi (not_mem_hyperovalSubspace_inl_of_ne hz)])
      · rw [mem_hyperovalSubspace_inr, hx, mul_zero, zero_add] at ha hi
        have hsq0 : ((b : K) - (a : K)) ^ 2 = 0 := by
          have hmul : ((b : K) - (a : K)) ^ 2 * v 1 = 0 := by
            calc
              ((b : K) - (a : K)) ^ 2 * v 1
                = ((b : K) ^ 2 * v 1 + v 2) - ((a : K) ^ 2 * v 1 + v 2) +
                    (2 : K) * ((a : K) ^ 2 * v 1 - (b : K) * (a : K) * v 1) := by ring
              _ = 0 := by rw [hi, ha, htwo]; ring
          exact (mul_eq_zero.mp hmul).resolve_right hy
        rw [sq, mul_eq_zero, or_self] at hsq0
        exact Or.inr (congrArg _ (Units.ext (sub_eq_zero.mp hsq0)))
    · refine ⟨.inl 0, .inl 0, fun i hi ↦ ?_⟩
      rcases i with k | b
      · exact (by fin_cases k <;> [exact Or.inl rfl;
          exact absurd hi (not_mem_hyperovalSubspace_inl_of_ne hy);
          exact absurd hi (not_mem_hyperovalSubspace_inl_of_ne hz)])
      · exact absurd ⟨b, hi⟩ hex

private lemma exists_two_covering_of_y_zero {K : Type*} [Field K]
    {v : Fin 3 → K} (hx : v 0 ≠ 0) (hy : v 1 = 0) :
    ∃ i₁ i₂ : Fin 3 ⊕ Kˣ, ∀ i : Fin 3 ⊕ Kˣ, v ∈ hyperovalSubspace K i → i = i₁ ∨ i = i₂ := by
  by_cases hz : v 2 = 0
  · refine ⟨.inl 1, .inl 2, fun i hi ↦ ?_⟩
    rcases i with k | a
    · exact (by fin_cases k <;> [exact absurd hi (not_mem_hyperovalSubspace_inl_of_ne hx);
        exact Or.inl rfl; exact Or.inr rfl])
    · rw [mem_hyperovalSubspace_inr, hy, hz] at hi
      simp only [sq, mul_zero, add_zero, mul_eq_zero, Units.ne_zero, false_or] at hi
      exact absurd hi hx
  · by_cases hex : ∃ a : Kˣ, v ∈ hyperovalSubspace K (.inr a)
    · obtain ⟨a, ha⟩ := hex
      refine ⟨.inl 1, .inr a, fun i hi ↦ ?_⟩
      rcases i with k | b
      · exact (by fin_cases k <;> [exact absurd hi (not_mem_hyperovalSubspace_inl_of_ne hx);
          exact Or.inl rfl; exact absurd hi (not_mem_hyperovalSubspace_inl_of_ne hz)])
      · rw [mem_hyperovalSubspace_inr, hy] at ha hi
        have hmul : ((b : K) - (a : K)) * v 0 = 0 := by
          calc
            ((b : K) - (a : K)) * v 0
              = ((b : K) * v 0 + (b : K) ^ 2 * 0 + v 2) -
                  ((a : K) * v 0 + (a : K) ^ 2 * 0 + v 2) := by ring
            _ = 0 := by rw [hi, ha, sub_self]
        exact Or.inr (congrArg _ (Units.ext (sub_eq_zero.mp
          ((mul_eq_zero.mp hmul).resolve_right hx))))
    · refine ⟨.inl 1, .inl 1, fun i hi ↦ ?_⟩
      rcases i with k | b
      · exact (by fin_cases k <;> [exact absurd hi (not_mem_hyperovalSubspace_inl_of_ne hx);
          exact Or.inl rfl; exact absurd hi (not_mem_hyperovalSubspace_inl_of_ne hz)])
      · exact absurd ⟨b, hi⟩ hex

private lemma exists_two_covering_of_xy_ne_zero {K : Type*} [Field K]
    {v : Fin 3 → K} (hx : v 0 ≠ 0) (hy : v 1 ≠ 0) :
    ∃ i₁ i₂ : Fin 3 ⊕ Kˣ, ∀ i : Fin 3 ⊕ Kˣ, v ∈ hyperovalSubspace K i → i = i₁ ∨ i = i₂ := by
  by_cases hz : v 2 = 0
  · by_cases hex : ∃ a : Kˣ, v ∈ hyperovalSubspace K (.inr a)
    · obtain ⟨a, ha⟩ := hex
      refine ⟨.inl 2, .inr a, fun i hi ↦ ?_⟩
      rcases i with k | b
      · exact (by fin_cases k <;> [exact absurd hi (not_mem_hyperovalSubspace_inl_of_ne hx);
          exact absurd hi (not_mem_hyperovalSubspace_inl_of_ne hy); exact Or.inl rfl])
      · rw [mem_hyperovalSubspace_inr, hz, add_zero] at ha hi
        have ha' : v 0 + (a : K) * v 1 = 0 :=
          (mul_eq_zero.mp (by linear_combination ha)).resolve_left a.ne_zero
        have hb' : v 0 + (b : K) * v 1 = 0 :=
          (mul_eq_zero.mp (by linear_combination hi)).resolve_left b.ne_zero
        have hmul : ((b : K) - (a : K)) * v 1 = 0 := by linear_combination hb' - ha'
        exact Or.inr (congrArg _ (Units.ext (sub_eq_zero.mp
          ((mul_eq_zero.mp hmul).resolve_right hy))))
    · refine ⟨.inl 2, .inl 2, fun i hi ↦ ?_⟩
      rcases i with k | b
      · exact (by fin_cases k <;> [exact absurd hi (not_mem_hyperovalSubspace_inl_of_ne hx);
          exact absurd hi (not_mem_hyperovalSubspace_inl_of_ne hy); exact Or.inl rfl])
      · exact absurd ⟨b, hi⟩ hex
  · by_cases hex₁ : ∃ a : Kˣ, v ∈ hyperovalSubspace K (.inr a)
    · obtain ⟨a, ha⟩ := hex₁
      by_cases hex₂ : ∃ b : Kˣ, b ≠ a ∧ v ∈ hyperovalSubspace K (.inr b)
      · obtain ⟨b, hba, hb⟩ := hex₂
        refine ⟨.inr a, .inr b, fun i hi ↦ ?_⟩
        rcases i with k | c
        · exact absurd hi (not_mem_hyperovalSubspace_inl_of_ne (by fin_cases k <;> assumption))
        · by_cases hca : c = a
          · exact Or.inl (congrArg _ hca)
          · rw [mem_hyperovalSubspace_inr] at ha hb hi
            have hab_lin : v 0 + ((a : K) + (b : K)) * v 1 = 0 :=
              (mul_eq_zero.mp (by linear_combination hb - ha :
                ((b : K) - (a : K)) * (v 0 + ((a : K) + (b : K)) * v 1) = 0)).resolve_left
                (sub_ne_zero.mpr fun h ↦ hba (Units.ext h))
            have hac_lin : v 0 + ((a : K) + (c : K)) * v 1 = 0 :=
              (mul_eq_zero.mp (by linear_combination hi - ha :
                ((c : K) - (a : K)) * (v 0 + ((a : K) + (c : K)) * v 1) = 0)).resolve_left
                (sub_ne_zero.mpr fun h ↦ hca (Units.ext h))
            have hbc_mul : ((c : K) - (b : K)) * v 1 = 0 := by
              linear_combination hac_lin - hab_lin
            exact Or.inr (congrArg _ (Units.ext (sub_eq_zero.mp
              ((mul_eq_zero.mp hbc_mul).resolve_right hy))))
      · refine ⟨.inr a, .inr a, fun i hi ↦ ?_⟩
        rcases i with k | c
        · exact absurd hi (not_mem_hyperovalSubspace_inl_of_ne (by fin_cases k <;> assumption))
        · by_contra hne
          push Not at hne
          exact hex₂ ⟨c, fun h ↦ hne.1 (congrArg Sum.inr h), hi⟩
    · refine ⟨.inl 0, .inl 0, fun i hi ↦ ?_⟩
      rcases i with k | b
      · exact absurd hi (not_mem_hyperovalSubspace_inl_of_ne (by fin_cases k <;> assumption))
      · exact absurd ⟨b, hi⟩ hex₁

private lemma exists_two_covering_hyperovalSubspace {K : Type*} [Field K] [CharP K 2]
    {v : Fin 3 → K} (hv : v ≠ 0) :
    ∃ i₁ i₂ : Fin 3 ⊕ Kˣ, ∀ i : Fin 3 ⊕ Kˣ, v ∈ hyperovalSubspace K i → i = i₁ ∨ i = i₂ := by
  by_cases hx : v 0 = 0 <;> by_cases hy : v 1 = 0
  · have hz : v 2 ≠ 0 := fun hz0 ↦ hv (funext fun k ↦ by fin_cases k <;> simp [hx, hy, hz0])
    refine ⟨.inl 0, .inl 1, fun i hi ↦ ?_⟩
    rcases i with k | a
    · exact (by fin_cases k <;> [exact Or.inl rfl; exact Or.inr rfl;
        exact absurd hi (not_mem_hyperovalSubspace_inl_of_ne hz)])
    · rw [mem_hyperovalSubspace_inr, hx, hy] at hi
      simp only [mul_zero, add_zero, zero_add] at hi
      exact absurd hi hz
  · exact exists_two_covering_of_x_zero hx hy
  · exact exists_two_covering_of_y_zero hx hy
  · exact exists_two_covering_of_xy_ne_zero hx hy

/-- In characteristic `2`, any three distinct hyperplanes in the dual hyperoval family intersect
trivially: `hyperovalSubspace K i₁ ⊓ hyperovalSubspace K i₂ ⊓ hyperovalSubspace K i₃ = ⊥`. -/
theorem triple_inf_hyperovalSubspace_eq_bot {K : Type*} [Field K] [CharP K 2]
    {i₁ i₂ i₃ : Fin 3 ⊕ Kˣ} (h₁₂ : i₁ ≠ i₂) (h₁₃ : i₁ ≠ i₃) (h₂₃ : i₂ ≠ i₃) :
    hyperovalSubspace K i₁ ⊓ hyperovalSubspace K i₂ ⊓ hyperovalSubspace K i₃ = ⊥ := by
  rw [eq_bot_iff]
  intro v hv
  rw [Submodule.mem_bot]
  by_contra hv0
  obtain ⟨a, b, hab⟩ := exists_two_covering_hyperovalSubspace hv0
  rcases hab i₁ hv.1.1 with rfl | rfl <;>
    rcases hab i₂ hv.1.2 with h2 | h2 <;>
    rcases hab i₃ hv.2 with h3 | h3
  · exact h₁₂ h2.symm
  · exact h₁₂ h2.symm
  · exact h₁₃ h3.symm
  · exact h₂₃ (h2.trans h3.symm)
  · exact h₂₃ (h2.trans h3.symm)
  · exact h₁₃ h3.symm
  · exact h₁₂ h2.symm
  · exact h₁₂ h2.symm

/-- For any injective indexing `idx : Fin p → Fin 3 ⊕ Kˣ` in characteristic `2`, every nonzero
vector lies in at most two subspaces of `hyperovalSubspace K ∘ idx`. -/
theorem card_filter_mem_hyperovalSubspace_le_two {K : Type*} [Field K] [CharP K 2]
    {p : ℕ} {idx : Fin p → Fin 3 ⊕ Kˣ} (hidx : Function.Injective idx)
    {v : Fin 3 → K} (hv : v ≠ 0) :
    (by classical exact (Finset.univ.filter fun j : Fin p ↦ v ∈ hyperovalSubspace K (idx j)).card) ≤
      2 := by
  classical
  by_contra hlt
  push Not at hlt
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := Finset.two_lt_card_iff.mp hlt
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb hc
  have hbot := triple_inf_hyperovalSubspace_eq_bot
    (hidx.ne hab) (hidx.ne hac) (hidx.ne hbc)
  have hvmem : v ∈ hyperovalSubspace K (idx a) ⊓ hyperovalSubspace K (idx b) ⊓
      hyperovalSubspace K (idx c) := ⟨⟨ha, hb⟩, hc⟩
  rw [hbot, Submodule.mem_bot] at hvmem
  exact hv hvmem

end Hyperoval

/-! ### Belov triple-free subspace packing and Belov binary linear codes -/

section SubspacePacking

private lemma strictAnti_add_le_zero {p : ℕ} {u : Fin p → ℕ} (hu : StrictAnti u)
    (hp : 1 ≤ p) (i : Fin p) : u i + i.1 ≤ u ⟨0, hp⟩ := by
  obtain ⟨k, hk⟩ := i
  induction k with
  | zero => simp
  | succ k ih =>
    have hk_lt : k < p := Nat.lt_of_succ_lt hk
    have hstep : u ⟨k + 1, hk⟩ < u ⟨k, hk_lt⟩ := hu (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
    have hih := ih hk_lt
    dsimp at hih hstep ⊢
    omega

private lemma exists_le_submodule_finrank_eq {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] (S : Submodule F V) {k : ℕ}
    (hk : k ≤ Module.finrank F S) :
    ∃ W : Submodule F V, W ≤ S ∧ Module.finrank F W = k := by
  let b := Module.finBasis F S
  let W₀ : Submodule F S :=
    Submodule.span F (Set.range fun j : Fin k ↦ b ⟨j.1, lt_of_lt_of_le j.2 hk⟩)
  have hli : LinearIndependent F (fun j : Fin k ↦ b ⟨j.1, lt_of_lt_of_le j.2 hk⟩) :=
    b.linearIndependent.comp _ (fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
  have hW₀ : Module.finrank F W₀ = k := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  refine ⟨W₀.map S.subtype, ?_, ?_⟩
  · rintro x ⟨y, _, rfl⟩; exact y.2
  · rw [← (Submodule.equivMapOfInjective S.subtype S.subtype_injective W₀).finrank_eq, hW₀]

private lemma card_filter_mem_le_two_of_le_hyperoval {F K : Type*} [Field F] [Field K]
    [CharP K 2] [Algebra F K] {m p : ℕ} {H : Submodule F (Fin 3 → K)}
    (eH : H ≃ₗ[F] (Fin m → F))
    {idx : Fin p → Fin 3 ⊕ Kˣ} (hidx : Function.Injective idx)
    {B₀ : Fin p → Submodule F (Fin 3 → K)}
    (hB₀_le : ∀ i, B₀ i ≤ (hyperovalSubspace K (idx i)).restrictScalars F ⊓ H)
    {B : Fin p → Submodule F (Fin m → F)}
    (hB_def : ∀ i, B i = (B₀ i |>.comap H.subtype).map eH.toLinearMap) :
    ∀ v : Fin m → F, v ≠ 0 →
      (by classical exact (Finset.univ.filter fun i : Fin p ↦ v ∈ B i).card) ≤ 2 := by
  intro v hv
  classical
  let w : Fin 3 → K := (eH.symm v).1
  have hw0 : w ≠ 0 := fun h ↦ hv (by
    have hsym : eH.symm v = 0 := Subtype.ext h
    exact (eH.symm.injective (hsym.trans (map_zero eH.symm).symm)))
  have hsub : (Finset.univ.filter fun i : Fin p ↦ v ∈ B i) ⊆
      Finset.univ.filter fun i : Fin p ↦ w ∈ hyperovalSubspace K (idx i) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rw [hB_def i, Submodule.mem_map] at hi
    obtain ⟨y, hy, hyv⟩ := hi
    have hy_eq : y = eH.symm v := by
      rw [← hyv]
      exact (eH.symm_apply_apply y).symm
    rw [hy_eq] at hy
    exact (hB₀_le i hy).1
  exact (Finset.card_le_card hsub).trans (card_filter_mem_hyperovalSubspace_le_two hidx hw0)

private lemma exists_subspaces_of_hyperoval_subspace {K : Type*} [Field K] [CharP K 2]
    [Algebra (ZMod 2) K] [FiniteDimensional (ZMod 2) K] {m p : ℕ} {u : Fin p → ℕ}
    {idx : Fin p → Fin 3 ⊕ Kˣ} (hidx : Function.Injective idx)
    (H : Submodule (ZMod 2) (Fin 3 → K)) (hH_dim : Module.finrank (ZMod 2) H = m)
    (hdim_le : ∀ i : Fin p,
      u i ≤ Module.finrank (ZMod 2)
        ↥((hyperovalSubspace K (idx i)).restrictScalars (ZMod 2) ⊓ H)) :
    ∃ B : Fin p → Submodule (ZMod 2) (Fin m → ZMod 2),
      (∀ i, Module.finrank (ZMod 2) (B i) = u i) ∧
      ∀ v : Fin m → ZMod 2, v ≠ 0 →
        (by classical exact (Finset.univ.filter fun i : Fin p ↦ v ∈ B i).card) ≤ 2 := by
  have hB₀ : ∀ i : Fin p, ∃ W : Submodule (ZMod 2) (Fin 3 → K),
      W ≤ (hyperovalSubspace K (idx i)).restrictScalars (ZMod 2) ⊓ H ∧
        Module.finrank (ZMod 2) W = u i :=
    fun i ↦ exists_le_submodule_finrank_eq _ (hdim_le i)
  let B₀ := fun i ↦ (hB₀ i).choose
  let eH : H ≃ₗ[ZMod 2] (Fin m → ZMod 2) :=
    LinearEquiv.ofFinrankEq H (Fin m → ZMod 2) (by rw [hH_dim, Module.finrank_fin_fun])
  let B : Fin p → Submodule (ZMod 2) (Fin m → ZMod 2) :=
    fun i ↦ ((B₀ i).comap H.subtype).map eH.toLinearMap
  refine ⟨B, fun i ↦ ?_, card_filter_mem_le_two_of_le_hyperoval eH hidx
    (fun i ↦ (hB₀ i).choose_spec.1) (fun _ ↦ rfl)⟩
  have hmap : ((B₀ i).comap H.subtype).map H.subtype = B₀ i :=
    Submodule.map_comap_eq_self (by
      rw [Submodule.range_subtype]; exact ((hB₀ i).choose_spec.1).trans inf_le_right)
  dsimp only [B]
  rw [eH.finrank_map_eq,
    (Submodule.equivMapOfInjective H.subtype H.subtype_injective _).finrank_eq, hmap]
  exact (hB₀ i).choose_spec.2

private lemma three_mul_le_two_pow_add_two {s : ℕ} (hs : 2 ≤ s) : 3 * s ≤ 2 ^ s + 2 := by
  induction s with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le hs with h2 | hgt
    · have hk1 : k = 1 := by omega
      subst hk1; norm_num
    · have hk : 2 ≤ k := by omega
      have hih := ih hk
      have hpow : 4 ≤ 2 ^ k := by
        calc
          4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
      rw [pow_succ]; omega

private lemma exists_zmod_two_functional_surj {K : Type*} [AddCommGroup K] [Module (ZMod 2) K]
    [FiniteDimensional (ZMod 2) K] (hpos : 0 < Module.finrank (ZMod 2) K) :
    ∃ (π : K →ₗ[ZMod 2] ZMod 2) (b₀ : K), π b₀ = 1 := by
  let b := Module.finBasis (ZMod 2) K
  exact ⟨b.coord ⟨0, hpos⟩, b ⟨0, hpos⟩, by simp⟩

private lemma exists_packing_mod_three_zero {K : Type*} [Field K] [CharP K 2]
    [Algebra (ZMod 2) K] [FiniteDimensional (ZMod 2) K] {m p q : ℕ}
    (hp2 : 2 ≤ p) (hm_eq : m = 3 * q)
    {u : Fin p → ℕ} (hu_anti : StrictAnti u) (hu_pos : ∀ i, 1 ≤ u i)
    (hrpow : (∑ i : Fin p, (2 : ℝ) ^ (u i - 1)) ≤ (2 : ℝ) ^ (((2 : ℝ) / 3) * m))
    (hS_q : ∀ j : Fin 3 ⊕ Kˣ,
      Module.finrank (ZMod 2) ((hyperovalSubspace K j).restrictScalars (ZMod 2)) = 2 * q)
    (hV_q : Module.finrank (ZMod 2) (Fin 3 → K) = 3 * q)
    {idx : Fin p → Fin 3 ⊕ Kˣ} (hidx : Function.Injective idx) :
    ∃ B : Fin p → Submodule (ZMod 2) (Fin m → ZMod 2),
      (∀ i, Module.finrank (ZMod 2) (B i) = u i) ∧
      ∀ v : Fin m → ZMod 2, v ≠ 0 →
        (by classical exact (Finset.univ.filter fun i : Fin p ↦ v ∈ B i).card) ≤ 2 := by
  have : NeZero p := ⟨by omega⟩
  let i₀ : Fin p := ⟨0, by omega⟩
  let i₁ : Fin p := ⟨1, by omega⟩
  let H : Submodule (ZMod 2) (Fin 3 → K) := ⊤
  have hH_dim : Module.finrank (ZMod 2) H = m := by rw [finrank_top, hV_q, hm_eq]
  have hu0_lt : (2 : ℝ) ^ (u i₀ - 1) < ∑ i : Fin p, (2 : ℝ) ^ (u i - 1) := by
    have h01 : i₀ ≠ i₁ := by simp [i₀, i₁]
    have hpair : (2 : ℝ) ^ (u i₀ - 1) + (2 : ℝ) ^ (u i₁ - 1) ≤
        ∑ i : Fin p, (2 : ℝ) ^ (u i - 1) := by
      have hsum2 : (∑ i ∈ ({i₀, i₁} : Finset (Fin p)), (2 : ℝ) ^ (u i - 1)) =
          (2 : ℝ) ^ (u i₀ - 1) + (2 : ℝ) ^ (u i₁ - 1) := Finset.sum_pair h01
      rw [← hsum2]
      exact Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ by positivity)
    have hpos1 : (0 : ℝ) < (2 : ℝ) ^ (u i₁ - 1) := by positivity
    linarith
  have hrpow_m : (2 : ℝ) ^ (((2 : ℝ) / 3) * m) = ((2 ^ (2 * q) : ℕ) : ℝ) := by
    rw [show (m : ℝ) = 3 * (q : ℝ) by exact_mod_cast hm_eq,
      show ((2 : ℝ) / 3) * (3 * (q : ℝ)) = ((2 * q : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast]
    norm_cast
  have hpow_lt : ((2 ^ (u i₀ - 1) : ℕ) : ℝ) < ((2 ^ (2 * q) : ℕ) : ℝ) := by
    calc
      ((2 ^ (u i₀ - 1) : ℕ) : ℝ) = (2 : ℝ) ^ (u i₀ - 1) := by norm_cast
      _ < ∑ i : Fin p, (2 : ℝ) ^ (u i - 1) := hu0_lt
      _ ≤ (2 : ℝ) ^ (((2 : ℝ) / 3) * m) := hrpow
      _ = ((2 ^ (2 * q) : ℕ) : ℝ) := hrpow_m
  have hpow_nat : 2 ^ (u i₀ - 1) < 2 ^ (2 * q) := by exact_mod_cast hpow_lt
  have hu0_le : u i₀ ≤ 2 * q := by
    have h1 : u i₀ - 1 < 2 * q := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hpow_nat
    have hu0_pos := hu_pos i₀
    omega
  refine exists_subspaces_of_hyperoval_subspace hidx H hH_dim fun i ↦ ?_
  rw [inf_top_eq, hS_q]
  exact (hu_anti.antitone (Fin.zero_le i)).trans hu0_le

private lemma exists_packing_mod_three_one {K : Type*} [Field K] [CharP K 2]
    [Algebra (ZMod 2) K] [FiniteDimensional (ZMod 2) K] {m p q : ℕ}
    (hp : 1 ≤ p) (hm_eq : m = 3 * q + 1)
    {u : Fin p → ℕ} (hu_anti : StrictAnti u) (hu_pos : ∀ i, 1 ≤ u i)
    (hrpow : (∑ i : Fin p, (2 : ℝ) ^ (u i - 1)) ≤ (2 : ℝ) ^ (((2 : ℝ) / 3) * m))
    (hS_q : ∀ j : Fin 3 ⊕ Kˣ,
      Module.finrank (ZMod 2) ((hyperovalSubspace K j).restrictScalars (ZMod 2)) = 2 * (q + 1))
    (hV_q : Module.finrank (ZMod 2) (Fin 3 → K) = 3 * (q + 1))
    {idx : Fin p → Fin 3 ⊕ Kˣ} (hidx : Function.Injective idx)
    (hidx_zero : idx ⟨0, hp⟩ = .inl 0)
    (π : K →ₗ[ZMod 2] ZMod 2) (b₀ : K) (hb₀ : π b₀ = 1) :
    ∃ B : Fin p → Submodule (ZMod 2) (Fin m → ZMod 2),
      (∀ i, Module.finrank (ZMod 2) (B i) = u i) ∧
      ∀ v : Fin m → ZMod 2, v ≠ 0 →
        (by classical exact (Finset.univ.filter fun i : Fin p ↦ v ∈ B i).card) ≤ 2 := by
  have : NeZero p := ⟨by omega⟩
  let i₀ : Fin p := ⟨0, hp⟩
  let Φ : (Fin 3 → K) →ₗ[ZMod 2] (ZMod 2 × ZMod 2) :=
    { toFun := fun v ↦ (π (v 0), π (v 1))
      map_add' := fun v w ↦ by ext <;> simp
      map_smul' := fun c v ↦ by ext <;> simp }
  let H : Submodule (ZMod 2) (Fin 3 → K) := LinearMap.ker Φ
  have hΦ_surj : Function.Surjective Φ := fun ⟨a, b⟩ ↦ by
    refine ⟨![a • b₀, b • b₀, 0], ?_⟩
    ext <;> simp [Φ, hb₀]
  have hH_dim : Module.finrank (ZMod 2) H = m := by
    have hrk := Φ.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hΦ_surj, finrank_top, Module.finrank_prod,
      Module.finrank_self, hV_q] at hrk
    change 1 + 1 + Module.finrank (ZMod 2) H = 3 * (q + 1) at hrk
    omega
  have hu0_le : u i₀ ≤ 2 * q + 1 := by
    have hexp : ((2 : ℝ) / 3) * m < ((2 * q + 1 : ℕ) : ℝ) := by
      rw [show (m : ℝ) = 3 * (q : ℝ) + 1 by exact_mod_cast hm_eq]
      push_cast; linarith
    have hsingle : (2 : ℝ) ^ (u i₀ - 1) ≤ ∑ i : Fin p, (2 : ℝ) ^ (u i - 1) :=
      Finset.single_le_sum (f := fun i : Fin p ↦ (2 : ℝ) ^ (u i - 1))
        (fun _ _ ↦ by positivity) (Finset.mem_univ i₀)
    have hpow_lt : ((2 ^ (u i₀ - 1) : ℕ) : ℝ) < (2 : ℝ) ^ ((2 * q + 1 : ℕ) : ℝ) := by
      calc
        ((2 ^ (u i₀ - 1) : ℕ) : ℝ) = (2 : ℝ) ^ (u i₀ - 1) := by norm_cast
        _ ≤ ∑ i : Fin p, (2 : ℝ) ^ (u i - 1) := hsingle
        _ ≤ (2 : ℝ) ^ (((2 : ℝ) / 3) * m) := hrpow
        _ < (2 : ℝ) ^ ((2 * q + 1 : ℕ) : ℝ) :=
          (Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mpr hexp
    rw [Real.rpow_natCast] at hpow_lt
    have hpow_nat : 2 ^ (u i₀ - 1) < 2 ^ (2 * q + 1) := by exact_mod_cast hpow_lt
    have h1 : u i₀ - 1 < 2 * q + 1 := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hpow_nat
    have hu0_pos := hu_pos i₀
    omega
  have hinf_rank : ∀ W : Submodule (ZMod 2) (Fin 3 → K),
      Module.finrank (ZMod 2) ↥(W ⊓ H) +
        Module.finrank (ZMod 2) (LinearMap.range (Φ.comp W.subtype)) =
      Module.finrank (ZMod 2) W := fun W ↦ by
    have hrk := (Φ.comp W.subtype).finrank_range_add_finrank_ker
    have hker : (LinearMap.ker (Φ.comp W.subtype)).map W.subtype = W ⊓ H := by
      ext v; constructor
      · rintro ⟨⟨x, hxW⟩, hkx, rfl⟩; exact ⟨hxW, hkx⟩
      · rintro ⟨hvW, hvH⟩; exact ⟨⟨v, hvW⟩, hvH, rfl⟩
    rw [(Submodule.equivMapOfInjective W.subtype W.subtype_injective _).finrank_eq, hker] at hrk
    omega
  refine exists_subspaces_of_hyperoval_subspace hidx H hH_dim fun i ↦ ?_
  set W := (hyperovalSubspace K (idx i)).restrictScalars (ZMod 2)
  have hinf := hinf_rank W
  rw [hS_q (idx i)] at hinf
  by_cases hi0 : i = i₀
  · subst hi0
    have hrng_le : LinearMap.range (Φ.comp W.subtype) ≤
        LinearMap.ker (LinearMap.fst (ZMod 2) (ZMod 2) (ZMod 2)) := by
      rintro _ ⟨⟨v, hv⟩, rfl⟩
      have hv0 : v 0 = 0 := by
        dsimp only [W] at hv; rw [hidx_zero] at hv; exact mem_hyperovalSubspace_inl_zero.mp hv
      simp [Φ, hv0]
    have hker_dim : Module.finrank (ZMod 2)
        (LinearMap.ker (LinearMap.fst (ZMod 2) (ZMod 2) (ZMod 2))) = 1 := by
      have hrk := (LinearMap.fst (ZMod 2) (ZMod 2) (ZMod 2)).finrank_range_add_finrank_ker
      rw [LinearMap.range_eq_top.mpr (fun c ↦ ⟨(c, 0), rfl⟩), finrank_top,
        Module.finrank_prod, Module.finrank_self] at hrk
      omega
    have hrng_dim : Module.finrank (ZMod 2) (LinearMap.range (Φ.comp W.subtype)) ≤ 1 :=
      (Submodule.finrank_mono hrng_le).trans_eq hker_dim
    omega
  · have hrng_dim : Module.finrank (ZMod 2) (LinearMap.range (Φ.comp W.subtype)) ≤ 2 := by
      have hle := Submodule.finrank_le (LinearMap.range (Φ.comp W.subtype))
      rwa [Module.finrank_prod, Module.finrank_self] at hle
    have hui : u i < u i₀ := hu_anti (lt_of_le_of_ne (Fin.zero_le i) (Ne.symm hi0))
    omega

private lemma exists_packing_mod_three_two {K : Type*} [Field K] [CharP K 2]
    [Algebra (ZMod 2) K] [FiniteDimensional (ZMod 2) K] {m p q : ℕ}
    (hp2 : 2 ≤ p) (hm_eq : m = 3 * q + 2)
    {u : Fin p → ℕ} (hu_anti : StrictAnti u) (hu_pos : ∀ i, 1 ≤ u i)
    (hrpow : (∑ i : Fin p, (2 : ℝ) ^ (u i - 1)) ≤ (2 : ℝ) ^ (((2 : ℝ) / 3) * m))
    (hS_q : ∀ j : Fin 3 ⊕ Kˣ,
      Module.finrank (ZMod 2) ((hyperovalSubspace K j).restrictScalars (ZMod 2)) = 2 * (q + 1))
    (hV_q : Module.finrank (ZMod 2) (Fin 3 → K) = 3 * (q + 1))
    {idx : Fin p → Fin 3 ⊕ Kˣ} (hidx : Function.Injective idx)
    (hidx_zero : idx ⟨0, by omega⟩ = .inl 0)
    (π : K →ₗ[ZMod 2] ZMod 2) (b₀ : K) (hb₀ : π b₀ = 1) :
    ∃ B : Fin p → Submodule (ZMod 2) (Fin m → ZMod 2),
      (∀ i, Module.finrank (ZMod 2) (B i) = u i) ∧
      ∀ v : Fin m → ZMod 2, v ≠ 0 →
        (by classical exact (Finset.univ.filter fun i : Fin p ↦ v ∈ B i).card) ≤ 2 := by
  have : NeZero p := ⟨by omega⟩
  let i₀ : Fin p := ⟨0, by omega⟩
  let i₁ : Fin p := ⟨1, by omega⟩
  let Ψ : (Fin 3 → K) →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun v ↦ π (v 0), map_add' := fun v w ↦ by simp, map_smul' := fun c v ↦ by simp }
  let H : Submodule (ZMod 2) (Fin 3 → K) := LinearMap.ker Ψ
  have hΨ_surj : Function.Surjective Ψ := fun c ↦ ⟨![c • b₀, 0, 0], by simp [Ψ, hb₀]⟩
  have hH_dim : Module.finrank (ZMod 2) H = m := by
    have hrk := Ψ.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hΨ_surj, finrank_top, Module.finrank_self, hV_q] at hrk
    change 1 + Module.finrank (ZMod 2) H = 3 * (q + 1) at hrk
    omega
  have hu0_le : u i₀ ≤ 2 * q + 2 := by
    have hexp : ((2 : ℝ) / 3) * m < ((2 * q + 2 : ℕ) : ℝ) := by
      rw [show (m : ℝ) = 3 * (q : ℝ) + 2 by exact_mod_cast hm_eq]
      push_cast; linarith
    have hsingle : (2 : ℝ) ^ (u i₀ - 1) ≤ ∑ i : Fin p, (2 : ℝ) ^ (u i - 1) :=
      Finset.single_le_sum (f := fun i : Fin p ↦ (2 : ℝ) ^ (u i - 1))
        (fun _ _ ↦ by positivity) (Finset.mem_univ i₀)
    have hpow_lt : ((2 ^ (u i₀ - 1) : ℕ) : ℝ) < (2 : ℝ) ^ ((2 * q + 2 : ℕ) : ℝ) := by
      calc
        ((2 ^ (u i₀ - 1) : ℕ) : ℝ) = (2 : ℝ) ^ (u i₀ - 1) := by norm_cast
        _ ≤ ∑ i : Fin p, (2 : ℝ) ^ (u i - 1) := hsingle
        _ ≤ (2 : ℝ) ^ (((2 : ℝ) / 3) * m) := hrpow
        _ < (2 : ℝ) ^ ((2 * q + 2 : ℕ) : ℝ) :=
          (Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mpr hexp
    rw [Real.rpow_natCast] at hpow_lt
    have hpow_nat : 2 ^ (u i₀ - 1) < 2 ^ (2 * q + 2) := by exact_mod_cast hpow_lt
    have h1 : u i₀ - 1 < 2 * q + 2 := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hpow_nat
    have hu0_pos := hu_pos i₀
    omega
  have hu1_le : u i₁ ≤ 2 * q := by
    by_contra hlt
    have hge1 : 2 * q + 1 ≤ u i₁ := by omega
    have h01_lt : u i₁ < u i₀ := hu_anti (Fin.mk_lt_mk.mpr (by omega))
    have hge0 : 2 * q + 2 ≤ u i₀ := by omega
    have h01 : i₀ ≠ i₁ := by simp [i₀, i₁]
    have hpair : (2 : ℝ) ^ (u i₀ - 1) + (2 : ℝ) ^ (u i₁ - 1) ≤
        ∑ i : Fin p, (2 : ℝ) ^ (u i - 1) := by
      have hsum2 : (∑ i ∈ ({i₀, i₁} : Finset (Fin p)), (2 : ℝ) ^ (u i - 1)) =
          (2 : ℝ) ^ (u i₀ - 1) + (2 : ℝ) ^ (u i₁ - 1) := Finset.sum_pair h01
      rw [← hsum2]
      exact Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ by positivity)
    have hpow0 : (2 : ℝ) ^ (2 * q + 1) ≤ (2 : ℝ) ^ (u i₀ - 1) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
    have hpow1 : (2 : ℝ) ^ (2 * q) ≤ (2 : ℝ) ^ (u i₁ - 1) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
    have h3mul : (3 : ℝ) * (2 : ℝ) ^ (2 * q) ≤ (2 : ℝ) ^ (((2 : ℝ) / 3) * m) := by
      calc
        (3 : ℝ) * (2 : ℝ) ^ (2 * q) = 2 * (2 : ℝ) ^ (2 * q) + (2 : ℝ) ^ (2 * q) := by ring
        _ = (2 : ℝ) ^ (2 * q + 1) + (2 : ℝ) ^ (2 * q) := by rw [pow_succ']
        _ ≤ (2 : ℝ) ^ (u i₀ - 1) + (2 : ℝ) ^ (u i₁ - 1) := add_le_add hpow0 hpow1
        _ ≤ ∑ i : Fin p, (2 : ℝ) ^ (u i - 1) := hpair
        _ ≤ (2 : ℝ) ^ (((2 : ℝ) / 3) * m) := hrpow
    have hm_real : ((2 : ℝ) / 3) * m = ((2 * q : ℕ) : ℝ) + (4 : ℝ) / 3 := by
      rw [show (m : ℝ) = 3 * (q : ℝ) + 2 by exact_mod_cast hm_eq]; push_cast; ring
    rw [hm_real, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast] at h3mul
    have hpos2q : (0 : ℝ) < (2 : ℝ) ^ (2 * q) := by positivity
    have h3le : (3 : ℝ) ≤ (2 : ℝ) ^ ((4 : ℝ) / 3) := by nlinarith
    have hcube : (3 : ℝ) ^ (3 : ℕ) ≤ ((2 : ℝ) ^ ((4 : ℝ) / 3)) ^ (3 : ℕ) :=
      pow_le_pow_left₀ (by norm_num) h3le 3
    rw [← Real.rpow_natCast ((2 : ℝ) ^ ((4 : ℝ) / 3)) 3,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      show ((4 : ℝ) / 3) * ((3 : ℕ) : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hcube
    norm_num at hcube
  refine exists_subspaces_of_hyperoval_subspace hidx H hH_dim fun i ↦ ?_
  set W := (hyperovalSubspace K (idx i)).restrictScalars (ZMod 2)
  have hW := hS_q (idx i)
  by_cases hi0 : i = i₀
  · subst hi0
    have hWH : W ≤ H := fun v hv ↦ by
      have hv0 : v 0 = 0 := by
        dsimp only [W] at hv; rw [hidx_zero] at hv; exact mem_hyperovalSubspace_inl_zero.mp hv
      simp [H, Ψ, hv0]
    rw [inf_eq_left.mpr hWH, hW]
    omega
  · have hrk := (Ψ.comp W.subtype).finrank_range_add_finrank_ker
    have hker : (LinearMap.ker (Ψ.comp W.subtype)).map W.subtype = W ⊓ H := by
      ext v; constructor
      · rintro ⟨⟨x, hxW⟩, hkx, rfl⟩; exact ⟨hxW, hkx⟩
      · rintro ⟨hvW, hvH⟩; exact ⟨⟨v, hvW⟩, hvH, rfl⟩
    rw [(Submodule.equivMapOfInjective W.subtype W.subtype_injective _).finrank_eq,
      hker, hW] at hrk
    have hrng_dim : Module.finrank (ZMod 2) (LinearMap.range (Ψ.comp W.subtype)) ≤ 1 := by
      have hle := Submodule.finrank_le (LinearMap.range (Ψ.comp W.subtype))
      rwa [Module.finrank_self] at hle
    have hi1 : i₁ ≤ i := by
      change 1 ≤ i.1
      have hne0 : i.1 ≠ 0 := fun h ↦ hi0 (Fin.ext (by simpa [i₀] using h))
      omega
    have hui : u i ≤ u i₁ := hu_anti.antitone hi1
    omega

/-- **Belov triple-free subspace packing** (`\label{thm:coding-belov-subspace-packing}`, part 1):
given `2 ≤ m`, `1 ≤ p`, and strictly decreasing dimensions `u : Fin p → ℕ` with `1 ≤ u i < m`
and `∑ i, 2 ^ (u i - 1) ≤ 2 ^ ((2 / 3) * m)`, there exist subspaces `B i ≤ Fin m → ZMod 2` of
dimension `u i` such that every nonzero vector belongs to at most two of them. -/
theorem exists_triple_disjoint_subspaces_of_rpow_le {m p : ℕ} (hm : 2 ≤ m) (hp : 1 ≤ p)
    {u : Fin p → ℕ} (hu_anti : StrictAnti u) (hu_bounds : ∀ i, 1 ≤ u i ∧ u i < m)
    (hrpow : (∑ i : Fin p, (2 : ℝ) ^ (u i - 1)) ≤ (2 : ℝ) ^ (((2 : ℝ) / 3) * m)) :
    ∃ B : Fin p → Submodule (ZMod 2) (Fin m → ZMod 2),
      (∀ i, Module.finrank (ZMod 2) (B i) = u i) ∧
      ∀ v : Fin m → ZMod 2, v ≠ 0 →
        (by classical exact (Finset.univ.filter fun i : Fin p ↦ v ∈ B i).card) ≤ 2 := by
  classical
  by_cases hp2 : p ≤ 2
  · have hex : ∀ i : Fin p, ∃ W : Submodule (ZMod 2) (Fin m → ZMod 2),
        Module.finrank (ZMod 2) W = u i := fun i ↦ by
      have hle : u i ≤ Module.finrank (ZMod 2) (Fin m → ZMod 2) := by
        rw [Module.finrank_fin_fun]; exact le_of_lt (hu_bounds i).2
      obtain ⟨W, _, hW⟩ := exists_le_submodule_finrank_eq (⊤ : Submodule (ZMod 2) (Fin m → ZMod 2))
        (by simpa [finrank_top] using hle)
      exact ⟨W, hW⟩
    refine ⟨fun i ↦ (hex i).choose, fun i ↦ (hex i).choose_spec, fun v _ ↦ ?_⟩
    exact (Finset.card_le_univ _).trans (by simpa using hp2)
  have hp3 : 3 ≤ p := by omega
  have hm4 : 4 ≤ m := by
    have h20 := strictAnti_add_le_zero hu_anti hp ⟨2, by omega⟩
    have hu2 := (hu_bounds ⟨2, by omega⟩).1
    have hu0 := (hu_bounds ⟨0, hp⟩).2
    dsimp at h20 hu2 hu0; omega
  have hp_lt_m : p < m := by
    let ilast : Fin p := ⟨p - 1, Nat.sub_lt hp one_pos⟩
    have hlast := strictAnti_add_le_zero hu_anti hp ilast
    have hulast := (hu_bounds ilast).1
    have hu0 := (hu_bounds ⟨0, hp⟩).2
    dsimp [ilast] at hlast hulast hu0; omega
  let q := m / 3
  let r := m % 3
  have hqr : m = 3 * q + r := (Nat.div_add_mod m 3).symm
  have hr_lt : r < 3 := Nat.mod_lt m (by omega)
  let s := if r = 0 then q else q + 1
  have hs2 : 2 ≤ s := by
    by_cases hr0 : r = 0 <;> [simp only [s, hr0, ↓reduceIte]; simp only [s, hr0, ↓reduceIte]] <;>
      omega
  have hs0 : s ≠ 0 := by omega
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let K := GaloisField 2 s
  have hK_finrank : Module.finrank (ZMod 2) K = s := GaloisField.finrank 2 hs0
  have : Fintype K := Fintype.ofFinite K
  have hK_card : Fintype.card K = 2 ^ s := by
    rw [Fintype.card_eq_nat_card, GaloisField.card 2 s hs0]
  have hK_units_card : Fintype.card Kˣ = 2 ^ s - 1 := by rw [Fintype.card_units, hK_card]
  have h1_le_pow : 1 ≤ 2 ^ s := Nat.one_le_pow s 2 (by omega)
  have hp_le_cards : p ≤ 3 + (2 ^ s - 1) := by
    have h3s : m ≤ 3 * s := by
      by_cases hr0 : r = 0 <;> [simp only [s, hr0, ↓reduceIte]; simp only [s, hr0, ↓reduceIte]] <;>
        omega
    have hpow := three_mul_le_two_pow_add_two hs2
    omega
  let eK : Fin (2 ^ s - 1) ≃ Kˣ := (Fintype.equivFinOfCardEq hK_units_card).symm
  let eIdx : Fin (3 + (2 ^ s - 1)) ≃ Fin 3 ⊕ Kˣ :=
    finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl (Fin 3)) eK)
  let idx : Fin p → Fin 3 ⊕ Kˣ := fun i ↦ eIdx (Fin.castLE hp_le_cards i)
  have hidx_inj : Function.Injective idx := eIdx.injective.comp (Fin.castLE_injective hp_le_cards)
  have hidx_zero : idx ⟨0, hp⟩ = .inl 0 := by
    have h0 : Fin.castLE hp_le_cards ⟨0, hp⟩ = finSumFinEquiv (.inl 0) := by ext; rfl
    simp [idx, eIdx, h0]
  have hV_finrank : Module.finrank (ZMod 2) (Fin 3 → K) = 3 * s := by
    rw [← Module.finrank_mul_finrank (ZMod 2) K (Fin 3 → K), hK_finrank, Module.finrank_fin_fun,
      mul_comm]
  have hS_finrank : ∀ j : Fin 3 ⊕ Kˣ,
      Module.finrank (ZMod 2) ((hyperovalSubspace K j).restrictScalars (ZMod 2)) = 2 * s :=
    fun j ↦ finrank_restrictScalars_hyperovalSubspace_galoisField hs0 j
  obtain ⟨π, b₀, hb₀⟩ :=
    exists_zmod_two_functional_surj (K := K) (by omega : 0 < Module.finrank (ZMod 2) K)
  rcases Nat.lt_trichotomy r 1 with hr0 | hr1 | hr2
  · have hs_eq : s = q := by simp [s, show r = 0 by omega]
    exact exists_packing_mod_three_zero (K := K) (q := q) (by omega) (by omega) hu_anti
      (fun i ↦ (hu_bounds i).1) hrpow (fun j ↦ by rw [hS_finrank j, hs_eq])
      (by rw [hV_finrank, hs_eq]) hidx_inj
  · have hs_eq : s = q + 1 := by simp [s, hr1]
    exact exists_packing_mod_three_one (K := K) (q := q) hp (by omega) hu_anti
      (fun i ↦ (hu_bounds i).1) hrpow (fun j ↦ by rw [hS_finrank j, hs_eq])
      (by rw [hV_finrank, hs_eq]) hidx_inj hidx_zero π b₀ hb₀
  · have hs_eq : s = q + 1 := by simp [s, show r = 2 by omega]
    exact exists_packing_mod_three_two (K := K) (q := q) (by omega) (by omega) hu_anti
      (fun i ↦ (hu_bounds i).1) hrpow (fun j ↦ by rw [hS_finrank j, hs_eq])
      (by rw [hV_finrank, hs_eq]) hidx_inj hidx_zero π b₀ hb₀

private lemma sum_range_two_pow (k : ℕ) : ∑ i ∈ Finset.range k, 2 ^ i = 2 ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, pow_succ']
    have := Nat.one_le_pow k 2 (by omega)
    omega

private lemma sum_two_pow_sub_one_lt {m p : ℕ} (hm : 2 ≤ m) (hp : 1 ≤ p)
    {u : Fin p → ℕ} (hu_anti : StrictAnti u) (hu_bounds : ∀ i, 1 ≤ u i ∧ u i < m)
    (hrpow : (∑ i : Fin p, (2 : ℝ) ^ (u i - 1)) ≤ (2 : ℝ) ^ (((2 : ℝ) / 3) * m)) :
    ∑ i : Fin p, 2 ^ (u i - 1) < 2 ^ (m - 1) := by
  rcases Nat.lt_trichotomy m 3 with hm2 | hm3 | hm4
  · have hm_eq : m = 2 := by omega
    subst hm_eq
    have hp1 : p = 1 := by
      by_contra hne
      have hp2 : 2 ≤ p := by omega
      have h10 := hu_anti (by simp : (⟨0, hp⟩ : Fin p) < ⟨1, hp2⟩)
      have hu0 := (hu_bounds ⟨0, hp⟩).2
      have hu1 := (hu_bounds ⟨1, hp2⟩).1
      omega
    subst hp1
    have hu0 : u 0 = 1 := by have := hu_bounds 0; omega
    simp [hu0]
  · subst hm3
    have hp2 : p ≤ 2 := by
      by_contra hgt
      have hp3 : 3 ≤ p := by omega
      have h0 := strictAnti_add_le_zero hu_anti hp ⟨2, hp3⟩
      have hu0 := (hu_bounds ⟨0, hp⟩).2
      have hu2 := (hu_bounds ⟨2, hp3⟩).1
      dsimp at h0 hu0 hu2; omega
    rcases (by omega : p = 1 ∨ p = 2) with rfl | rfl
    · have := hu_bounds 0
      have hle : u 0 - 1 ≤ 1 := by omega
      calc
        ∑ i : Fin 1, 2 ^ (u i - 1) = 2 ^ (u 0 - 1) := by simp
        _ ≤ 2 ^ 1 := Nat.pow_le_pow_right (by omega) hle
        _ < 2 ^ (3 - 1) := by norm_num
    · have h0 := (hu_bounds 0).2
      have h1 := (hu_bounds 1).1
      have h10 := hu_anti (by decide : (0 : Fin 2) < 1)
      have hu0_le : u 0 - 1 ≤ 1 := by omega
      have hu1_le : u 1 - 1 ≤ 0 := by omega
      calc
        ∑ i : Fin 2, 2 ^ (u i - 1) = 2 ^ (u 0 - 1) + 2 ^ (u 1 - 1) := Fin.sum_univ_two _
        _ ≤ 2 ^ 1 + 2 ^ 0 := add_le_add
          (Nat.pow_le_pow_right (by omega) hu0_le)
          (Nat.pow_le_pow_right (by omega) hu1_le)
        _ < 2 ^ (3 - 1) := by norm_num
  · have hexp : ((2 : ℝ) / 3) * m < ((m - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
      have hm_real : (4 : ℝ) ≤ m := by exact_mod_cast hm4
      linarith
    have hlt : ((∑ i : Fin p, 2 ^ (u i - 1) : ℕ) : ℝ) < ((2 ^ (m - 1) : ℕ) : ℝ) := by
      calc
        ((∑ i : Fin p, 2 ^ (u i - 1) : ℕ) : ℝ)
          = ∑ i : Fin p, (2 : ℝ) ^ (u i - 1) := by push_cast; rfl
        _ ≤ (2 : ℝ) ^ (((2 : ℝ) / 3) * m) := hrpow
        _ < (2 : ℝ) ^ ((m - 1 : ℕ) : ℝ) :=
          (Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mpr hexp
        _ = ((2 ^ (m - 1) : ℕ) : ℝ) := by rw [Real.rpow_natCast]; norm_cast
    exact_mod_cast hlt

private lemma exists_reindex_finCongr {n n' m d : ℕ} (h : n = n') (C : LinearCode (ZMod 2) (Fin n'))
    (hdim : Module.finrank (ZMod 2) C = m) (hd : ∀ c ∈ C, c ≠ 0 → d ≤ hammingNorm c) :
    ∃ C' : LinearCode (ZMod 2) (Fin n),
      Module.finrank (ZMod 2) C' = m ∧ ∀ c ∈ C', c ≠ 0 → d ≤ hammingNorm c := by
  let e : Fin n ≃ Fin n' := finCongr h
  refine ⟨reindex C e, by rw [finrank_reindex, hdim], fun c hc hc0 ↦ ?_⟩
  rw [mem_reindex] at hc
  obtain ⟨x, hx, hxe⟩ := hc
  have hceq : c = x ∘ e := funext fun j ↦ (hxe j).symm
  have hx0 : x ≠ 0 := fun h0 ↦ hc0 (by rw [hceq, h0]; rfl)
  rw [hceq, Equiv.hammingNorm_comp]
  exact hd x hx hx0

/-- **Belov–Solomon–Stiffler binary linear code existence**
(`\label{thm:coding-belov-subspace-packing}`, part 2 general form):
under the hypotheses of `exists_triple_disjoint_subspaces_of_rpow_le`, setting
`d = 2 ^ m - ∑ i, 2 ^ (u i - 1)` yields a binary `[2 * d - 2 + p, m, ≥ d]` linear code. -/
theorem exists_binary_linearCode_of_rpow_le {m p : ℕ} (hm : 2 ≤ m) (hp : 1 ≤ p)
    {u : Fin p → ℕ} (hu_anti : StrictAnti u) (hu_bounds : ∀ i, 1 ≤ u i ∧ u i < m)
    (hrpow : (∑ i : Fin p, (2 : ℝ) ^ (u i - 1)) ≤ (2 : ℝ) ^ (((2 : ℝ) / 3) * m)) :
    let d := 2 ^ m - ∑ i : Fin p, 2 ^ (u i - 1)
    ∃ C : LinearCode (ZMod 2) (Fin (2 * d - 2 + p)),
      Module.finrank (ZMod 2) C = m ∧
      ∀ c ∈ C, c ≠ 0 → d ≤ hammingNorm c := by
  intro d
  obtain ⟨B, hB_dim, hB_cov⟩ :=
    exists_triple_disjoint_subspaces_of_rpow_le hm hp hu_anti hu_bounds hrpow
  let _ : Fintype (Projectivization (ZMod 2) (Fin m → ZMod 2)) := Fintype.ofFinite _
  let M := solomonStifflerMultiset 2 B
  have hcover : ∀ P : Projectivization (ZMod 2) (Fin m → ZMod 2),
      (by classical exact (Finset.univ.filter fun j : Fin p ↦ P.submodule ≤ B j).card) ≤ 2 := by
    intro P
    classical
    have heq : (Finset.univ.filter fun j : Fin p ↦ P.submodule ≤ B j) =
        Finset.univ.filter fun j : Fin p ↦ P.rep ∈ B j := by
      ext j; simp [rep_mem_iff_submodule_le]
    rw [heq]
    exact hB_cov P.rep P.rep_ne_zero
  have hB_pos : ∀ j : Fin p, 1 ≤ Module.finrank (ZMod 2) (B j) := fun j ↦ by
    rw [hB_dim j]; exact (hu_bounds j).1
  have hsum_lt : ∑ i : Fin p, 2 ^ (u i - 1) < 2 ^ (m - 1) :=
    sum_two_pow_sub_one_lt hm hp hu_anti hu_bounds hrpow
  have hpos_span : ∑ j : Fin p, Fintype.card (ZMod 2) ^ (Module.finrank (ZMod 2) (B j) - 1) <
      2 * Fintype.card (ZMod 2) ^ (m - 1) := by
    simp only [ZMod.card, hB_dim]
    have hpow_pos : 0 < 2 ^ (m - 1) := by positivity
    omega
  have hspan : M.IsSpanning :=
    isSpanning_solomonStifflerMultiset (by omega : 1 ≤ m) hcover hB_pos hpos_span
  have hpow_m : 2 ^ m = 2 * 2 ^ (m - 1) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
  have h1_pow : 1 ≤ 2 ^ (m - 1) := Nat.one_le_pow _ 2 (by omega)
  have hsum_le_pow : ∑ i : Fin p, 2 ^ (u i - 1) ≤ 2 ^ m := by omega
  have hd_add : d + ∑ i : Fin p, 2 ^ (u i - 1) = 2 * 2 ^ (m - 1) := by
    rw [← hpow_m]; exact Nat.sub_add_cancel hsum_le_pow
  have hcard_eq : M.card = 2 * d - 2 + p := by
    have hc := card_solomonStifflerMultiset hcover
    simp only [ZMod.card, hB_dim, sum_range_two_pow] at hc
    rw [hpow_m] at hc
    change M.card + ∑ x, (2 ^ u x - 1) = 2 * (2 * 2 ^ (m - 1) - 1) at hc
    have hp_sum : p = ∑ _j : Fin p, 1 := by simp
    have hsub_add : (∑ j : Fin p, (2 ^ u j - 1)) + p = 2 * ∑ j : Fin p, 2 ^ (u j - 1) := by
      conv_lhs => rhs; rw [hp_sum]
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have huj := (hu_bounds j).1
      have h1 : 1 ≤ 2 ^ (u j - 1) := Nat.one_le_pow _ 2 (by omega)
      conv_lhs => rw [show u j = (u j - 1) + 1 by omega, pow_succ']
      omega
    omega
  refine exists_reindex_finCongr hcard_eq.symm M.toFinLinearCode
    (M.finrank_toFinLinearCode hspan) ?_
  refine (M.forall_le_hammingNorm_toFinLinearCode_iff hspan d).mpr fun H hH ↦ ?_
  have hle := le_card_sub_evalSubspace_solomonStifflerMultiset (by omega : 1 ≤ m) hcover hB_pos hH
  simp only [ZMod.card, hB_dim] at hle
  change 2 * 2 ^ (m - 1) ≤ (M.card - M.evalSubspace H) + ∑ j : Fin p, 2 ^ (u j - 1) at hle
  have heval_le : M.evalSubspace H ≤ M.card := M.evalSubspace_le_card H
  omega

/-- **Belov binary linear code existence** (`\label{thm:coding-belov-subspace-packing}`, part 2):
for `t ≥ 1`, letting `m = Nat.clog 2 (2 * t + 1)`, `diff = 2 ^ m - (2 * t + 1)`, and
`p = diff.popcount`, if `(diff : ℝ) ≤ 2 ^ ((2 / 3) * m)` then there exists a binary linear
code of length `4 * t + p`, dimension `m`, and minimum Hamming weight at least `2 * t + 1`. -/
theorem exists_belov_binary_linearCode {t : ℕ} (ht : 1 ≤ t)
    (hdiff : ((2 ^ Nat.clog 2 (2 * t + 1) - (2 * t + 1) : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (((2 : ℝ) / 3) * Nat.clog 2 (2 * t + 1))) :
    let m := Nat.clog 2 (2 * t + 1)
    let p := (2 ^ m - (2 * t + 1)).popcount
    ∃ C : LinearCode (ZMod 2) (Fin (4 * t + p)),
      Module.finrank (ZMod 2) C = m ∧
      ∀ c ∈ C, c ≠ 0 → 2 * t + 1 ≤ hammingNorm c := by
  intro m p
  set diff := 2 ^ m - (2 * t + 1)
  have hm2 : 2 ≤ m := by
    have h1lt : 1 < m := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (by omega)
    omega
  have hle_pow : 2 * t + 1 ≤ 2 ^ m := Nat.le_pow_clog (by decide : 1 < 2) (2 * t + 1)
  have hpred_lt : 2 ^ (m - 1) < 2 * t + 1 := by
    simpa [Nat.pred_eq_sub_one] using
      Nat.pow_pred_clog_lt_self 2 (by omega : 1 < 2 * t + 1)
  have hdiff_pos : 0 < diff := by
    have heven : 2 ∣ 2 ^ m := dvd_pow_self 2 (by omega)
    have hne : 2 ^ m ≠ 2 * t + 1 := fun heq ↦ by omega
    omega
  have hp_pos : 1 ≤ p := Nat.popcount_pos_iff.mpr hdiff_pos
  let S := Finset.equivBitIndices diff
  let L := S.sort (· ≥ ·)
  have hL_len : L.length = p := by rw [Finset.length_sort, ← Nat.popcount_def]
  let u : Fin p → ℕ := fun i ↦ L[i.1]'(by rw [hL_len]; exact i.2) + 1
  have hu_anti : StrictAnti u := by
    intro i j hij
    have hgt := (Finset.sortedGT_sort S).pairwise
    have hlt := List.pairwise_iff_getElem.mp hgt i.1 j.1
      (by rw [hL_len]; exact i.2) (by rw [hL_len]; exact j.2) hij
    change L[j.1]'(by rw [hL_len]; exact j.2) < L[i.1]'(by rw [hL_len]; exact i.2) at hlt
    dsimp [u]
    exact Nat.add_lt_add_right hlt 1
  have hpow_m : 2 ^ m = 2 * 2 ^ (m - 1) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
  have hdiff_lt : diff < 2 ^ (m - 1) := by
    dsimp only [diff]
    rw [hpow_m]
    omega
  have hu_bounds : ∀ i : Fin p, 1 ≤ u i ∧ u i < m := fun i ↦ by
    refine ⟨Nat.succ_pos _, ?_⟩
    have hmemL : L[i.1]'(by rw [hL_len]; exact i.2) ∈ L := List.getElem_mem _
    have hmemS : L[i.1]'(by rw [hL_len]; exact i.2) ∈ S := (Finset.mem_sort _).mp hmemL
    have hmem_bi : L[i.1]'(by rw [hL_len]; exact i.2) ∈ diff.bitIndices := by
      simpa [S, Finset.equivBitIndices_apply] using hmemS
    have h2le : 2 ^ L[i.1]'(by rw [hL_len]; exact i.2) ≤ diff :=
      Nat.two_pow_le_of_mem_bitIndices hmem_bi
    have h2lt : 2 ^ L[i.1]'(by rw [hL_len]; exact i.2) < 2 ^ (m - 1) := h2le.trans_lt hdiff_lt
    have hlt_m1 : L[i.1]'(by rw [hL_len]; exact i.2) < m - 1 :=
      (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp h2lt
    dsimp [u]
    omega
  have hsum_u : ∑ i : Fin p, 2 ^ (u i - 1) = diff := by
    have h1 : (∑ i : Fin p, 2 ^ (u i - 1)) = (L.map (2 ^ ·)).sum := by
      have hsub : ∀ i : Fin p, 2 ^ (u i - 1) = 2 ^ (L[i.1]'(by rw [hL_len]; exact i.2)) :=
        fun _ ↦ rfl
      simp_rw [hsub]
      rw [← List.sum_ofFn]
      congr 1
      refine List.ext_getElem (by simp [hL_len]) fun k hk1 _ ↦ by simp [L]
    have h2 : (L.map (2 ^ ·)).sum = ∑ j ∈ S, 2 ^ j := by
      change (Multiset.map (2 ^ ·) ↑L).sum = ∑ j ∈ S, 2 ^ j
      rw [Finset.sort_eq]
      rfl
    have h3 : ∑ j ∈ S, 2 ^ j = diff := by simp [S]
    rw [h1, h2, h3]
  have hrpow_u : (∑ i : Fin p, (2 : ℝ) ^ (u i - 1)) ≤ (2 : ℝ) ^ (((2 : ℝ) / 3) * m) := by
    have hcast : (∑ i : Fin p, (2 : ℝ) ^ (u i - 1)) = (diff : ℝ) := by exact_mod_cast hsum_u
    rw [hcast]
    exact hdiff
  obtain ⟨C, hC_dim, hC_d⟩ :=
    exists_binary_linearCode_of_rpow_le hm2 hp_pos hu_anti hu_bounds hrpow_u
  have hd_eq : 2 ^ m - ∑ i : Fin p, 2 ^ (u i - 1) = 2 * t + 1 := by rw [hsum_u]; omega
  have hlen_eq : 2 * (2 ^ m - ∑ i : Fin p, 2 ^ (u i - 1)) - 2 + p = 4 * t + p := by
    rw [hd_eq]; omega
  exact exists_reindex_finCongr hlen_eq.symm C hC_dim
    (fun c hc hc0 ↦ hd_eq ▸ hC_d c hc hc0)

end SubspacePacking

/-! ### Systematic generator presentation via coordinate permutation -/

section SystematicPresentation

/-- **Systematic generator presentation via coordinate permutation**
(`\label{lem:coding-systematic-perm}`): any `[n, k, d]` linear code `C : LinearCode F (Fin n)`
over a field `F` satisfies `k ≤ n` and admits a coordinate permutation `π : Equiv.Perm (Fin n)`
and linear parity map `parity : (Fin k → F) →ₗ[F] (Fin (n - k) → F)` such that every systematic
encoding `(a, parity a)` lies in the permuted code (reindexed via `Fin k ⊕ Fin (n - k) ≃ Fin n`)
and `d ≤ hammingDist (Sum.elim a (parity a)) (Sum.elim b (parity b))` for `a ≠ b`. -/
theorem exists_systematic_perm_of_linearCode {F : Type*} [Field F] [DecidableEq F]
    {n k d : ℕ} {C : LinearCode F (Fin n)} (hk : Module.finrank F C = k)
    (hd : ∀ c ∈ C, c ≠ 0 → d ≤ hammingNorm c) :
    ∃ hkn : k ≤ n, ∃ (π : Equiv.Perm (Fin n)) (parity : (Fin k → F) →ₗ[F] (Fin (n - k) → F)),
      (∀ a : Fin k → F, Sum.elim a (parity a) ∈
        reindex (reindex C π) (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hkn)))) ∧
      (∀ a b : Fin k → F, a ≠ b →
        d ≤ hammingDist (Sum.elim a (parity a)) (Sum.elim b (parity b))) := by
  classical
  have hkn : k ≤ n := by
    have hle := Submodule.finrank_le C
    rwa [Module.finrank_fin_fun, hk] at hle
  obtain ⟨s, _, hs_info⟩ := exists_isInformationSet C
  let _ : Fintype s := Fintype.ofFinite s
  let _ : Fintype ↥(sᶜ) := Fintype.ofFinite ↥(sᶜ)
  have hs_card : Fintype.card s = k := by
    rw [Set.fintypeCard_eq_ncard, hs_info.ncard_eq_finrank, hk]
  have hsc_card : Fintype.card ↥(sᶜ) = n - k := by
    have hsum := Fintype.card_congr (Equiv.Set.sumCompl s)
    rw [Fintype.card_sum, Fintype.card_fin, hs_card] at hsum
    omega
  let es : Fin k ≃ s := (Fintype.equivFinOfCardEq hs_card).symm
  let ec : Fin (n - k) ≃ ↥(sᶜ) := (Fintype.equivFinOfCardEq hsc_card).symm
  let e : Fin k ⊕ Fin (n - k) ≃ Fin n := (Equiv.sumCongr es ec).trans (Equiv.Set.sumCompl s)
  let eSplit : Fin k ⊕ Fin (n - k) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hkn))
  let π : Equiv.Perm (Fin n) := eSplit.symm.trans e
  let enc : (Fin k → F) →ₗ[F] C :=
    hs_info.equiv.symm.toLinearMap.comp (LinearEquiv.funCongrLeft F F es.symm).toLinearMap
  let parity : (Fin k → F) →ₗ[F] (Fin (n - k) → F) :=
    (LinearMap.funLeft F F (fun j : Fin (n - k) ↦ (ec j : Fin n))).comp (C.subtype.comp enc)
  have henc_apply : ∀ a : Fin k → F, Sum.elim a (parity a) = (enc a : Fin n → F) ∘ e := by
    intro a
    ext x
    rcases x with i | j
    · simp only [Sum.elim_inl, Function.comp_apply, e, Equiv.trans_apply, Equiv.sumCongr_apply,
        Sum.map_inl, Equiv.Set.sumCompl_apply_inl]
      change a i = (hs_info.equiv.symm (LinearEquiv.funCongrLeft F F es.symm a) : Fin n → F) (es i)
      rw [hs_info.equiv_symm_apply]
      simp
    · simp [parity, e]
  refine ⟨hkn, π, parity, fun a ↦ ?_, fun a b hab ↦ ?_⟩
  · rw [reindex_reindex, show eSplit.trans π = e by ext z; simp [π], mem_reindex]
    exact ⟨(enc a : Fin n → F), (enc a).2, fun z ↦ by rw [henc_apply a]; rfl⟩
  · rw [henc_apply a, henc_apply b, Equiv.hammingDist_comp, hammingDist_eq_hammingNorm_sub]
    have hsub_eq : (enc a : Fin n → F) - (enc b : Fin n → F) = (enc (a - b) : Fin n → F) := by
      ext i; simp [map_sub]
    have henc_inj : Function.Injective enc :=
      hs_info.equiv.symm.injective.comp (LinearEquiv.funCongrLeft F F es.symm).injective
    have hnz : (enc (a - b) : Fin n → F) ≠ 0 := by
      intro h0
      have h0' : enc (a - b) = 0 := Subtype.ext h0
      exact hab (sub_eq_zero.mp (henc_inj (h0'.trans (map_zero enc).symm)))
    rw [hsub_eq]
    exact hd _ (enc (a - b)).2 hnz

/-- **Systematic encoder extraction** (`\label{lem:coding-systematic-perm}`):
any `[n, k, d]` linear code `C : LinearCode F (Fin n)` over a field `F` satisfies `k ≤ n` and
admits a linear parity map `parity : (Fin k → F) →ₗ[F] (Fin (n - k) → F)` whose systematic
encoding satisfies `d ≤ hammingDist (Sum.elim a (parity a)) (Sum.elim b (parity b))` for
`a ≠ b`. -/
theorem exists_systematic_encoder_of_linearCode {F : Type*} [Field F] [DecidableEq F]
    {n k d : ℕ} {C : LinearCode F (Fin n)} (hk : Module.finrank F C = k)
    (hd : ∀ c ∈ C, c ≠ 0 → d ≤ hammingNorm c) :
    k ≤ n ∧ ∃ parity : (Fin k → F) →ₗ[F] (Fin (n - k) → F),
      ∀ a b : Fin k → F, a ≠ b →
        d ≤ hammingDist (Sum.elim a (parity a)) (Sum.elim b (parity b)) := by
  obtain ⟨hkn, _, parity, _, hdist⟩ := exists_systematic_perm_of_linearCode hk hd
  exact ⟨hkn, parity, hdist⟩

end SystematicPresentation

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Positive witness (`t = 2`): a `[10, 3, ≥ 5]` binary Belov linear code exists. -/
theorem exists_belov_binary_linearCode_two :
    ∃ C : LinearCode (ZMod 2) (Fin 10),
      Module.finrank (ZMod 2) C = 3 ∧
      ∀ c ∈ C, c ≠ 0 → 5 ≤ hammingNorm c := by
  have hclog : Nat.clog 2 (2 * 2 + 1) = 3 := by
    apply le_antisymm
    · exact (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (by decide)
    · exact (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (by decide : 2 ^ 2 < 5)
  have hpop : (2 ^ Nat.clog 2 (2 * 2 + 1) - (2 * 2 + 1)).popcount = 2 := by
    rw [hclog, show 2 ^ 3 - (2 * 2 + 1) = 2 * 1 + 1 from rfl,
      Nat.popcount_two_mul_add_one, Nat.popcount_one]
  have hdiff : ((2 ^ Nat.clog 2 (2 * 2 + 1) - (2 * 2 + 1) : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (((2 : ℝ) / 3) * Nat.clog 2 (2 * 2 + 1)) := by
    rw [hclog]
    norm_num [show ((2 : ℝ) / 3) * (3 : ℕ) = (2 : ℝ) by norm_num, Real.rpow_two]
  obtain ⟨C, hdim, hd⟩ := exists_belov_binary_linearCode (t := 2) (by decide) hdiff
  exact exists_reindex_finCongr (by rw [hpop]) C (by rw [hdim, hclog]) hd

/-- Positive witness (`t = 12`): a `[51, 5, ≥ 25]` binary Belov linear code exists, exercising
the `p = 3` hyperoval branch (`m = 5`, `diff = 7`). -/
theorem exists_belov_binary_linearCode_twelve :
    ∃ C : LinearCode (ZMod 2) (Fin 51),
      Module.finrank (ZMod 2) C = 5 ∧
      ∀ c ∈ C, c ≠ 0 → 25 ≤ hammingNorm c := by
  have hclog : Nat.clog 2 (2 * 12 + 1) = 5 := by
    apply le_antisymm
    · exact (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (by decide)
    · exact (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (by decide : 2 ^ 4 < 25)
  have hpop : (2 ^ Nat.clog 2 (2 * 12 + 1) - (2 * 12 + 1)).popcount = 3 := by
    rw [hclog, show 2 ^ 5 - (2 * 12 + 1) = 2 * (2 * 1 + 1) + 1 from rfl,
      Nat.popcount_two_mul_add_one, Nat.popcount_two_mul_add_one, Nat.popcount_one]
  have hdiff : ((2 ^ Nat.clog 2 (2 * 12 + 1) - (2 * 12 + 1) : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (((2 : ℝ) / 3) * Nat.clog 2 (2 * 12 + 1)) := by
    rw [hclog]
    norm_num
    have hle : (7 : ℝ) ^ (3 : ℕ) ≤ ((2 : ℝ) ^ ((10 : ℝ) / 3)) ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ ((10 : ℝ) / 3)) 3,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        show ((10 : ℝ) / 3) * ((3 : ℕ) : ℝ) = ((10 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
      norm_num
    exact le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity) hle
  obtain ⟨C, hdim, hd⟩ := exists_belov_binary_linearCode (t := 12) (by decide) hdiff
  exact exists_reindex_finCongr (by rw [hpop]) C (by rw [hdim, hclog]) hd

/-- Negative witness (sharpness of the packing/dimension bound): no three `3`-dimensional
subspaces of `Fin 4 → ZMod 2` can be triple-free, since their triple intersection has dimension at
least `1`. -/
theorem not_exists_triple_disjoint_fin_four_finrank_three :
    ¬ ∃ B : Fin 3 → Submodule (ZMod 2) (Fin 4 → ZMod 2),
      (∀ i, Module.finrank (ZMod 2) (B i) = 3) ∧
      ∀ v : Fin 4 → ZMod 2, v ≠ 0 →
        (by classical exact (Finset.univ.filter fun i : Fin 3 ↦ v ∈ B i).card) ≤ 2 := by
  rintro ⟨B, hdim, hcov⟩
  have h01 : 2 ≤ Module.finrank (ZMod 2) ↥(B 0 ⊓ B 1) := by
    have hg := Submodule.finrank_sup_add_finrank_inf_eq (B 0) (B 1)
    have hsup := Submodule.finrank_le (B 0 ⊔ B 1)
    rw [Module.finrank_fin_fun] at hsup
    rw [hdim 0, hdim 1] at hg
    omega
  have h012 : 1 ≤ Module.finrank (ZMod 2) ↥(B 0 ⊓ B 1 ⊓ B 2) := by
    have hg := Submodule.finrank_sup_add_finrank_inf_eq (B 0 ⊓ B 1) (B 2)
    have hsup := Submodule.finrank_le ((B 0 ⊓ B 1) ⊔ B 2)
    rw [Module.finrank_fin_fun] at hsup
    rw [hdim 2] at hg
    omega
  have hne : B 0 ⊓ B 1 ⊓ B 2 ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at h012
    omega
  obtain ⟨v, hv_mem, hv0⟩ : ∃ v ∈ B 0 ⊓ B 1 ⊓ B 2, v ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (eq_bot_iff.mpr fun x hx ↦ (Submodule.mem_bot (ZMod 2)).mpr (hall x hx))
  have hcard : (by classical exact (Finset.univ.filter fun i : Fin 3 ↦ v ∈ B i).card) = 3 := by
    classical
    rw [show (Finset.univ.filter fun i : Fin 3 ↦ v ∈ B i) = Finset.univ from by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      fin_cases i
      · exact hv_mem.1.1
      · exact hv_mem.1.2
      · exact hv_mem.2, Finset.card_univ, Fintype.card_fin]
  have h2 := hcov v hv0
  omega

/-- Negative witness (characteristic-`2` sharpness): over `ZMod 3`, the hyperoval hyperplanes at
`.inl 0`, `.inr 1`, and `.inr (-1)` have nontrivial triple intersection containing `![0, 1, 2]`. -/
theorem not_triple_inf_hyperovalSubspace_eq_bot_zmod_three :
    hyperovalSubspace (ZMod 3) (.inl 0) ⊓ hyperovalSubspace (ZMod 3) (.inr 1) ⊓
      hyperovalSubspace (ZMod 3) (.inr (-1)) ≠ ⊥ := by
  intro hbot
  let v : Fin 3 → ZMod 3 := ![0, 1, 2]
  have hv_mem : v ∈ hyperovalSubspace (ZMod 3) (.inl 0) ⊓ hyperovalSubspace (ZMod 3) (.inr 1) ⊓
      hyperovalSubspace (ZMod 3) (.inr (-1)) := by
    rw [Submodule.mem_inf, Submodule.mem_inf]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · exact mem_hyperovalSubspace_inl_zero.mpr (by decide)
    · exact mem_hyperovalSubspace_inr.mpr (by decide)
    · exact mem_hyperovalSubspace_inr.mpr (by decide)
  rw [hbot, Submodule.mem_bot] at hv_mem
  have h1 : v 1 = 0 := congrFun hv_mem 1
  simp [v] at h1

/-- Positive witness: applying `exists_systematic_encoder_of_linearCode` to the `[10, 3, ≥ 5]`
binary Belov code yields a linear parity map `(Fin 3 → ZMod 2) →ₗ[ZMod 2] (Fin 7 → ZMod 2)`
achieving pairwise Hamming distance at least `5` on distinct messages. -/
theorem exists_systematic_encoder_belov_two :
    ∃ parity : (Fin 3 → ZMod 2) →ₗ[ZMod 2] (Fin 7 → ZMod 2),
      ∀ a b : Fin 3 → ZMod 2, a ≠ b →
        5 ≤ hammingDist (Sum.elim a (parity a)) (Sum.elim b (parity b)) := by
  obtain ⟨_, hdim, hd⟩ := exists_belov_binary_linearCode_two
  exact (exists_systematic_encoder_of_linearCode hdim hd).2

end Witnesses

end Coding
