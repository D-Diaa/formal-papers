module

public import PaperLib.Dynamics.IteratedFunctionSystem.HomogeneousGraphDirected.MauldinWilliams

/-!
# Positive and Sharpness Witnesses for Homogeneous Graph-Directed Systems

Concrete witnesses on `ℝ` for the Mauldin–Williams dimension formula
(`PaperLib.Dynamics.IteratedFunctionSystem.HomogeneousGraphDirected.MauldinWilliams`):

1. **Positive witness (`Dynamics.cantorBuchi`, `Dynamics.dimH_cantorBuchi_eq`)**: the middle-thirds
   Cantor system modeled via `Dynamics.radixSimilarityBranch 3 Dynamics.cantorDigitVal` and the
   one-state nondeterministic Büchi automaton `Dynamics.cantorBuchi`, having Hausdorff dimension
   `log 2 / log 3`.
2. **Sharpness counterexample (`Dynamics.dimH_collapsedBuchi_ne`)**: the same irreducible one-state
   automaton `Dynamics.cantorBuchi` with both branches collapsed (`val := fun _ ↦ 0`), where
   the spectral radius is `2` (giving `log 2 / log 3 > 0`) while the limit set `{0}` has dimension
   `0`.

## Main declarations

- `Dynamics.cantorBuchi`, `Dynamics.cantorDigitVal`, `Dynamics.dimH_cantorBuchi_eq`,
  `Dynamics.dimH_collapsedBuchi_ne`.
-/

namespace Dynamics

open MeasureTheory Set
open scoped ENNReal

/-- One-state nondeterministic Büchi automaton (`NBA`) over `Bool` accepting all infinite binary
words (`cantorBuchi.accept = Set.univ`). -/
@[expose] public def cantorBuchi : NBA Bool Unit where
  step := fun _ _ ↦ Set.univ
  start := Set.univ
  accept := Set.univ

/-- Digit valuation for the middle-thirds Cantor system: `false ↦ 0`, `true ↦ 2`. -/
@[expose] public def cantorDigitVal (b : Bool) : ℝ :=
  if b then 2 else 0

private lemma cantorBuchi_isIrreducible : cantorBuchi.adjacencyMatrix.IsIrreducible := by
  have hnn : ∀ i j : Unit, 0 ≤ cantorBuchi.adjacencyMatrix i j :=
    fun i j ↦ cantorBuchi.adjacencyMatrix_nonneg i j
  rw [Matrix.isIrreducible_iff_forall_hasAccess hnn]
  intro i j
  refine ⟨1, le_rfl, ?_⟩
  rw [pow_one, cantorBuchi.adjacencyMatrix_pos_iff]
  exact ⟨false, by simp [cantorBuchi]⟩

private lemma cantorBuchi_spectralRadius_toReal :
    (spectralRadius ℂ (cantorBuchi.adjacencyMatrix.map Complex.ofReal)).toReal = 2 := by
  have hspec : spectralRadius ℂ (cantorBuchi.adjacencyMatrix.map Complex.ofReal) =
      ENNReal.ofReal 2 := by
    refine Matrix.spectralRadius_eq_perronRoot cantorBuchi_isIrreducible (fun _ ↦ one_pos) ?_
    ext ⟨⟩
    have hnc : ({a : Bool | () ∈ cantorBuchi.step () a}.ncard : ℝ) = 2 := by
      have huniv : {a : Bool | () ∈ cantorBuchi.step () a} = Set.univ := by
        ext a; simp [cantorBuchi]
      rw [huniv, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_bool]
      norm_num
    simp [Matrix.mulVec, dotProduct, NBA.adjacencyMatrix_apply, hnc]
  rw [hspec, ENNReal.toReal_ofReal (by norm_num)]

/-- **Positive witness**: the middle-thirds Cantor system modeled via `radixSimilarityBranch 3
cantorDigitVal` and `cantorBuchi` has Hausdorff dimension `log 2 / log 3`. -/
public theorem dimH_cantorBuchi_eq :
    dimH (homCodingMap (radixSimilarityBranch (3 : ℝ) cantorDigitVal) ''
        cantorBuchi.language) =
      ENNReal.ofReal (Real.log 2 / Real.log 3) := by
  have hβ : (1 : ℝ) < |3| := by norm_num
  have hr₀ : (0 : ℝ) < ‖(3 : ℝ)‖⁻¹ := by norm_num
  have hr₁ : ‖(3 : ℝ)‖⁻¹ < 1 := by norm_num
  have hΦ : ∀ a : Bool,
      IsContractingSimilarity ‖(3 : ℝ)‖⁻¹ (radixSimilarityBranch (3 : ℝ) cantorDigitVal a) :=
    fun a ↦ isContractingSimilarity_radixSimilarityBranch
      (by norm_num : (1 : ℝ) < ‖(3 : ℝ)‖) cantorDigitVal a
  have hinj : ∀ m : ℕ, Function.Injective fun u : Fin m → Bool ↦
      ∑ k : Fin m, cantorDigitVal (u k) * (3 : ℝ) ^ (m - 1 - (k : ℕ)) := by
    intro m u₁ u₂ heq
    have hZ : ∑ k : Fin m, (if u₁ k then (2 : ℤ) else 0) * 3 ^ (m - 1 - (k : ℕ)) =
        ∑ k : Fin m, (if u₂ k then (2 : ℤ) else 0) * 3 ^ (m - 1 - (k : ℕ)) := by
      exact_mod_cast (by simpa [cantorDigitVal] using heq :
        ∑ k : Fin m, ((if u₁ k then (2 : ℤ) else 0) : ℝ) * ((3 : ℤ) : ℝ) ^ (m - 1 - (k : ℕ)) =
          ∑ k : Fin m, ((if u₂ k then (2 : ℤ) else 0) : ℝ) * ((3 : ℤ) : ℝ) ^ (m - 1 - (k : ℕ)))
    have hcoeff : ∀ k : Fin m, u₁ k = u₂ k := by
      suffices h : ∀ n : ℕ, ∀ a b : Fin n → Bool,
          ∑ k : Fin n, (if a k then (2 : ℤ) else 0) * 3 ^ (n - 1 - (k : ℕ)) =
            ∑ k : Fin n, (if b k then (2 : ℤ) else 0) * 3 ^ (n - 1 - (k : ℕ)) → a = b by
        exact fun k ↦ congrFun (h m u₁ u₂ hZ) k
      intro n
      induction n with
      | zero => intro a b _; exact Subsingleton.elim a b
      | succ n ih =>
        intro a b hab
        have hsplit (f : Fin (n + 1) → Bool) :
            ∑ k : Fin (n + 1), (if f k then (2 : ℤ) else 0) * 3 ^ (n + 1 - 1 - (k : ℕ)) =
              (∑ k : Fin n, (if f k.castSucc then (2 : ℤ) else 0) * 3 ^ (n - 1 - (k : ℕ))) * 3 +
                (if f (Fin.last n) then (2 : ℤ) else 0) := by
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.val_last, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one,
            Fin.val_castSucc]
          congr 1
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hk : n - (k : ℕ) = (n - 1 - (k : ℕ)) + 1 := by omega
          rw [hk, pow_succ]
          ring
        rw [hsplit a, hsplit b] at hab
        have hmod : (if a (Fin.last n) then (2 : ℤ) else 0) % 3 =
            (if b (Fin.last n) then (2 : ℤ) else 0) % 3 := by
          have := congrArg (· % 3) hab
          simpa [Int.add_emod, Int.mul_emod] using this
        have hlast : a (Fin.last n) = b (Fin.last n) := by
          cases ha : a (Fin.last n) <;> cases hb : b (Fin.last n) <;> simp_all
        have htail_sum :
            ∑ k : Fin n, (if a k.castSucc then (2 : ℤ) else 0) * 3 ^ (n - 1 - (k : ℕ)) =
              ∑ k : Fin n, (if b k.castSucc then (2 : ℤ) else 0) * 3 ^ (n - 1 - (k : ℕ)) := by
          rw [hlast] at hab
          omega
        have htail := ih (fun k ↦ a k.castSucc) (fun k ↦ b k.castSucc) htail_sum
        ext k
        refine Fin.lastCases hlast (fun j ↦ congrFun htail j) k
    exact funext hcoeff
  have hmult : HasBoundedWalkHitMultiplicity
      (radixSimilarityBranch (3 : ℝ) cantorDigitVal) ‖(3 : ℝ)‖⁻¹ cantorBuchi := by
    rw [Real.norm_eq_abs]
    refine hasBoundedWalkHitMultiplicity_real_int cantorBuchi hβ cantorDigitVal ⟨3, rfl⟩
      (fun d ↦ by cases d <;> [exact ⟨0, by simp [cantorDigitVal]⟩;
        exact ⟨2, by simp [cantorDigitVal]⟩]) hinj ⟨1, fun q₀ m u ↦ ?_⟩
    let S := {p : Fin (m + 1) → Unit | p 0 = q₀ ∧
      ∀ k : Fin m, (p k.succ : Unit) ∈ cantorBuchi.step (p k.castSucc) (u k)}
    have hsub : S.Subsingleton := fun _ _ _ _ ↦ Subsingleton.elim _ _
    exact (Set.toFinite S).cast_ncard_eq ▸
      Nat.cast_le.mpr ((Set.ncard_le_one (Set.toFinite S)).mpr hsub)
  have hacc : cantorBuchi.accept = Set.univ := rfl
  have heq := dimH_language_eq_of_isIrreducible hr₀ hr₁ hΦ hacc ⟨(), by simp [cantorBuchi]⟩
    cantorBuchi_isIrreducible hmult
  rw [cantorBuchi_spectralRadius_toReal, Real.norm_eq_abs,
    show (|(3 : ℝ)| : ℝ) = 3 by norm_num, one_div, inv_inv] at heq
  exact heq

/-- **Sharpness counterexample**: a one-state irreducible automaton over `Bool` where both
branches collapse to `x ↦ x / 3` (`cantorBuchi` with `val := fun _ ↦ 0`). This violates
`HasBoundedWalkHitMultiplicity` at ratio `1 / 3`, and while the spectral radius is `2` (giving
`log 2 / log 3 > 0`), the actual limit set is `{0}` of Hausdorff dimension `0`. -/
public theorem dimH_collapsedBuchi_ne :
    ¬ HasBoundedWalkHitMultiplicity
        (radixSimilarityBranch (3 : ℝ) (fun _ : Bool ↦ (0 : ℝ))) (1 / 3) cantorBuchi ∧
      (spectralRadius ℂ (cantorBuchi.adjacencyMatrix.map Complex.ofReal)).toReal = 2 ∧
      dimH (homCodingMap (radixSimilarityBranch (3 : ℝ) (fun _ : Bool ↦ (0 : ℝ))) ''
          cantorBuchi.language) = 0 ∧
      dimH (homCodingMap (radixSimilarityBranch (3 : ℝ) (fun _ : Bool ↦ (0 : ℝ))) ''
          cantorBuchi.language) ≠
        ENNReal.ofReal (Real.log
          (spectralRadius ℂ (cantorBuchi.adjacencyMatrix.map Complex.ofReal)).toReal /
          Real.log 3) := by
  have hnot_mult : ¬ HasBoundedWalkHitMultiplicity
      (radixSimilarityBranch (3 : ℝ) (fun _ : Bool ↦ (0 : ℝ))) (1 / 3) cantorBuchi := by
    rintro ⟨L, hL⟩
    let W := {walk : (Fin (L + 1 + 1) → Unit) × (Fin (L + 1) → Bool) |
      walk.1 0 = () ∧
      (∀ k : Fin (L + 1), walk.1 k.succ ∈ cantorBuchi.step (walk.1 k.castSucc) (walk.2 k)) ∧
      ∃ w : ℕ → Bool, (∀ k : Fin (L + 1), w k = walk.2 k) ∧
        dist (homCodingMap (radixSimilarityBranch (3 : ℝ) (fun _ : Bool ↦ (0 : ℝ))) w) 0 ≤
          (1 / 3 : ℝ) ^ (L + 1) / (1 / 3)}
    have hW_le : W.ncard ≤ L :=
      Set.ncard_def W ▸ ENat.toNat_le_of_le_natCast (hL () (L + 1) 0)
    have hW_univ : W = Set.univ := by
      ext walk
      refine ⟨fun _ ↦ mem_univ _, fun _ ↦ ⟨rfl, fun _ ↦ by simp [cantorBuchi],
        fun n ↦ if h : n < L + 1 then walk.2 ⟨n, h⟩ else false, fun k ↦ by simp [k.2], ?_⟩⟩
      have hts := (homCodingMap_radixSimilarityBranch_eq_tsum
        (by norm_num : (1 : ℝ) < ‖(3 : ℝ)‖) (fun _ : Bool ↦ (0 : ℝ))
        (fun n ↦ if h : n < L + 1 then walk.2 ⟨n, h⟩ else false)).2
      rw [hts, show (∑' _ : ℕ, (0 : ℝ) / (3 : ℝ) ^ (_ + 1)) = 0 by simp, dist_self]
      positivity
    rw [hW_univ, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fun,
      Fintype.card_unit, one_pow, one_mul, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin] at hW_le
    have hlt : L + 1 < 2 ^ (L + 1) := Nat.lt_two_pow_self
    omega
  have himg : homCodingMap (radixSimilarityBranch (3 : ℝ) (fun _ : Bool ↦ (0 : ℝ))) ''
      cantorBuchi.language = {(0 : ℝ)} := by
    ext x
    simp only [mem_image, mem_singleton_iff]
    constructor
    · rintro ⟨w, _, rfl⟩
      have hts := (homCodingMap_radixSimilarityBranch_eq_tsum
        (by norm_num : (1 : ℝ) < ‖(3 : ℝ)‖) (fun _ : Bool ↦ (0 : ℝ)) w).2
      simp [hts]
    · rintro rfl
      refine ⟨fun _ ↦ false, ⟨(), by simp [cantorBuchi], fun _ ↦ (),
        ⟨rfl, fun _ ↦ by simp [cantorBuchi]⟩,
        NBA.isAcceptingRun_of_accept_eq_univ rfl _⟩, ?_⟩
      have hts := (homCodingMap_radixSimilarityBranch_eq_tsum
        (by norm_num : (1 : ℝ) < ‖(3 : ℝ)‖) (fun _ : Bool ↦ (0 : ℝ)) (fun _ ↦ false)).2
      simp [hts]
  have hdim0 : dimH (homCodingMap (radixSimilarityBranch (3 : ℝ) (fun _ : Bool ↦ (0 : ℝ))) ''
      cantorBuchi.language) = 0 := by
    rw [himg, dimH_singleton]
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (Real.log 2 / Real.log 3) :=
    ENNReal.ofReal_pos.mpr (div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num)))
  refine ⟨hnot_mult, cantorBuchi_spectralRadius_toReal, hdim0, ?_⟩
  rw [hdim0, cantorBuchi_spectralRadius_toReal]
  exact hpos.ne

end Dynamics
