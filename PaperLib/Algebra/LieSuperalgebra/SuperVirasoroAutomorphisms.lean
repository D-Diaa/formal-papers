module

public import PaperLib.Algebra.LieSuperalgebra.SuperVirasoro
public import PaperLib.Algebra.LieSuperalgebra.LocalMaps
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Automorphisms of the N = 1 Super Virasoro Lie Superalgebras

Constructs explicit graded automorphisms of `LieSuperalgebra.SuperVirasoro K s` (`ramondAut` and
`neveuSchwarzAut`), classifies all `SuperEquiv` automorphisms over characteristic-zero fields
(together with the square-root parametrization over algebraically closed fields), establishes
ungraded bracket-equivalence rigidity (`superEquivOfBracketEquiv`), and proves nontriviality of
the parity automorphism.
-/

public section

namespace LieSuperalgebra
open Superalgebra

namespace SuperVirasoro
open PaperLib.LieSuperalgebra PaperLib.LieSuperalgebra.SuperVirasoro

/-! ### 1. Explicit Automorphisms of `SuperVirasoro K s` -/

section ExplicitAutomorphisms

private def twistOddIdx (s : Sector) (ε : ℤˣ) (i : ℤ) : ℤ :=
  match s with
  | .ramond => (ε : ℤ) * i
  | .neveuSchwarz => if ε = 1 then i else -i - 1

private lemma twistOddIdx_ramond (ε : ℤˣ) (i : ℤ) :
    twistOddIdx .ramond ε i = (ε : ℤ) * i := rfl

private lemma twistOddIdx_neveuSchwarz (ε : ℤˣ) (i : ℤ) :
    twistOddIdx .neveuSchwarz ε i = if ε = 1 then i else -i - 1 := rfl

private lemma twistOddIdx_involutive (s : Sector) (ε : ℤˣ) (i : ℤ) :
    twistOddIdx s ε (twistOddIdx s ε i) = i := by
  cases s <;> rcases Int.units_eq_one_or ε with rfl | rfl <;> simp [twistOddIdx]

private lemma twistOddIdx_add (s : Sector) (ε : ℤˣ) (m i : ℤ) :
    twistOddIdx s ε (m + i) = (ε : ℤ) * m + twistOddIdx s ε i := by
  cases s with
  | ramond => simp [twistOddIdx, mul_add]
  | neveuSchwarz => rcases Int.units_eq_one_or ε with rfl | rfl <;> simp [twistOddIdx]; omega

private lemma twistOddIdx_add_twiceShift (s : Sector) (ε : ℤˣ) (i j : ℤ) :
    twistOddIdx s ε i + twistOddIdx s ε j + s.twiceShift =
      (ε : ℤ) * (i + j + s.twiceShift) := by
  cases s with
  | ramond => simp [twistOddIdx, mul_add]
  | neveuSchwarz => rcases Int.units_eq_one_or ε with rfl | rfl <;> simp [twistOddIdx]; omega

private lemma oddIndex_twistOddIdx (s : Sector) (ε : ℤˣ) (i : ℤ) :
    s.oddIndex (twistOddIdx s ε i) = (ε : ℚ) * s.oddIndex i := by
  cases s with
  | ramond => simp [twistOddIdx]
  | neveuSchwarz => rcases Int.units_eq_one_or ε with rfl | rfl <;> simp [twistOddIdx]; ring

private lemma oddCentralCoeff_twistOddIdx (s : Sector) (ε : ℤˣ) (i : ℤ) :
    oddCentralCoeff s (twistOddIdx s ε i) = oddCentralCoeff s i := by
  rw [oddCentralCoeff_def, oddCentralCoeff_def, oddIndex_twistOddIdx]
  rcases Int.units_eq_one_or ε with rfl | rfl <;> simp

private lemma units_int_cast_sq {K : Type*} [CommRing K] (ε : ℤˣ) :
    ((ε : ℤ) : K) * ((ε : ℤ) : K) = 1 := by
  rcases Int.units_eq_one_or ε with rfl | rfl <;> simp

private lemma units_inv_sq_of_sq_eq {K : Type*} [CommRing K] {ε : ℤˣ} {δ : Kˣ}
    (hδ : (δ : K) ^ 2 = ((ε : ℤ) : K)) :
    ((δ⁻¹ : Kˣ) : K) ^ 2 = ((ε : ℤ) : K) := by
  have hinv : ((δ⁻¹ : Kˣ) : K) * (δ : K) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  calc
    ((δ⁻¹ : Kˣ) : K) ^ 2 = ((δ⁻¹ : Kˣ) : K) ^ 2 * ((δ : K) ^ 2 * ((ε : ℤ) : K)) := by
      rw [hδ, units_int_cast_sq, mul_one]
    _ = (((δ⁻¹ : Kˣ) : K) * (δ : K)) ^ 2 * ((ε : ℤ) : K) := by ring
    _ = ((ε : ℤ) : K) := by rw [hinv, one_pow, one_mul]

private lemma units_zpow_mul_zpow {K : Type*} [CommRing K] (a : Kˣ) (m n : ℤ) :
    ((a ^ m : Kˣ) : K) * ((a ^ n : Kˣ) : K) = ((a ^ (m + n) : Kˣ) : K) := by
  rw [← Units.val_mul, ← zpow_add]

private lemma centralCoeff_units_mul (ε : ℤˣ) (m : ℤ) :
    LieAlgebra.Virasoro.centralCoeff ((ε : ℤ) * m) =
      (ε : ℚ) * LieAlgebra.Virasoro.centralCoeff m := by
  rcases Int.units_eq_one_or ε with rfl | rfl <;> simp [LieAlgebra.Virasoro.centralCoeff_neg]

private lemma map_mem_grading_of_generators {K : Type*} [CommRing K] {s : Sector}
    (f : SuperVirasoro K s →ₗ[K] SuperVirasoro K s)
    (hL : ∀ m : ℤ, f (L K s m) ∈ grading K s 0)
    (hC : f (C K s) ∈ grading K s 0)
    (hG : ∀ i : ℤ, f (G K s i) ∈ grading K s 1)
    {i : ZMod 2} {x : SuperVirasoro K s} (hx : x ∈ grading K s i) :
    f x ∈ grading K s i := by
  rcases eq_zero_or_eq_one i with rfl | rfl
  · rw [eq_sum x, mem_grading_zero_iff.mp hx, Finsupp.sum_zero_index, add_zero, Finsupp.sum,
      map_add, map_sum, map_smul]
    exact add_mem (sum_mem fun m _ ↦ by rw [map_smul]; exact Submodule.smul_mem _ _ (hL m))
      (Submodule.smul_mem _ _ hC)
  · rw [eq_sum x, mem_grading_one_iff.mp hx, LieAlgebra.Virasoro.zero_mode, neg_zero,
      Finsupp.sum_zero_index, LieAlgebra.Virasoro.zero_central, zero_smul, add_zero, zero_add,
      Finsupp.sum, map_sum]
    exact sum_mem fun j _ ↦ by rw [map_smul]; exact Submodule.smul_mem _ _ (hG j)

private lemma map_bracket_of_generators {K : Type*} [CommRing K] [Algebra ℚ K] {s : Sector}
    (f : SuperVirasoro K s →ₗ[K] SuperVirasoro K s)
    (hLL : ∀ m n : ℤ,
      f (bracket (grading K s) (L K s m) (L K s n)) =
        bracket (grading K s) (f (L K s m)) (f (L K s n)))
    (hLG : ∀ m i : ℤ,
      f (bracket (grading K s) (L K s m) (G K s i)) =
        bracket (grading K s) (f (L K s m)) (f (G K s i)))
    (hGG : ∀ i j : ℤ,
      f (bracket (grading K s) (G K s i) (G K s j)) =
        bracket (grading K s) (f (G K s i)) (f (G K s j)))
    (hC : ∃ c : K, f (C K s) = c • C K s) (hL0 : ∀ m : ℤ, f (L K s m) ∈ grading K s 0)
    (x y : SuperVirasoro K s) :
    f (bracket (grading K s) x y) = bracket (grading K s) (f x) (f y) := by
  obtain ⟨c, hc⟩ := hC
  have hCL (w : SuperVirasoro K s) :
      f (bracket (grading K s) (C K s) w) = bracket (grading K s) (f (C K s)) (f w) := by
    rw [bracket_C_left, map_zero, hc, map_smul, LinearMap.smul_apply, bracket_C_left, smul_zero]
  have hCR (w : SuperVirasoro K s) :
      f (bracket (grading K s) w (C K s)) = bracket (grading K s) (f w) (f (C K s)) := by
    rw [bracket_C_right, map_zero, hc, map_smul, bracket_C_right, smul_zero]
  have hGL (i m : ℤ) :
      f (bracket (grading K s) (G K s i) (L K s m)) =
        bracket (grading K s) (f (G K s i)) (f (L K s m)) := by
    rw [bracket_skew_of_mem_zero_right _ _ (L_mem_grading_zero m),
      bracket_skew_of_mem_zero_right _ _ (hL0 m), map_neg, hLG]
  let lhs := LinearMap.llcomp K _ _ _ f ∘ₗ bracket (grading K s)
  let rhs : SuperVirasoro K s →ₗ[K] SuperVirasoro K s →ₗ[K] SuperVirasoro K s :=
    LinearMap.mk₂ K (fun u v ↦ bracket (grading K s) (f u) (f v))
      (fun _ _ _ ↦ by simp [map_add]) (fun _ _ _ ↦ by simp [map_smul])
      (fun _ _ _ ↦ by simp [map_add]) (fun _ _ _ ↦ by simp [map_smul])
  suffices h : lhs = rhs from LinearMap.congr_fun (LinearMap.congr_fun h x) y
  refine linearMap_ext (fun m ↦ linearMap_ext (hLL m) (hCR _) (hLG m))
    (linearMap_ext (fun _ ↦ hCL _) (hCL _) (fun _ ↦ hCL _))
    (fun i ↦ linearMap_ext (hGL i) (hCR _) (hGG i))

private noncomputable def sectorAutLinearMap (K : Type*) [CommRing K] (s : Sector)
    (ε : ℤˣ) (a d₀ : Kˣ) : SuperVirasoro K s →ₗ[K] SuperVirasoro K s :=
  let g : Option ℤ ⊕ ℤ → SuperVirasoro K s := fun
    | Sum.inl (some m) => ((ε : ℤ) : K) • ((a ^ m : Kˣ) : K) • L K s ((ε : ℤ) * m)
    | Sum.inl none => ((ε : ℤ) : K) • C K s
    | Sum.inr i => (d₀ : K) • ((a ^ i : Kˣ) : K) • G K s (twistOddIdx s ε i)
  (Finsupp.linearCombination K g).comp (basis K s).repr.toLinearMap

private lemma sectorAutLinearMap_L (K : Type*) [CommRing K] (s : Sector) (ε : ℤˣ) (a d₀ : Kˣ)
    (m : ℤ) :
    sectorAutLinearMap K s ε a d₀ (L K s m) =
      ((ε : ℤ) : K) • ((a ^ m : Kˣ) : K) • L K s ((ε : ℤ) * m) := by
  simp [sectorAutLinearMap, ← basis_inl_some]

private lemma sectorAutLinearMap_C (K : Type*) [CommRing K] (s : Sector) (ε : ℤˣ) (a d₀ : Kˣ) :
    sectorAutLinearMap K s ε a d₀ (C K s) = ((ε : ℤ) : K) • C K s := by
  simp [sectorAutLinearMap, ← basis_inl_none]

private lemma sectorAutLinearMap_G (K : Type*) [CommRing K] (s : Sector) (ε : ℤˣ) (a d₀ : Kˣ)
    (i : ℤ) :
    sectorAutLinearMap K s ε a d₀ (G K s i) =
      (d₀ : K) • ((a ^ i : Kˣ) : K) • G K s (twistOddIdx s ε i) := by
  simp [sectorAutLinearMap, ← basis_inr]

private lemma sectorAut_inv_sq {K : Type*} [CommRing K] {s : Sector} {ε : ℤˣ} {a d₀ : Kˣ}
    (hd₀ : (d₀ : K) ^ 2 = ((ε : ℤ) : K) * ((a ^ s.twiceShift : Kˣ) : K)) :
    ((if ε = 1 then d₀⁻¹ else -d₀ : Kˣ) : K) ^ 2 =
      ((ε : ℤ) : K) * (((a ^ (-(ε : ℤ))) ^ s.twiceShift : Kˣ) : K) := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · simp only [↓reduceIte, Units.val_one, Int.cast_one, one_mul] at hd₀ ⊢
    have hda : d₀ ^ 2 = a ^ s.twiceShift := Units.val_inj.mp (by simpa using hd₀)
    have hinv : (d₀⁻¹) ^ 2 = (a ^ (-1 : ℤ)) ^ s.twiceShift := by
      rw [inv_pow, hda, ← zpow_neg_one, ← zpow_mul, ← zpow_mul, mul_comm]
    simpa using congrArg (Units.val : Kˣ → K) hinv
  · simp only [show (-1 : ℤˣ) ≠ 1 by decide, ↓reduceIte, Units.val_neg, neg_sq,
      Units.val_one, Int.cast_neg, Int.cast_one, neg_neg, zpow_one] at hd₀ ⊢
    exact hd₀

private lemma sectorAutLinearMap_comp_inv (K : Type*) [CommRing K] (s : Sector) (ε : ℤˣ)
    (a d₀ : Kˣ) (hd₀ : (d₀ : K) ^ 2 = ((ε : ℤ) : K) * ((a ^ s.twiceShift : Kˣ) : K)) :
    (sectorAutLinearMap K s ε (a ^ (-(ε : ℤ))) (if ε = 1 then d₀⁻¹ else -d₀)).comp
      (sectorAutLinearMap K s ε a d₀) = LinearMap.id := by
  refine linearMap_ext (fun m ↦ ?_) ?_ (fun i ↦ ?_)
  · simp only [LinearMap.comp_apply, LinearMap.id_apply, sectorAutLinearMap_L, map_smul,
      smul_smul]
    have hmul : (ε : ℤ) * ((ε : ℤ) * m) = m := by
      rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
    have hpow : ((a ^ m : Kˣ) : K) *
        (((a ^ (-(ε : ℤ)) : Kˣ) ^ ((ε : ℤ) * m) : Kˣ) : K) = 1 := by
      rw [← zpow_mul, units_zpow_mul_zpow, show m + -(ε : ℤ) * ((ε : ℤ) * m) = 0 by
        rcases Int.units_eq_one_or ε with rfl | rfl <;> simp, zpow_zero, Units.val_one]
    rw [hmul, show ((ε : ℤ) : K) * ((a ^ m : Kˣ) : K) *
        (((ε : ℤ) : K) * (((a ^ (-(ε : ℤ)) : Kˣ) ^ ((ε : ℤ) * m) : Kˣ) : K)) =
        (((ε : ℤ) : K) * ((ε : ℤ) : K)) * (((a ^ m : Kˣ) : K) *
          (((a ^ (-(ε : ℤ)) : Kˣ) ^ ((ε : ℤ) * m) : Kˣ) : K)) by ring,
      units_int_cast_sq, hpow, one_mul, one_smul]
  · simp only [LinearMap.comp_apply, LinearMap.id_apply, sectorAutLinearMap_C, map_smul,
      smul_smul, units_int_cast_sq, one_smul]
  · simp only [LinearMap.comp_apply, LinearMap.id_apply, sectorAutLinearMap_G, map_smul,
      smul_smul, twistOddIdx_involutive]
    suffices hc : (d₀ : K) * ((a ^ i : Kˣ) : K) *
        (((if ε = 1 then d₀⁻¹ else -d₀ : Kˣ) : K) *
          (((a ^ (-(ε : ℤ)) : Kˣ) ^ twistOddIdx s ε i : Kˣ) : K)) = 1 by rw [hc, one_smul]
    rcases Int.units_eq_one_or ε with rfl | rfl
    · have hidx : twistOddIdx s 1 i = i := by cases s <;> simp [twistOddIdx]
      simp only [↓reduceIte, Units.val_one, hidx, ← zpow_mul]
      rw [show (d₀ : K) * ((a ^ i : Kˣ) : K) * (((d₀⁻¹ : Kˣ) : K) * ((a ^ (-1 * i) : Kˣ) : K)) =
          ((d₀ : K) * ((d₀⁻¹ : Kˣ) : K)) * (((a ^ i : Kˣ) : K) * ((a ^ (-1 * i) : Kˣ) : K)) by
        ring, ← Units.val_mul, mul_inv_cancel, Units.val_one, units_zpow_mul_zpow,
        show i + -1 * i = 0 by omega, zpow_zero, Units.val_one, mul_one]
    · have hidx : i + twistOddIdx s (-1) i = -s.twiceShift := by
        cases s <;> simp [twistOddIdx]; omega
      simp only [show (-1 : ℤˣ) ≠ 1 by decide, ↓reduceIte, Units.val_neg, Units.val_one,
        Int.cast_neg, Int.cast_one, neg_neg, zpow_one] at hd₀ ⊢
      rw [show (d₀ : K) * ((a ^ i : Kˣ) : K) *
            (-(d₀ : K) * ((a ^ twistOddIdx s (-1) i : Kˣ) : K)) =
          -((d₀ : K) ^ 2) * (((a ^ i : Kˣ) : K) * ((a ^ twistOddIdx s (-1) i : Kˣ) : K)) by ring,
        hd₀, ← neg_mul, neg_neg, one_mul, units_zpow_mul_zpow, hidx, units_zpow_mul_zpow,
        add_neg_cancel, zpow_zero, Units.val_one]

private lemma sectorAutLinearMap_comp_inv_right (K : Type*) [CommRing K] (s : Sector)
    (ε : ℤˣ) (a d₀ : Kˣ) (hd₀ : (d₀ : K) ^ 2 = ((ε : ℤ) : K) * ((a ^ s.twiceShift : Kˣ) : K)) :
    (sectorAutLinearMap K s ε a d₀).comp
      (sectorAutLinearMap K s ε (a ^ (-(ε : ℤ))) (if ε = 1 then d₀⁻¹ else -d₀)) =
        LinearMap.id := by
  have hinv := sectorAutLinearMap_comp_inv K s ε (a ^ (-(ε : ℤ)))
    (if ε = 1 then d₀⁻¹ else -d₀) (sectorAut_inv_sq hd₀)
  have ha : (a ^ (-(ε : ℤ))) ^ (-(ε : ℤ)) = a := by
    rw [← zpow_mul]; rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
  have hd : (if ε = 1 then (if ε = 1 then d₀⁻¹ else -d₀)⁻¹ else
      -(if ε = 1 then d₀⁻¹ else -d₀)) = d₀ := by
    rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
  rwa [ha, hd] at hinv

private lemma sectorAutLinearMap_map_bracket (K : Type*) [CommRing K] [Algebra ℚ K] (s : Sector)
    (ε : ℤˣ) (a d₀ : Kˣ) (hd₀ : (d₀ : K) ^ 2 = ((ε : ℤ) : K) * ((a ^ s.twiceShift : Kˣ) : K))
    (x y : SuperVirasoro K s) :
    sectorAutLinearMap K s ε a d₀ (bracket (grading K s) x y) =
      bracket (grading K s) (sectorAutLinearMap K s ε a d₀ x)
        (sectorAutLinearMap K s ε a d₀ y) := by
  refine map_bracket_of_generators (sectorAutLinearMap K s ε a d₀) (fun m n ↦ ?_) (fun m i ↦ ?_)
    (fun i j ↦ ?_) ⟨((ε : ℤ) : K), sectorAutLinearMap_C K s ε a d₀⟩ (fun m ↦ by
      rw [sectorAutLinearMap_L]; exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _
        (L_mem_grading_zero _))) x y
  · have hsum : (ε : ℤ) * m + (ε : ℤ) * n = 0 ↔ m + n = 0 := by
      rcases Int.units_eq_one_or ε with rfl | rfl
      · simp
      · simp only [Units.val_neg, Units.val_one, neg_mul]; constructor <;> intro h <;> omega
    have hmul : (ε : ℤ) * m + (ε : ℤ) * n = (ε : ℤ) * (m + n) := by ring
    have ha : ((a ^ n : Kˣ) : K) * ((a ^ m : Kˣ) : K) = ((a ^ (m + n) : Kˣ) : K) := by
      rw [units_zpow_mul_zpow, add_comm]
    simp only [bracket_L_L, map_add, sectorAutLinearMap_L, map_smul,
      LinearMap.smul_apply, smul_add, smul_smul, ← Int.cast_smul_eq_zsmul K, hmul]
    congr 1
    · congr 1
      rw [← ha]
      rcases Int.units_eq_one_or ε with rfl | rfl <;> simp <;> ring
    · by_cases h1 : m + n = 0
      · have h2 : (ε : ℤ) * (m + n) = 0 := by rw [h1, mul_zero]
        rw [h1, zpow_zero, Units.val_one] at ha
        simp only [eq_true h1, eq_true h2, ↓reduceIte, map_smul, sectorAutLinearMap_C, smul_smul,
          centralCoeff_units_mul, map_mul, map_intCast]
        congr 1
        calc algebraMap ℚ K (LieAlgebra.Virasoro.centralCoeff m) * ((ε : ℤ) : K)
            = (((ε : ℤ) : K) * ((ε : ℤ) : K)) * ((ε : ℤ) : K) *
                algebraMap ℚ K (LieAlgebra.Virasoro.centralCoeff m) := by
              rw [units_int_cast_sq, one_mul, mul_comm]
          _ = ((ε : ℤ) : K) * ((a ^ n : Kˣ) : K) * (((ε : ℤ) : K) * ((a ^ m : Kˣ) : K)) *
                (((ε : ℤ) : K) * algebraMap ℚ K (LieAlgebra.Virasoro.centralCoeff m)) := by
              rw [show ((ε : ℤ) : K) * ((a ^ n : Kˣ) : K) * (((ε : ℤ) : K) * ((a ^ m : Kˣ) : K)) =
                  (((ε : ℤ) : K) * ((ε : ℤ) : K)) * (((a ^ n : Kˣ) : K) * ((a ^ m : Kˣ) : K)) by
                ring, ha, mul_one]; ring
      · have h2 : (ε : ℤ) * (m + n) ≠ 0 := fun h ↦ h1 (hsum.mp (hmul.trans h))
        simp [h1, h2]
  · have ha : ((a ^ i : Kˣ) : K) * ((a ^ m : Kˣ) : K) = ((a ^ (m + i) : Kˣ) : K) := by
      rw [units_zpow_mul_zpow, add_comm]
    simp only [bracket_L_G, map_smul, LinearMap.smul_apply, sectorAutLinearMap_G,
      sectorAutLinearMap_L, smul_smul, (twistOddIdx_add s ε m i).symm, oddIndex_twistOddIdx,
      show ((((ε : ℤ) * m : ℤ) : ℚ) / 2 - (ε : ℚ) * s.oddIndex i) =
        (ε : ℚ) * ((m : ℚ) / 2 - s.oddIndex i) by push_cast; ring, map_mul, map_intCast]
    congr 1
    rw [← ha]
    calc algebraMap ℚ K ((m : ℚ) / 2 - s.oddIndex i) *
          ((d₀ : K) * (((a ^ i : Kˣ) : K) * ((a ^ m : Kˣ) : K)))
        = (((ε : ℤ) : K) * ((ε : ℤ) : K)) * algebraMap ℚ K ((m : ℚ) / 2 - s.oddIndex i) *
            ((d₀ : K) * (((a ^ i : Kˣ) : K) * ((a ^ m : Kˣ) : K))) := by
          rw [units_int_cast_sq, one_mul]
      _ = (d₀ : K) * ((a ^ i : Kˣ) : K) * (((ε : ℤ) : K) * ((a ^ m : Kˣ) : K) *
            (((ε : ℤ) : K) * algebraMap ℚ K ((m : ℚ) / 2 - s.oddIndex i))) := by ring
  · have hmul : twistOddIdx s ε i + twistOddIdx s ε j + s.twiceShift =
        (ε : ℤ) * (i + j + s.twiceShift) := twistOddIdx_add_twiceShift s ε i j
    have hsum : (ε : ℤ) * (i + j + s.twiceShift) = 0 ↔ i + j + s.twiceShift = 0 := by
      rcases Int.units_eq_one_or ε with rfl | rfl
      · simp
      · simp only [Units.val_neg, Units.val_one, neg_mul]; constructor <;> intro h <;> omega
    have ha : ((a ^ j : Kˣ) : K) * ((a ^ i : Kˣ) : K) * ((a ^ s.twiceShift : Kˣ) : K) =
        ((a ^ (i + j + s.twiceShift) : Kˣ) : K) := by
      rw [units_zpow_mul_zpow, units_zpow_mul_zpow]; congr 2; omega
    have hd2 : (d₀ : K) * (d₀ : K) = ((ε : ℤ) : K) * ((a ^ s.twiceShift : Kˣ) : K) := by
      rw [← sq, hd₀]
    simp only [bracket_G_G, map_add, map_smul, LinearMap.smul_apply, sectorAutLinearMap_L,
      sectorAutLinearMap_G, smul_add, smul_smul, hmul]
    congr 1
    · congr 1
      rw [show (d₀ : K) * ((a ^ j : Kˣ) : K) * ((d₀ : K) * ((a ^ i : Kˣ) : K) * 2) =
          2 * (((d₀ : K) * (d₀ : K)) * (((a ^ j : Kˣ) : K) * ((a ^ i : Kˣ) : K))) by ring,
        hd2, ← ha]
      ring
    · by_cases h1 : i + j + s.twiceShift = 0
      · have h2 : (ε : ℤ) * (i + j + s.twiceShift) = 0 := by rw [h1, mul_zero]
        rw [h1, zpow_zero, Units.val_one] at ha
        simp only [eq_true h1, eq_true h2, ↓reduceIte, map_smul, sectorAutLinearMap_C, smul_smul,
          oddCentralCoeff_twistOddIdx]
        congr 1
        calc algebraMap ℚ K (oddCentralCoeff s i) * ((ε : ℤ) : K)
            = ((ε : ℤ) : K) * (((a ^ j : Kˣ) : K) * ((a ^ i : Kˣ) : K) *
                ((a ^ s.twiceShift : Kˣ) : K)) * algebraMap ℚ K (oddCentralCoeff s i) := by
              rw [ha, mul_one, mul_comm]
          _ = (((d₀ : K) * (d₀ : K)) * (((a ^ j : Kˣ) : K) * ((a ^ i : Kˣ) : K))) *
                algebraMap ℚ K (oddCentralCoeff s i) := by rw [hd2]; ring
          _ = (d₀ : K) * ((a ^ j : Kˣ) : K) * ((d₀ : K) * ((a ^ i : Kˣ) : K)) *
                algebraMap ℚ K (oddCentralCoeff s i) := by ring
      · have h2 : (ε : ℤ) * (i + j + s.twiceShift) ≠ 0 := fun h ↦ h1 (hsum.mp h)
        simp [h1, h2]

private noncomputable def sectorAut (K : Type*) [CommRing K] [Algebra ℚ K] (s : Sector)
    (ε : ℤˣ) (a d₀ : Kˣ) (hd₀ : (d₀ : K) ^ 2 = ((ε : ℤ) : K) * ((a ^ s.twiceShift : Kˣ) : K)) :
    SuperEquiv K (grading K s) (grading K s) where
  toLinearEquiv := LinearEquiv.ofLinearMap (sectorAutLinearMap K s ε a d₀)
    (sectorAutLinearMap K s ε (a ^ (-(ε : ℤ))) (if ε = 1 then d₀⁻¹ else -d₀))
    (sectorAutLinearMap_comp_inv_right K s ε a d₀ hd₀)
    (sectorAutLinearMap_comp_inv K s ε a d₀ hd₀)
  map_mem' {_ _} hx := map_mem_grading_of_generators (sectorAutLinearMap K s ε a d₀)
    (fun m ↦ by
      rw [sectorAutLinearMap_L]; exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _
        (L_mem_grading_zero _)))
    (by rw [sectorAutLinearMap_C]; exact Submodule.smul_mem _ _ C_mem_grading_zero)
    (fun i ↦ by
      rw [sectorAutLinearMap_G]; exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _
        (G_mem_grading_one _))) hx
  map_bracket' := sectorAutLinearMap_map_bracket K s ε a d₀ hd₀

private lemma sectorAut_symm {K : Type*} [CommRing K] [Algebra ℚ K] {s : Sector} {ε : ℤˣ}
    {a d₀ : Kˣ} {hd₀ : (d₀ : K) ^ 2 = ((ε : ℤ) : K) * ((a ^ s.twiceShift : Kˣ) : K)} :
    (sectorAut K s ε a d₀ hd₀).symm =
      sectorAut K s ε (a ^ (-(ε : ℤ))) (if ε = 1 then d₀⁻¹ else -d₀) (sectorAut_inv_sq hd₀) := by
  refine SuperEquiv.ext fun x ↦ EquivLike.injective (sectorAut K s ε a d₀ hd₀) ?_
  rw [SuperEquiv.apply_symm_apply]
  simpa [sectorAut] using
    (LinearMap.congr_fun (sectorAutLinearMap_comp_inv_right K s ε a d₀ hd₀) x).symm

private lemma sectorAut_congr {K : Type*} [CommRing K] [Algebra ℚ K] {s : Sector} {ε : ℤˣ}
    {a₁ a₂ d₁ d₂ : Kˣ} {h₁ h₂} (ha : a₁ = a₂) (hd : d₁ = d₂) :
    sectorAut K s ε a₁ d₁ h₁ = sectorAut K s ε a₂ d₂ h₂ := by
  subst ha; subst hd; rfl

/-- Explicit graded automorphism of the Ramond super Virasoro algebra `SuperVirasoro K .ramond`
determined by sign `ε : ℤˣ`, scaling `a : Kˣ`, and odd prefactor `δ : Kˣ` with `δ^2 = ε`. -/
noncomputable def ramondAut (K : Type*) [CommRing K] [Algebra ℚ K] (ε : ℤˣ) (a δ : Kˣ)
    (hδ : (δ : K) ^ 2 = ((ε : ℤ) : K)) :
    SuperEquiv K (grading K .ramond) (grading K .ramond) :=
  sectorAut K .ramond ε a δ⁻¹ (by simpa [Sector.twiceShift_ramond] using units_inv_sq_of_sq_eq hδ)

section RamondAutAPI
variable {K : Type*} [CommRing K] [Algebra ℚ K] {ε : ℤˣ} {a δ : Kˣ}
  {hδ : (δ : K) ^ 2 = ((ε : ℤ) : K)}

/-- Action of `ramondAut` on a bosonic generator `L K .ramond m`. -/
@[simp, grind =] theorem ramondAut_apply_L (m : ℤ) :
    ramondAut K ε a δ hδ (L K .ramond m) =
      ((ε : ℤ) : K) • ((a ^ m : Kˣ) : K) • L K .ramond ((ε : ℤ) * m) :=
  sectorAutLinearMap_L K .ramond ε a δ⁻¹ m

/-- Action of `ramondAut` on a fermionic generator `G K .ramond i`. -/
@[simp, grind =] theorem ramondAut_apply_G (i : ℤ) :
    ramondAut K ε a δ hδ (G K .ramond i) =
      ((δ⁻¹ : Kˣ) : K) • ((a ^ i : Kˣ) : K) • G K .ramond ((ε : ℤ) * i) :=
  sectorAutLinearMap_G K .ramond ε a δ⁻¹ i

/-- Action of `ramondAut` on the central generator `C K .ramond`. -/
@[simp, grind =] theorem ramondAut_apply_C :
    ramondAut K ε a δ hδ (C K .ramond) = ((ε : ℤ) : K) • C K .ramond :=
  sectorAutLinearMap_C K .ramond ε a δ⁻¹

/-- The inverse of `ramondAut K ε a δ hδ` in `SuperEquiv`. -/
@[simp, grind =] theorem ramondAut_symm :
    (ramondAut K ε a δ hδ).symm =
      ramondAut K ε (a ^ (-(ε : ℤ))) (if ε = 1 then δ else -δ)
        (by rcases Int.units_eq_one_or ε with rfl | rfl <;> simpa using hδ) := by
  have hd : (if ε = 1 then (δ⁻¹)⁻¹ else -δ⁻¹) = (if ε = 1 then δ else -δ)⁻¹ := by
    rcases Int.units_eq_one_or ε with rfl | rfl
    · simp only [↓reduceIte, inv_inv, Units.val_one, Int.cast_one] at hδ ⊢
      have hδ1 : δ ^ 2 = 1 := Units.val_inj.mp (by simpa using hδ)
      exact eq_inv_of_mul_eq_one_left (by simpa [sq] using hδ1)
    · simp
  exact (sectorAut_symm).trans (sectorAut_congr rfl hd)

end RamondAutAPI

/-- Specializing `ramondAut` at `(ε, a, δ) = (1, 1, -1)` gives the parity automorphism on
`SuperVirasoro K .ramond`. -/
theorem ramondAut_one_one_neg_one_eq_parityAut (K : Type*) [CommRing K] [Algebra ℚ K] :
    ramondAut K 1 1 (-1) (by simp) = SuperEquiv.parityAut (grading K .ramond) := by
  refine SuperEquiv.toLinearEquiv_inj (LinearEquiv.toLinearMap_inj.mp (linearMap_ext
    (fun m ↦ ?_) ?_ (fun i ↦ ?_)))
  · simp [SuperEquiv.parityAut_of_mem_zero _ (L_mem_grading_zero m)]
  · simp [SuperEquiv.parityAut_of_mem_zero _ C_mem_grading_zero]
  · simp [SuperEquiv.parityAut_of_mem_one _ (G_mem_grading_one i)]

/-- Explicit graded automorphism of the Neveu-Schwarz super Virasoro algebra
`SuperVirasoro K .neveuSchwarz` determined by sign `ε : ℤˣ`, scaling `a : Kˣ`, and odd
prefactor `c₀ : Kˣ` satisfying `c₀^2 = ε * a`. -/
noncomputable def neveuSchwarzAut (K : Type*) [CommRing K] [Algebra ℚ K] (ε : ℤˣ) (a c₀ : Kˣ)
    (hc₀ : (c₀ : K) ^ 2 = ((ε : ℤ) : K) * (a : K)) :
    SuperEquiv K (grading K .neveuSchwarz) (grading K .neveuSchwarz) :=
  sectorAut K .neveuSchwarz ε a c₀ (by simpa [Sector.twiceShift_neveuSchwarz] using hc₀)

section NeveuSchwarzAutAPI
variable {K : Type*} [CommRing K] [Algebra ℚ K] {ε : ℤˣ} {a c₀ : Kˣ}
  {hc₀ : (c₀ : K) ^ 2 = ((ε : ℤ) : K) * (a : K)}

/-- Action of `neveuSchwarzAut` on a bosonic generator `L K .neveuSchwarz m`. -/
@[simp, grind =] theorem neveuSchwarzAut_apply_L (m : ℤ) :
    neveuSchwarzAut K ε a c₀ hc₀ (L K .neveuSchwarz m) =
      ((ε : ℤ) : K) • ((a ^ m : Kˣ) : K) • L K .neveuSchwarz ((ε : ℤ) * m) :=
  sectorAutLinearMap_L K .neveuSchwarz ε a c₀ m

/-- Action of `neveuSchwarzAut` on a fermionic generator `G K .neveuSchwarz i`. -/
@[simp, grind =] theorem neveuSchwarzAut_apply_G (i : ℤ) :
    neveuSchwarzAut K ε a c₀ hc₀ (G K .neveuSchwarz i) =
      (c₀ : K) • ((a ^ i : Kˣ) : K) • G K .neveuSchwarz (if ε = 1 then i else -i - 1) :=
  sectorAutLinearMap_G K .neveuSchwarz ε a c₀ i

/-- Action of `neveuSchwarzAut` on the central generator `C K .neveuSchwarz`. -/
@[simp, grind =] theorem neveuSchwarzAut_apply_C :
    neveuSchwarzAut K ε a c₀ hc₀ (C K .neveuSchwarz) = ((ε : ℤ) : K) • C K .neveuSchwarz :=
  sectorAutLinearMap_C K .neveuSchwarz ε a c₀

/-- The inverse of `neveuSchwarzAut K ε a c₀ hc₀` in `SuperEquiv`. -/
@[simp, grind =] theorem neveuSchwarzAut_symm :
    (neveuSchwarzAut K ε a c₀ hc₀).symm =
      neveuSchwarzAut K ε (a ^ (-(ε : ℤ))) (if ε = 1 then c₀⁻¹ else -c₀)
        (by
          have h := sectorAut_inv_sq (s := .neveuSchwarz) (ε := ε) (a := a) (d₀ := c₀)
            (by simpa [Sector.twiceShift_neveuSchwarz] using hc₀)
          simpa [Sector.twiceShift_neveuSchwarz] using h) :=
  sectorAut_symm

end NeveuSchwarzAutAPI

/-- Specializing `neveuSchwarzAut` at `(ε, a, c₀) = (1, 1, -1)` gives the parity automorphism
on `SuperVirasoro K .neveuSchwarz`. -/
theorem neveuSchwarzAut_one_one_neg_one_eq_parityAut (K : Type*) [CommRing K] [Algebra ℚ K] :
    neveuSchwarzAut K 1 1 (-1) (by simp) = SuperEquiv.parityAut (grading K .neveuSchwarz) := by
  refine SuperEquiv.toLinearEquiv_inj (LinearEquiv.toLinearMap_inj.mp (linearMap_ext
    (fun m ↦ ?_) ?_ (fun i ↦ ?_)))
  · simp [SuperEquiv.parityAut_of_mem_zero _ (L_mem_grading_zero m)]
  · simp [SuperEquiv.parityAut_of_mem_zero _ C_mem_grading_zero]
  · simp [SuperEquiv.parityAut_of_mem_one _ (G_mem_grading_one i)]

end ExplicitAutomorphisms

/-! ### 2. Classification of Graded Automorphisms over Characteristic-Zero Fields -/

section Classification

private def evenCoeffLM (K : Type*) [CommRing K] (s : Sector) (m : ℤ) :
    SuperVirasoro K s →ₗ[K] K where
  toFun x := evenCoeff x m
  map_add' _ _ := evenCoeff_add _ _ m
  map_smul' r _ := evenCoeff_smul _ r m

private lemma evenCoeffLM_apply {K : Type*} [CommRing K] {s : Sector} (m : ℤ)
    (x : SuperVirasoro K s) : evenCoeffLM K s m x = evenCoeff x m := rfl

private def oddCoeffLM (K : Type*) [CommRing K] (s : Sector) (i : ℤ) :
    SuperVirasoro K s →ₗ[K] K where
  toFun x := x.odd i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma oddCoeffLM_apply {K : Type*} [CommRing K] {s : Sector} (i : ℤ)
    (x : SuperVirasoro K s) : oddCoeffLM K s i x = x.odd i := rfl

private lemma evenCoeff_zsmul {K : Type*} [CommRing K] {s : Sector}
    (z : ℤ) (x : SuperVirasoro K s) (m : ℤ) :
    evenCoeff (z • x) m = (z : K) * evenCoeff x m := by
  rw [← Int.cast_smul_eq_zsmul K, evenCoeff_smul]

private lemma evenCoeff_sum {K ι : Type*} [CommRing K] {s : Sector}
    (t : Finset ι) (f : ι → SuperVirasoro K s) (m : ℤ) :
    evenCoeff (∑ i ∈ t, f i) m = ∑ i ∈ t, evenCoeff (f i) m :=
  map_sum (evenCoeffLM K s m) f t

private lemma eq_sum_of_mem_zero {K : Type*} [CommRing K] {s : Sector}
    {x : SuperVirasoro K s} (hx : x ∈ grading K s 0) :
    x = x.even.mode.support.sum (fun m ↦ evenCoeff x m • L K s m) + x.even.central • C K s := by
  conv_lhs => rw [eq_sum x]
  rw [mem_grading_zero_iff.mp hx, Finsupp.sum_zero_index, add_zero]
  congr 1; rw [Finsupp.sum, Finsupp.support_neg]
  exact Finset.sum_congr rfl fun m _ ↦ by simp [evenCoeff_def]

private lemma evenCoeff_ne_zero_iff_mem_support {K : Type*} [CommRing K] {s : Sector}
    {x : SuperVirasoro K s} {m : ℤ} : evenCoeff x m ≠ 0 ↔ m ∈ x.even.mode.support := by
  rw [Finsupp.mem_support_iff, evenCoeff_def, neg_ne_zero]

private lemma odd_bracket_L_zero {K : Type*} [CommRing K] [Algebra ℚ K] {s : Sector}
    (x : SuperVirasoro K s) (i : ℤ) :
    (bracket (grading K s) (L K s 0) x).odd i = algebraMap ℚ K (-s.oddIndex i) * x.odd i :=
  LinearMap.congr_fun (linearMap_ext
    (f := (oddCoeffLM K s i).comp (bracket (grading K s) (L K s 0)))
    (g := algebraMap ℚ K (-s.oddIndex i) • oddCoeffLM K s i)
    (fun m ↦ by
      simp only [LinearMap.comp_apply, oddCoeffLM_apply, bracket_L_L, add_odd, zsmul_odd, L_odd,
        smul_zero, zero_add, LinearMap.smul_apply, smul_eq_mul]
      split_ifs <;> simp)
    (by simp [oddCoeffLM_apply, bracket_C_right, C_odd])
    (fun j ↦ by
      simp only [LinearMap.comp_apply, oddCoeffLM_apply, bracket_L_G, Int.cast_zero, zero_div,
        zero_sub, smul_odd, G_odd, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul,
        LinearMap.smul_apply]
      by_cases h : j = i <;> simp [h])) x

private lemma evenCoeff_bracket_L_zero {K : Type*} [CommRing K] [Algebra ℚ K] {s : Sector}
    (x : SuperVirasoro K s) (k : ℤ) :
    evenCoeff (bracket (grading K s) (L K s 0) x) k = -((k : ℤ) : K) * evenCoeff x k :=
  LinearMap.congr_fun (linearMap_ext
    (f := (evenCoeffLM K s k).comp (bracket (grading K s) (L K s 0)))
    (g := -((k : ℤ) : K) • evenCoeffLM K s k)
    (fun m ↦ by
      simp only [LinearMap.comp_apply, evenCoeffLM_apply, bracket_L_L, zero_sub, zero_add,
        LieAlgebra.Virasoro.centralCoeff_zero, map_zero, zero_smul, ite_self, add_zero,
        evenCoeff_zsmul, evenCoeff_L, LinearMap.smul_apply, smul_eq_mul, neg_mul, Int.cast_neg]
      by_cases h : k = m <;> simp [h])
    (by simp [evenCoeffLM_apply])
    (fun i ↦ by
      simp [evenCoeffLM_apply, bracket_L_G, evenCoeff_def])) x

private lemma evenCoeff_bracket_of_mem_zero {K : Type*} [CommRing K] [Algebra ℚ K] {s : Sector}
    {x y : SuperVirasoro K s} (hx : x ∈ grading K s 0) (hy : y ∈ grading K s 0) (r : ℤ) :
    evenCoeff (bracket (grading K s) x y) r =
      ∑ m ∈ x.even.mode.support, ∑ n ∈ y.even.mode.support,
        if m + n = r then ((m - n : ℤ) : K) * evenCoeff x m * evenCoeff y n else 0 := by
  have hbr : bracket (grading K s) x y =
      ∑ m ∈ x.even.mode.support, ∑ n ∈ y.even.mode.support,
        (evenCoeff x m * evenCoeff y n) • bracket (grading K s) (L K s m) (L K s n) := by
    conv_lhs => rw [eq_sum_of_mem_zero hx, eq_sum_of_mem_zero hy]
    simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, bracket_C_left,
      bracket_C_right, smul_zero, add_zero, map_sum, LinearMap.sum_apply, Finset.smul_sum,
      Finset.sum_const_zero, smul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ by rw [mul_comm]
  rw [hbr, evenCoeff_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [evenCoeff_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [evenCoeff_smul, bracket_L_L, evenCoeff_add, evenCoeff_zsmul, evenCoeff_L]
  have hc : evenCoeff (if m + n = 0 then
      algebraMap ℚ K (LieAlgebra.Virasoro.centralCoeff m) • C K s else 0) r = 0 := by
    split_ifs <;> simp
  rw [hc, add_zero]
  by_cases h : m + n = r
  · simp [h]; ring
  · simp [h, Ne.symm h]

private lemma evenCoeff_bracket_extremum {K : Type*} [CommRing K] [Algebra ℚ K] {s : Sector}
    {x y : SuperVirasoro K s} (hx : x ∈ grading K s 0) (hy : y ∈ grading K s 0)
    (q p : ℤ) (hq : q ∈ x.even.mode.support) (hp : p ∈ y.even.mode.support)
    (hord : (∀ m ∈ x.even.mode.support, ∀ n ∈ y.even.mode.support,
      m + n = q + p → m = q ∧ n = p)) :
    evenCoeff (bracket (grading K s) x y) (q + p) =
      ((q - p : ℤ) : K) * evenCoeff x q * evenCoeff y p := by
  rw [evenCoeff_bracket_of_mem_zero hx hy, Finset.sum_eq_single q, Finset.sum_eq_single p]
  · simp
  · intro n hn hnp; exact ite_eq_right_iff.mpr fun h ↦ absurd (hord q hq n hn h).2 hnp
  · intro h; exact absurd hp h
  · intro m hm hmq; exact Finset.sum_eq_zero fun n hn ↦
      ite_eq_right_iff.mpr fun h ↦ absurd (hord m hm n hn h).1 hmq
  · intro h; exact absurd hq h

private lemma he_symm_bracket {K : Type*} [CommRing K] [Algebra ℚ K] {s : Sector}
    (e : SuperVirasoro K s ≃ₗ[K] SuperVirasoro K s)
    (he : ∀ x y, e (bracket (grading K s) x y) = bracket (grading K s) (e x) (e y))
    (x y : SuperVirasoro K s) :
    e.symm (bracket (grading K s) x y) = bracket (grading K s) (e.symm x) (e.symm y) :=
  e.injective (by rw [e.apply_symm_apply, he, e.apply_symm_apply, e.apply_symm_apply])

private lemma exists_evenCoeff_ne_zero_of_ne_zero_mode {K : Type*} [Field K] [CharZero K]
    {s : Sector} (e : SuperVirasoro K s ≃ₗ[K] SuperVirasoro K s)
    (he : ∀ x y, e (bracket (grading K s) x y) = bracket (grading K s) (e x) (e y))
    (he0 : ∀ x, x ∈ grading K s 0 → e x ∈ grading K s 0) {n : ℤ} (hn : n ≠ 0) :
    ∃ k : ℤ, evenCoeff (e (L K s n)) k ≠ 0 := by
  by_contra hall; push Not at hall
  have hmem : e (L K s n) ∈ centerSubmodule (grading K s) :=
    PaperLib.LieSuperalgebra.SuperVirasoro.mem_centerSubmodule_iff.mpr
      ⟨Finsupp.ext fun k ↦ by simpa [evenCoeff_def] using hall k,
        mem_grading_zero_iff.mp (he0 _ (L_mem_grading_zero n))⟩
  have hbr : e (bracket (grading K s) (L K s 0) (L K s n)) = 0 := by
    rw [he, bracket_skew_of_mem_zero_right _ _ (he0 _ (L_mem_grading_zero n)),
      ((LieSuperalgebra.mem_centerSubmodule_iff (grading K s)).mp hmem) _, neg_zero]
  rw [bracket_L_L, zero_sub, zero_add, ite_eq_right_iff.mpr (fun h ↦ absurd h hn), add_zero,
    map_zsmul, ← Int.cast_smul_eq_zsmul K, smul_eq_zero] at hbr
  have hLn : L K s n = 0 :=
    e.injective ((hbr.resolve_left (Int.cast_ne_zero.mpr (by omega))).trans (map_zero e).symm)
  exact one_ne_zero (α := K)
    (by simpa using congrArg (fun v : SuperVirasoro K s ↦ evenCoeff v n) hLn)

private lemma bracketEquiv_C {K : Type*} [Field K] [CharZero K] {s : Sector}
    (e : SuperVirasoro K s ≃ₗ[K] SuperVirasoro K s)
    (he : ∀ x y, e (bracket (grading K s) x y) = bracket (grading K s) (e x) (e y)) :
    ∃ γ : Kˣ, e (C K s) = (γ : K) • C K s := by
  have hmem : e (C K s) ∈ centerSubmodule (grading K s) := by
    rw [LieSuperalgebra.mem_centerSubmodule_iff]; intro y
    obtain ⟨x, rfl⟩ := e.surjective y; rw [← he, bracket_C_left, map_zero]
  rw [centerSubmodule_eq_span_C, Submodule.mem_span_singleton] at hmem
  obtain ⟨γ, hγ⟩ := hmem
  have hγ0 : γ ≠ 0 := by
    rintro rfl; rw [zero_smul] at hγ
    have hC0 : C K s = 0 := e.injective (hγ.symm.trans (map_zero e).symm)
    exact one_ne_zero (α := K)
      (by simpa using congrArg (fun v : SuperVirasoro K s ↦ v.even.central) hC0)
  exact ⟨Units.mk0 γ hγ0, hγ.symm⟩

private lemma bracketEquiv_L_zero {K : Type*} [Field K] [CharZero K] {s : Sector}
    (e : SuperVirasoro K s ≃ₗ[K] SuperVirasoro K s)
    (he : ∀ x y, e (bracket (grading K s) x y) = bracket (grading K s) (e x) (e y))
    (he0 : ∀ x, x ∈ grading K s 0 → e x ∈ grading K s 0)
    (he0_symm : ∀ x, x ∈ grading K s 0 → e.symm x ∈ grading K s 0) :
    ∃ (α₀ : Kˣ) (γ₀ : K), e (L K s 0) = (α₀ : K) • L K s 0 + γ₀ • C K s := by
  obtain ⟨γ, hC⟩ := bracketEquiv_C e he
  let w := e (L K s 0)
  have hw0 : w ∈ grading K s 0 := he0 _ (L_mem_grading_zero 0)
  have hne : w.even.mode.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro hem
    have hw_cent : w ∈ centerSubmodule (grading K s) :=
      PaperLib.LieSuperalgebra.SuperVirasoro.mem_centerSubmodule_iff.mpr
        ⟨Finsupp.support_eq_empty.mp hem, mem_grading_zero_iff.mp hw0⟩
    have hbr : e (bracket (grading K s) (L K s 0) (L K s 1)) = 0 := by
      rw [he]; exact (LieSuperalgebra.mem_centerSubmodule_iff (grading K s)).mp hw_cent _
    rw [bracket_L_L] at hbr
    simp only [zero_sub, zero_add, show (1 : ℤ) ≠ 0 by decide, ↓reduceIte, add_zero,
      neg_smul, one_zsmul, map_neg, neg_eq_zero] at hbr
    have hL1 : L K s 1 = 0 := e.injective (hbr.trans (map_zero e).symm)
    exact one_ne_zero (α := K) (by simpa using congrArg (fun v ↦ evenCoeff v 1) hL1)
  have hbound : ∀ (sgn : ℤ), sgn = 1 ∨ sgn = -1 → ∀ (q : ℤ),
      q ∈ w.even.mode.support → (∀ m ∈ w.even.mode.support, sgn * m ≤ sgn * q) →
      sgn * q ≤ 0 := fun sgn hsgn q hq hord ↦ by
    by_contra hlt
    have hq_pos : 0 < sgn * q := by omega
    have hkill : ∀ n k : ℤ, sgn * q < sgn * k → evenCoeff (e (L K s n)) k = 0 := fun n k hk ↦ by
      by_cases hn : n = 0
      · subst hn; by_contra h0
        exact absurd (hord k (evenCoeff_ne_zero_iff_mem_support.mp h0)) (by omega)
      · by_contra h0
        have hy0 : e (L K s n) ∈ grading K s 0 := he0 _ (L_mem_grading_zero n)
        have hny : (e (L K s n)).even.mode.support.Nonempty :=
          ⟨k, evenCoeff_ne_zero_iff_mem_support.mp h0⟩
        let S := (e (L K s n)).even.mode.support
        let p : ℤ := if sgn = 1 then S.max' hny else S.min' hny
        have hp_mem : p ∈ S := by
          rcases hsgn with rfl | rfl
          · exact Finset.max'_mem _ hny
          · exact Finset.min'_mem _ hny
        have hp_ord : ∀ r ∈ S, sgn * r ≤ sgn * p := fun r hr ↦ by
          rcases hsgn with rfl | rfl
          · simpa [p] using Finset.le_max' _ r hr
          · simpa [p] using Finset.min'_le _ r hr
        have hkp : sgn * k ≤ sgn * p := hp_ord k (evenCoeff_ne_zero_iff_mem_support.mp h0)
        have hqp : sgn * q < sgn * p := by omega
        have hqp_zero : evenCoeff (e (L K s n)) (q + p) = 0 := by
          by_contra h1
          exact absurd (hp_ord (q + p) (evenCoeff_ne_zero_iff_mem_support.mp h1)) (by
            rcases hsgn with rfl | rfl <;> omega)
        have hbr : bracket (grading K s) w (e (L K s n)) = (-n : ℤ) • e (L K s n) := by
          rw [← he, bracket_L_L, zero_sub, zero_add,
            ite_eq_right_iff.mpr (fun h ↦ absurd h hn), add_zero, map_zsmul]
        have hlhs := congrArg (fun v ↦ evenCoeff v (q + p)) hbr
        have hext := evenCoeff_bracket_extremum hw0 hy0 q p hq hp_mem fun m hm r hr hsum ↦ by
          have hm1 := hord m hm; have hr1 := hp_ord r hr
          rcases hsgn with rfl | rfl <;> omega
        rw [hext, evenCoeff_zsmul, hqp_zero, mul_zero] at hlhs
        exact mul_ne_zero (mul_ne_zero (Int.cast_ne_zero.mpr (by
          rcases hsgn with rfl | rfl <;> omega)) (evenCoeff_ne_zero_iff_mem_support.mpr hq))
          (evenCoeff_ne_zero_iff_mem_support.mpr hp_mem) hlhs
    let x := e.symm (L K s (q + sgn))
    have hx0 : x ∈ grading K s 0 := he0_symm _ (L_mem_grading_zero (q + sgn))
    have hex : L K s (q + sgn) =
        x.even.mode.support.sum (fun m ↦ evenCoeff x m • e (L K s m)) +
          x.even.central • e (C K s) := by
      have h1 : L K s (q + sgn) = e x := (e.apply_symm_apply _).symm
      conv_rhs at h1 => rw [eq_sum_of_mem_zero hx0]
      simpa [map_add, map_sum, map_smul] using h1
    have hcoeff := congrArg (fun v ↦ evenCoeff v (q + sgn)) hex
    simp only [evenCoeff_L, ↓reduceIte, evenCoeff_add, evenCoeff_sum, evenCoeff_smul, hC,
      evenCoeff_C, mul_zero, add_zero] at hcoeff
    rw [Finset.sum_eq_zero (fun m _ ↦ by
      rw [hkill m (q + sgn) (by rcases hsgn with rfl | rfl <;> omega), mul_zero])] at hcoeff
    exact one_ne_zero hcoeff
  have hmax := hbound 1 (Or.inl rfl) (w.even.mode.support.max' hne) (Finset.max'_mem _ hne)
    (fun m hm ↦ by simpa using Finset.le_max' _ m hm)
  have hmin := hbound (-1) (Or.inr rfl) (w.even.mode.support.min' hne) (Finset.min'_mem _ hne)
    (fun m hm ↦ by simpa using Finset.min'_le _ m hm)
  have hsupp_zero : w.even.mode.support = {0} := by
    ext m; simp only [Finset.mem_singleton]
    refine ⟨fun hm ↦ ?_, ?_⟩
    · have h1 := Finset.le_max' _ m hm; have h2 := Finset.min'_le _ m hm; omega
    · rintro rfl; obtain ⟨m₀, hm₀⟩ := hne
      have h1 := Finset.le_max' _ m₀ hm₀; have h2 := Finset.min'_le _ m₀ hm₀
      rwa [show m₀ = 0 by omega] at hm₀
  have hα0 : evenCoeff w 0 ≠ 0 := by
    rw [evenCoeff_ne_zero_iff_mem_support, hsupp_zero]; exact Finset.mem_singleton_self 0
  refine ⟨Units.mk0 (evenCoeff w 0) hα0, w.even.central, ?_⟩
  change w = _; conv_lhs => rw [eq_sum_of_mem_zero hw0]
  rw [hsupp_zero, Finset.sum_singleton]; rfl

private lemma eig_L_zero_coeff {K : Type*} [Field K] [CharZero K] {s : Sector}
    (e : SuperVirasoro K s ≃ₗ[K] SuperVirasoro K s)
    (he : ∀ x y, e (bracket (grading K s) x y) = bracket (grading K s) (e x) (e y))
    {α₀ : Kˣ} {γ₀ : K} (hL0 : e (L K s 0) = (α₀ : K) • L K s 0 + γ₀ • C K s) (n k : ℤ) :
    ((α₀ : K) * (k : K) - (n : K)) * evenCoeff (e (L K s n)) k = 0 := by
  have h1 : bracket (grading K s) (e (L K s 0)) (e (L K s n)) = (-n : ℤ) • e (L K s n) := by
    rw [← he, bracket_L_L, zero_sub, zero_add]; simp [LieAlgebra.Virasoro.centralCoeff_zero]
  have h2 := congrArg (fun v ↦ evenCoeff v k) h1
  rw [hL0, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, map_smul,
    LinearMap.smul_apply, bracket_C_left, smul_zero, add_zero, evenCoeff_smul,
    evenCoeff_bracket_L_zero, evenCoeff_zsmul] at h2
  push_cast at h2 ⊢; linear_combination -h2

private lemma classify_even_part {K : Type*} [Field K] [CharZero K] {s : Sector}
    (e : SuperVirasoro K s ≃ₗ[K] SuperVirasoro K s)
    (he : ∀ x y, e (bracket (grading K s) x y) = bracket (grading K s) (e x) (e y))
    (he0 : ∀ x, x ∈ grading K s 0 → e x ∈ grading K s 0)
    (he0_symm : ∀ x, x ∈ grading K s 0 → e.symm x ∈ grading K s 0) :
    ∃ (ε : ℤˣ) (a : Kˣ),
      e (C K s) = ((ε : ℤ) : K) • C K s ∧
      ∀ m : ℤ, e (L K s m) = ((ε : ℤ) : K) • ((a ^ m : Kˣ) : K) • L K s ((ε : ℤ) * m) := by
  obtain ⟨γ, hC⟩ := bracketEquiv_C e he
  obtain ⟨α₀, γ₀, hL0⟩ := bracketEquiv_L_zero e he he0 he0_symm
  obtain ⟨β₀, δ₀, hL0_symm⟩ :=
    bracketEquiv_L_zero e.symm (he_symm_bracket e he) he0_symm he0
  have hβα : (β₀ : K) * (α₀ : K) = 1 := by
    have h1 := congrArg e hL0_symm
    rw [e.apply_symm_apply, map_add, map_smul, map_smul, hL0, hC] at h1
    simpa using (congrArg (fun v ↦ evenCoeff v 0) h1).symm
  obtain ⟨k₁, hk₁⟩ := exists_evenCoeff_ne_zero_of_ne_zero_mode e he he0 (n := 1) (by decide)
  obtain ⟨m₁, hm₁⟩ :=
    exists_evenCoeff_ne_zero_of_ne_zero_mode e.symm (he_symm_bracket e he) he0_symm (n := 1)
      (by decide)
  have hαk : (α₀ : K) * (k₁ : K) = 1 :=
    sub_eq_zero.mp
      ((mul_eq_zero.mp (by simpa using eig_L_zero_coeff e he hL0 1 k₁)).resolve_right hk₁)
  have hβm : (β₀ : K) * (m₁ : K) = 1 :=
    sub_eq_zero.mp ((mul_eq_zero.mp
      (by simpa using eig_L_zero_coeff e.symm (he_symm_bracket e he) hL0_symm 1 m₁)).resolve_right
        hm₁)
  have hmk : m₁ * k₁ = 1 := Int.cast_injective (α := K) <| by
    push_cast
    calc (m₁ : K) * (k₁ : K) = (m₁ : K) * (k₁ : K) * ((β₀ : K) * (α₀ : K)) := by
          rw [hβα, mul_one]
      _ = ((β₀ : K) * (m₁ : K)) * ((α₀ : K) * (k₁ : K)) := by ring
      _ = 1 := by rw [hβm, hαk, mul_one]
  obtain ⟨ε, hε_k1⟩ : ∃ ε : ℤˣ, (ε : ℤ) = k₁ := by
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hmk with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨-1, rfl⟩
  have hαε : (α₀ : K) = ((ε : ℤ) : K) := by
    have hsq := units_int_cast_sq (K := K) ε
    rw [hε_k1] at hsq
    calc (α₀ : K) = (α₀ : K) * ((k₁ : K) * (k₁ : K)) := by rw [hsq, mul_one]
      _ = ((ε : ℤ) : K) := by rw [← mul_assoc, hαk, one_mul, hε_k1]
  let c : ℤ → K := fun n ↦ evenCoeff (e (L K s n)) ((ε : ℤ) * n)
  let γm : ℤ → K := fun n ↦ (e (L K s n)).even.central
  have hL_form : ∀ n : ℤ, e (L K s n) = c n • L K s ((ε : ℤ) * n) + γm n • C K s := fun n ↦ by
    have hn0 := he0 _ (L_mem_grading_zero n)
    conv_lhs => rw [eq_sum_of_mem_zero hn0]
    have hkill : ∀ k : ℤ, k ≠ (ε : ℤ) * n → evenCoeff (e (L K s n)) k = 0 := fun k hk ↦ by
      have hk' := eig_L_zero_coeff e he hL0 n k
      rw [hαε] at hk'
      have hne0 : ((ε : ℤ) : K) * (k : K) - (n : K) ≠ 0 := by
        rw [show ((ε : ℤ) : K) * (k : K) - (n : K) = (((ε : ℤ) * k - n : ℤ) : K) by
          push_cast; ring]
        exact Int.cast_ne_zero.mpr fun h ↦ hk <| by
          rcases Int.units_eq_one_or ε with rfl | rfl <;> simp at h ⊢ <;> omega
      exact (mul_eq_zero.mp hk').resolve_left hne0
    rw [show (e (L K s n)).even.mode.support.sum
        (fun k ↦ evenCoeff (e (L K s n)) k • L K s k) = c n • L K s ((ε : ℤ) * n) by
      by_cases hmem : (ε : ℤ) * n ∈ (e (L K s n)).even.mode.support
      · exact Finset.sum_eq_single ((ε : ℤ) * n)
          (fun k _ hk ↦ by rw [hkill k hk, zero_smul]) (fun h ↦ absurd hmem h)
      · have hc0 : c n = 0 := by
          by_contra hc; exact hmem (evenCoeff_ne_zero_iff_mem_support.mp hc)
        rw [hc0, zero_smul]
        exact Finset.sum_eq_zero fun k hk ↦ by
          rw [hkill k (fun h ↦ hmem (h ▸ hk)), zero_smul]]
  have hc0 : c 0 = ((ε : ℤ) : K) := by
    simpa [c, hαε] using congrArg (fun v ↦ evenCoeff v 0) hL0
  have hc1_ne : c 1 ≠ 0 := fun hc1 ↦ by
    obtain ⟨k, hk⟩ := exists_evenCoeff_ne_zero_of_ne_zero_mode e he he0 (n := 1) (by decide)
    have h1 := congrArg (fun v ↦ evenCoeff v k) (hL_form 1)
    exact hk (by simpa [hc1] using h1)
  have hbr_LL : ∀ m n : ℤ,
      ((m - n : ℤ) : K) * c (m + n) = ((m - n : ℤ) : K) * (((ε : ℤ) : K) * c m * c n) ∧
      ((m - n : ℤ) : K) * γm (m + n) +
        (if m + n = 0 then (γ : K) * algebraMap ℚ K (LieAlgebra.Virasoro.centralCoeff m) else 0) =
        (if m + n = 0 then
          c m * c n * algebraMap ℚ K (LieAlgebra.Virasoro.centralCoeff ((ε : ℤ) * m))
          else 0) := by
    intro m n
    have hsum : (ε : ℤ) * m + (ε : ℤ) * n = 0 ↔ m + n = 0 := by
      rcases Int.units_eq_one_or ε with rfl | rfl
      · simp
      · simp only [Units.val_neg, Units.val_one, neg_mul]; constructor <;> intro h <;> omega
    have h1 := he (L K s m) (L K s n)
    rw [bracket_L_L, map_add, map_zsmul, hL_form (m + n), hL_form m, hL_form n] at h1
    simp only [smul_add, smul_smul, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      bracket_C_left, bracket_C_right, smul_zero, add_zero, bracket_L_L,
      show (ε : ℤ) * m + (ε : ℤ) * n = (ε : ℤ) * (m + n) by ring] at h1
    have h2 : (m - n) • c (m + n) • L K s ((ε : ℤ) * (m + n)) +
        (m - n) • γm (m + n) • C K s +
        (if m + n = 0 then ((γ : K) * algebraMap ℚ K (LieAlgebra.Virasoro.centralCoeff m)) •
          C K s else 0) =
        (c m * c n * ((ε : ℤ) : K) * ((m - n : ℤ) : K)) • L K s ((ε : ℤ) * (m + n)) +
          (if m + n = 0 then (c m * c n *
            algebraMap ℚ K (LieAlgebra.Virasoro.centralCoeff ((ε : ℤ) * m))) • C K s else 0) := by
      calc
        _ = (m - n) • c (m + n) • L K s ((ε : ℤ) * (m + n)) + (m - n) • γm (m + n) • C K s +
              e (if m + n = 0 then
                algebraMap ℚ K (LieAlgebra.Virasoro.centralCoeff m) • C K s else 0) := by
              congr 1; split_ifs <;> simp [hC, smul_smul, mul_comm (γ : K)]
        _ = _ := by
            rw [h1]; congr 1
            · rw [← Int.cast_smul_eq_zsmul K, smul_smul,
                show ((ε : ℤ) * m - (ε : ℤ) * n : ℤ) = (ε : ℤ) * (m - n) by ring, Int.cast_mul]
              congr 1; ring
            · have hmul' : (ε : ℤ) * m + (ε : ℤ) * n = (ε : ℤ) * (m + n) := by ring
              by_cases h1' : m + n = 0
              · have h2' : (ε : ℤ) * (m + n) = 0 := by rw [h1', mul_zero]
                simp only [eq_true h1', eq_true h2', ↓reduceIte, smul_smul,
                  mul_comm (c n) (c m), mul_assoc]
              · have h2' : (ε : ℤ) * (m + n) ≠ 0 := fun h ↦ h1' (hsum.mp (hmul'.trans h))
                simp only [h1', h2', ↓reduceIte, smul_zero]
    have hLcoef := congrArg (fun v ↦ evenCoeff v ((ε : ℤ) * (m + n))) h2
    have hCcoef := congrArg (fun v : SuperVirasoro K s ↦ v.even.central) h2
    refine ⟨?_, ?_⟩
    · simp only [evenCoeff_add, evenCoeff_zsmul, evenCoeff_smul, evenCoeff_L, evenCoeff_C,
        mul_zero, add_zero, ↓reduceIte, mul_one] at hLcoef
      have hite : ∀ p : Prop, ∀ [Decidable p], ∀ r : K,
          evenCoeff (if p then r • C K s else 0) ((ε : ℤ) * (m + n)) = 0 := fun _ _ _ ↦ by
        split_ifs <;> simp
      rw [hite, add_zero, hite, add_zero] at hLcoef
      calc ((m - n : ℤ) : K) * c (m + n)
          = c m * c n * ((ε : ℤ) : K) * ((m - n : ℤ) : K) := hLcoef
        _ = ((m - n : ℤ) : K) * (((ε : ℤ) : K) * c m * c n) := by ring
    · simp only [add_even, zsmul_even, smul_even, L_even, C_even,
        LieAlgebra.Virasoro.add_central, LieAlgebra.Virasoro.zsmul_central,
        LieAlgebra.Virasoro.smul_central, LieAlgebra.Virasoro.L_central,
        LieAlgebra.Virasoro.c_central] at hCcoef
      have hcval : ∀ p : Prop, ∀ [Decidable p], ∀ r : K,
          (if p then r • C K s else 0).even.central = if p then r else 0 := fun _ _ _ ↦ by
        split_ifs <;> simp
      simpa [← Int.cast_mul, hcval] using hCcoef
  let u : ℤ → K := fun n ↦ ((ε : ℤ) : K) * c n
  have huc : ∀ n : ℤ, c n = ((ε : ℤ) : K) * u n := fun n ↦ by
    simp only [u, ← mul_assoc, units_int_cast_sq, one_mul]
  have humul : ∀ m n : ℤ, m ≠ n → u (m + n) = u m * u n := fun m n hmn ↦ by
    have hm := mul_left_cancel₀ (Int.cast_ne_zero.mpr (sub_ne_zero.mpr hmn)) (hbr_LL m n).1
    have h1 := congrArg (((ε : ℤ) : K) * ·) hm
    simp only [u]; rw [h1]; ring
  let a : Kˣ := Units.mk0 (u 1) (mul_ne_zero
    (by rcases Int.units_eq_one_or ε with rfl | rfl <;> simp) hc1_ne)
  have hu0 : u 0 = 1 := by simp [u, hc0, units_int_cast_sq]
  have hu1 : u 1 = (a : K) := rfl
  have hum1 : u (-1) = ((a ^ (-1 : ℤ) : Kˣ) : K) := by
    have h := humul 1 (-1) (by omega)
    rw [show (1 : ℤ) + -1 = 0 by omega, hu0, hu1] at h
    rw [zpow_neg_one, Units.val_inv_eq_inv_val]
    exact eq_inv_of_mul_eq_one_right h.symm
  have hu2 : u 2 = ((a ^ (2 : ℤ) : Kˣ) : K) := by
    have h := humul 2 (-1) (by omega)
    rw [show (2 : ℤ) + -1 = 1 by omega, hu1, hum1, zpow_neg_one, Units.val_inv_eq_inv_val] at h
    calc u 2 = (u 2 * (a : K)⁻¹) * (a : K) := by
          rw [mul_assoc, inv_mul_cancel₀ a.ne_zero, mul_one]
      _ = (a : K) * (a : K) := by rw [← h]
      _ = ((a ^ (2 : ℤ) : Kˣ) : K) := by simp [sq]
  have hum2 : u (-2) = ((a ^ (-2 : ℤ) : Kˣ) : K) := by
    have h := humul 1 (-2) (by omega)
    rw [show (1 : ℤ) + -2 = -1 by omega, hu1, hum1] at h
    have h1 := congrArg (((a ^ (-1 : ℤ) : Kˣ) : K) * ·) h
    rw [← mul_assoc, units_zpow_mul_zpow, show (a : K) = ((a ^ (1 : ℤ) : Kˣ) : K) by simp,
      units_zpow_mul_zpow, show (-1 : ℤ) + 1 = 0 by omega, zpow_zero, Units.val_one, one_mul,
      show (-1 : ℤ) + -1 = -2 by omega] at h1
    exact h1.symm
  have hu_pos : ∀ k : ℕ, u (k + 2) = ((a ^ ((k : ℤ) + 2) : Kˣ) : K) := fun k ↦ by
    induction k with
    | zero => simpa using hu2
    | succ k ih =>
      have h := humul 1 ((k : ℤ) + 2) (by omega)
      rw [show (1 : ℤ) + ((k : ℤ) + 2) = (k + 1 : ℕ) + 2 by push_cast; omega] at h
      rw [h, ih, show u 1 = ((a ^ (1 : ℤ) : Kˣ) : K) by simp [hu1], units_zpow_mul_zpow]
      congr 2; push_cast; omega
  have hu_neg : ∀ k : ℕ, u (-((k : ℤ) + 2)) = ((a ^ (-((k : ℤ) + 2)) : Kˣ) : K) := fun k ↦ by
    induction k with
    | zero => simpa using hum2
    | succ k ih =>
      have h := humul (-1) (-((k : ℤ) + 2)) (by omega)
      rw [show (-1 : ℤ) + -((k : ℤ) + 2) = -(((k + 1 : ℕ) : ℤ) + 2) by push_cast; omega] at h
      rw [h, ih, hum1, units_zpow_mul_zpow]; congr 2; push_cast; omega
  have hu_all : ∀ m : ℤ, u m = ((a ^ m : Kˣ) : K) := fun m ↦ by
    cases m with
    | ofNat k => match k with
      | 0 => simpa using hu0
      | 1 => simpa using hu1
      | k + 2 => simpa using hu_pos k
    | negSucc k => match k with
      | 0 => simpa using hum1
      | 1 => simpa using hum2
      | k + 2 => rw [show Int.negSucc (k + 2) = -(((k + 1 : ℕ) : ℤ) + 2) by omega]; exact hu_neg _
  have hγ0 : γm 0 = 0 := by
    have h1 := (hbr_LL 1 (-1)).2
    simp only [add_neg_cancel, ↓reduceIte, LieAlgebra.Virasoro.centralCoeff_one, map_zero,
      mul_zero, sub_neg_eq_add, Int.reduceAdd, Int.cast_ofNat, centralCoeff_units_mul] at h1
    exact mul_left_cancel₀ (by norm_num : (2 : K) ≠ 0) (by simpa using h1)
  have hγε : (γ : K) = ((ε : ℤ) : K) := by
    have h1 := (hbr_LL 2 (-2)).2
    have hc2m2 : c 2 * c (-2) = 1 := by
      rw [huc 2, huc (-2), hu_all 2, hu_all (-2),
        show ((ε : ℤ) : K) * ((a ^ (2 : ℤ) : Kˣ) : K) *
            (((ε : ℤ) : K) * ((a ^ (-2 : ℤ) : Kˣ) : K)) =
          (((ε : ℤ) : K) * ((ε : ℤ) : K)) *
            (((a ^ (2 : ℤ) : Kˣ) : K) * ((a ^ (-2 : ℤ) : Kˣ) : K)) by ring,
        units_int_cast_sq, units_zpow_mul_zpow, add_neg_cancel, zpow_zero, Units.val_one, mul_one]
    simp only [add_neg_cancel, ↓reduceIte, hγ0, mul_zero, zero_add, hc2m2, one_mul,
      centralCoeff_units_mul, map_mul, map_intCast, LieAlgebra.Virasoro.centralCoeff_two] at h1
    exact mul_right_cancel₀ (by rw [map_ne_zero]; norm_num : algebraMap ℚ K (1 / 2) ≠ 0)
      (by simpa [mul_comm] using h1)
  have hγm : ∀ m : ℤ, γm m = 0 := fun m ↦ by
    by_cases hm : m = 0
    · exact hm ▸ hγ0
    · have h1 := (hbr_LL m 0).2
      rw [add_zero, sub_zero, ite_eq_right_iff.mpr (fun h ↦ absurd h hm),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hm), add_zero] at h1
      exact mul_left_cancel₀ (Int.cast_ne_zero.mpr hm) (by simpa using h1)
  refine ⟨ε, a, by rw [hC, hγε], fun m ↦ ?_⟩
  rw [hL_form m, huc m, hu_all m, hγm m, zero_smul, add_zero, smul_smul]

private lemma odd_bracket_L_zero_super {K : Type*} [Field K] [CharZero K] {s : Sector}
    (ε : ℤˣ) (σx : SuperVirasoro K s) (i : ℤ)
    (heig : bracket (grading K s) (((ε : ℤ) : K) • L K s 0) σx =
      algebraMap ℚ K (-s.oddIndex i) • σx) :
    ∃ d : K, (⟨0, σx.odd⟩ : SuperVirasoro K s) = d • G K s (twistOddIdx s ε i) := by
  have hkill : ∀ j : ℤ, j ≠ twistOddIdx s ε i → σx.odd j = 0 := fun j hj ↦ by
    have h1 := congrArg (fun v : SuperVirasoro K s ↦ v.odd j) heig
    rw [map_smul, LinearMap.smul_apply, smul_odd, Finsupp.smul_apply, smul_eq_mul,
      odd_bracket_L_zero, smul_odd, Finsupp.smul_apply, smul_eq_mul] at h1
    have h2 : algebraMap ℚ K ((ε : ℚ) * s.oddIndex j - s.oddIndex i) * σx.odd j = 0 := by
      rw [map_sub, map_mul, map_intCast]
      calc
        (((ε : ℤ) : K) * algebraMap ℚ K (s.oddIndex j) - algebraMap ℚ K (s.oddIndex i)) *
            σx.odd j
            = -(((ε : ℤ) : K) * (algebraMap ℚ K (-s.oddIndex j) * σx.odd j) -
                algebraMap ℚ K (-s.oddIndex i) * σx.odd j) := by rw [map_neg, map_neg]; ring
        _ = 0 := by rw [h1, sub_self, neg_zero]
    have hq : (ε : ℚ) * s.oddIndex j - s.oddIndex i ≠ 0 := by
      have hid : s.oddIndex i = (ε : ℚ) * s.oddIndex (twistOddIdx s ε i) := by
        rw [oddIndex_twistOddIdx, ← mul_assoc, show (ε : ℚ) * (ε : ℚ) = 1 by
          rcases Int.units_eq_one_or ε with rfl | rfl <;> norm_num, one_mul]
      rw [hid, ← mul_sub]
      refine mul_ne_zero (by rcases Int.units_eq_one_or ε with rfl | rfl <;> norm_num) ?_
      rw [Sector.oddIndex_def, Sector.oddIndex_def]
      exact fun heq ↦ hj (Int.cast_injective (α := ℚ) (by linarith))
    exact (mul_eq_zero.mp h2).resolve_left ((map_ne_zero _).mpr hq)
  refine ⟨σx.odd (twistOddIdx s ε i), SuperVirasoro.ext (by simp) ?_⟩
  ext j; by_cases hj : j = twistOddIdx s ε i
  · subst hj; simp
  · rw [hkill j hj, smul_odd, G_odd, Finsupp.smul_apply, Finsupp.single_eq_of_ne hj, smul_zero]

private lemma classify_odd_coeffs {K : Type*} [Field K] [CharZero K] {s : Sector}
    (σ : SuperEquiv K (grading K s) (grading K s)) (ε : ℤˣ) (a : Kˣ)
    (hL : ∀ m : ℤ, σ (L K s m) = ((ε : ℤ) : K) • ((a ^ m : Kˣ) : K) • L K s ((ε : ℤ) * m)) :
    ∃ d₀ : Kˣ, ∀ i : ℤ,
      σ (G K s i) = (d₀ : K) • ((a ^ i : Kˣ) : K) • G K s (twistOddIdx s ε i) := by
  have hG_form : ∀ i : ℤ, ∃ d : K, σ (G K s i) = d • G K s (twistOddIdx s ε i) := fun i ↦ by
    have heig : bracket (grading K s) (((ε : ℤ) : K) • L K s 0) (σ (G K s i)) =
        algebraMap ℚ K (-s.oddIndex i) • σ (G K s i) := by
      have h0 : σ (L K s 0) = ((ε : ℤ) : K) • L K s 0 := by simpa using hL 0
      rw [← h0, ← σ.map_bracket, bracket_L_G]; simp
    obtain ⟨d, hd⟩ := odd_bracket_L_zero_super ε (σ (G K s i)) i heig
    have hev : (σ (G K s i)).even = 0 := mem_grading_one_iff.mp (σ.map_mem (G_mem_grading_one i))
    exact ⟨d, by rw [← hd]; exact SuperVirasoro.ext hev rfl⟩
  let d : ℤ → K := fun i ↦ (σ (G K s i)).odd (twistOddIdx s ε i)
  have hGd : ∀ i : ℤ, σ (G K s i) = d i • G K s (twistOddIdx s ε i) := fun i ↦ by
    obtain ⟨c, hc⟩ := hG_form i; have hc' : d i = c := by simp [d, hc]
    rw [hc', hc]
  have hd_ne : ∀ i : ℤ, d i ≠ 0 := fun i h0 ↦ by
    have hGi : σ (G K s i) = 0 := by rw [hGd i, h0, zero_smul]
    have hG0 : G K s i = 0 := EquivLike.injective σ (hGi.trans (map_zero σ).symm)
    exact one_ne_zero (α := K) (by simpa using congrArg (fun v : SuperVirasoro K s ↦ v.odd i) hG0)
  have hstep : ∀ (m i : ℤ), (m : ℚ) / 2 - s.oddIndex i ≠ 0 →
      d (m + i) = ((a ^ m : Kˣ) : K) * d i := fun m i hq ↦ by
    have h1 := σ.map_bracket (L K s m) (G K s i)
    rw [bracket_L_G, map_smul, hGd (m + i), hL m, hGd i, map_smul, map_smul,
      LinearMap.smul_apply, map_smul, LinearMap.smul_apply, bracket_L_G,
      (twistOddIdx_add s ε m i).symm, oddIndex_twistOddIdx,
      show (((ε : ℤ) * m : ℤ) : ℚ) / 2 - (ε : ℚ) * s.oddIndex i =
        (ε : ℚ) * ((m : ℚ) / 2 - s.oddIndex i) by push_cast; ring,
      map_mul, map_intCast] at h1
    have h2 := congrArg (fun v : SuperVirasoro K s ↦ v.odd (twistOddIdx s ε (m + i))) h1
    simp only [smul_odd, G_odd, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul,
      mul_one] at h2
    refine mul_left_cancel₀ ((map_ne_zero (algebraMap ℚ K)).mpr hq) ?_
    rw [h2]; calc
      d i * (((ε : ℤ) : K) * (((a ^ m : Kˣ) : K) * (((ε : ℤ) : K) *
          algebraMap ℚ K ((m : ℚ) / 2 - s.oddIndex i))))
          = (((ε : ℤ) : K) * ((ε : ℤ) : K)) *
              (algebraMap ℚ K ((m : ℚ) / 2 - s.oddIndex i) * (((a ^ m : Kˣ) : K) * d i)) := by
            ring
      _ = _ := by rw [units_int_cast_sq, one_mul]
  have hd_succ : ∀ i : ℤ, d (i + 1) = (a : K) * d i := fun i ↦ by
    by_cases h1 : (1 : ℚ) / 2 - s.oddIndex i ≠ 0
    · simpa [add_comm 1 i] using hstep 1 i h1
    · push Not at h1
      have hi1 : (1 : ℚ) / 2 - s.oddIndex (i + 1) ≠ 0 := by
        rw [show i + 1 = 1 + i by omega, Sector.oddIndex_add]; linarith
      have h12 : d (i + 2) = (a : K) * d (i + 1) := by
        simpa [add_comm 1 (i + 1), add_assoc] using hstep 1 (i + 1) hi1
      have h2' := hstep 2 i (by linarith)
      rw [show (2 : ℤ) + i = i + 2 by omega] at h2'
      have heq : (a : K) * d (i + 1) = (a : K) * ((a : K) * d i) := by
        rw [← h12, h2']; simp [sq, mul_assoc]
      exact mul_left_cancel₀ a.ne_zero heq
  have hd_all : ∀ i : ℤ, d i = ((a ^ i : Kˣ) : K) * d 0 := fun i ↦ by
    refine Int.induction_on i (by simp) (fun k ih ↦ ?_) (fun k ih ↦ ?_)
    · rw [hd_succ k, ih, ← mul_assoc, show (a : K) = ((a ^ (1 : ℤ) : Kˣ) : K) by simp,
        units_zpow_mul_zpow, add_comm 1 (k : ℤ)]
    · have hk := hd_succ (-k - 1)
      rw [show (-k - 1 : ℤ) + 1 = -k by omega, ih] at hk
      have ha_inv : ((a ^ (-1 : ℤ) : Kˣ) : K) * (a : K) = 1 := by
        rw [zpow_neg_one, Units.val_inv_eq_inv_val, inv_mul_cancel₀ a.ne_zero]
      calc d (-k - 1) = ((a ^ (-1 : ℤ) : Kˣ) : K) * ((a : K) * d (-k - 1)) := by
            rw [← mul_assoc, ha_inv, one_mul]
        _ = ((a ^ (-1 : ℤ) : Kˣ) : K) * (((a ^ (-k : ℤ) : Kˣ) : K) * d 0) := by rw [← hk]
        _ = ((a ^ (-k - 1 : ℤ) : Kˣ) : K) * d 0 := by
            rw [← mul_assoc, units_zpow_mul_zpow, show (-1 : ℤ) + -k = -k - 1 by omega]
  refine ⟨Units.mk0 (d 0) (hd_ne 0), fun i ↦ ?_⟩
  rw [hGd i, hd_all i, mul_comm ((a ^ i : Kˣ) : K) (d 0), smul_smul]; rfl

/-- Every Lie superalgebra automorphism of the Ramond super Virasoro algebra
`SuperVirasoro K .ramond` over a characteristic-zero field belongs to the `ramondAut` family. -/
theorem eq_ramondAut_of_superEquiv {K : Type*} [Field K] [CharZero K]
    (σ : SuperEquiv K (grading K .ramond) (grading K .ramond)) :
    ∃ (ε : ℤˣ) (a δ : Kˣ) (hδ : (δ : K) ^ 2 = ((ε : ℤ) : K)), σ = ramondAut K ε a δ hδ := by
  obtain ⟨ε, a, hC, hL⟩ := classify_even_part σ.toLinearEquiv
    (fun x y ↦ σ.map_bracket x y) (fun _ hx ↦ σ.map_mem hx)
    (fun _ hx ↦ by
      rw [← SuperEquiv.toLinearEquiv_symm, SuperEquiv.coe_toLinearEquiv]
      exact σ.symm.map_mem hx)
  simp only [SuperEquiv.coe_toLinearEquiv] at hC hL
  obtain ⟨d₀, hG⟩ := classify_odd_coeffs σ ε a hL
  have hsq : (d₀ : K) ^ 2 = ((ε : ℤ) : K) := by
    have h1 := σ.map_bracket (G K .ramond 0) (G K .ramond 0)
    have hL0 := hL 0; simp only [zpow_zero, Units.val_one, mul_zero, one_smul] at hL0
    have hG0 := hG 0; simp only [zpow_zero, Units.val_one, one_smul, twistOddIdx_ramond,
      mul_zero] at hG0
    simp only [bracket_G_G, Sector.twiceShift_ramond, add_zero, ↓reduceIte, map_add, map_smul,
      hL0, hC, hG0, LinearMap.smul_apply] at h1
    have h2 := congrArg (fun v ↦ evenCoeff v 0) h1
    simp only [evenCoeff_add, evenCoeff_smul, evenCoeff_L, ↓reduceIte, evenCoeff_C, mul_zero,
      add_zero, mul_one] at h2
    exact mul_left_cancel₀ (by norm_num : (2 : K) ≠ 0) (by linear_combination -h2)
  refine ⟨ε, a, d₀⁻¹, units_inv_sq_of_sq_eq hsq, SuperEquiv.toLinearEquiv_inj
    (LinearEquiv.toLinearMap_inj.mp (linearMap_ext (fun m ↦ by simp [hL m]) (by simp [hC])
      (fun i ↦ by simp [hG i, twistOddIdx_ramond])))⟩

/-- Every Lie superalgebra automorphism of the Neveu-Schwarz super Virasoro algebra
`SuperVirasoro K .neveuSchwarz` over a characteristic-zero field belongs to the
`neveuSchwarzAut` family. -/
theorem eq_neveuSchwarzAut_of_superEquiv {K : Type*} [Field K] [CharZero K]
    (σ : SuperEquiv K (grading K .neveuSchwarz) (grading K .neveuSchwarz)) :
    ∃ (ε : ℤˣ) (a c₀ : Kˣ) (hc₀ : (c₀ : K) ^ 2 = ((ε : ℤ) : K) * (a : K)),
      σ = neveuSchwarzAut K ε a c₀ hc₀ := by
  obtain ⟨ε, a, hC, hL⟩ := classify_even_part σ.toLinearEquiv
    (fun x y ↦ σ.map_bracket x y) (fun _ hx ↦ σ.map_mem hx)
    (fun _ hx ↦ by
      rw [← SuperEquiv.toLinearEquiv_symm, SuperEquiv.coe_toLinearEquiv]
      exact σ.symm.map_mem hx)
  simp only [SuperEquiv.coe_toLinearEquiv] at hC hL
  obtain ⟨c₀, hG⟩ := classify_odd_coeffs σ ε a hL
  have hc₀ : (c₀ : K) ^ 2 = ((ε : ℤ) : K) * (a : K) := by
    have h1 := σ.map_bracket (G K .neveuSchwarz 0) (G K .neveuSchwarz (-1))
    have hL0 := hL 0; simp only [zpow_zero, Units.val_one, mul_zero, one_smul] at hL0
    have hflip : twistOddIdx .neveuSchwarz ε 0 + twistOddIdx .neveuSchwarz ε (-1) +
        (1 : ℤ) = 0 := by
      rcases Int.units_eq_one_or ε with rfl | rfl <;> simp [twistOddIdx]
    simp only [bracket_G_G, Sector.twiceShift_neveuSchwarz, show (0 : ℤ) + -1 + 1 = 0 by omega,
      oddCentralCoeff_neveuSchwarz_zero, map_zero, zero_smul, ↓reduceIte, add_zero, map_smul,
      hL0, hG 0, hG (-1), LinearMap.smul_apply] at h1
    rw [hflip] at h1
    simp only [↓reduceIte, oddCentralCoeff_twistOddIdx,
      show oddCentralCoeff .neveuSchwarz 0 = 0 by
        rcases Int.units_eq_one_or ε with rfl | rfl <;> simp [oddCentralCoeff_neveuSchwarz_zero],
      map_zero, zero_smul, add_zero] at h1
    have h2 := congrArg (fun v ↦ evenCoeff v 0) h1
    simp only [evenCoeff_smul, evenCoeff_L, ↓reduceIte, mul_one, zpow_zero, Units.val_one,
      one_mul, zpow_neg_one, Units.val_inv_eq_inv_val] at h2
    have hmul : (c₀ : K) * ((c₀ : K) * (a : K)⁻¹) = ((ε : ℤ) : K) :=
      mul_left_cancel₀ (by norm_num : (2 : K) ≠ 0) (by linear_combination -h2)
    calc (c₀ : K) ^ 2 = (c₀ : K) * ((c₀ : K) * (a : K)⁻¹) * (a : K) := by
          rw [sq, mul_assoc, mul_assoc, inv_mul_cancel₀ a.ne_zero, mul_one]
      _ = ((ε : ℤ) : K) * (a : K) := by rw [hmul]
  refine ⟨ε, a, c₀, hc₀, SuperEquiv.toLinearEquiv_inj (LinearEquiv.toLinearMap_inj.mp
    (linearMap_ext (fun m ↦ by simp [hL m]) (by simp [hC])
      (fun i ↦ by simp [hG i, twistOddIdx_neveuSchwarz])))⟩

/-- Over an algebraically closed field of characteristic zero, every automorphism of
`SuperVirasoro K .neveuSchwarz` admits a square-root parametrization with `a = b^2` and
`c₀ = δ⁻¹ * b` for `δ^2 = ε`. -/
theorem eq_neveuSchwarzAut_sqrt_of_isAlgClosed {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    (σ : SuperEquiv K (grading K .neveuSchwarz) (grading K .neveuSchwarz)) :
    ∃ (ε : ℤˣ) (b δ : Kˣ), (δ : K) ^ 2 = ((ε : ℤ) : K) ∧
      (∀ m : ℤ, σ (L K .neveuSchwarz m) =
        ((ε : ℤ) : K) • ((b : K) ^ 2) ^ m • L K .neveuSchwarz ((ε : ℤ) * m)) ∧
      (∀ i : ℤ, σ (G K .neveuSchwarz i) =
        ((δ⁻¹ : Kˣ) : K) • (b : K) ^ (2 * i + 1) •
          G K .neveuSchwarz (if ε = 1 then i else -i - 1)) ∧
      σ (C K .neveuSchwarz) = ((ε : ℤ) : K) • C K .neveuSchwarz := by
  obtain ⟨ε, a, c₀, hc₀, rfl⟩ := eq_neveuSchwarzAut_of_superEquiv σ
  obtain ⟨b0, hb0⟩ := IsAlgClosed.exists_pow_nat_eq (a : K) (by decide : 0 < 2)
  let b : Kˣ := Units.mk0 b0
    (fun h0 ↦ by rw [h0, zero_pow (by decide)] at hb0; exact a.ne_zero hb0.symm)
  have hb2 : (b : K) ^ 2 = (a : K) := hb0
  let δ : Kˣ := b * c₀⁻¹
  have hδ : (δ : K) ^ 2 = ((ε : ℤ) : K) := by
    calc (δ : K) ^ 2 = (b : K) ^ 2 * ((c₀ : K) ^ 2)⁻¹ := by simp [δ, mul_pow, inv_pow]
      _ = (a : K) * (((ε : ℤ) : K) * (a : K))⁻¹ := by rw [hb2, hc₀]
      _ = ((ε : ℤ) : K)⁻¹ := by rw [mul_inv, mul_left_comm, mul_inv_cancel₀ a.ne_zero, mul_one]
      _ = ((ε : ℤ) : K) := by rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
  refine ⟨ε, b, δ, hδ, fun m ↦ ?_, fun i ↦ ?_, ?_⟩
  · simp [hb2, Units.val_zpow_eq_zpow_val]
  · rw [neveuSchwarzAut_apply_G, Units.val_zpow_eq_zpow_val, ← hb2,
      show ((δ⁻¹ : Kˣ) : K) = (c₀ : K) * (b : K)⁻¹ by simp [δ, mul_comm], smul_smul, smul_smul]
    congr 1
    rw [show (2 * i + 1 : ℤ) = 1 + 2 * i by omega, zpow_add₀ b.ne_zero, zpow_one, zpow_mul,
      zpow_two, ← sq]
    calc (c₀ : K) * ((b : K) ^ 2) ^ i
        = (c₀ : K) * ((b : K)⁻¹ * (b : K)) * ((b : K) ^ 2) ^ i := by
          rw [inv_mul_cancel₀ b.ne_zero, mul_one]
      _ = (c₀ : K) * (b : K)⁻¹ * ((b : K) * ((b : K) ^ 2) ^ i) := by ring
  · simp

end Classification

/-! ### 3. Ungraded Bracket-Equivalence Rigidity and Parity Automorphism Nontriviality -/

section UngradedRigidity

/-- An element `x : SuperVirasoro K s` satisfies `[x, x] = 0` if and only if `x` is even
(`x ∈ grading K s 0`). -/
theorem bracket_self_eq_zero_iff_mem_grading_zero {K : Type*} [Field K] [CharZero K] {s : Sector}
    (x : SuperVirasoro K s) :
    bracket (grading K s) x x = 0 ↔ x ∈ grading K s 0 := by
  have : Invertible (2 : K) := invertibleOfNonzero (by norm_num)
  refine ⟨fun hbr ↦ ?_, fun hx ↦ bracket_self_eq_zero_of_mem_zero (grading K s) hx⟩
  let x₀ : SuperVirasoro K s := ⟨x.even, 0⟩
  let x₁ : SuperVirasoro K s := ⟨0, x.odd⟩
  have hx0 : x₀ ∈ grading K s 0 := mem_grading_zero_iff.mpr rfl
  have h11 : bracket (grading K s) x₁ x₁ = 0 := by
    rw [show x = x₀ + x₁ from SuperVirasoro.ext (by simp [x₀, x₁]) (by simp [x₀, x₁])] at hbr
    simp only [map_add, LinearMap.add_apply, bracket_self_eq_zero_of_mem_zero (grading K s) hx0,
      zero_add, bracket_skew_of_mem_zero_left _ hx0 x₁, add_neg_cancel_left] at hbr
    exact hbr
  have hodd : x₁.odd = 0 := by
    by_contra hne
    have hsupp : x₁.odd.support.Nonempty := Finsupp.support_nonempty_iff.mpr hne
    set i := x₁.odd.support.max' hsupp
    have hx₁_sum : x₁ = x₁.odd.support.sum (fun j ↦ x₁.odd j • G K s j) := by
      conv_lhs => rw [eq_sum x₁]; simp [x₁, Finsupp.sum]
    have hbr_sum : bracket (grading K s) x₁ x₁ =
        ∑ j ∈ x₁.odd.support, ∑ k ∈ x₁.odd.support,
          (x₁.odd j * x₁.odd k) • bracket (grading K s) (G K s j) (G K s k) := by
      conv_lhs => rw [hx₁_sum]
      simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, Finset.smul_sum,
        smul_smul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by rw [mul_comm]
    have hc0 : ∀ j k : ℤ, evenCoeff (if j + k + s.twiceShift = 0 then
        algebraMap ℚ K (oddCentralCoeff s j) • C K s else 0) (2 * i + s.twiceShift) = 0 :=
      fun _ _ ↦ by split_ifs <;> simp
    have hcoeff : evenCoeff (bracket (grading K s) x₁ x₁) (2 * i + s.twiceShift) =
        (2 : K) * (x₁.odd i * x₁.odd i) := by
      rw [hbr_sum, evenCoeff_sum, Finset.sum_eq_single i, evenCoeff_sum, Finset.sum_eq_single i]
      · rw [evenCoeff_smul, bracket_G_G, evenCoeff_add, evenCoeff_smul, evenCoeff_L,
          ite_eq_left_iff.mpr
            (fun h ↦ absurd (by ring : 2 * i + s.twiceShift = i + i + s.twiceShift) h),
          hc0, add_zero, mul_one]; ring
      · intro k hk hki
        have _hle : k ≤ i := Finset.le_max' _ k hk
        rw [evenCoeff_smul, bracket_G_G, evenCoeff_add, evenCoeff_smul, evenCoeff_L,
          ite_eq_right_iff.mpr (by omega), hc0, mul_zero, add_zero, mul_zero]
      · intro hi; exact absurd (Finset.max'_mem _ hsupp) hi
      · intro j hj hji
        rw [evenCoeff_sum]
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hj1 := Finset.le_max' _ j hj; have hk1 := Finset.le_max' _ k hk
        rw [evenCoeff_smul, bracket_G_G, evenCoeff_add, evenCoeff_smul, evenCoeff_L,
          ite_eq_right_iff.mpr (by omega), hc0, mul_zero, add_zero, mul_zero]
      · intro hi; exact absurd (Finset.max'_mem _ hsupp) hi
    rw [h11, evenCoeff_zero] at hcoeff
    have hxi := Finsupp.mem_support_iff.mp (Finset.max'_mem _ hsupp)
    exact mul_ne_zero (by norm_num : (2 : K) ≠ 0) (mul_ne_zero hxi hxi) hcoeff.symm
  exact mem_grading_zero_iff.mpr hodd

/-- Any ungraded Lie-bracket equivalence `SuperVirasoro K s ≃ₗ[K] SuperVirasoro K s`
automatically preserves both homogeneous summands `grading K s 0` and `grading K s 1`. -/
theorem map_mem_of_bracketEquiv {K : Type*} [Field K] [CharZero K] {s : Sector}
    (e : SuperVirasoro K s ≃ₗ[K] SuperVirasoro K s)
    (he : ∀ x y : SuperVirasoro K s,
      e (bracket (grading K s) x y) = bracket (grading K s) (e x) (e y))
    {i : ZMod 2} {x : SuperVirasoro K s} (hx : x ∈ grading K s i) :
    e x ∈ grading K s i := by
  have he0 : ∀ u : SuperVirasoro K s, u ∈ grading K s 0 → e u ∈ grading K s 0 := fun u hu ↦ by
    rw [← bracket_self_eq_zero_iff_mem_grading_zero, ← he,
      (bracket_self_eq_zero_iff_mem_grading_zero u).mpr hu, map_zero]
  have he0_symm : ∀ u : SuperVirasoro K s, u ∈ grading K s 0 → e.symm u ∈ grading K s 0 :=
    fun u hu ↦ by
      rw [← bracket_self_eq_zero_iff_mem_grading_zero, ← he_symm_bracket e he,
        (bracket_self_eq_zero_iff_mem_grading_zero u).mpr hu, map_zero]
  obtain ⟨ε, a, hC, hL⟩ := classify_even_part e he he0 he0_symm
  have hG1 : ∀ j : ℤ, e (G K s j) ∈ grading K s 1 := by
    let y₀ : ℤ → SuperVirasoro K s := fun j ↦ ⟨(e (G K s j)).even, 0⟩
    let y₁ : ℤ → SuperVirasoro K s := fun j ↦ ⟨0, (e (G K s j)).odd⟩
    have hy₀_mem : ∀ j : ℤ, y₀ j ∈ grading K s 0 := fun _ ↦ mem_grading_zero_iff.mpr rfl
    have hy₁_mem : ∀ j : ℤ, y₁ j ∈ grading K s 1 := fun _ ↦ mem_grading_one_iff.mpr rfl
    have hy_sum : ∀ j : ℤ, e (G K s j) = y₀ j + y₁ j :=
      fun j ↦ SuperVirasoro.ext (by simp [y₀, y₁]) (by simp [y₀, y₁])
    have heig : ∀ j : ℤ,
        bracket (grading K s) (((ε : ℤ) : K) • L K s 0) (e (G K s j)) =
          algebraMap ℚ K (-s.oddIndex j) • e (G K s j) := fun j ↦ by
      have h0 : e (L K s 0) = ((ε : ℤ) : K) • L K s 0 := by simpa using hL 0
      rw [← h0, ← he, bracket_L_G]; simp
    have hy₁_form : ∀ j : ℤ, ∃ d : K, y₁ j = d • G K s (twistOddIdx s ε j) := fun j ↦ by
      simpa [y₁] using odd_bracket_L_zero_super ε (e (G K s j)) j (heig j)
    let d : ℤ → K := fun j ↦ (e (G K s j)).odd (twistOddIdx s ε j)
    have hy₁_d : ∀ j : ℤ, y₁ j = d j • G K s (twistOddIdx s ε j) := fun j ↦ by
      obtain ⟨c, hc⟩ := hy₁_form j
      have hc' : d j = c := by simp [d, ← show (y₁ j).odd = (e (G K s j)).odd from rfl, hc]
      rw [hc', hc]
    have hd_ne : ∀ j : ℤ, d j ≠ 0 := fun j hd0 ↦ by
      have heG_even : e (G K s j) ∈ grading K s 0 := by
        rw [hy_sum j, hy₁_d j, hd0, zero_smul, add_zero]; exact hy₀_mem j
      have hG_even : G K s j ∈ grading K s 0 := by
        simpa using he0_symm (e (G K s j)) heG_even
      exact one_ne_zero (α := K)
        (by simpa using congrArg (fun f : ℤ →₀ K ↦ f j) (mem_grading_zero_iff.mp hG_even))
    have hy₀_even_kill : ∀ j k : ℤ,
        s.oddIndex j ≠ ((ε : ℤ) * k : ℚ) → evenCoeff (y₀ j) k = 0 := fun j k hjk ↦ by
      have h1 := heig j
      rw [hy_sum j, map_add, smul_add] at h1
      have hL0_mem : (((ε : ℤ) : K) • L K s 0) ∈ grading K s 0 :=
        Submodule.smul_mem _ _ (L_mem_grading_zero 0)
      have hsplit0 : bracket (grading K s) (((ε : ℤ) : K) • L K s 0) (y₀ j) -
          algebraMap ℚ K (-s.oddIndex j) • y₀ j ∈ grading K s 0 :=
        sub_mem (bracket_mem_grading hL0_mem (hy₀_mem j)) (Submodule.smul_mem _ _ (hy₀_mem j))
      have hsplit1 : algebraMap ℚ K (-s.oddIndex j) • y₁ j -
          bracket (grading K s) (((ε : ℤ) : K) • L K s 0) (y₁ j) ∈ grading K s 1 :=
        sub_mem (Submodule.smul_mem _ _ (hy₁_mem j)) (by
          simpa using bracket_mem_grading hL0_mem (hy₁_mem j))
      have heq : bracket (grading K s) (((ε : ℤ) : K) • L K s 0) (y₀ j) -
          algebraMap ℚ K (-s.oddIndex j) • y₀ j =
          algebraMap ℚ K (-s.oddIndex j) • y₁ j -
            bracket (grading K s) (((ε : ℤ) : K) • L K s 0) (y₁ j) := by
        rw [sub_eq_sub_iff_add_eq_add, h1, add_comm]
      have hz := eq_zero_of_mem_of_mem_add_one (grading K s) hsplit0 (heq ▸ hsplit1)
      have h2 := congrArg (fun v ↦ evenCoeff v k) (sub_eq_zero.mp hz)
      rw [map_smul, LinearMap.smul_apply, evenCoeff_smul, evenCoeff_bracket_L_zero,
        evenCoeff_smul] at h2
      have h3 : algebraMap ℚ K (s.oddIndex j - ((ε : ℤ) * k : ℚ)) * evenCoeff (y₀ j) k = 0 := by
        rw [map_sub, map_mul, map_intCast, map_intCast]
        rw [map_neg] at h2
        linear_combination h2
      exact (mul_eq_zero.mp h3).resolve_left ((map_ne_zero _).mpr (sub_ne_zero.mpr hjk))
    have hbr_GG_odd : ∀ i j : ℤ,
        bracket (grading K s) (y₀ i) (y₁ j) + bracket (grading K s) (y₁ i) (y₀ j) = 0 := by
      intro i j
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      have hbr0 : bracket (grading K s) (e (G K s i)) (e (G K s j)) ∈ grading K s 0 := by
        rw [← he]; refine he0 _ ?_
        rw [← h11]; exact bracket_mem_grading (G_mem_grading_one i) (G_mem_grading_one j)
      have hsplit : bracket (grading K s) (e (G K s i)) (e (G K s j)) =
          (bracket (grading K s) (y₀ i) (y₀ j) + bracket (grading K s) (y₁ i) (y₁ j)) +
          (bracket (grading K s) (y₀ i) (y₁ j) + bracket (grading K s) (y₁ i) (y₀ j)) := by
        simp only [hy_sum i, hy_sum j, map_add, LinearMap.add_apply]; abel
      have hev : bracket (grading K s) (y₀ i) (y₀ j) + bracket (grading K s) (y₁ i) (y₁ j) ∈
          grading K s 0 :=
        add_mem (by simpa using bracket_mem_grading (hy₀_mem i) (hy₀_mem j))
          (by rw [← h11]; exact bracket_mem_grading (hy₁_mem i) (hy₁_mem j))
      have hod : bracket (grading K s) (y₀ i) (y₁ j) + bracket (grading K s) (y₁ i) (y₀ j) ∈
          grading K s 1 :=
        add_mem (by simpa using bracket_mem_grading (hy₀_mem i) (hy₁_mem j))
          (by simpa using bracket_mem_grading (hy₁_mem i) (hy₀_mem j))
      have hod' : bracket (grading K s) (y₀ i) (y₁ j) + bracket (grading K s) (y₁ i) (y₀ j) ∈
          grading K s 0 := by
        have hsub := sub_mem hbr0 hev; rwa [hsplit, add_sub_cancel_left] at hsub
      exact eq_zero_of_mem_of_mem_add_one (grading K s) hod' hod
    have hy₀_mode : ∀ j : ℤ, (y₀ j).even.mode = 0 := by
      cases s with
      | neveuSchwarz =>
        intro j; refine Finsupp.ext fun k ↦ ?_
        simpa [evenCoeff_def] using hy₀_even_kill j k (by
          rw [Sector.oddIndex_neveuSchwarz]; intro heq
          have hq : (2 * j + 1 : ℤ) = 2 * ((ε : ℤ) * k) :=
            Int.cast_injective (α := ℚ) (by push_cast; linarith)
          omega)
      | ramond =>
        let b : ℤ → K := fun j ↦ evenCoeff (y₀ j) ((ε : ℤ) * j)
        have hy₀_eq : ∀ j : ℤ, y₀ j = b j • L K .ramond ((ε : ℤ) * j) +
            (y₀ j).even.central • C K .ramond := fun j ↦ by
          conv_lhs => rw [eq_sum_of_mem_zero (hy₀_mem j)]
          have hkill : ∀ k : ℤ, k ≠ (ε : ℤ) * j → evenCoeff (y₀ j) k = 0 := fun k hk ↦
            hy₀_even_kill j k (by
              rw [Sector.oddIndex_ramond]
              exact fun h ↦ hk (by
                have hq : j = (ε : ℤ) * k := Int.cast_injective (α := ℚ) (by simpa using h)
                rcases Int.units_eq_one_or ε with rfl | rfl <;> simp at hq ⊢ <;> omega))
          congr 1
          by_cases hmem : (ε : ℤ) * j ∈ (y₀ j).even.mode.support
          · exact Finset.sum_eq_single ((ε : ℤ) * j)
              (fun k _ hk ↦ by rw [hkill k hk, zero_smul]) (fun h ↦ absurd hmem h)
          · have hb0 : b j = 0 := by
              by_contra hb; exact hmem (evenCoeff_ne_zero_iff_mem_support.mp hb)
            rw [hb0, zero_smul]
            exact Finset.sum_eq_zero fun k hk ↦ by
              rw [hkill k (fun h ↦ hmem (h ▸ hk)), zero_smul]
        have hb_ne0 : ∀ j : ℤ, j ≠ 0 → b j = 0 := fun j hj ↦ by
          have hjj2 := hbr_GG_odd j (2 * j)
          have h0_gl : ((((ε : ℤ) * (2 * j) : ℤ) : ℚ) / 2 -
              Sector.ramond.oddIndex ((ε : ℤ) * j)) = 0 := by
            rw [Sector.oddIndex_ramond]; push_cast; ring
          rw [hy₀_eq j, hy₀_eq (2 * j)] at hjj2
          simp only [hy₁_d (2 * j), hy₁_d j, map_add, LinearMap.add_apply, map_smul,
            LinearMap.smul_apply, bracket_C_left, bracket_C_right, smul_zero, add_zero,
            bracket_L_G, bracket_G_L, twistOddIdx_ramond, h0_gl, map_zero, zero_smul,
            neg_zero] at hjj2
          have hcoef := congrArg (fun v : SuperVirasoro K .ramond ↦
            v.odd ((ε : ℤ) * j + (ε : ℤ) * (2 * j))) hjj2
          simp only [smul_odd, G_odd, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul,
            mul_one, zero_odd, Finsupp.zero_apply] at hcoef
          have hq : (((ε : ℤ) * j : ℤ) : ℚ) / 2 - Sector.ramond.oddIndex ((ε : ℤ) * (2 * j)) ≠
              0 := by
            rw [Sector.oddIndex_ramond]
            rcases Int.units_eq_one_or ε with rfl | rfl <;>
              simp only [Units.val_one, one_mul, Units.val_neg, neg_mul, Int.cast_neg] <;>
              intro h <;> exact hj (Int.cast_injective (α := ℚ) (by push_cast at h ⊢; linarith))
          exact mul_left_cancel₀ (mul_ne_zero (hd_ne (2 * j)) ((map_ne_zero _).mpr hq))
            (by rw [mul_zero]; linear_combination hcoef)
        have hb0 : b 0 = 0 := by
          have h01 := hbr_GG_odd 0 1
          have hy1 : y₀ 1 = (y₀ 1).even.central • C K .ramond := by
            conv_lhs => rw [hy₀_eq 1, hb_ne0 1 (by decide), zero_smul, zero_add]
          rw [hy1, hy₀_eq 0] at h01
          simp only [hy₁_d 1, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
            bracket_C_right, bracket_C_left, smul_zero, add_zero, bracket_L_G, twistOddIdx_ramond,
            mul_zero, mul_one, Sector.oddIndex_ramond, zero_add, Int.cast_zero, zero_div,
            zero_sub, smul_smul] at h01
          have hcoef := congrArg (fun v : SuperVirasoro K .ramond ↦ v.odd (ε : ℤ)) h01
          simp only [smul_odd, G_odd, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul,
            mul_one, zero_odd, Finsupp.zero_apply] at hcoef
          have hεK : algebraMap ℚ K (-((ε : ℤ) : ℚ)) ≠ 0 :=
            (map_ne_zero _).mpr (by rcases Int.units_eq_one_or ε with rfl | rfl <;> norm_num)
          exact mul_left_cancel₀ (mul_ne_zero (hd_ne 1) hεK)
            (by rw [mul_zero]; linear_combination hcoef)
        intro j
        have hb : b j = 0 := by by_cases hj : j = 0 <;> [exact hj ▸ hb0; exact hb_ne0 j hj]
        rw [hy₀_eq j, hb, zero_smul, zero_add]; simp
    have hy₀_central : ∀ j : ℤ, y₀ j = (y₀ j).even.central • C K s := fun j ↦
      SuperVirasoro.ext (LieAlgebra.Virasoro.ext (by simp [hy₀_mode j]) (by simp [y₀]))
        (by simp [y₀])
    intro j
    have hfrom : ∀ m : ℤ, ((m : ℚ) / 2 - s.oddIndex (j - m)) ≠ 0 →
        e (G K s j) ∈ grading K s 1 := fun m hm ↦ by
      have hbr : e (G K s j) = algebraMap ℚ K ((m : ℚ) / 2 - s.oddIndex (j - m))⁻¹ •
          bracket (grading K s) (e (L K s m)) (e (G K s (j - m))) := by
        rw [← he, bracket_L_G, show m + (j - m) = j by omega, map_smul, smul_smul,
          ← map_mul, inv_mul_cancel₀ hm, map_one, one_smul]
      rw [hbr, hy_sum (j - m), hy₀_central (j - m), map_add, map_smul, bracket_C_right,
        smul_zero, zero_add]
      exact Submodule.smul_mem _ _ (by
        simpa using bracket_mem_grading (he0 _ (L_mem_grading_zero m)) (hy₁_mem (j - m)))
    by_cases h1 : (1 : ℚ) / 2 - s.oddIndex (j - 1) ≠ 0
    · exact hfrom 1 h1
    · push Not at h1
      refine hfrom (-1) ?_
      rw [Sector.oddIndex_def] at h1 ⊢; push_cast at h1 ⊢; linarith
  exact map_mem_grading_of_generators e.toLinearMap (fun m ↦ he0 _ (L_mem_grading_zero m))
    (he0 _ C_mem_grading_zero) hG1 hx

/-- Promote an ungraded `K`-linear bracket equivalence `SuperVirasoro K s ≃ₗ[K] SuperVirasoro K s`
to a graded `SuperEquiv K (grading K s) (grading K s)`. -/
noncomputable def superEquivOfBracketEquiv {K : Type*} [Field K] [CharZero K] {s : Sector}
    (e : SuperVirasoro K s ≃ₗ[K] SuperVirasoro K s)
    (he : ∀ x y : SuperVirasoro K s,
      e (bracket (grading K s) x y) = bracket (grading K s) (e x) (e y)) :
    SuperEquiv K (grading K s) (grading K s) where
  toLinearEquiv := e
  map_mem' {_ _} hx := map_mem_of_bracketEquiv e he hx
  map_bracket' := he

/-- Evaluation of `superEquivOfBracketEquiv e he` coincides with `e`. -/
@[simp, grind =] theorem superEquivOfBracketEquiv_apply
    {K : Type*} [Field K] [CharZero K] {s : Sector}
    (e : SuperVirasoro K s ≃ₗ[K] SuperVirasoro K s)
    (he : ∀ x y : SuperVirasoro K s,
      e (bracket (grading K s) x y) = bracket (grading K s) (e x) (e y))
    (x : SuperVirasoro K s) :
    superEquivOfBracketEquiv e he x = e x := by rfl

/-- Evaluating `SuperEquiv.parityAut (grading K s)` on `L K s 1` fixes `L K s 1`. -/
theorem parityAut_apply_L_one (K : Type*) [CommRing K] [Algebra ℚ K] (s : Sector) :
    SuperEquiv.parityAut (grading K s) (L K s 1) = L K s 1 :=
  SuperEquiv.parityAut_of_mem_zero (grading K s) (L_mem_grading_zero 1)

/-- Evaluating `SuperEquiv.parityAut (grading K s)` on `G K s 0` yields `-G K s 0`. -/
theorem parityAut_apply_G_zero (K : Type*) [CommRing K] [Algebra ℚ K] (s : Sector) :
    SuperEquiv.parityAut (grading K s) (G K s 0) = -G K s 0 :=
  SuperEquiv.parityAut_of_mem_one (grading K s) (G_mem_grading_one 0)

/-- Over any nontrivial `ℚ`-algebra `K`, the parity automorphism of `SuperVirasoro K s`
is nontrivial (`SuperEquiv.parityAut (grading K s) ≠ 1`). -/
theorem parityAut_ne_one (K : Type*) [CommRing K] [Algebra ℚ K] [Nontrivial K] (s : Sector) :
    SuperEquiv.parityAut (grading K s) ≠ 1 := by
  intro h
  have h0 := congrArg (fun v : SuperVirasoro K s ↦ v.odd 0) (DFunLike.congr_fun h (G K s 0))
  rw [parityAut_apply_G_zero, SuperEquiv.one_apply, neg_odd, G_odd, Finsupp.neg_apply,
    Finsupp.single_eq_same] at h0
  have h2 : (2 : K) = 0 := by
    calc (2 : K) = (1 : K) + 1 := one_add_one_eq_two.symm
      _ = 1 + -1 := by nth_rw 2 [← h0]
      _ = 0 := add_neg_cancel 1
  have h2_unit : algebraMap ℚ K (1 / 2) * (2 : K) = 1 := by
    rw [← map_ofNat (algebraMap ℚ K) 2, ← map_mul, show (1 / 2 : ℚ) * 2 = 1 by norm_num, map_one]
  rw [h2, mul_zero] at h2_unit
  exact zero_ne_one h2_unit

end UngradedRigidity

end SuperVirasoro
end LieSuperalgebra
