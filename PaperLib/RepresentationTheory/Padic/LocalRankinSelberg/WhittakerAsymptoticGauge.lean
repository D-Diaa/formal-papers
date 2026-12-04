module

public import PaperLib.RepresentationTheory.Padic.LocalRankinSelberg.MellinRationality
public import PaperLib.RepresentationTheory.ZelevinskySegmentLanglands.LocalFieldHarmonic
public import PaperLib.RepresentationTheory.ZelevinskySegmentLanglands.LocalSchwartzSubspaces
public import PaperLib.RepresentationTheory.ZelevinskySegmentLanglands.PadicGLPrimitives
public import TauCeti.NumberTheory.LocalField.Padic

import Mathlib.Data.Fin.VecNotation
import Mathlib.Topology.Compactness.Compact

/-!
# Whittaker Asymptotic Gauges, Simple-Root Cutoffs, and Torus Mellin Rationality

Foundational theory (under standard Lean axioms) of smooth Whittaker functions on
$\mathrm{GL}_n(F)$ over a non-Archimedean local field $F$, simple-root coordinate
decompositions of the diagonal torus $A_n(F)$, unconditional cone-vanishing cutoffs,
principal congruence smooth Whittaker test functions, Whittaker gauges dominating torus
finite-function terms, and multi-variable torus Mellin convergence and rationality in `RatFunc ℂ`.

Note on pure-add reuse: `PaperLib.RepresentationTheory.PadicGL.Defs` imports
`PadicGL.AntiDiagSymplectic`, which currently fails to compile on HEAD
(`AntiDiagSymplectic.lean:814`: unsolved goals), so `borelModularChar` is provided locally here
under `PaperLib.LocalRankinSelberg` without modifying upstream `PaperLib` files.

## Main declarations

* Simple-root coordinates and elementary root unipotents:
  `PaperLib.LocalRankinSelberg.simpleRoot`, `PaperLib.LocalRankinSelberg.torusOfSimpleRoots`,
  `PaperLib.LocalRankinSelberg.torusEquivSimpleRoots`,
  `PaperLib.LocalRankinSelberg.borelModularChar_torusOfSimpleRoots`,
  `PaperLib.LocalRankinSelberg.simpleRootUnipotent`,
  `PaperLib.LocalRankinSelberg.diagUnit_mul_simpleRootUnipotent`.
* Smooth Whittaker functions, unconditional cutoff theorem, and principal congruence test
  functions: `PaperLib.LocalRankinSelberg.IsSmoothWhittaker`,
  `PaperLib.LocalRankinSelberg.whittakerSubmodule`,
  `PaperLib.LocalRankinSelberg.exists_simpleRoot_cutoff_of_isSmoothWhittaker`,
  `PaperLib.LocalRankinSelberg.principalCongruenceSubgroup`,
  `PaperLib.LocalRankinSelberg.congruenceWhittakerTest`,
  `PaperLib.LocalRankinSelberg.isSmoothWhittaker_congruenceWhittakerTest`.
* Whittaker gauges and multi-variable torus Mellin convergence/rationality:
  `PaperLib.LocalRankinSelberg.whittakerGauge`, `PaperLib.LocalRankinSelberg.TorusFiniteTerm`,
  `PaperLib.LocalRankinSelberg.norm_torusFiniteTerm_eval_le_whittakerGauge`,
  `PaperLib.LocalRankinSelberg.TorusFiniteExpansion`,
  `PaperLib.LocalRankinSelberg.torusMellinRatFunc`,
  `PaperLib.LocalRankinSelberg.torusMellin_term_converges_and_rational`.
* Instantiated witness:
  `PaperLib.LocalRankinSelberg.exists_smoothWhittaker_and_mellin_witness_padic`.
-/

public section

open Filter Matrix MeasureTheory Polynomial Topology ValuativeRel
open ValueDistribution (evalRatFunc evalRatFunc_def evalRatFunc_zero evalRatFunc_one
  evalRatFunc_algebraMap)
open scoped ENNReal NNReal NNRat Pointwise

namespace PaperLib.LocalRankinSelberg

universe u

/-! ### Section 1: Simple-root coordinates and elementary root unipotents -/

section SimpleRoots

/-- The $i$-th simple root $\alpha_i(a) = a_i / a_{i+1} \in F^\times$ on the diagonal torus
$A_n(F) = (\mathrm{Fin}\,n \to F^\times)$, for $i : \mathrm{Fin}\,(n - 1)$. -/
@[expose] def simpleRoot {F : Type u} [Field F] {n : ℕ} (a : Fin n → Fˣ)
    (i : Fin (n - 1)) : Fˣ :=
  a ⟨i.1, by omega⟩ * (a ⟨i.1 + 1, by omega⟩)⁻¹

lemma simpleRoot_def {F : Type u} [Field F] {n : ℕ} (a : Fin n → Fˣ) (i : Fin (n - 1)) :
    simpleRoot a i = a ⟨i.1, by omega⟩ * (a ⟨i.1 + 1, by omega⟩)⁻¹ := rfl

@[simp, grind =] lemma simpleRoot_one {F : Type u} [Field F] {n : ℕ} (i : Fin (n - 1)) :
    simpleRoot (1 : Fin n → Fˣ) i = 1 := by simp [simpleRoot]

@[simp, grind =] lemma simpleRoot_mul {F : Type u} [Field F] {n : ℕ}
    (a b : Fin n → Fˣ) (i : Fin (n - 1)) :
    simpleRoot (a * b) i = simpleRoot a i * simpleRoot b i := by
  simp only [simpleRoot, Pi.mul_apply, mul_inv]; ac_rfl

@[simp, grind =] lemma simpleRoot_inv {F : Type u} [Field F] {n : ℕ}
    (a : Fin n → Fˣ) (i : Fin (n - 1)) :
    simpleRoot a⁻¹ i = (simpleRoot a i)⁻¹ := by
  simp only [simpleRoot, Pi.inv_apply, mul_inv, inv_inv]

/-- Reconstruction of a diagonal torus element $a \in A_n(F)$ from its simple roots
$t_i = a_i / a_{i+1}$ and central coordinate $z = a_{n-1}$, for $n \ge 1$. -/
@[expose] def torusOfSimpleRoots {F : Type u} [Field F] {n : ℕ} (_hn : 1 ≤ n)
    (t : Fin (n - 1) → Fˣ) (z : Fˣ) : Fin n → Fˣ :=
  fun k ↦ z * ∏ i ∈ Finset.univ.filter (fun i : Fin (n - 1) ↦ k.1 ≤ i.1), t i

lemma torusOfSimpleRoots_def {F : Type u} [Field F] {n : ℕ} (hn : 1 ≤ n)
    (t : Fin (n - 1) → Fˣ) (z : Fˣ) (k : Fin n) :
    torusOfSimpleRoots hn t z k =
      z * ∏ i ∈ Finset.univ.filter (fun i : Fin (n - 1) ↦ k.1 ≤ i.1), t i := rfl

@[simp, grind =] theorem torusOfSimpleRoots_last {F : Type u} [Field F] {n : ℕ} (hn : 1 ≤ n)
    (t : Fin (n - 1) → Fˣ) (z : Fˣ) :
    torusOfSimpleRoots hn t z ⟨n - 1, by omega⟩ = z := by
  have hempty : Finset.univ.filter (fun i : Fin (n - 1) ↦ n - 1 ≤ i.1) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro i _; exact not_le_of_gt i.2
  rw [torusOfSimpleRoots_def, hempty, Finset.prod_empty, mul_one]

@[simp, grind =] theorem simpleRoot_torusOfSimpleRoots {F : Type u} [Field F] {n : ℕ} (hn : 1 ≤ n)
    (t : Fin (n - 1) → Fˣ) (z : Fˣ) (i : Fin (n - 1)) :
    simpleRoot (torusOfSimpleRoots hn t z) i = t i := by
  have hsplit :
      Finset.univ.filter (fun j : Fin (n - 1) ↦ i.1 ≤ j.1) =
        insert i (Finset.univ.filter (fun j : Fin (n - 1) ↦ i.1 + 1 ≤ j.1)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hnotmem : i ∉ Finset.univ.filter (fun j : Fin (n - 1) ↦ i.1 + 1 ≤ j.1) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  let P : Fˣ := ∏ j ∈ Finset.univ.filter (fun j : Fin (n - 1) ↦ i.1 + 1 ≤ j.1), t j
  change z * (∏ j ∈ Finset.univ.filter (fun j : Fin (n - 1) ↦ i.1 ≤ j.1), t j) * (z * P)⁻¹ = t i
  rw [hsplit, Finset.prod_insert hnotmem]
  change z * (t i * P) * (z * P)⁻¹ = t i
  rw [mul_inv, mul_comm (t i) P, ← mul_assoc z P, mul_comm (z * P) (t i), mul_assoc (t i),
    mul_assoc z P, mul_comm z⁻¹ P⁻¹, ← mul_assoc P, mul_inv_cancel, one_mul, mul_inv_cancel,
    mul_one]

theorem torusOfSimpleRoots_simpleRoot {F : Type u} [Field F] {n : ℕ} (hn : 1 ≤ n)
    (a : Fin n → Fˣ) :
    torusOfSimpleRoots hn (simpleRoot a) (a ⟨n - 1, by omega⟩) = a := by
  ext k
  have haux : ∀ d : ℕ, (hd : d ≤ n - 1) →
      torusOfSimpleRoots hn (simpleRoot a) (a ⟨n - 1, by omega⟩) ⟨n - 1 - d, by omega⟩ =
        a ⟨n - 1 - d, by omega⟩ := by
    intro d
    induction d with
    | zero =>
      intro _
      simp
    | succ d ih =>
      intro hd
      let idx : Fin (n - 1) := ⟨n - 1 - (d + 1), by omega⟩
      have hsr := simpleRoot_torusOfSimpleRoots hn (simpleRoot a) (a ⟨n - 1, by omega⟩) idx
      have hnext : (⟨idx.1 + 1, by omega⟩ : Fin n) = ⟨n - 1 - d, by omega⟩ := by
        ext; dsimp [idx]; omega
      have hcur : (⟨idx.1, by omega⟩ : Fin n) = ⟨n - 1 - (d + 1), by omega⟩ := rfl
      rw [simpleRoot_def, hnext, hcur, ih (by omega)] at hsr
      have hsr2 : simpleRoot a idx = a ⟨n - 1 - (d + 1), by omega⟩ *
          (a ⟨n - 1 - d, by omega⟩)⁻¹ := by
        rw [simpleRoot_def, hnext, hcur]
      rw [hsr2] at hsr
      exact mul_right_cancel hsr
  have hk := haux (n - 1 - k.1) (by omega)
  have hidx : (⟨n - 1 - (n - 1 - k.1), by omega⟩ : Fin n) = k := by ext; dsimp; omega
  rw [hidx] at hk
  exact congrArg Units.val hk

/-- Multiplicative isomorphism $A_n(F) \simeq^* (F^\times)^{n-1} \times F^\times$ via simple roots
and the central coordinate $a_{n-1}$, for $n \ge 1$. -/
@[expose] def torusEquivSimpleRoots {F : Type u} [Field F] {n : ℕ} (hn : 1 ≤ n) :
    (Fin n → Fˣ) ≃* (Fin (n - 1) → Fˣ) × Fˣ where
  toFun a := (simpleRoot a, a ⟨n - 1, by omega⟩)
  invFun p := torusOfSimpleRoots hn p.1 p.2
  left_inv a := torusOfSimpleRoots_simpleRoot hn a
  right_inv p := Prod.ext (funext fun i ↦ simpleRoot_torusOfSimpleRoots hn p.1 p.2 i)
    (torusOfSimpleRoots_last hn p.1 p.2)
  map_mul' a b := Prod.ext (funext fun i ↦ simpleRoot_mul a b i) rfl

@[simp, grind =] theorem torusEquivSimpleRoots_apply {F : Type u} [Field F] {n : ℕ} (hn : 1 ≤ n)
    (a : Fin n → Fˣ) :
    torusEquivSimpleRoots hn a = (simpleRoot a, a ⟨n - 1, by omega⟩) := rfl

@[simp, grind =] theorem torusEquivSimpleRoots_symm_apply {F : Type u} [Field F] {n : ℕ}
    (hn : 1 ≤ n) (p : (Fin (n - 1) → Fˣ) × Fˣ) :
    (torusEquivSimpleRoots hn).symm p = torusOfSimpleRoots hn p.1 p.2 := rfl

private theorem card_filter_le_fin {n : ℕ} (m : ℕ) (hm : m < n) :
    (Finset.univ.filter (fun k : Fin n ↦ k.1 ≤ m)).card = m + 1 := by
  have hbij : Finset.univ.filter (fun k : Fin n ↦ k.1 ≤ m) =
      (Finset.range (m + 1)).attach.image
        (fun j ↦ (⟨j.1, by have := Finset.mem_range.mp j.2; omega⟩ : Fin n)) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach,
      Subtype.exists, Finset.mem_range, Fin.ext_iff]
    exact ⟨fun hk ↦ ⟨k.1, by omega, rfl⟩, fun ⟨j, hj, hjk⟩ ↦ by omega⟩
  rw [hbij, Finset.card_image_of_injective]
  · simp
  · intro x y hxy; ext; exact congrArg Fin.val hxy

private theorem card_filter_gt_fin {n : ℕ} (m : ℕ) (hm : m < n) :
    (Finset.univ.filter (fun k : Fin n ↦ m < k.1)).card = n - 1 - m := by
  have hdisj : Disjoint (Finset.univ.filter (fun k : Fin n ↦ k.1 ≤ m))
      (Finset.univ.filter (fun k : Fin n ↦ m < k.1)) := by
    rw [Finset.disjoint_left]; intro k h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
  have hunion : Finset.univ.filter (fun k : Fin n ↦ k.1 ≤ m) ∪
      Finset.univ.filter (fun k : Fin n ↦ m < k.1) = Finset.univ := by
    ext k; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    omega
  have htot := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_univ, Fintype.card_fin,
    card_filter_le_fin m hm] at htot
  omega

/-- Determinant formula in simple-root coordinates:
$\prod_{k=0}^{n-1} a_k = z^n \prod_{i=0}^{n-2} t_i^{i + 1}$. -/
theorem prod_torusOfSimpleRoots {F : Type u} [Field F] {n : ℕ} (hn : 1 ≤ n)
    (t : Fin (n - 1) → Fˣ) (z : Fˣ) :
    ∏ k : Fin n, torusOfSimpleRoots hn t z k =
      z ^ n * ∏ i : Fin (n - 1), t i ^ (i.1 + 1) := by
  simp only [torusOfSimpleRoots, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  congr 1
  calc
    ∏ k : Fin n, ∏ i ∈ Finset.univ.filter (fun i : Fin (n - 1) ↦ k.1 ≤ i.1), t i
      = ∏ k : Fin n, ∏ i : Fin (n - 1), if k.1 ≤ i.1 then t i else 1 := by
          congr 1 with k; rw [Finset.prod_filter]
    _ = ∏ i : Fin (n - 1), ∏ k : Fin n, if k.1 ≤ i.1 then t i else 1 := Finset.prod_comm
    _ = ∏ i : Fin (n - 1), t i ^ (i.1 + 1) := by
          congr 1 with i
          rw [← Finset.prod_filter, Finset.prod_const, card_filter_le_fin (n := n) i.1 (by omega)]

/-- Borel modular character $\delta_{B_n}(a) = \prod_{i < j} |a_i / a_j|_F$ on the diagonal torus
$A_n(F) = (\mathrm{Fin}\,n \to F^\times)$. -/
noncomputable def borelModularChar (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {n : ℕ} (a : Fin n → Fˣ) : ℝ≥0 :=
  ∏ j : Fin n, ∏ k ∈ Finset.univ.filter (fun k : Fin n ↦ j < k),
    ((TauCeti.normalizedAbsoluteValue F ((a j : F) / (a k : F)) : ℚ≥0) : ℝ≥0)

lemma borelModularChar_def (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {n : ℕ} (a : Fin n → Fˣ) :
    borelModularChar F a =
      ∏ j : Fin n, ∏ k ∈ Finset.univ.filter (fun k : Fin n ↦ j < k),
        ((TauCeti.normalizedAbsoluteValue F ((a j : F) / (a k : F)) : ℚ≥0) : ℝ≥0) := by rfl

/-- Borel modular character $\delta_{B_n}(a) = \prod_{i < j} |a_i / a_j|_F$ expressed in
simple-root coordinates: $\delta_{B_n}(a) = \prod_{i=0}^{n-2} |\alpha_i(a)|_F^{(i+1)(n-1-i)}$. -/
theorem borelModularChar_torusOfSimpleRoots {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {n : ℕ} (hn : 1 ≤ n)
    (t : Fin (n - 1) → Fˣ) (z : Fˣ) :
    borelModularChar F (torusOfSimpleRoots hn t z) =
      ∏ i : Fin (n - 1),
        ((TauCeti.normalizedAbsoluteValue F (t i : F) : ℚ≥0) : ℝ≥0) ^
          ((i.1 + 1) * (n - 1 - i.1)) := by
  let a := torusOfSimpleRoots hn t z
  have hratio : ∀ (j k : Fin n), j < k →
      ((a j : F) / (a k : F)) =
        ∏ i ∈ Finset.univ.filter (fun i : Fin (n - 1) ↦ j.1 ≤ i.1 ∧ i.1 < k.1), (t i : F) := by
    intro j k hjk
    have hsub : Finset.univ.filter (fun i : Fin (n - 1) ↦ k.1 ≤ i.1) ⊆
        Finset.univ.filter (fun i : Fin (n - 1) ↦ j.1 ≤ i.1) := by
      intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; omega
    have hsdiff :
        Finset.univ.filter (fun i : Fin (n - 1) ↦ j.1 ≤ i.1) \
          Finset.univ.filter (fun i : Fin (n - 1) ↦ k.1 ≤ i.1) =
        Finset.univ.filter (fun i : Fin (n - 1) ↦ j.1 ≤ i.1 ∧ i.1 < k.1) := by
      ext i; simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    have hmul :
        (∏ i ∈ Finset.univ.filter (fun i : Fin (n - 1) ↦ j.1 ≤ i.1), t i) =
        (∏ i ∈ Finset.univ.filter (fun i : Fin (n - 1) ↦ j.1 ≤ i.1 ∧ i.1 < k.1), t i) *
        (∏ i ∈ Finset.univ.filter (fun i : Fin (n - 1) ↦ k.1 ≤ i.1), t i) := by
      rw [← hsdiff, Finset.prod_sdiff hsub]
    have ha : a j * (a k)⁻¹ =
        ∏ i ∈ Finset.univ.filter (fun i : Fin (n - 1) ↦ j.1 ≤ i.1 ∧ i.1 < k.1), t i := by
      let Q := ∏ i ∈ Finset.univ.filter (fun i : Fin (n - 1) ↦ j.1 ≤ i.1 ∧ i.1 < k.1), t i
      let P := ∏ i ∈ Finset.univ.filter (fun i : Fin (n - 1) ↦ k.1 ≤ i.1), t i
      change z * (∏ i ∈ Finset.univ.filter (fun i : Fin (n - 1) ↦ j.1 ≤ i.1), t i) * (z * P)⁻¹ = Q
      rw [hmul]
      change z * (Q * P) * (z * P)⁻¹ = Q
      rw [mul_inv, mul_comm Q P, ← mul_assoc z P, mul_comm (z * P) Q, mul_assoc Q,
        mul_assoc z P, mul_comm z⁻¹ P⁻¹, ← mul_assoc P, mul_inv_cancel, one_mul, mul_inv_cancel,
        mul_one]
    rw [div_eq_mul_inv, ← Units.val_inv_eq_inv_val, ← Units.val_mul, ha]
    exact map_prod (Units.coeHom F) t _
  let f : Fin (n - 1) → ℝ≥0 := fun i ↦
    ((TauCeti.normalizedAbsoluteValue F (t i : F) : ℚ≥0) : ℝ≥0)
  rw [borelModularChar_def]
  calc
    ∏ j : Fin n, ∏ k ∈ Finset.univ.filter (fun k : Fin n ↦ j < k),
        ((TauCeti.normalizedAbsoluteValue F ((a j : F) / (a k : F)) : ℚ≥0) : ℝ≥0)
      = ∏ j : Fin n, ∏ k ∈ Finset.univ.filter (fun k : Fin n ↦ j < k),
          ∏ i ∈ Finset.univ.filter (fun i : Fin (n - 1) ↦ j.1 ≤ i.1 ∧ i.1 < k.1), f i := by
          refine Finset.prod_congr rfl fun j _ ↦ Finset.prod_congr rfl fun k hk ↦ ?_
          rw [hratio j k (Finset.mem_filter.mp hk).2, map_prod]
          exact map_prod (NNRat.castHom ℝ≥0) _ _
    _ = ∏ j : Fin n, ∏ k : Fin n, ∏ i : Fin (n - 1),
          if j.1 ≤ i.1 ∧ i.1 < k.1 then f i else 1 := by
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          rw [Finset.prod_filter]
          refine Finset.prod_congr rfl fun k _ ↦ ?_
          by_cases hjk : j < k
          · simp only [hjk, ↓reduceIte, Finset.prod_filter]
          · simp only [hjk, ↓reduceIte]
            symm
            refine Finset.prod_eq_one fun i _ ↦ ?_
            have hnot : ¬ (j.1 ≤ i.1 ∧ i.1 < k.1) := fun ⟨h1, h2⟩ ↦
              hjk (Nat.lt_of_le_of_lt h1 h2)
            simp [hnot]
    _ = ∏ i : Fin (n - 1), ∏ j : Fin n, ∏ k : Fin n,
          if j.1 ≤ i.1 ∧ i.1 < k.1 then f i else 1 := by
          calc
            _ = ∏ j : Fin n, ∏ i : Fin (n - 1), ∏ k : Fin n,
                  if j.1 ≤ i.1 ∧ i.1 < k.1 then f i else 1 :=
                  Finset.prod_congr rfl fun _ _ ↦ Finset.prod_comm
            _ = _ := Finset.prod_comm
    _ = ∏ i : Fin (n - 1), f i ^ ((i.1 + 1) * (n - 1 - i.1)) := by
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          have hinner : ∀ j : Fin n,
              (∏ k : Fin n, if j.1 ≤ i.1 ∧ i.1 < k.1 then f i else 1) =
                if j.1 ≤ i.1 then f i ^ (n - 1 - i.1) else 1 := by
            intro j
            by_cases hj : j.1 ≤ i.1
            · simp only [hj, true_and, ↓reduceIte, ← Finset.prod_filter, Finset.prod_const,
                card_filter_gt_fin (n := n) i.1 (by omega)]
            · simp [hj]
          simp only [hinner, ← Finset.prod_filter, Finset.prod_const, ← pow_mul,
            card_filter_le_fin (n := n) i.1 (by omega), mul_comm (n - 1 - i.1)]

/-- Elementary simple-root unipotent matrix
$u_{i, i+1}(x) = I_n + x E_{i, i+1} \in \mathrm{GL}_n(R)$. -/
def simpleRootUnipotent {R : Type*} [CommRing R] (n : ℕ) (i : Fin (n - 1)) (x : R) :
    GL (Fin n) R where
  val := 1 + Matrix.single ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ x
  inv := 1 + Matrix.single ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ (-x)
  val_inv := by
    have hmul0 : Matrix.single (⟨i.1, by omega⟩ : Fin n) (⟨i.1 + 1, by omega⟩ : Fin n) x *
        Matrix.single (⟨i.1, by omega⟩ : Fin n) (⟨i.1 + 1, by omega⟩ : Fin n) (-x) = 0 := by
      ext r c; rw [Matrix.mul_apply, Matrix.zero_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      simp only [Matrix.single, Matrix.of_apply, Fin.ext_iff]
      split_ifs <;> first | omega | simp
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul, hmul0, add_zero, add_assoc, ← Matrix.single_add, neg_add_cancel,
      Matrix.single_zero, add_zero]
  inv_val := by
    have hmul0 : Matrix.single (⟨i.1, by omega⟩ : Fin n) (⟨i.1 + 1, by omega⟩ : Fin n) (-x) *
        Matrix.single (⟨i.1, by omega⟩ : Fin n) (⟨i.1 + 1, by omega⟩ : Fin n) x = 0 := by
      ext r c; rw [Matrix.mul_apply, Matrix.zero_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      simp only [Matrix.single, Matrix.of_apply, Fin.ext_iff]
      split_ifs <;> first | omega | simp
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul, hmul0, add_zero, add_assoc, ← Matrix.single_add, add_neg_cancel,
      Matrix.single_zero, add_zero]

@[simp, grind =] lemma simpleRootUnipotent_val_apply {R : Type*} [CommRing R] (n : ℕ)
    (i : Fin (n - 1)) (x : R) (r c : Fin n) :
    (simpleRootUnipotent n i x).val r c =
      (1 : Matrix (Fin n) (Fin n) R) r c +
        if r.1 = i.1 ∧ c.1 = i.1 + 1 then x else 0 := by
  unfold simpleRootUnipotent
  simp only [Matrix.add_apply, Matrix.single, Matrix.of_apply, Fin.ext_iff, eq_comm]

@[simp, grind =] lemma simpleRootUnipotent_inv_apply {R : Type*} [CommRing R] (n : ℕ)
    (i : Fin (n - 1)) (x : R) (r c : Fin n) :
    ((simpleRootUnipotent n i x)⁻¹ : GL (Fin n) R).val r c =
      (1 : Matrix (Fin n) (Fin n) R) r c +
        if r.1 = i.1 ∧ c.1 = i.1 + 1 then -x else 0 := by
  change (simpleRootUnipotent n i x).inv r c = _
  unfold simpleRootUnipotent
  simp only [Matrix.add_apply, Matrix.single, Matrix.of_apply, Fin.ext_iff, eq_comm]

@[simp, grind =] lemma simpleRootUnipotent_zero {R : Type*} [CommRing R] (n : ℕ)
    (i : Fin (n - 1)) : simpleRootUnipotent n i (0 : R) = 1 := by
  ext r c; simp

/-- Every elementary simple-root unipotent matrix lies in the maximal unipotent subgroup
$N_n(R)$. -/
theorem simpleRootUnipotent_mem_maxUnipotentSubgroup {R : Type*} [CommRing R] (n : ℕ)
    (i : Fin (n - 1)) (x : R) :
    simpleRootUnipotent n i x ∈ AutomorphicForm.maxUnipotentSubgroup R n := by
  rw [AutomorphicForm.maxUnipotentSubgroup_def, AutomorphicForm.mem_blockUnipotentSubgroup_iff]
  refine ⟨fun r c hrc ↦ ?_, fun r c hrc ↦ ?_, fun r c hrc ↦ ?_, fun r c hrc ↦ ?_⟩
  · have hEq : r = c := hrc; subst hEq
    simp only [simpleRootUnipotent_val_apply]
    have hnot : ¬ (r.1 = i.1 ∧ r.1 = i.1 + 1) := by omega
    simp [hnot]
  · have hlt : c.1 < r.1 := hrc
    have hne : r ≠ c := fun h ↦ by subst h; omega
    have hnot : ¬ (r.1 = i.1 ∧ c.1 = i.1 + 1) := by omega
    simp [simpleRootUnipotent_val_apply, hne, hnot]
  · have hEq : r = c := hrc; subst hEq
    rw [simpleRootUnipotent_inv_apply]
    have hnot : ¬ (r.1 = i.1 ∧ r.1 = i.1 + 1) := by omega
    simp [hnot]
  · have hlt : c.1 < r.1 := hrc
    have hne : r ≠ c := fun h ↦ by subst h; omega
    rw [simpleRootUnipotent_inv_apply]
    have hnot : ¬ (r.1 = i.1 ∧ c.1 = i.1 + 1) := by omega
    simp [hne, hnot]

/-- Evaluation of the standard generic unipotent character $\psi_n$ on $u_{i, i+1}(x)$ equals
$\psi(x)$. -/
theorem genericUnipotentChar_simpleRootUnipotent {R : Type*} [CommRing R] (n : ℕ)
    (ψ : AddChar R ℂ) (i : Fin (n - 1)) (x : R) :
    PaperLib.ZelevinskyLanglands.genericUnipotentChar R n ψ
      ⟨simpleRootUnipotent n i x, simpleRootUnipotent_mem_maxUnipotentSubgroup n i x⟩ = ψ x := by
  rw [PaperLib.ZelevinskyLanglands.genericUnipotentChar_apply, AutomorphicForm.superdiagSum_def]
  congr 1
  rw [Finset.sum_eq_single (⟨i.1, by omega⟩ : Fin n)]
  · rw [Finset.sum_eq_single (⟨i.1 + 1, by omega⟩ : Fin n)]
    · have hne : (⟨i.1, by omega⟩ : Fin n) ≠ ⟨i.1 + 1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      simp [simpleRootUnipotent_val_apply, hne]
    · intro c hc hne
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
      exact absurd (Fin.ext hc) hne
    · intro hnot; exact absurd (by simp) hnot
  · intro r _ hr
    refine Finset.sum_eq_zero fun c hc ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    have hne : r ≠ c := fun h ↦ by subst h; omega
    have hri : r.1 ≠ i.1 := fun h ↦ hr (Fin.ext h)
    simp [simpleRootUnipotent_val_apply, hne, hri]
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

/-- Torus conjugation identity:
$\mathrm{diag}(a) \cdot u_{i,i+1}(x) = u_{i,i+1}(\alpha_i(a) x) \cdot \mathrm{diag}(a)$. -/
theorem diagUnit_mul_simpleRootUnipotent {F : Type u} [Field F] {n : ℕ}
    (a : Fin n → Fˣ) (i : Fin (n - 1)) (x : F) :
    PaperLib.ZelevinskyLanglands.diagUnit a * simpleRootUnipotent n i x =
      simpleRootUnipotent n i ((simpleRoot a i : F) * x) *
        PaperLib.ZelevinskyLanglands.diagUnit a := by
  ext r c
  change ((PaperLib.ZelevinskyLanglands.diagUnit a).val *
      (simpleRootUnipotent n i x).val) r c =
    ((simpleRootUnipotent n i ((simpleRoot a i : F) * x)).val *
      (PaperLib.ZelevinskyLanglands.diagUnit a).val) r c
  rw [PaperLib.ZelevinskyLanglands.diagUnit_val, Matrix.diagonal_mul, Matrix.mul_diagonal]
  simp only [simpleRootUnipotent_val_apply, Matrix.one_apply, mul_add, add_mul]
  by_cases hrc : r = c
  · subst hrc
    have hnot : ¬ (r.1 = i.1 ∧ r.1 = i.1 + 1) := by omega
    simp [hnot]
  · by_cases hpair : r.1 = i.1 ∧ c.1 = i.1 + 1
    · rcases hpair with ⟨hr, hc⟩
      have hr' : r = ⟨i.1, by omega⟩ := Fin.ext hr
      have hc' : c = ⟨i.1 + 1, by omega⟩ := Fin.ext hc
      simp only [hrc, ↓reduceIte, mul_zero, zero_mul, zero_add, hr, hc, and_self, simpleRoot,
        Units.val_mul, Units.val_inv_eq_inv_val]
      simp only [hr', hc']
      field_simp [(a ⟨i.1 + 1, by omega⟩).ne_zero]
    · simp [hrc, hpair]

theorem continuous_simpleRootUnipotent {F : Type u} [Field F] [TopologicalSpace F]
    [IsTopologicalRing F] (n : ℕ) (i : Fin (n - 1)) :
    Continuous (simpleRootUnipotent n i : F → GL (Fin n) F) := by
  rw [Units.isInducing_embedProduct.continuous_iff]
  refine Continuous.prodMk ?_ (MulOpposite.continuous_op.comp ?_)
  · refine continuous_pi fun r ↦ continuous_pi fun c ↦ ?_
    have hfun : (fun x : F ↦ (simpleRootUnipotent n i x).val r c) =
        fun x : F ↦ (1 : Matrix (Fin n) (Fin n) F) r c +
          if r.1 = i.1 ∧ c.1 = i.1 + 1 then x else 0 :=
      funext fun x ↦ simpleRootUnipotent_val_apply n i x r c
    rw [hfun]
    by_cases h : r.1 = i.1 ∧ c.1 = i.1 + 1
    · have hfn : (fun x : F ↦ (1 : Matrix (Fin n) (Fin n) F) r c +
          if r.1 = i.1 ∧ c.1 = i.1 + 1 then x else 0) =
          fun x : F ↦ (1 : Matrix (Fin n) (Fin n) F) r c + x := funext fun _ ↦ by simp [h]
      rw [hfn]; exact continuous_const.add continuous_id
    · simp only [h, ↓reduceIte, add_zero]; exact continuous_const
  · refine continuous_pi fun r ↦ continuous_pi fun c ↦ ?_
    have hfun : (fun x : F ↦ ((simpleRootUnipotent n i x)⁻¹ : GL (Fin n) F).val r c) =
        fun x : F ↦ (1 : Matrix (Fin n) (Fin n) F) r c +
          if r.1 = i.1 ∧ c.1 = i.1 + 1 then -x else 0 :=
      funext fun x ↦ simpleRootUnipotent_inv_apply n i x r c
    rw [hfun]
    by_cases h : r.1 = i.1 ∧ c.1 = i.1 + 1
    · have hfn : (fun x : F ↦ (1 : Matrix (Fin n) (Fin n) F) r c +
          if r.1 = i.1 ∧ c.1 = i.1 + 1 then -x else 0) =
          fun x : F ↦ (1 : Matrix (Fin n) (Fin n) F) r c + (-x) := funext fun _ ↦ by simp [h]
      rw [hfn]; exact continuous_const.add continuous_neg
    · simp only [h, ↓reduceIte, add_zero]; exact continuous_const

end SimpleRoots

/-! ### Section 2: Smooth Whittaker functions and unconditional simple-root cutoff -/

section SmoothWhittaker

/-- A function $W : \mathrm{GL}_n(F) \to \mathbb{C}$ is a **smooth $(N_n, \psi_n)$-Whittaker
function** if it transforms on the left by `PaperLib.ZelevinskyLanglands.genericUnipotentChar F n ψ`
and is invariant under right translation by some compact open subgroup $K \le \mathrm{GL}_n(F)$. -/
@[expose] def IsSmoothWhittaker (F : Type u) [Field F] [TopologicalSpace F]
    (n : ℕ) (ψ : AddChar F ℂ) (W : GL (Fin n) F → ℂ) : Prop :=
  (∀ (u : AutomorphicForm.maxUnipotentSubgroup F n) (g : GL (Fin n) F),
    W ((u : GL (Fin n) F) * g) =
      PaperLib.ZelevinskyLanglands.genericUnipotentChar F n ψ u * W g) ∧
  (∃ K : OpenSubgroup (GL (Fin n) F), IsCompact (K : Set (GL (Fin n) F)) ∧
    ∀ k ∈ K, ∀ g : GL (Fin n) F, W (g * k) = W g)

@[grind =] theorem isSmoothWhittaker_iff {F : Type u} [Field F] [TopologicalSpace F]
    {n : ℕ} {ψ : AddChar F ℂ} {W : GL (Fin n) F → ℂ} :
    IsSmoothWhittaker F n ψ W ↔
      (∀ (u : AutomorphicForm.maxUnipotentSubgroup F n) (g : GL (Fin n) F),
        W ((u : GL (Fin n) F) * g) =
          PaperLib.ZelevinskyLanglands.genericUnipotentChar F n ψ u * W g) ∧
      (∃ K : OpenSubgroup (GL (Fin n) F), IsCompact (K : Set (GL (Fin n) F)) ∧
        ∀ k ∈ K, ∀ g : GL (Fin n) F, W (g * k) = W g) := Iff.rfl

/-- Right translation $R(h) W(g) = W(g h)$ on functions on a group $G$. -/
@[expose] def rightTranslate {G : Type*} [Group G] (h : G) (W : G → ℂ) : G → ℂ :=
  fun g ↦ W (g * h)

@[simp, grind =] lemma rightTranslate_apply {G : Type*} [Group G] (h : G) (W : G → ℂ) (g : G) :
    rightTranslate h W g = W (g * h) := rfl

@[simp, grind =] theorem rightTranslate_one {G : Type*} [Group G] (W : G → ℂ) :
    rightTranslate (1 : G) W = W := by ext g; simp

theorem rightTranslate_mul {G : Type*} [Group G] (h₁ h₂ : G) (W : G → ℂ) :
    rightTranslate h₁ (rightTranslate h₂ W) = rightTranslate (h₁ * h₂) W := by
  ext g; simp [mul_assoc]

/-- Right translation preserves smoothness and $(N_n, \psi_n)$-equivariance. -/
theorem IsSmoothWhittaker.rightTranslate {F : Type u} [Field F] [TopologicalSpace F]
    [IsTopologicalRing F] {n : ℕ} {ψ : AddChar F ℂ} {W : GL (Fin n) F → ℂ}
    (hW : IsSmoothWhittaker F n ψ W) (h : GL (Fin n) F) :
    IsSmoothWhittaker F n ψ (rightTranslate h W) := by
  obtain ⟨hL, K, hKc, hR⟩ := hW
  refine ⟨fun u g ↦ by simpa [rightTranslate, mul_assoc] using hL u (g * h), ?_⟩
  let conjAut : GL (Fin n) F ≃ₜ* GL (Fin n) F :=
    { toMulEquiv := MulAut.conj h⁻¹
      continuous_toFun := (continuous_const.mul continuous_id).mul continuous_const
      continuous_invFun := (continuous_const.mul continuous_id).mul continuous_const }
  have hcont : Continuous conjAut.toMonoidHom := conjAut.continuous
  let K' : OpenSubgroup (GL (Fin n) F) := K.comap conjAut.toMonoidHom hcont
  refine ⟨K', ?_, fun k hk g ↦ ?_⟩
  · have hset : (K' : Set (GL (Fin n) F)) = conjAut.symm '' (K : Set (GL (Fin n) F)) := by
      ext x
      simp only [Set.mem_image, SetLike.mem_coe]
      refine ⟨fun hx ↦ ⟨conjAut x, hx, conjAut.symm_apply_apply x⟩, fun ⟨y, hy, hyx⟩ ↦ ?_⟩
      change conjAut x ∈ K
      rw [← hyx, conjAut.apply_symm_apply]; exact hy
    rw [hset]
    exact hKc.image conjAut.continuous_invFun
  · have hk' : h⁻¹ * k * h ∈ K := by simpa [K', conjAut, MulAut.conj_apply] using hk
    change W (g * k * h) = W (g * h)
    have heq : g * k * h = (g * h) * (h⁻¹ * k * h) := by group
    rw [heq]; exact hR (h⁻¹ * k * h) hk' (g * h)

/-- The $\mathbb{C}$-vector space of smooth $(N_n, \psi_n)$-Whittaker functions on
$\mathrm{GL}_n(F)$. -/
def whittakerSubmodule (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (n : ℕ) (ψ : AddChar F ℂ) :
    Submodule ℂ (GL (Fin n) F → ℂ) where
  carrier := {W | IsSmoothWhittaker F n ψ W}
  zero_mem' :=
    ⟨fun _ _ ↦ by simp,
     ⟨⟨PaperLib.ZelevinskyLanglands.glIntCompactSubgroup F n,
       PaperLib.ZelevinskyLanglands.isOpen_glIntCompactSubgroup F n⟩,
      PaperLib.ZelevinskyLanglands.isCompact_glIntCompactSubgroup F n, fun _ _ _ ↦ rfl⟩⟩
  add_mem' := by
    rintro W₁ W₂ ⟨hL₁, K₁, hKc₁, hR₁⟩ ⟨hL₂, K₂, _, hR₂⟩
    refine ⟨fun u g ↦ by simp only [Pi.add_apply, hL₁ u g, hL₂ u g, mul_add],
      ⟨K₁ ⊓ K₂, hKc₁.of_isClosed_subset (K₁ ⊓ K₂).isClosed (fun _ hx ↦ hx.1),
       fun k hk g ↦ by simp only [Pi.add_apply, hR₁ k hk.1 g, hR₂ k hk.2 g]⟩⟩
  smul_mem' := by
    rintro c W ⟨hL, K, hKc, hR⟩
    refine ⟨fun u g ↦ by simp only [Pi.smul_apply, smul_eq_mul, hL u g]; ring,
      ⟨K, hKc, fun k hk g ↦ by simp only [Pi.smul_apply, hR k hk g]⟩⟩

@[simp, grind =] theorem mem_whittakerSubmodule_iff {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {n : ℕ} {ψ : AddChar F ℂ}
    {W : GL (Fin n) F → ℂ} :
    W ∈ whittakerSubmodule F n ψ ↔ IsSmoothWhittaker F n ψ W := Iff.rfl

/-- **Unconditional Simple-Root Cutoff Theorem (JPSS 1983, Proposition 2.2 cone bound)**:
Every smooth $(N_n, \psi_n)$-Whittaker function $W$ on $\mathrm{GL}_n(F)$ (for any nontrivial
smooth unitary additive character $\psi$) vanishes outside a uniform simple-root cone:
there exists $M \in \mathbb{Z}$ such that for all $a \in A_n(F)$ and
$k \in \mathrm{GL}_n(\mathcal{O}_F)$, if $W(\mathrm{diag}(a) k) \neq 0$, then
$\alpha_i(a) \in \varpi^{-M} \mathcal{O}_F$ for every $i \in \{0, \dots, n - 2\}$. -/
theorem exists_simpleRoot_cutoff_of_isSmoothWhittaker {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {n : ℕ} {ψ : AddChar F ℂ}
    (hψ : ZelevinskyLanglands.IsSmoothUnitaryChar ψ) {W : GL (Fin n) F → ℂ}
    (hW : IsSmoothWhittaker F n ψ W) :
    ∃ M : ℤ, ∀ (a : Fin n →
      Fˣ) (k : PaperLib.ZelevinskyLanglands.glIntCompactSubgroup F n) (i : Fin (n - 1)),
      W (PaperLib.ZelevinskyLanglands.diagUnit a * (k : GL (Fin n) F)) ≠ 0 →
        ((simpleRoot a i : Fˣ) : F) ∈ ZelevinskyLanglands.valBall F (-M) := by
  obtain ⟨hL, K, _, hR⟩ := hW
  have hK_compact :
      IsCompact (PaperLib.ZelevinskyLanglands.glIntCompactSubgroup F n : Set (GL (Fin n) F)) :=
    PaperLib.ZelevinskyLanglands.isCompact_glIntCompactSubgroup F n
  have hN_each : ∀ i : Fin (n - 1), ∃ N : ℤ,
      ∀ (k : PaperLib.ZelevinskyLanglands.glIntCompactSubgroup F n) (x : F),
        x ∈ ZelevinskyLanglands.valBall F N →
          (k : GL (Fin n) F)⁻¹ * simpleRootUnipotent n i x * (k : GL (Fin n) F) ∈ K := by
    intro i
    let conjMap : GL (Fin n) F × F → GL (Fin n) F :=
      fun p ↦ p.1⁻¹ * simpleRootUnipotent n i p.2 * p.1
    have hcont : Continuous conjMap :=
      ((continuous_inv.comp continuous_fst).mul
        ((continuous_simpleRootUnipotent n i).comp continuous_snd)).mul continuous_fst
    let Kn : Set (GL (Fin n) F) :=
      (PaperLib.ZelevinskyLanglands.glIntCompactSubgroup F n : Set (GL (Fin n) F))
    have hopen : IsOpen (conjMap ⁻¹' (K : Set (GL (Fin n) F))) := K.isOpen.preimage hcont
    have hsub : Kn ×ˢ ({0} : Set F) ⊆ conjMap ⁻¹' (K : Set (GL (Fin n) F)) := by
      rintro ⟨k, x⟩ ⟨_, hx⟩
      rw [Set.mem_singleton_iff] at hx; subst hx
      simp [conjMap]
    have hKn_comp : IsCompact Kn := hK_compact
    obtain ⟨U, V, _, hVopen, hKU, h0V, hUV⟩ :=
      generalized_tube_lemma hKn_comp isCompact_singleton hopen hsub
    obtain ⟨N, hN⟩ := ZelevinskyLanglands.exists_valBall_subset_of_mem_nhds_zero
      (hVopen.mem_nhds (h0V (Set.mem_singleton 0)))
    refine ⟨N, fun k x hx ↦ ?_⟩
    have hkU : (k : GL (Fin n) F) ∈ U := hKU k.2
    have hxV : x ∈ V := hN hx
    have hmem : ((k : GL (Fin n) F), x) ∈ conjMap ⁻¹' (K : Set (GL (Fin n) F)) := hUV ⟨hkU, hxV⟩
    exact hmem
  choose N_i hN_i using hN_each
  let N : ℤ := ∑ i : Fin (n - 1), |N_i i|
  have hN_ge : ∀ i : Fin (n - 1), N_i i ≤ N := fun i ↦
    (le_abs_self (N_i i)).trans
      (Finset.single_le_sum (fun j _ ↦ abs_nonneg (N_i j)) (Finset.mem_univ i))
  obtain ⟨c, _, x₀, hx₀_ball, hx₀_ne⟩ := ZelevinskyLanglands.exists_conductor hψ
  refine ⟨N - c, fun a k i hne ↦ ?_⟩
  by_contra hnot
  rw [ZelevinskyLanglands.mem_valBall_iff_normalizedAbsoluteValue_le] at hnot
  push Not at hnot
  have hq_gt : (1 : ℚ≥0) < (Nat.card 𝓀[F] : ℚ≥0) := by
    exact_mod_cast (Finite.one_lt_card (α := 𝓀[F]))
  let α : Fˣ := simpleRoot a i
  rw [TauCeti.normalizedAbsoluteValue_coe α, neg_neg] at hnot
  have hexp_lt : N - c < -(TauCeti.normalizedValuation F α).toAdd := by
    by_contra hle; push Not at hle
    exact not_lt_of_ge (zpow_le_zpow_right₀ hq_gt.le hle) hnot
  have hv_le : (TauCeti.normalizedValuation F α).toAdd ≤ c - N - 1 := by omega
  let x : F := ((α⁻¹ : Fˣ) : F) * x₀
  have hx_ball : x ∈ ZelevinskyLanglands.valBall F N := by
    rw [ZelevinskyLanglands.mem_valBall_iff_normalizedAbsoluteValue_le] at hx₀_ball ⊢
    rw [map_mul, TauCeti.normalizedAbsoluteValue_coe α⁻¹]
    have hinv_val : -(TauCeti.normalizedValuation F α⁻¹).toAdd =
        (TauCeti.normalizedValuation F α).toAdd := by simp [map_inv, toAdd_inv]
    rw [hinv_val]
    calc
      (Nat.card 𝓀[F] : ℚ≥0) ^ (TauCeti.normalizedValuation F α).toAdd *
          TauCeti.normalizedAbsoluteValue F x₀
        ≤ (Nat.card 𝓀[F] : ℚ≥0) ^ (c - N - 1) * (Nat.card 𝓀[F] : ℚ≥0) ^ (-(c - 1)) :=
          mul_le_mul (zpow_le_zpow_right₀ hq_gt.le hv_le) hx₀_ball zero_le zero_le
      _ = (Nat.card 𝓀[F] : ℚ≥0) ^ (-N) := by
          rw [← zpow_add₀ (ne_of_gt (lt_trans zero_lt_one hq_gt))]; congr 1; omega
  have hk_mem := hN_i i k x (ZelevinskyLanglands.valBall_antitone (hN_ge i) hx_ball)
  have hW_eq : W (PaperLib.ZelevinskyLanglands.diagUnit a * (k : GL (Fin n) F)) =
      ψ x₀ * W (PaperLib.ZelevinskyLanglands.diagUnit a * (k : GL (Fin n) F)) := by
    calc
      W (PaperLib.ZelevinskyLanglands.diagUnit a * (k : GL (Fin n) F))
        = W ((PaperLib.ZelevinskyLanglands.diagUnit a * (k : GL (Fin n) F)) *
            ((k : GL (Fin n) F)⁻¹ * simpleRootUnipotent n i x * (k : GL (Fin n) F))) :=
          (hR _ hk_mem _).symm
      _ = W ((PaperLib.ZelevinskyLanglands.diagUnit a * simpleRootUnipotent n i x) *
            (k : GL (Fin n) F)) := by
          congr 1; group
      _ = W ((simpleRootUnipotent n i ((α : F) * x) *
            PaperLib.ZelevinskyLanglands.diagUnit a) * (k : GL (Fin n) F)) := by
          rw [diagUnit_mul_simpleRootUnipotent]
      _ = W ((simpleRootUnipotent n i x₀ : GL (Fin n) F) *
            (PaperLib.ZelevinskyLanglands.diagUnit a * (k : GL (Fin n) F))) := by
          have hαx : (α : F) * x = x₀ := by simp [x]
          rw [hαx, mul_assoc]
      _ = ψ x₀ * W (PaperLib.ZelevinskyLanglands.diagUnit a * (k : GL (Fin n) F)) := by
          simpa only [genericUnipotentChar_simpleRootUnipotent] using
            hL ⟨simpleRootUnipotent n i x₀,
              simpleRootUnipotent_mem_maxUnipotentSubgroup n i x₀⟩
              (PaperLib.ZelevinskyLanglands.diagUnit a * (k : GL (Fin n) F))
  exact hx₀_ne (sub_eq_zero.mp ((mul_eq_zero.mp (show (ψ x₀ - 1) *
    W (PaperLib.ZelevinskyLanglands.diagUnit a * (k : GL (Fin n) F)) =
      0 by linear_combination -hW_eq)).resolve_right hne))

end SmoothWhittaker

section WhittakerGauge

/-- A **Whittaker gauge** on the diagonal torus $A_n(F)$ ($n \ge 1$). -/
noncomputable def whittakerGauge (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {n : ℕ} (hn : 1 ≤ n)
    (σ : Fin (n - 1) → ℝ) (σ₀ : ℝ) (M : ℤ) (a : Fin n → Fˣ) : ℝ :=
  if ∀ i : Fin (n - 1), -M ≤ (TauCeti.normalizedValuation F (simpleRoot a i)).toAdd then
    ((TauCeti.normalizedAbsoluteValue F (a ⟨n - 1, by omega⟩ : F) : ℚ≥0) : ℝ) ^ σ₀ *
      ∏ i : Fin (n - 1),
        ((TauCeti.normalizedAbsoluteValue F (simpleRoot a i : F) : ℚ≥0) : ℝ) ^ (σ i)
  else 0

theorem whittakerGauge_nonneg {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {n : ℕ} (hn : 1 ≤ n)
    (σ : Fin (n - 1) → ℝ) (σ₀ : ℝ) (M : ℤ) (a : Fin n → Fˣ) :
    0 ≤ whittakerGauge F hn σ σ₀ M a := by
  unfold whittakerGauge
  split_ifs
  · exact mul_nonneg (Real.rpow_nonneg (NNRat.cast_nonneg _) _)
      (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (NNRat.cast_nonneg _) _)
  · exact le_rfl

end WhittakerGauge

/-! ### Section 5: Multi-variable torus finite-function expansions and convergence/rationality -/

section TorusMellin

/-- A single tensor-product finite-function term on the diagonal torus $A_n(F)$ ($n \ge 1$) in
simple-root coordinates $t_i = \alpha_i(a)$ and central coordinate $z = a_{n - 1}$. -/
structure TorusFiniteTerm (F : Type u) [Field F] [TopologicalSpace F] (n : ℕ) where
  /-- Scalar coefficient. -/
  coeff : ℂ
  /-- Finite-function factors in the $n - 1$ simple-root coordinates. -/
  rootTerms : Fin (n - 1) → FiniteFuncTerm F
  /-- Finite-function factor in the central coordinate $a_{n-1}$. -/
  centralTerm : FiniteFuncTerm F

/-- A finite linear combination of `TorusFiniteTerm`s on $A_n(F)$. -/
abbrev TorusFiniteExpansion (F : Type u) [Field F] [TopologicalSpace F] (n : ℕ) : Type u :=
  List (TorusFiniteTerm F n)

namespace TorusFiniteTerm

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- Evaluation of a torus finite-function term at $a \in A_n(F)$ ($n \ge 1$). -/
noncomputable def eval {n : ℕ} (hn : 1 ≤ n) (T : TorusFiniteTerm F n) (a : Fin n → Fˣ) : ℂ :=
  T.coeff * T.centralTerm.eval (a ⟨n - 1, by omega⟩) *
    ∏ i : Fin (n - 1), (T.rootTerms i).eval (simpleRoot a i)

/-- Abscissa of absolute convergence for the $\mathrm{GL}_n$-weighted Mellin integral of `T`. -/
noncomputable def abscissa {n : ℕ} (T : TorusFiniteTerm F n) : ℝ :=
  max (T.centralTerm.char.abscissa / (n : ℝ))
    (Finset.univ.fold max 0 fun i : Fin (n - 1) ↦
      ((T.rootTerms i).char.abscissa + (((i.1 + 1) * (n - 1 - i.1) : ℕ) : ℝ)) /
        ((i.1 + 1 : ℕ) : ℝ))

/-- Rational function substitution $f(X) \mapsto f(c \cdot X^k)$ in `RatFunc ℂ` for $c \neq 0$,
$k \ge 1$. -/
noncomputable def substMonomialRatFunc (c : ℂ) (hc : c ≠ 0) (k : ℕ) (hk : 1 ≤ k) :
    RatFunc ℂ →+* RatFunc ℂ :=
  RatFunc.liftRingHom
    ((algebraMap (Polynomial ℂ) (RatFunc ℂ)).comp
      (Polynomial.eval₂RingHom Polynomial.C (Polynomial.C c * Polynomial.X ^ k)))
    (by
      intro p hp
      rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero]
      rw [mem_nonZeroDivisors_iff_ne_zero] at hp
      refine RatFunc.algebraMap_ne_zero ?_
      intro hcomp
      change p.comp (Polynomial.C c * Polynomial.X ^ k) = 0 at hcomp
      have hdeg : (Polynomial.C c * Polynomial.X ^ k).natDegree = k := by
        rw [Polynomial.natDegree_C_mul hc, Polynomial.natDegree_X_pow]
      have hnat : (p.comp (Polynomial.C c * Polynomial.X ^ k)).natDegree = p.natDegree * k := by
        rw [Polynomial.natDegree_comp, hdeg]
      have hp0 : p.natDegree = 0 := by
        rw [hcomp, Polynomial.natDegree_zero] at hnat
        exact (mul_eq_zero.mp hnat.symm).resolve_right (by omega)
      rw [Polynomial.eq_C_of_natDegree_eq_zero hp0] at hcomp hp
      simp only [Polynomial.C_comp] at hcomp; exact hp hcomp)

/-- Canonical rational function in $\mathbb{C}(X)$ representing the torus Mellin integral of `T`. -/
noncomputable def torusMellinRatFunc {n : ℕ} (hn : 1 ≤ n) (T : TorusFiniteTerm F n) :
    RatFunc ℂ :=
  let q : ℂ := (Nat.card 𝓀[F] : ℂ)
  have hq : q ≠ 0 := Nat.cast_ne_zero.mpr (Finite.card_pos (α := 𝓀[F])).ne'
  RatFunc.C T.coeff *
    substMonomialRatFunc 1 one_ne_zero n hn (mellinRatFunc T.centralTerm) *
    ∏ i : Fin (n - 1),
      substMonomialRatFunc (q ^ ((i.1 + 1) * (n - 1 - i.1)))
        (pow_ne_zero _ hq) (i.1 + 1) (Nat.succ_pos _) (mellinRatFunc (T.rootTerms i))

theorem torusMellinRatFunc_def {n : ℕ} (hn : 1 ≤ n) (T : TorusFiniteTerm F n) :
    T.torusMellinRatFunc hn =
      let q : ℂ := (Nat.card 𝓀[F] : ℂ)
      have hq : q ≠ 0 := Nat.cast_ne_zero.mpr (Finite.card_pos (α := 𝓀[F])).ne'
      RatFunc.C T.coeff *
        substMonomialRatFunc 1 one_ne_zero n hn (mellinRatFunc T.centralTerm) *
        ∏ i : Fin (n - 1),
          substMonomialRatFunc (q ^ ((i.1 + 1) * (n - 1 - i.1)))
            (pow_ne_zero _ hq) (i.1 + 1) (Nat.succ_pos _) (mellinRatFunc (T.rootTerms i)) := by
  rfl

end TorusFiniteTerm

/-- Factorized torus Mellin integral of a single `TorusFiniteTerm F n` at $s \in \mathbb{C}$. -/
noncomputable def torusMellinIntegralTerm {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [MeasurableSpace Fˣ] [BorelSpace Fˣ] {n : ℕ} (T : TorusFiniteTerm F n) (s : ℂ) : ℂ :=
  T.coeff *
    (∫ z : Fˣ, T.centralTerm.eval z *
      ((TauCeti.normalizedAbsoluteValue F (z : F) : ℝ) : ℂ) ^ ((n : ℂ) * s)
      ∂(localMulHaar F)) *
    ∏ i : Fin (n - 1),
      ∫ t : Fˣ, (T.rootTerms i).eval t *
        ((TauCeti.normalizedAbsoluteValue F (t : F) : ℝ) : ℂ) ^
          (((i.1 + 1 : ℕ) : ℂ) * s - (((i.1 + 1) * (n - 1 - i.1) : ℕ) : ℂ))
        ∂(localMulHaar F)

/-- Torus Mellin integral of a finite-function expansion `E : TorusFiniteExpansion F n`. -/
noncomputable def torusMellinIntegral {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [MeasurableSpace Fˣ] [BorelSpace Fˣ] {n : ℕ} (E : TorusFiniteExpansion F n) (s : ℂ) : ℂ :=
  (E.map fun T ↦ torusMellinIntegralTerm T s).sum

/-- Rational function in $\mathbb{C}(X)$ attached to a `TorusFiniteExpansion F n`. -/
noncomputable def torusMellinRatFunc {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {n : ℕ} (hn : 1 ≤ n)
    (E : TorusFiniteExpansion F n) : RatFunc ℂ :=
  (E.map fun T ↦ T.torusMellinRatFunc hn).sum

theorem evalRatFunc_substMonomialRatFunc {c : ℂ} (hc : c ≠ 0) {k : ℕ} (hk : 1 ≤ k)
    {f : RatFunc ℂ} {z : ℂ} (hf : f.denom.eval (c * z ^ k) ≠ 0) :
    evalRatFunc (TorusFiniteTerm.substMonomialRatFunc c hc k hk f) z =
      evalRatFunc f (c * z ^ k) := by
  have hmap : TorusFiniteTerm.substMonomialRatFunc c hc k hk f =
      algebraMap (Polynomial ℂ) (RatFunc ℂ) (f.num.comp (Polynomial.C c * Polynomial.X ^ k)) /
      algebraMap (Polynomial ℂ) (RatFunc ℂ) (f.denom.comp (Polynomial.C c * Polynomial.X ^ k)) := by
    rw [TorusFiniteTerm.substMonomialRatFunc, RatFunc.liftRingHom_apply]; rfl
  rw [hmap, evalRatFunc_div_algebraMap (by simpa [Polynomial.eval_comp] using hf)]
  simp [evalRatFunc_def, Polynomial.eval_comp]

/-- **Multi-Variable Torus Mellin Convergence and Rationality Theorem**:
For any `TorusFiniteTerm F n` ($n \ge 1$) and any $s \in \mathbb{C}$ with
$\mathrm{Re}(s) > T.\mathrm{abscissa}$, every coordinate Mellin integrand is `Integrable` and
`torusMellinIntegralTerm T s = evalRatFunc (T.torusMellinRatFunc hn) (q ^ (-s))`. -/
theorem torusMellin_term_converges_and_rational {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [MeasurableSpace Fˣ] [BorelSpace Fˣ] {n : ℕ} (hn : 1 ≤ n)
    (T : TorusFiniteTerm F n) {s : ℂ} (hs : T.abscissa < s.re) :
    Integrable
      (fun z : Fˣ ↦ T.centralTerm.eval z *
        ((TauCeti.normalizedAbsoluteValue F (z : F) : ℝ) : ℂ) ^ ((n : ℂ) * s))
      (localMulHaar F) ∧
    (∀ i : Fin (n - 1), Integrable
      (fun t : Fˣ ↦ (T.rootTerms i).eval t *
        ((TauCeti.normalizedAbsoluteValue F (t : F) : ℝ) : ℂ) ^
          (((i.1 + 1 : ℕ) : ℂ) * s - (((i.1 + 1) * (n - 1 - i.1) : ℕ) : ℂ)))
      (localMulHaar F)) ∧
    torusMellinIntegralTerm T s =
      evalRatFunc (T.torusMellinRatFunc hn) ((Nat.card 𝓀[F] : ℂ) ^ (-s)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsc : T.centralTerm.char.abscissa < ((n : ℂ) * s).re := by
    have h1 : T.centralTerm.char.abscissa / (n : ℝ) < s.re := lt_of_le_of_lt (le_max_left _ _) hs
    rw [div_lt_iff₀ hn_pos, mul_comm] at h1
    simpa [Complex.mul_re] using h1
  have hsr : ∀ i : Fin (n - 1),
      (T.rootTerms i).char.abscissa <
        (((i.1 + 1 : ℕ) : ℂ) * s - (((i.1 + 1) * (n - 1 - i.1) : ℕ) : ℂ)).re := fun i ↦ by
    have hfold := (Finset.le_fold_max (b := 0) (s := Finset.univ)
      (f := fun j : Fin (n - 1) ↦
        ((T.rootTerms j).char.abscissa + (((j.1 + 1) * (n - 1 - j.1) : ℕ) : ℝ)) /
          ((j.1 + 1 : ℕ) : ℝ))
      (c := ((T.rootTerms i).char.abscissa + (((i.1 + 1) * (n - 1 - i.1) : ℕ) : ℝ)) /
        ((i.1 + 1 : ℕ) : ℝ))).mpr (Or.inr ⟨i, Finset.mem_univ i, le_rfl⟩)
    have h1 := lt_of_le_of_lt (hfold.trans (le_max_right _ _)) hs
    have hi_pos : (0 : ℝ) < ((i.1 + 1 : ℕ) : ℝ) := by positivity
    rw [div_lt_iff₀ hi_pos] at h1
    simp only [Complex.sub_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul,
      sub_zero]
    push_cast at h1 ⊢; linarith
  refine ⟨integrable_mellin_finiteFuncTerm T.centralTerm hsc,
    fun i ↦ integrable_mellin_finiteFuncTerm (T.rootTerms i) (hsr i), ?_⟩
  rw [torusMellinIntegralTerm, mellinIntegral_finiteFuncTerm_eq_evalRatFunc T.centralTerm hsc]
  have hprod_eval :
      (∏ i : Fin (n - 1),
        ∫ t : Fˣ, (T.rootTerms i).eval t *
          ((TauCeti.normalizedAbsoluteValue F (t : F) : ℝ) : ℂ) ^
            (((i.1 + 1 : ℕ) : ℂ) * s - (((i.1 + 1) * (n - 1 - i.1) : ℕ) : ℂ))
          ∂(localMulHaar F)) =
      ∏ i : Fin (n - 1),
        evalRatFunc (mellinRatFunc (T.rootTerms i))
          ((Nat.card 𝓀[F] : ℂ) ^
            (-(((i.1 + 1 : ℕ) : ℂ) * s - (((i.1 + 1) * (n - 1 - i.1) : ℕ) : ℂ)))) :=
    Finset.prod_congr rfl fun i _ ↦
      mellinIntegral_finiteFuncTerm_eq_evalRatFunc (T.rootTerms i) (hsr i)
  rw [hprod_eval]
  have hq_ne : (Nat.card 𝓀[F] : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Finite.card_pos (α := 𝓀[F])).ne'
  have hcpow_central : (Nat.card 𝓀[F] : ℂ) ^ (-((n : ℂ) * s)) =
      1 * ((Nat.card 𝓀[F] : ℂ) ^ (-s)) ^ n := by
    rw [one_mul, cpow_natCard_pow]; congr 1; ring
  have hcpow_root : ∀ i : Fin (n - 1),
      (Nat.card 𝓀[F] : ℂ) ^
        (-(((i.1 + 1 : ℕ) : ℂ) * s - (((i.1 + 1) * (n - 1 - i.1) : ℕ) : ℂ))) =
      (Nat.card 𝓀[F] : ℂ) ^ ((i.1 + 1) * (n - 1 - i.1)) *
        ((Nat.card 𝓀[F] : ℂ) ^ (-s)) ^ (i.1 + 1) := fun i ↦ by
    rw [cpow_natCard_pow, ← Complex.cpow_natCast, ← Complex.cpow_add _ _ hq_ne]
    congr 1; push_cast; ring
  have hsubst_denom : ∀ {c : ℂ} (hc : c ≠ 0) {k : ℕ} (hk : 1 ≤ k) {f : RatFunc ℂ},
      f.denom.eval (c * ((Nat.card 𝓀[F] : ℂ) ^ (-s)) ^ k) ≠ 0 →
      (TorusFiniteTerm.substMonomialRatFunc c hc k hk f).denom.eval
        ((Nat.card 𝓀[F] : ℂ) ^ (-s)) ≠ 0 := by
    intro c hc k hk f hf
    let Q : Polynomial ℂ := f.denom.comp (Polynomial.C c * Polynomial.X ^ k)
    have hQ_eval : Q.eval ((Nat.card 𝓀[F] : ℂ) ^ (-s)) ≠ 0 := by
      simpa [Q, Polynomial.eval_comp] using hf
    exact denom_eval_ne_zero_of_dvd ((RatFunc.denom_dvd (fun h ↦ hQ_eval (by simp [h]))).mpr
      ⟨f.num.comp (Polynomial.C c * Polynomial.X ^ k), by
        rw [TorusFiniteTerm.substMonomialRatFunc, RatFunc.liftRingHom_apply]; rfl⟩) hQ_eval
  have hdc := hsubst_denom one_ne_zero hn
    (hcpow_central ▸ mellinRatFunc_denom_eval_ne_zero T.centralTerm hsc)
  have hdr : ∀ i : Fin (n - 1),
      (TorusFiniteTerm.substMonomialRatFunc ((Nat.card 𝓀[F] : ℂ) ^ ((i.1 + 1) * (n - 1 - i.1)))
        (pow_ne_zero _ hq_ne) (i.1 + 1) (Nat.succ_pos _) (mellinRatFunc (T.rootTerms i))).denom.eval
        ((Nat.card 𝓀[F] : ℂ) ^ (-s)) ≠ 0 := fun i ↦
    hsubst_denom (pow_ne_zero _ hq_ne) (Nat.succ_pos _)
      (hcpow_root i ▸ mellinRatFunc_denom_eval_ne_zero (T.rootTerms i) (hsr i))
  have hprod_rat : ∀ (S : Finset (Fin (n - 1))) (g : Fin (n - 1) → RatFunc ℂ),
      (∀ i ∈ S, (g i).denom.eval ((Nat.card 𝓀[F] : ℂ) ^ (-s)) ≠ 0) →
      (∏ i ∈ S, g i).denom.eval ((Nat.card 𝓀[F] : ℂ) ^ (-s)) ≠ 0 ∧
      evalRatFunc (∏ i ∈ S, g i) ((Nat.card 𝓀[F] : ℂ) ^ (-s)) =
        ∏ i ∈ S, evalRatFunc (g i) ((Nat.card 𝓀[F] : ℂ) ^ (-s)) := by
    intro S g hg
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
      obtain ⟨hdS, hevS⟩ := ih (fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
      have hda := hg a (Finset.mem_insert_self a S)
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact ⟨denom_eval_ne_zero_of_dvd (RatFunc.denom_mul_dvd _ _)
        (by rw [Polynomial.eval_mul]; exact mul_ne_zero hda hdS),
        by rw [evalRatFunc_mul hda hdS, hevS]⟩
  obtain ⟨hd_prod, hev_prod⟩ := hprod_rat Finset.univ _ (fun i _ ↦ hdr i)
  have hd_left := denom_eval_ne_zero_of_dvd (RatFunc.denom_mul_dvd (RatFunc.C T.coeff)
    (TorusFiniteTerm.substMonomialRatFunc 1 one_ne_zero n hn (mellinRatFunc T.centralTerm)))
    (by rw [Polynomial.eval_mul, RatFunc.denom_C, Polynomial.eval_one, one_mul]; exact hdc)
  dsimp only [TorusFiniteTerm.torusMellinRatFunc]
  rw [evalRatFunc_mul hd_left hd_prod, evalRatFunc_smul hdc, hev_prod,
    evalRatFunc_substMonomialRatFunc one_ne_zero hn
      (hcpow_central ▸ mellinRatFunc_denom_eval_ne_zero T.centralTerm hsc), ← hcpow_central]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [evalRatFunc_substMonomialRatFunc (pow_ne_zero _ hq_ne) (Nat.succ_pos _)
    (hcpow_root i ▸ mellinRatFunc_denom_eval_ne_zero (T.rootTerms i) (hsr i)), ← hcpow_root i]

/-- **Multi-Variable Torus Gauge Bound**: every `T : TorusFiniteTerm F n` ($n \ge 1$) is
dominated pointwise on $A_n(F)$ by a constant multiple of `whittakerGauge` for any
$\varepsilon > 0$ and any uniform simple-root cutoff $M$ dominating every root factor cutoff. -/
theorem norm_torusFiniteTerm_eval_le_whittakerGauge {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {n : ℕ} (hn : 1 ≤ n)
    (T : TorusFiniteTerm F n) {M : ℤ} (hM : ∀ i : Fin (n - 1), (T.rootTerms i).cutoff ≤ M)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : Fin n → Fˣ,
      ‖T.eval hn a‖ ≤ C * whittakerGauge F hn
        (fun i ↦ -((T.rootTerms i).char.abscissa + ε))
        (-(T.centralTerm.char.abscissa + ε)) M a := by
  obtain ⟨C₀, hC₀_nn, hC₀⟩ := norm_finiteFuncTerm_le_gauge T.centralTerm hε
  choose Cr hCr_nn hCr using fun i : Fin (n - 1) ↦ norm_finiteFuncTerm_le_gauge (T.rootTerms i) hε
  refine ⟨‖T.coeff‖ * C₀ * ∏ i : Fin (n - 1), Cr i,
    mul_nonneg (mul_nonneg (norm_nonneg _) hC₀_nn) (Finset.prod_nonneg fun i _ ↦ hCr_nn i), ?_⟩
  intro a
  rw [TorusFiniteTerm.eval, norm_mul, norm_mul, norm_prod, whittakerGauge]
  by_cases ha : ∀ i : Fin (n - 1), -M ≤ (TauCeti.normalizedValuation F (simpleRoot a i)).toAdd
  · rw [ite_eq_left ha]
    have h0 : ‖T.centralTerm.eval (a ⟨n - 1, by omega⟩)‖ ≤
        C₀ * ((TauCeti.normalizedAbsoluteValue F (a ⟨n - 1, by omega⟩ : F) : ℚ≥0) : ℝ) ^
          (-(T.centralTerm.char.abscissa + ε)) := by
      have h := hC₀ (a ⟨n - 1, by omega⟩)
      split_ifs at h
      · exact h
      · exact h.trans (mul_nonneg hC₀_nn (Real.rpow_nonneg (NNRat.cast_nonneg _) _))
    have hri : ∀ i : Fin (n - 1),
        ‖(T.rootTerms i).eval (simpleRoot a i)‖ ≤
          Cr i * ((TauCeti.normalizedAbsoluteValue F (simpleRoot a i : F) : ℚ≥0) : ℝ) ^
            (-((T.rootTerms i).char.abscissa + ε)) := fun i ↦ by
      have h := hCr i (simpleRoot a i)
      split_ifs at h
      · exact h
      · exact h.trans (mul_nonneg (hCr_nn i) (Real.rpow_nonneg (NNRat.cast_nonneg _) _))
    have hprod_le :
        (∏ i : Fin (n - 1), ‖(T.rootTerms i).eval (simpleRoot a i)‖) ≤
          (∏ i : Fin (n - 1), Cr i) *
            ∏ i : Fin (n - 1),
              ((TauCeti.normalizedAbsoluteValue F (simpleRoot a i : F) : ℚ≥0) : ℝ) ^
                (-((T.rootTerms i).char.abscissa + ε)) := by
      rw [← Finset.prod_mul_distrib]
      have hgen : ∀ s : Finset (Fin (n - 1)),
          (∏ i ∈ s, ‖(T.rootTerms i).eval (simpleRoot a i)‖) ≤
            ∏ i ∈ s, (Cr i * ((TauCeti.normalizedAbsoluteValue F (simpleRoot a i : F) : ℚ≥0) : ℝ) ^
              (-((T.rootTerms i).char.abscissa + ε))) := by
        intro s
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert i s hi ih =>
          rw [Finset.prod_insert hi, Finset.prod_insert hi]
          exact mul_le_mul (hri i) ih (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
            (mul_nonneg (hCr_nn i) (Real.rpow_nonneg (NNRat.cast_nonneg _) _))
      exact hgen Finset.univ
    have h1 := mul_le_mul_of_nonneg_left h0 (norm_nonneg T.coeff)
    have h2 := mul_le_mul h1 hprod_le
      (Finset.prod_nonneg fun i _ ↦ norm_nonneg _)
      (mul_nonneg (norm_nonneg _) (mul_nonneg hC₀_nn (Real.rpow_nonneg (NNRat.cast_nonneg _) _)))
    calc
      ‖T.coeff‖ * ‖T.centralTerm.eval (a ⟨n - 1, by omega⟩)‖ *
          ∏ i : Fin (n - 1), ‖(T.rootTerms i).eval (simpleRoot a i)‖
        ≤ (‖T.coeff‖ * (C₀ *
            ((TauCeti.normalizedAbsoluteValue F (a ⟨n - 1, by omega⟩ : F) : ℚ≥0) : ℝ) ^
              (-(T.centralTerm.char.abscissa + ε)))) *
          ((∏ i : Fin (n - 1), Cr i) *
            ∏ i : Fin (n - 1),
              ((TauCeti.normalizedAbsoluteValue F (simpleRoot a i : F) : ℚ≥0) : ℝ) ^
                (-((T.rootTerms i).char.abscissa + ε))) := h2
      _ = _ := by ring
  · rw [ite_eq_right ha, mul_zero]
    push Not at ha
    obtain ⟨i₀, hi₀⟩ := ha
    have hlt : (TauCeti.normalizedValuation F (simpleRoot a i₀)).toAdd < -(T.rootTerms i₀).cutoff :=
      lt_of_lt_of_le hi₀ (neg_le_neg (hM i₀))
    have hzero : ‖(T.rootTerms i₀).eval (simpleRoot a i₀)‖ = 0 := by
      have h := hCr i₀ (simpleRoot a i₀)
      rw [ite_eq_right (not_le.mpr hlt)] at h
      exact le_antisymm h (norm_nonneg _)
    have hprod0 : ∏ i : Fin (n - 1), ‖(T.rootTerms i).eval (simpleRoot a i)‖ = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₀) hzero
    rw [hprod0, mul_zero]

end TorusMellin

/-! ### Section 6: Principal congruence subgroups and smooth Whittaker test functions -/

section CongruenceWhittaker

private lemma mul_mem_valBall_of_mem_intRing {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {N : ℤ} {a x : F}
    (ha : a ∈ 𝒪[F]) (hx : x ∈ ZelevinskyLanglands.valBall F N) :
    a * x ∈ ZelevinskyLanglands.valBall F N := by
  have ha0 : a ∈ ZelevinskyLanglands.valBall F 0 := by
    rwa [ZelevinskyLanglands.valBall_zero]
  simpa only [zero_add] using ZelevinskyLanglands.mul_mem_valBall ha0 hx

private lemma sum_mem_valBall {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {N : ℤ} {ι : Type*} (s : Finset ι) (f : ι → F)
    (hf : ∀ i ∈ s, f i ∈ ZelevinskyLanglands.valBall F N) :
    ∑ i ∈ s, f i ∈ ZelevinskyLanglands.valBall F N := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ZelevinskyLanglands.zero_mem_valBall N
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact ZelevinskyLanglands.add_mem_valBall (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Principal congruence compact open subgroup
$K_n(N) = \{k \in \mathrm{GL}_n(\mathcal{O}_F) \mid k \equiv I_n \pmod{\varpi^N}\}$
for any $N \ge 1$. -/
noncomputable def principalCongruenceSubgroup (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (n : ℕ) (N : ℤ) (_hN : 1 ≤ N) :
    OpenSubgroup (GL (Fin n) F) where
  carrier := {g : GL (Fin n) F |
    g ∈ PaperLib.ZelevinskyLanglands.glIntCompactSubgroup F n ∧
    ∀ i j : Fin n, g.val i j - (1 : Matrix (Fin n) (Fin n) F) i j ∈
      ZelevinskyLanglands.valBall F N}
  one_mem' := ⟨Subgroup.one_mem _, fun i j ↦ by
    change (1 : Matrix (Fin n) (Fin n) F) i j - (1 : Matrix (Fin n) (Fin n) F) i j ∈ _
    rw [sub_self]; exact ZelevinskyLanglands.zero_mem_valBall N⟩
  mul_mem' := by
    rintro a b ⟨ha_int, ha⟩ ⟨hb_int, hb⟩
    refine ⟨Subgroup.mul_mem _ ha_int hb_int, fun i j ↦ ?_⟩
    have ha_entry : ∀ r c, a.val r c ∈ 𝒪[F] :=
      (PaperLib.ZelevinskyLanglands.mem_glIntCompactSubgroup_iff.mp ha_int).1
    have hsplit : (a.val * b.val) i j - (1 : Matrix (Fin n) (Fin n) F) i j =
        (∑ k : Fin n, a.val i k * (b.val k j - (1 : Matrix (Fin n) (Fin n) F) k j)) +
          (a.val i j - (1 : Matrix (Fin n) (Fin n) F) i j) := by
      have h1 : (a.val * b.val) i j =
          (∑ k : Fin n, a.val i k * (b.val k j - (1 : Matrix (Fin n) (Fin n) F) k j)) +
            a.val i j := by
        rw [Matrix.mul_apply]
        have hsub : ∑ k : Fin n, a.val i k * (b.val k j - (1 : Matrix (Fin n) (Fin n) F) k j) =
            (∑ k : Fin n, a.val i k * b.val k j) -
              ∑ k : Fin n, a.val i k * (1 : Matrix (Fin n) (Fin n) F) k j := by
          simp_rw [mul_sub, Finset.sum_sub_distrib]
        have hdiag : ∑ k : Fin n, a.val i k * (1 : Matrix (Fin n) (Fin n) F) k j = a.val i j := by
          rw [Finset.sum_eq_single j]
          · simp
          · intro k _ hkj; simp [hkj]
          · intro h; exact absurd (Finset.mem_univ j) h
        rw [hsub, hdiag, sub_add_cancel]
      rw [h1]; ring
    change (a.val * b.val) i j - (1 : Matrix (Fin n) (Fin n) F) i j ∈
      ZelevinskyLanglands.valBall F N
    rw [hsplit]
    exact ZelevinskyLanglands.add_mem_valBall
      (sum_mem_valBall Finset.univ _ fun k _ ↦
        mul_mem_valBall_of_mem_intRing (ha_entry i k) (hb k j))
      (ha i j)
  inv_mem' := by
    rintro a ⟨ha_int, ha⟩
    refine ⟨Subgroup.inv_mem _ ha_int, fun i j ↦ ?_⟩
    have hinv_entry : ∀ r c, a.inv r c ∈ 𝒪[F] :=
      (PaperLib.ZelevinskyLanglands.mem_glIntCompactSubgroup_iff.mp ha_int).2
    have hsplit : a.inv i j - (1 : Matrix (Fin n) (Fin n) F) i j =
        -(∑ k : Fin n, a.inv i k * (a.val k j - (1 : Matrix (Fin n) (Fin n) F) k j)) := by
      have hsub : ∑ k : Fin n, a.inv i k * (a.val k j - (1 : Matrix (Fin n) (Fin n) F) k j) =
          (∑ k : Fin n, a.inv i k * a.val k j) -
            ∑ k : Fin n, a.inv i k * (1 : Matrix (Fin n) (Fin n) F) k j := by
        simp_rw [mul_sub, Finset.sum_sub_distrib]
      have hmul : ∑ k : Fin n, a.inv i k * a.val k j = (1 : Matrix (Fin n) (Fin n) F) i j := by
        rw [← Matrix.mul_apply, a.inv_val]
      have hdiag : ∑ k : Fin n, a.inv i k * (1 : Matrix (Fin n) (Fin n) F) k j = a.inv i j := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hkj; simp [hkj]
        · intro h; exact absurd (Finset.mem_univ j) h
      rw [hsub, hmul, hdiag]; ring
    change a.inv i j - (1 : Matrix (Fin n) (Fin n) F) i j ∈ ZelevinskyLanglands.valBall F N
    rw [hsplit]
    exact ZelevinskyLanglands.neg_mem_valBall (sum_mem_valBall Finset.univ _ fun k _ ↦
      mul_mem_valBall_of_mem_intRing (hinv_entry i k) (ha k j))
  isOpen' := by
    have h1 : IsOpen
        (PaperLib.ZelevinskyLanglands.glIntCompactSubgroup F n : Set (GL (Fin n) F)) :=
      PaperLib.ZelevinskyLanglands.isOpen_glIntCompactSubgroup F n
    have h2 : IsOpen {g : GL (Fin n) F |
        ∀ i j : Fin n, g.val i j - (1 : Matrix (Fin n) (Fin n) F) i j ∈
          ZelevinskyLanglands.valBall F N} := by
      have heq : {g : GL (Fin n) F |
          ∀ i j : Fin n, g.val i j - (1 : Matrix (Fin n) (Fin n) F) i j ∈
            ZelevinskyLanglands.valBall F N} =
          ⋂ p : Fin n × Fin n,
            (fun g : GL (Fin n) F ↦ g.val p.1 p.2 - (1 : Matrix (Fin n) (Fin n) F) p.1 p.2) ⁻¹'
              ZelevinskyLanglands.valBall F N := by
        ext g; simp [Prod.forall]
      rw [heq]
      refine isOpen_iInter_of_finite fun p ↦ (ZelevinskyLanglands.isOpen_valBall N).preimage ?_
      exact (((continuous_apply p.2).comp ((continuous_apply p.1).comp
        (Units.continuous_val (M := Matrix (Fin n) (Fin n) F)))).sub continuous_const)
    exact h1.inter h2

theorem mem_principalCongruenceSubgroup_iff {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {n : ℕ} {N : ℤ} {hN : 1 ≤ N}
    {g : GL (Fin n) F} :
    g ∈ principalCongruenceSubgroup F n N hN ↔
      g ∈ PaperLib.ZelevinskyLanglands.glIntCompactSubgroup F n ∧
      ∀ i j : Fin n, g.val i j - (1 : Matrix (Fin n) (Fin n) F) i j ∈
        ZelevinskyLanglands.valBall F N := by rfl

theorem principalCongruenceSubgroup_le_glInt {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (n : ℕ) (N : ℤ) (hN : 1 ≤ N) :
    (principalCongruenceSubgroup F n N hN).toSubgroup ≤
      PaperLib.ZelevinskyLanglands.glIntCompactSubgroup F n :=
  fun _ hg ↦ hg.1

theorem isCompact_principalCongruenceSubgroup {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (n : ℕ) (N : ℤ) (hN : 1 ≤ N) :
    IsCompact (principalCongruenceSubgroup F n N hN : Set (GL (Fin n) F)) :=
  (PaperLib.ZelevinskyLanglands.isCompact_glIntCompactSubgroup F n).of_isClosed_subset
    (principalCongruenceSubgroup F n N hN).isClosed (fun _ hg ↦ hg.1)

theorem genericUnipotentChar_eq_one_of_mem_principalCongruenceSubgroup {F : Type u} [Field F]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] {n : ℕ}
    {ψ : AddChar F ℂ} {c N : ℤ} (hN : 1 ≤ N) (hcN : c ≤ N)
    (hc : ∀ x ∈ ZelevinskyLanglands.valBall F c, ψ x = 1)
    {u : AutomorphicForm.maxUnipotentSubgroup F n}
    (hu : (u : GL (Fin n) F) ∈ principalCongruenceSubgroup F n N hN) :
    PaperLib.ZelevinskyLanglands.genericUnipotentChar F n ψ u = 1 := by
  rw [PaperLib.ZelevinskyLanglands.genericUnipotentChar_apply]
  apply hc
  rw [AutomorphicForm.superdiagSum_def]
  refine sum_mem_valBall Finset.univ _ fun i _ ↦ sum_mem_valBall _ _ fun j hj ↦ ?_
  have hij : i ≠ j := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    intro h; subst h; omega
  have hmem := hu.2 i j
  rw [Matrix.one_apply_ne hij, sub_zero] at hmem
  exact ZelevinskyLanglands.valBall_antitone hcN hmem

/-- Every open subgroup $K \le \mathrm{GL}_n(F)$ contains `principalCongruenceSubgroup F n N hN`
for sufficiently large $N \ge 1$. -/
theorem exists_principalCongruenceSubgroup_le {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {n : ℕ}
    (K : OpenSubgroup (GL (Fin n) F)) :
    ∃ (N : ℤ) (hN : 1 ≤ N), principalCongruenceSubgroup F n N hN ≤ K := by
  have hnhds : (K : Set (GL (Fin n) F)) ∈ nhds (1 : GL (Fin n) F) := K.isOpen.mem_nhds K.one_mem
  have hmat_open : ∃ U : Set (Matrix (Fin n) (Fin n) F),
      U ∈ nhds (1 : Matrix (Fin n) (Fin n) F) ∧
      ∀ g : GL (Fin n) F, g.val ∈ U → g.inv ∈ U → g ∈ K := by
    have hind := (Units.isInducing_embedProduct (M := Matrix (Fin n) (Fin n) F)).nhds_eq_comap
      (x := (1 : GL (Fin n) F))
    rw [hind, Filter.mem_comap] at hnhds
    obtain ⟨W, hW, hWK⟩ := hnhds
    have hW1 : W ∈ nhds ((1 : Matrix (Fin n) (Fin n) F),
        MulOpposite.op (1 : Matrix (Fin n) (Fin n) F)) := hW
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hW1
    obtain ⟨U₁, hU₁, U₂, hU₂, hU⟩ := hW1
    have hU₂' : MulOpposite.op ⁻¹' U₂ ∈ nhds (1 : Matrix (Fin n) (Fin n) F) :=
      MulOpposite.continuous_op.continuousAt.preimage_mem_nhds hU₂
    refine ⟨U₁ ∩ (MulOpposite.op ⁻¹' U₂), Filter.inter_mem hU₁ hU₂', fun g h1 h2 ↦ ?_⟩
    exact hWK (hU ⟨h1.1, h2.2⟩)
  obtain ⟨U, hU, hUK⟩ := hmat_open
  let U' : Set (Fin n → Fin n → F) := U
  have hU' : U' ∈ nhds (fun i j : Fin n ↦ (1 : Matrix (Fin n) (Fin n) F) i j) := hU
  rw [nhds_pi, Filter.mem_pi'] at hU'
  obtain ⟨_, S, hS_mem, hS_sub⟩ := hU'
  have hS_each : ∀ i : Fin n, ∃ N_i : ℤ,
      ∀ row : Fin n → F,
        (∀ j : Fin n, row j - (1 : Matrix (Fin n) (Fin n) F) i j ∈
          ZelevinskyLanglands.valBall F N_i) → row ∈ S i := fun i ↦ by
    have hi := hS_mem i
    rw [nhds_pi, Filter.mem_pi'] at hi
    obtain ⟨_, T, hT_mem, hT_sub⟩ := hi
    have hTj : ∀ j : Fin n, ∃ m : ℤ,
        ∀ x : F, x - (1 : Matrix (Fin n) (Fin n) F) i j ∈ ZelevinskyLanglands.valBall F m →
          x ∈ T j := fun j ↦ by
      have h0 : (fun y : F ↦ y + (1 : Matrix (Fin n) (Fin n) F) i j) ⁻¹' T j ∈ nhds (0 : F) := by
        have hcont : ContinuousAt (fun y : F ↦ y + (1 : Matrix (Fin n) (Fin n) F) i j) 0 :=
          (continuous_id.add continuous_const).continuousAt
        have hmem : T j ∈ nhds ((0 : F) + (1 : Matrix (Fin n) (Fin n) F) i j) := by
          simpa using hT_mem j
        exact hcont.preimage_mem_nhds hmem
      obtain ⟨m, hm⟩ := ZelevinskyLanglands.exists_valBall_subset_of_mem_nhds_zero h0
      exact ⟨m, fun x hx ↦ by simpa [sub_add_cancel] using hm hx⟩
    choose m hm using hTj
    let N_i : ℤ := Finset.univ.sup' ⟨i, Finset.mem_univ i⟩ m
    refine ⟨N_i, fun row hrow ↦
      hT_sub fun j _ ↦ hm j (row j) (ZelevinskyLanglands.valBall_antitone ?_ (hrow j))⟩
    exact Finset.le_sup' m (Finset.mem_univ j)
  choose Ni hNi using hS_each
  let N : ℤ := max 1 (Finset.univ.fold max (1 : ℤ) Ni)
  have hN1 : 1 ≤ N := le_max_left _ _
  have hNi_le : ∀ i : Fin n, Ni i ≤ N := fun i ↦ by
    refine le_trans ?_ (le_max_right 1 _)
    have : ∀ (s : Finset (Fin n)), i ∈ s → Ni i ≤ s.fold max (1 : ℤ) Ni := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro h; exact absurd h (Finset.notMem_empty _)
      | insert a s ha ih =>
        intro hi
        rw [Finset.fold_insert ha]
        rcases Finset.mem_insert.mp hi with rfl | his
        · exact le_max_left _ _
        · exact le_trans (ih his) (le_max_right _ _)
    exact this Finset.univ (Finset.mem_univ i)
  refine ⟨N, hN1, fun g hg ↦ ?_⟩
  have hginv : g⁻¹ ∈ principalCongruenceSubgroup F n N hN1 := Subgroup.inv_mem _ hg
  apply hUK g
  · exact hS_sub fun i _ ↦ hNi i (g.val i) fun j ↦
      ZelevinskyLanglands.valBall_antitone (hNi_le i) (hg.2 i j)
  · exact hS_sub fun i _ ↦ hNi i (g.inv i) fun j ↦
      ZelevinskyLanglands.valBall_antitone (hNi_le i) (hginv.2 i j)

/-- **Smooth Principal-Congruence Whittaker Test Function** on $\mathrm{GL}_n(F)$:
supported on the open set $N_n(F) \cdot K_n$, where $K_n \le \mathrm{GL}_n(F)$ is a compact open
subgroup on which $\psi_n|_{N_n \cap K_n} = 1$, taking the value $c_0 \psi_n(u)$ at $u k$. -/
noncomputable def congruenceWhittakerTest {F : Type u} [Field F] [TopologicalSpace F]
    (n : ℕ) (ψ : AddChar F ℂ) (K_n : OpenSubgroup (GL (Fin n) F)) (c₀ : ℂ) :
    GL (Fin n) F → ℂ := by
  classical
  exact fun g ↦
    if h : ∃ (u : AutomorphicForm.maxUnipotentSubgroup F n) (k : K_n),
        g = (u : GL (Fin n) F) * k.1 then
      c₀ * PaperLib.ZelevinskyLanglands.genericUnipotentChar F n ψ h.choose
    else 0

theorem congruenceWhittakerTest_apply_mul {F : Type u} [Field F] [TopologicalSpace F]
    {n : ℕ} {ψ : AddChar F ℂ} {K_n : OpenSubgroup (GL (Fin n) F)}
    (hψK : ∀ u : AutomorphicForm.maxUnipotentSubgroup F n,
      (u : GL (Fin n) F) ∈ K_n →
        PaperLib.ZelevinskyLanglands.genericUnipotentChar F n ψ u = 1)
    (c₀ : ℂ) (u : AutomorphicForm.maxUnipotentSubgroup F n) (k : K_n) :
    congruenceWhittakerTest n ψ K_n c₀ ((u : GL (Fin n) F) * k.1) =
      c₀ * PaperLib.ZelevinskyLanglands.genericUnipotentChar F n ψ u := by
  classical
  have hex : ∃ (u' : AutomorphicForm.maxUnipotentSubgroup F n) (k' : K_n),
      (u : GL (Fin n) F) * k.1 = (u' : GL (Fin n) F) * k'.1 := ⟨u, k, rfl⟩
  unfold congruenceWhittakerTest
  rw [dite_eq_left hex]
  congr 1
  obtain ⟨k', hk'⟩ := hex.choose_spec
  set u' := hex.choose
  have hrel : ((u'⁻¹ * u : AutomorphicForm.maxUnipotentSubgroup F n) : GL (Fin n) F) ∈ K_n := by
    have hmul : (u' : GL (Fin n) F)⁻¹ * (u : GL (Fin n) F) = k'.1 * k.1⁻¹ := by
      have h1 := congrArg (fun x ↦ (u' : GL (Fin n) F)⁻¹ * x * k.1⁻¹) hk'
      simpa [mul_assoc] using h1
    change (u' : GL (Fin n) F)⁻¹ * (u : GL (Fin n) F) ∈ K_n
    rw [hmul]
    exact K_n.mul_mem k'.2 (K_n.inv_mem k.2)
  have h1 := hψK (u'⁻¹ * u) hrel
  rw [map_mul, map_inv] at h1
  exact (inv_mul_eq_one₀ (by
    intro h0; rw [h0, _root_.inv_zero, zero_mul] at h1; exact zero_ne_one h1)).mp h1

theorem congruenceWhittakerTest_eq_zero {F : Type u} [Field F] [TopologicalSpace F]
    {n : ℕ} {ψ : AddChar F ℂ} {K_n : OpenSubgroup (GL (Fin n) F)} (c₀ : ℂ)
    {g : GL (Fin n) F}
    (hg : ¬ ∃ (u : AutomorphicForm.maxUnipotentSubgroup F n) (k : K_n),
      g = (u : GL (Fin n) F) * k.1) :
    congruenceWhittakerTest n ψ K_n c₀ g = 0 := by
  classical
  unfold congruenceWhittakerTest
  rw [dite_eq_right hg]

/-- `congruenceWhittakerTest` is a genuine **smooth Whittaker function** on $\mathrm{GL}_n(F)$,
left $(N_n, \psi_n)$-equivariant and right $K_n$-invariant, supported on $N_n(F) \cdot K_n$. -/
theorem isSmoothWhittaker_congruenceWhittakerTest {F : Type u} [Field F] [TopologicalSpace F]
    {n : ℕ} {ψ : AddChar F ℂ} {K_n : OpenSubgroup (GL (Fin n) F)}
    (hK_comp : IsCompact (K_n : Set (GL (Fin n) F)))
    (hψK : ∀ u : AutomorphicForm.maxUnipotentSubgroup F n,
      (u : GL (Fin n) F) ∈ K_n →
        PaperLib.ZelevinskyLanglands.genericUnipotentChar F n ψ u = 1)
    (c₀ : ℂ) :
    IsSmoothWhittaker F n ψ (congruenceWhittakerTest n ψ K_n c₀) := by
  refine ⟨fun u g ↦ ?_, K_n, hK_comp, fun k hk g ↦ ?_⟩
  · by_cases hex : ∃ (u' : AutomorphicForm.maxUnipotentSubgroup F n) (k : K_n),
        g = (u' : GL (Fin n) F) * k.1
    · rcases hex with ⟨u', k, rfl⟩
      rw [← mul_assoc]
      change congruenceWhittakerTest n ψ K_n c₀
          (((u * u' : AutomorphicForm.maxUnipotentSubgroup F n) : GL (Fin n) F) * k.1) = _
      rw [congruenceWhittakerTest_apply_mul hψK, congruenceWhittakerTest_apply_mul hψK, map_mul]
      ring
    · have hex' : ¬ ∃ (u' : AutomorphicForm.maxUnipotentSubgroup F n) (k : K_n),
          (u : GL (Fin n) F) * g = (u' : GL (Fin n) F) * k.1 := by
        rintro ⟨u', k, heq⟩
        refine hex ⟨u⁻¹ * u', k, ?_⟩
        have := congrArg (fun x ↦ (u : GL (Fin n) F)⁻¹ * x) heq
        simpa [mul_assoc] using this
      rw [congruenceWhittakerTest_eq_zero c₀ hex, congruenceWhittakerTest_eq_zero c₀ hex', mul_zero]
  · by_cases hex : ∃ (u' : AutomorphicForm.maxUnipotentSubgroup F n) (k' : K_n),
        g = (u' : GL (Fin n) F) * k'.1
    · rcases hex with ⟨u', k', rfl⟩
      rw [mul_assoc]
      change congruenceWhittakerTest n ψ K_n c₀
          ((u' : GL (Fin n) F) * (k' * ⟨k, hk⟩ : K_n).1) = _
      rw [congruenceWhittakerTest_apply_mul hψK, congruenceWhittakerTest_apply_mul hψK]
    · have hex' : ¬ ∃ (u' : AutomorphicForm.maxUnipotentSubgroup F n) (k' : K_n),
          g * k = (u' : GL (Fin n) F) * k'.1 := by
        rintro ⟨u', k', heq⟩
        refine hex ⟨u', k' * ⟨k, hk⟩⁻¹, ?_⟩
        have := congrArg (fun x ↦ x * k⁻¹) heq
        simpa [mul_assoc] using this
      rw [congruenceWhittakerTest_eq_zero c₀ hex, congruenceWhittakerTest_eq_zero c₀ hex']

end CongruenceWhittaker

/-! ### Section 7: Instantiated non-vacuity witnesses on `ℚ_[2]` -/

section Witnesses

/-- Concrete non-vacuity witness on $\mathbb{Q}_2$:
1. There exist a genuinely nontrivial smooth unitary additive character $\psi$ on $\mathbb{Q}_2$
   and a nontrivial smooth $(N_2, \psi_2)$-Whittaker function $W$ on $\mathrm{GL}_2(\mathbb{Q}_2)$
   with $W(1) = 1$ (constructed via `congruenceWhittakerTest` on a principal congruence subgroup).
2. The unit-cutoff trivial finite-function term `⟨1, SmoothMulChar.one ℚ_[2], 0, 0⟩` on
   $\mathbb{Q}_2^\times$ has Mellin integral equal to $(1 - 2^{-s})^{-1}$ for
   $\mathrm{Re}(s) > 0$. -/
theorem exists_smoothWhittaker_and_mellin_witness_padic :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let _ : MeasurableSpace ℚ_[2]ˣ := borel ℚ_[2]ˣ
    have : BorelSpace ℚ_[2]ˣ := ⟨rfl⟩
    (∃ (ψ : AddChar ℚ_[2] ℂ) (W : GL (Fin 2) ℚ_[2] → ℂ),
      ZelevinskyLanglands.IsSmoothUnitaryChar ψ ∧
      IsSmoothWhittaker ℚ_[2] 2 ψ W ∧ W 1 = 1) ∧
    (∀ s : ℂ, 0 < s.re →
      ∫ x : ℚ_[2]ˣ,
        (⟨1, SmoothMulChar.one ℚ_[2], 0, 0⟩ : FiniteFuncTerm ℚ_[2]).eval x *
          ((TauCeti.normalizedAbsoluteValue ℚ_[2] (x : ℚ_[2]) : ℝ) : ℂ) ^ s
        ∂(localMulHaar ℚ_[2]) = (1 - (2 : ℂ) ^ (-s))⁻¹) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : MeasurableSpace ℚ_[2]ˣ := borel ℚ_[2]ˣ
  have : BorelSpace ℚ_[2]ˣ := ⟨rfl⟩
  constructor
  · obtain ⟨ψ, hψ⟩ := ZelevinskyLanglands.exists_isSmoothUnitaryChar (F := ℚ_[2])
    obtain ⟨c, hc_triv, _⟩ := ZelevinskyLanglands.exists_conductor hψ
    let N : ℤ := max 1 c
    have hN : 1 ≤ N := le_max_left _ _
    let K₂ := principalCongruenceSubgroup ℚ_[2] 2 N hN
    have hψK : ∀ u : AutomorphicForm.maxUnipotentSubgroup ℚ_[2] 2,
        (u : GL (Fin 2) ℚ_[2]) ∈ K₂ →
          PaperLib.ZelevinskyLanglands.genericUnipotentChar ℚ_[2] 2 ψ u = 1 :=
      fun _ hu ↦ genericUnipotentChar_eq_one_of_mem_principalCongruenceSubgroup hN
        (le_max_right _ _) hc_triv hu
    refine ⟨ψ, congruenceWhittakerTest 2 ψ K₂ 1, hψ,
      isSmoothWhittaker_congruenceWhittakerTest (isCompact_principalCongruenceSubgroup 2 N hN)
        hψK 1, ?_⟩
    have h1 : (1 : GL (Fin 2) ℚ_[2]) = ((1 : AutomorphicForm.maxUnipotentSubgroup ℚ_[2] 2) :
        GL (Fin 2) ℚ_[2]) * (1 : K₂).1 := by simp
    rw [h1, congruenceWhittakerTest_apply_mul hψK, map_one, mul_one]
  · intro s hs
    let t : FiniteFuncTerm ℚ_[2] := ⟨1, SmoothMulChar.one ℚ_[2], 0, 0⟩
    have habs : t.char.abscissa = 0 := SmoothMulChar.abscissa_one
    have hme := mellinIntegral_finiteFuncTerm_eq_evalRatFunc t (by rwa [habs])
    rw [hme, mellinRatFunc_deg_zero_cutoff_zero 1 (SmoothMulChar.one ℚ_[2])
      SmoothMulChar.isUnramified_one]
    have hq2 : (Nat.card 𝓀[ℚ_[2]] : ℂ) = 2 := by
      have : Nat.card 𝓀[ℚ_[2]] = 2 := by simp
      exact_mod_cast this
    rw [hq2, SmoothMulChar.frobParam_one, Units.val_one, map_one,
      ← map_one (algebraMap (Polynomial ℂ) (RatFunc ℂ))]
    have h12 : (1 - Polynomial.C 1 * Polynomial.X : Polynomial ℂ).eval ((2 : ℂ) ^ (-s)) ≠ 0 := by
      simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
        one_mul, Polynomial.eval_X]
      intro h
      have hn := congrArg norm (sub_eq_zero.mp h).symm
      have h2 : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
      rw [h2, Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0 : ℝ) < 2), Complex.neg_re,
        norm_one] at hn
      linarith [Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) (neg_lt_zero.mpr hs)]
    rw [evalRatFunc_div_algebraMap h12]
    simp [one_div]

end Witnesses

end PaperLib.LocalRankinSelberg
