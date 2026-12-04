module

public import PaperLib.CategoryTheory.ModularTensorExtension.G2QuantumBraiding

import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp

/-!
# The 7-Dimensional Fundamental Module of $U_v(\mathfrak{g}_2)$

This module constructs the $7$-dimensional fundamental representation $V = V(\omega_1)$ of
Lusztig's quantum group $U_v(\mathfrak{g}_2)$ over any field `F` with parameter `v : Fˣ`
satisfying `ValidParam v` and `(v : F) ^ 2 + 1 ≠ 0`, and derives closed-form entry formulas for
the quasi-$\mathcal{R}$-matrix `g2Theta V V` and braiding `g2Braiding V V`:

- `g2FundMod v hv hv2 : G2WeightMod F v` on basis `Fin 7`, verified via an explicit
  `leftR`-peeling tower `g2FundPeel` for the 15 contiguous subwords of `[0, 1, 0, 0, 1, 0]`
  together with the basis reversal involution `g2FundRevLin`.
- `g2Pair_basisVec_g2FundPeel` and `g2Pair_g2FundPeel_eq_coeff`: exact pairing orthogonality
  $\langle u, y_w \rangle = \delta_{u, w}$ for all 15 subwords.
- `g2ThetaTerm_g2FundMod_entry`, `g2Theta_g2FundMod_entry`, and `g2Braiding_g2FundMod_entry`:
  closed-form single-lookup matrix entries for `g2Theta V V` and `g2Braiding V V` via
  `g2DualBasis_eval_eq_of_pair`.
-/

@[expose] public section

namespace CategoryTheory

namespace G2Quantum

section FundamentalRep

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

/-! ### 1. Word Enumeration and Sparse Free-Space Elements -/

/-- Explicit list of all words in `Fin 2` of multidegree `(n, m)`. -/
def g2WordsList : ℕ → ℕ → List (List (Fin 2))
  | 0, 0 => [[]]
  | n + 1, 0 => (g2WordsList n 0).map (0 :: ·)
  | 0, m + 1 => (g2WordsList 0 m).map (1 :: ·)
  | n + 1, m + 1 =>
      (g2WordsList n (m + 1)).map (0 :: ·) ++ (g2WordsList (n + 1) m).map (1 :: ·)

lemma mem_g2WordsList_of_wordDeg (w : List (Fin 2)) :
    w ∈ g2WordsList (wordDeg w).1 (wordDeg w).2 := by
  induction w with
  | nil => simp [g2WordsList]
  | cons i w ih =>
    rw [wordDeg_cons]
    rcases fin2_cases i with rfl | rfl
    · simp only [g2UnitDeg_zero, Prod.fst_add, Prod.snd_add, zero_add]
      rw [Nat.add_comm 1 (wordDeg w).1]
      cases hm : (wordDeg w).2 with
      | zero =>
        rw [hm] at ih
        simp only [g2WordsList, List.mem_map]
        exact ⟨w, ih, rfl⟩
      | succ m =>
        rw [hm] at ih
        simp only [g2WordsList, List.mem_append, List.mem_map]
        exact Or.inl ⟨w, ih, rfl⟩
    · simp only [g2UnitDeg_one, Prod.fst_add, Prod.snd_add, zero_add]
      rw [Nat.add_comm 1 (wordDeg w).2]
      cases hn : (wordDeg w).1 with
      | zero =>
        rw [hn] at ih
        simp only [g2WordsList, List.mem_map]
        exact ⟨w, ih, rfl⟩
      | succ n =>
        rw [hn] at ih
        simp only [g2WordsList, List.mem_append, List.mem_map]
        exact Or.inr ⟨w, ih, rfl⟩

private lemma eq_of_wordDeg_eq_add {w : List (Fin 2)} {i : Fin 2} {μ ν : ℕ × ℕ}
    (hdeg : wordDeg w = g2UnitDeg i + μ) (h : wordDeg w = g2UnitDeg i + ν) : μ = ν :=
  (g2PredDeg_eq_of_add hdeg.symm).symm.trans (g2PredDeg_eq_of_add h.symm)

/-- Transport a free-space element along an equality of multidegrees without `Eq.rec`. -/
def g2FreeCast {F : Type*} {ν₁ ν₂ : ℕ × ℕ} (h : ν₁ = ν₂)
    (x : G2Free F ν₁) : G2Free F ν₂ :=
  fun u ↦ x ⟨u.1, u.2.trans h.symm⟩

lemma g2FreeCast_apply {F : Type*} {ν₁ ν₂ : ℕ × ℕ} (h : ν₁ = ν₂)
    (x : G2Free F ν₁) (u : G2Word ν₂) :
    g2FreeCast h x u = x ⟨u.1, u.2.trans h.symm⟩ := rfl

variable {F : Type*} [Field F]

private lemma g2Denom_zero (v : Fˣ) : g2Denom v 0 = (v : F) - (v : F)⁻¹ := by
  change (v : F) ^ (g2Deg 0 : ℤ) - (v : F) ^ (-(g2Deg 0 : ℤ)) = _
  rw [g2Deg_zero]; simp

private lemma g2Denom_one (v : Fˣ) :
    g2Denom v 1 = (v : F) ^ 3 - ((v : F) ^ 3)⁻¹ := by
  change (v : F) ^ (g2Deg 1 : ℤ) - (v : F) ^ (-(g2Deg 1 : ℤ)) = _
  rw [g2Deg_one]; simp

private lemma end_ext_fin7 {f g : Module.End F (Fin 7 → F)}
    (h : ∀ b, f (Pi.single b 1) = g (Pi.single b 1)) : f = g := by
  apply linMap_ext_single
  intro b a
  exact congrFun (h b) a

lemma g2Pair_freeCast {v : Fˣ} {ν₁ ν₂ : ℕ × ℕ} (h : ν₁ = ν₂)
    (x y : G2Free F ν₁) :
    g2Pair v ν₂ (g2FreeCast h x) (g2FreeCast h y) = g2Pair v ν₁ x y := by
  subst h; rfl

/-- Basis vector of `G2Free F ν` for a raw word `w : List (Fin 2)` (zero if `wordDeg w ≠ ν`). -/
def g2RawBasis (ν : ℕ × ℕ) (w : List (Fin 2)) : G2Free F ν :=
  if h : wordDeg w = ν then g2BasisVec ⟨w, h⟩ else 0

lemma g2RawBasis_apply (ν : ℕ × ℕ) (w : List (Fin 2)) (u : G2Word ν) :
    g2RawBasis (F := F) ν w u = if w = u.1 then 1 else 0 := by
  unfold g2RawBasis
  by_cases h : wordDeg w = ν
  · simp only [h, ↓reduceDIte, g2BasisVec_apply]
    by_cases hw : w = u.1
    · subst hw; simp
    · have hne : u ≠ ⟨w, h⟩ := fun heq ↦ hw (congrArg Subtype.val heq).symm
      simp [hw, hne]
  · simp only [h, ↓reduceDIte, Pi.zero_apply]
    by_cases hw : w = u.1
    · subst hw; exact (h u.2).elim
    · simp [hw]

lemma leftR_g2RawBasis {v : Fˣ} (i : Fin 2) (μ : ℕ × ℕ) (w : List (Fin 2)) (u : G2Word μ) :
    leftR v i μ (g2RawBasis (F := F) (g2UnitDeg i + μ) w) u =
      if wordDeg w = g2UnitDeg i + μ then leftRCoeff v i w u.1 else 0 := by
  unfold g2RawBasis
  split_ifs with h
  · rw [leftR_apply]
    simp only [g2BasisVec_apply]
    rw [Finset.sum_eq_single ⟨w, h⟩]
    · simp
    · intro x _ hx; simp [hx]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  · simp

/-- Sparse linear combination of raw basis words in `G2Free F ν`. -/
def g2Sparse (ν : ℕ × ℕ) (terms : List (List (Fin 2) × F)) : G2Free F ν :=
  terms.foldr (fun p acc ↦ p.2 • g2RawBasis ν p.1 + acc) 0

@[simp] lemma g2Sparse_nil (ν : ℕ × ℕ) : g2Sparse (F := F) ν [] = 0 := rfl

lemma g2Sparse_cons (ν : ℕ × ℕ) (p : List (Fin 2) × F) (terms : List (List (Fin 2) × F)) :
    g2Sparse ν (p :: terms) = p.2 • g2RawBasis ν p.1 + g2Sparse ν terms := rfl

lemma g2Sparse_apply (ν : ℕ × ℕ) (terms : List (List (Fin 2) × F)) (u : G2Word ν) :
    g2Sparse ν terms u =
      terms.foldr (fun p acc ↦ (if p.1 = u.1 then p.2 else 0) + acc) 0 := by
  induction terms with
  | nil => rfl
  | cons p terms ih =>
    simp only [g2Sparse_cons, Pi.add_apply, Pi.smul_apply, smul_eq_mul, g2RawBasis_apply, ih,
      List.foldr_cons]
    split_ifs <;> simp

lemma g2FreeCast_g2Sparse {ν₁ ν₂ : ℕ × ℕ} (h : ν₁ = ν₂)
    (terms : List (List (Fin 2) × F)) :
    g2FreeCast h (g2Sparse ν₁ terms) = g2Sparse ν₂ terms := by
  funext u
  rw [g2FreeCast_apply, g2Sparse_apply, g2Sparse_apply]

lemma leftR_g2Sparse {v : Fˣ} (i : Fin 2) (μ : ℕ × ℕ) (terms : List (List (Fin 2) × F))
    (u : G2Word μ) :
    leftR v i μ (g2Sparse (g2UnitDeg i + μ) terms) u =
      terms.foldr (fun p acc ↦
        p.2 * (if wordDeg p.1 = g2UnitDeg i + μ then leftRCoeff v i p.1 u.1 else 0) + acc) 0 := by
  induction terms with
  | nil => simp
  | cons p terms ih =>
    simp only [g2Sparse_cons, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      leftR_g2RawBasis, ih, List.foldr_cons]

/-! ### 2. The 7-Dimensional Fundamental Module $V(\omega_1)$ -/

/-- Weights of the 7 basis vectors of the fundamental $\mathfrak{g}_2$-module $V(\omega_1)$. -/
def g2FundWt (a : Fin 7) : ℤ × ℤ :=
  match a.1 with
  | 0 => (1, 0) | 1 => (-1, 1) | 2 => (2, -1) | 3 => (0, 0)
  | 4 => (-2, 1) | 5 => (1, -1) | _ => (-1, 0)

/-- The quantum integer $[2]_v = v + v^{-1}$. -/
def g2Q2 (v : Fˣ) : F := (v : F) + (v : F)⁻¹

lemma g2Q2_def (v : Fˣ) : g2Q2 v = (v : F) + (v : F)⁻¹ := rfl

lemma g2Q2_ne_zero {v : Fˣ} (hv2 : (v : F) ^ 2 + 1 ≠ 0) : g2Q2 v ≠ 0 := by
  rw [g2Q2_def]
  intro h
  apply hv2
  have hmul := congrArg ((v : F) * ·) h
  simp only [mul_add, mul_inv_cancel₀ v.ne_zero, mul_zero] at hmul
  linear_combination hmul

/-- Single-step raising chain `[0, 1, 0, 0, 1, 0]` indexing edges `b + 1 → b` in $V(\omega_1)$. -/
def g2FundChain : List (Fin 2) := [0, 1, 0, 0, 1, 0]

/-- Contiguous subword `chain[b' : b]` of `[0, 1, 0, 0, 1, 0]` for `b' ≤ b` in `Fin 7`. -/
def g2FundChainSlice (b' b : Fin 7) : List (Fin 2) :=
  (g2FundChain.drop b'.1).take (b.1 - b'.1)

/-- Step coefficient for `E` along edge `b' + 1 → b'`: `[2]_v` for `b' = 2`, and `1` otherwise. -/
def g2FundStepE (v : Fˣ) (b' : Fin 7) : F :=
  if b' = 2 then g2Q2 v else 1

/-- Cumulative coefficient for `E` along the unique chain path `b → b'` (`b' ≤ b`). -/
def g2FundCoeffE (v : Fˣ) (b' b : Fin 7) : F :=
  if b'.1 ≤ 2 ∧ 3 ≤ b.1 then g2Q2 v else 1

/-- Cumulative coefficient for `F` along the unique chain path `a → a'` (`a ≤ a'`). -/
def g2FundCoeffF (v : Fˣ) (a a' : Fin 7) : F :=
  if a.1 ≤ 3 ∧ 4 ≤ a'.1 then g2Q2 v else 1

/-- Basis-reversal involution `a ↦ 6 - a` on `Fin 7`. -/
def g2FundRev (a : Fin 7) : Fin 7 := ⟨6 - a.1, by omega⟩

@[simp] lemma g2FundRev_rev (a : Fin 7) : g2FundRev (g2FundRev a) = a := by
  ext; simp [g2FundRev]; omega

lemma g2FundWt_rev (a : Fin 7) : g2FundWt (g2FundRev a) = -g2FundWt a := by
  fin_cases a <;> decide

/-- Linear involution on `Fin 7 → F` reversing basis indices. -/
def g2FundRevLin : Module.End F (Fin 7 → F) where
  toFun u a := u (g2FundRev a)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma g2FundRevLin_apply (u : Fin 7 → F) (a : Fin 7) :
    g2FundRevLin u a = u (g2FundRev a) := rfl

lemma g2FundRevLin_single (a : Fin 7) :
    g2FundRevLin (Pi.single a (1 : F)) = Pi.single (g2FundRev a) (1 : F) := by
  funext b
  simp only [g2FundRevLin_apply, Pi.single_apply]
  by_cases h : b = g2FundRev a
  · subst h; simp
  · have h' : g2FundRev b ≠ a := fun heq ↦ h (by rw [← heq, g2FundRev_rev])
    simp [h, h']

lemma g2FundRevLin_comp_self : g2FundRevLin (F := F) ∘ₗ g2FundRevLin = LinearMap.id := by
  ext u a; simp

/-- Raising operators $E_0, E_1$ on $V(\omega_1)$. -/
def g2FundActE (v : Fˣ) (i : Fin 2) : Module.End F (Fin 7 → F) where
  toFun u a :=
    match i.1, a.1 with
    | 0, 0 => u 1
    | 0, 2 => g2Q2 v * u 3
    | 0, 3 => u 4
    | 0, 5 => u 6
    | 1, 1 => u 2
    | 1, 4 => u 5
    | _, _ => 0
  map_add' u₁ u₂ := by
    funext a; fin_cases i <;> fin_cases a <;> simp [mul_add]
  map_smul' c u := by
    funext a; fin_cases i <;> fin_cases a <;> simp [mul_left_comm]

/-- Lowering operators $F_0, F_1$ on $V(\omega_1)$, defined by reversal symmetry
$F_i = \mathrm{rev} \circ E_i \circ \mathrm{rev}$. -/
def g2FundActF (v : Fˣ) (i : Fin 2) : Module.End F (Fin 7 → F) :=
  g2FundRevLin ∘ₗ g2FundActE v i ∘ₗ g2FundRevLin

lemma g2FundActF_def (v : Fˣ) (i : Fin 2) :
    g2FundActF v i = g2FundRevLin ∘ₗ g2FundActE v i ∘ₗ g2FundRevLin := rfl

lemma g2FundActE_single_vec (v : Fˣ) (i : Fin 2) (b : Fin 7) :
    g2FundActE v i (Pi.single b (1 : F)) =
      match i.1, b.1 with
      | 0, 1 => Pi.single 0 1
      | 0, 3 => g2Q2 v • Pi.single 2 1
      | 0, 4 => Pi.single 3 1
      | 0, 6 => Pi.single 5 1
      | 1, 2 => Pi.single 1 1
      | 1, 5 => Pi.single 4 1
      | _, _ => 0 := by
  funext a
  fin_cases i <;> fin_cases b <;> fin_cases a <;>
    simp [g2FundActE]

lemma g2FundActF_single_vec (v : Fˣ) (i : Fin 2) (b : Fin 7) :
    g2FundActF v i (Pi.single b (1 : F)) =
      match i.1, b.1 with
      | 0, 0 => Pi.single 1 1
      | 0, 2 => Pi.single 3 1
      | 0, 3 => g2Q2 v • Pi.single 4 1
      | 0, 5 => Pi.single 6 1
      | 1, 1 => Pi.single 2 1
      | 1, 4 => Pi.single 5 1
      | _, _ => 0 := by
  rw [g2FundActF_def, LinearMap.comp_apply, LinearMap.comp_apply, g2FundRevLin_single]
  fin_cases i <;> fin_cases b <;>
    simp [g2FundRev, g2FundActE_single_vec, g2FundRevLin_single, map_smul]

lemma g2FundActE_wt (v : Fˣ) (i : Fin 2) (a b : Fin 7)
    (h : g2FundActE v i (Pi.single b 1) a ≠ 0) :
    g2FundWt a = g2FundWt b + g2SimpleRoot i := by
  fin_cases i <;> fin_cases a <;> fin_cases b <;>
    simp [g2FundActE, g2FundWt, g2SimpleRoot_zero, g2SimpleRoot_one] at h ⊢

lemma g2FundActF_wt (v : Fˣ) (i : Fin 2) (a b : Fin 7)
    (h : g2FundActF v i (Pi.single b 1) a ≠ 0) :
    g2FundWt a = g2FundWt b - g2SimpleRoot i := by
  simp only [g2FundActF_def, LinearMap.comp_apply, g2FundRevLin_single, g2FundRevLin_apply] at h
  have hw := g2FundActE_wt v i (g2FundRev a) (g2FundRev b) h
  rw [g2FundWt_rev, g2FundWt_rev] at hw
  ext
  · have h1 := congrArg Prod.fst hw; simp only [Prod.fst_neg, Prod.fst_add] at h1
    simp only [Prod.fst_sub]; omega
  · have h2 := congrArg Prod.snd hw; simp only [Prod.snd_neg, Prod.snd_add] at h2
    simp only [Prod.snd_sub]; omega

private lemma g2FundWt_dot0 (a : Fin 7) :
    g2WeightForm3 (g2FundWt a) (g2SimpleRoot 0) =
      match a.1 with
      | 0 => 1 | 1 => -1 | 2 => 2 | 3 => 0 | 4 => -2 | 5 => 1 | _ => -1 := by
  fin_cases a <;> simp [g2WeightForm3_eq, g2FundWt, g2SimpleRoot_zero]

private lemma g2FundWt_dot1 (a : Fin 7) :
    g2WeightForm3 (g2FundWt a) (g2SimpleRoot 1) =
      match a.1 with | 1 => 3 | 2 => -3 | 4 => 3 | 5 => -3 | _ => 0 := by
  fin_cases a <;> simp [g2WeightForm3_eq, g2FundWt, g2SimpleRoot_one]

private lemma g2FundActEF_diag_0 (v : Fˣ) (a : Fin 7) :
    (g2FundActE v 0 ∘ₗ g2FundActF v 0 - g2FundActF v 0 ∘ₗ g2FundActE v 0)
      (Pi.single a 1) a =
      match a.1 with
      | 0 => 1 | 1 => -1 | 2 => g2Q2 v | 3 => 0 | 4 => -g2Q2 v | 5 => 1 | _ => -1 := by
  fin_cases a <;> simp [g2FundActE_single_vec, g2FundActF_single_vec]

private lemma g2FundActEF_diag_1 (v : Fˣ) (a : Fin 7) :
    (g2FundActE v 1 ∘ₗ g2FundActF v 1 - g2FundActF v 1 ∘ₗ g2FundActE v 1)
      (Pi.single a 1) a =
      match a.1 with | 1 => 1 | 2 => -1 | 4 => 1 | 5 => -1 | _ => 0 := by
  fin_cases a <;> simp [g2FundActE_single_vec, g2FundActF_single_vec]

private lemma g2FundActEF_comm_00 (v : Fˣ) (hv : ValidParam v) :
    g2FundActE v 0 ∘ₗ g2FundActF v 0 - g2FundActF v 0 ∘ₗ g2FundActE v 0 =
      (g2Denom v 0)⁻¹ •
        (diagEnd (fun a ↦ (v : F) ^ g2WeightForm3 (g2FundWt a) (g2SimpleRoot 0)) -
          diagEnd (fun a ↦ (v : F) ^ (-g2WeightForm3 (g2FundWt a) (g2SimpleRoot 0)))) := by
  have hd0 : (v : F) - (v : F)⁻¹ ≠ 0 := by simpa [g2Denom_zero] using hv.denom_ne_zero 0
  have hv0 : (v : F) ≠ 0 := v.ne_zero
  have hd0' : (v : F) ^ 2 - 1 ≠ 0 := by intro h; apply hd0; field_simp; linear_combination h
  have hden0 : ((v : F) - (v : F)⁻¹)⁻¹ = (v : F) / ((v : F) ^ 2 - 1) := by field_simp
  apply linMap_ext_single
  intro b a
  by_cases hab : a = b
  · subst hab
    rw [g2FundActEF_diag_0]
    simp only [LinearMap.smul_apply, LinearMap.sub_apply, Pi.smul_apply, Pi.sub_apply,
      smul_eq_mul, diagEnd_single_vec, Pi.single_eq_same, g2Denom_zero, hden0, g2FundWt_dot0]
    fin_cases a
    all_goals simp only [g2Q2_def, neg_neg, zpow_neg, zpow_ofNat, sub_self, neg_zero]
    all_goals field_simp
    all_goals ring
  · simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, diagEnd_single_vec, Pi.single_eq_of_ne hab]
    fin_cases b <;> fin_cases a <;>
      simp [g2FundActE_single_vec, g2FundActF_single_vec] at hab ⊢

private lemma g2FundActEF_comm_11 (v : Fˣ) (hv : ValidParam v) :
    g2FundActE v 1 ∘ₗ g2FundActF v 1 - g2FundActF v 1 ∘ₗ g2FundActE v 1 =
      (g2Denom v 1)⁻¹ •
        (diagEnd (fun a ↦ (v : F) ^ g2WeightForm3 (g2FundWt a) (g2SimpleRoot 1)) -
          diagEnd (fun a ↦ (v : F) ^ (-g2WeightForm3 (g2FundWt a) (g2SimpleRoot 1)))) := by
  have hd1 : (v : F) ^ 3 - ((v : F) ^ 3)⁻¹ ≠ 0 := by
    simpa [g2Denom_one] using hv.denom_ne_zero 1
  have hv0 : (v : F) ≠ 0 := v.ne_zero
  have hd1' : (v : F) ^ 6 - 1 ≠ 0 := by intro h; apply hd1; field_simp; linear_combination h
  have hden1 : ((v : F) ^ 3 - ((v : F) ^ 3)⁻¹)⁻¹ = (v : F) ^ 3 / ((v : F) ^ 6 - 1) := by
    field_simp
  apply linMap_ext_single
  intro b a
  by_cases hab : a = b
  · subst hab
    rw [g2FundActEF_diag_1]
    simp only [LinearMap.smul_apply, LinearMap.sub_apply, Pi.smul_apply, Pi.sub_apply,
      smul_eq_mul, diagEnd_single_vec, Pi.single_eq_same, g2Denom_one, hden1, g2FundWt_dot1]
    fin_cases a
    all_goals simp only [neg_neg, zpow_neg, zpow_ofNat, sub_self, neg_zero]
    all_goals field_simp
    all_goals ring
  · simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, diagEnd_single_vec, Pi.single_eq_of_ne hab]
    fin_cases b <;> fin_cases a <;>
      simp [g2FundActE_single_vec, g2FundActF_single_vec] at hab ⊢

private lemma g2FundActEF_comm_01 (v : Fˣ) :
    g2FundActE v 0 ∘ₗ g2FundActF v 1 - g2FundActF v 1 ∘ₗ g2FundActE v 0 = 0 := by
  apply end_ext_fin7
  intro b
  fin_cases b <;> simp [g2FundActE_single_vec, g2FundActF_single_vec]

private lemma g2FundActEF_comm_10 (v : Fˣ) :
    g2FundActE v 1 ∘ₗ g2FundActF v 0 - g2FundActF v 0 ∘ₗ g2FundActE v 1 = 0 := by
  apply end_ext_fin7
  intro b
  fin_cases b <;> simp [g2FundActE_single_vec, g2FundActF_single_vec]

lemma g2FundActEF_comm (v : Fˣ) (hv : ValidParam v) (i j : Fin 2) :
    g2FundActE v i ∘ₗ g2FundActF v j - g2FundActF v j ∘ₗ g2FundActE v i =
      if i = j then
        (g2Denom v i)⁻¹ •
          (diagEnd (fun a ↦ (v : F) ^ g2WeightForm3 (g2FundWt a) (g2SimpleRoot i)) -
            diagEnd (fun a ↦ (v : F) ^ (-g2WeightForm3 (g2FundWt a) (g2SimpleRoot i))))
      else 0 := by
  rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
  · simpa using g2FundActEF_comm_00 v hv
  · simpa using g2FundActEF_comm_01 v
  · simpa using g2FundActEF_comm_10 v
  · simpa using g2FundActEF_comm_11 v hv

lemma g2FundActE_step (v : Fˣ) (i : Fin 2) (u : Fin 7 → F) (b' : Fin 7) :
    g2FundActE v i u b' =
      if h : b'.1 < 6 ∧ g2FundChain[b'.1]? = some i then
        g2FundStepE v b' * u ⟨b'.1 + 1, by omega⟩
      else 0 := by
  fin_cases i <;> fin_cases b' <;> simp [g2FundActE, g2FundChain, g2FundStepE]

private lemma g2FundChainSlice_cons_dec :
    ∀ (b' b : Fin 7) (i : Fin 2) (h : b'.1 < 6),
      g2FundChain[b'.1]? = some i → b'.1 + 1 ≤ b.1 →
      g2FundChainSlice b' b = i :: g2FundChainSlice ⟨b'.1 + 1, by omega⟩ b := by
  decide

private lemma g2FundChainSlice_head?_dec :
    ∀ (b' b : Fin 7), b'.1 < b.1 →
      (g2FundChainSlice b' b).head? = g2FundChain[b'.1]? := by
  decide

lemma evalWordList_g2FundActE (v : Fˣ) (w : List (Fin 2)) (b b' : Fin 7) :
    evalWordList (g2FundActE v) w (Pi.single b 1) b' =
      if b' ≤ b ∧ w = g2FundChainSlice b' b then g2FundCoeffE v b' b else 0 := by
  induction w generalizing b' with
  | nil =>
    simp only [evalWordList_nil, LinearMap.id_apply, Pi.single_apply]
    by_cases hbb : b' = b
    · subst hbb
      have hne : ¬ (b'.1 ≤ 2 ∧ 3 ≤ b'.1) := by omega
      simp [g2FundChainSlice, g2FundCoeffE, hne]
    · have hne : ¬ (b' ≤ b ∧ ([] : List (Fin 2)) = g2FundChainSlice b' b) := by
        intro ⟨hle, hsl⟩
        have hlt : b'.1 < b.1 := lt_of_le_of_ne hle (fun h ↦ hbb (Fin.ext h))
        have hlen : (g2FundChainSlice b' b).length = b.1 - b'.1 := by
          simp only [g2FundChainSlice, List.length_take, List.length_drop, g2FundChain,
            List.length_cons, List.length_nil]
          omega
        rw [← hsl] at hlen
        simp only [List.length_nil] at hlen
        omega
      simp only [hbb, hne, ↓reduceIte]
  | cons i w ih =>
    rw [evalWordList_cons, LinearMap.comp_apply, g2FundActE_step]
    by_cases hstep : b'.1 < 6 ∧ g2FundChain[b'.1]? = some i
    · simp only [hstep]
      rcases hstep with ⟨hlt6, hch⟩
      let b1 : Fin 7 := ⟨b'.1 + 1, by omega⟩
      change g2FundStepE v b' * evalWordList (g2FundActE v) w (Pi.single b 1) b1 = _
      rw [ih b1]
      have hslice (hle : b1 ≤ b) : g2FundChainSlice b' b = i :: g2FundChainSlice b1 b :=
        g2FundChainSlice_cons_dec b' b i hlt6 hch hle
      have hcoeff (hle : b1 ≤ b) :
          g2FundStepE v b' * g2FundCoeffE v b1 b = g2FundCoeffE v b' b := by
        have hltb : b'.1 < b.1 := hle
        fin_cases b' <;> fin_cases b <;>
          simp [g2FundStepE, g2FundCoeffE, b1] at hltb ⊢
      split_ifs with h1 h2 h2
      · exact hcoeff h1.1
      · exfalso
        exact h2 ⟨le_trans (Nat.le_succ _) h1.1, by rw [hslice h1.1, h1.2]⟩
      · exfalso
        apply h1
        have hltb : b'.1 < b.1 := by
          rcases lt_or_eq_of_le h2.1 with hlt | heq
          · exact hlt
          · exfalso
            have hsl : g2FundChainSlice b' b = [] := by simp [g2FundChainSlice, heq]
            have hweq := h2.2
            rw [hsl] at hweq
            exact List.cons_ne_nil _ _ hweq
        have hle1 : b1 ≤ b := hltb
        refine ⟨hle1, ?_⟩
        have hweq := h2.2
        rw [hslice hle1] at hweq
        exact (List.cons.inj hweq).2
      · exact mul_zero _
    · simp only [hstep, ↓reduceDIte]
      have h2 : ¬ (b' ≤ b ∧ i :: w = g2FundChainSlice b' b) := by
        intro ⟨hle, hweq⟩
        apply hstep
        have hltb : b'.1 < b.1 := by
          rcases lt_or_eq_of_le hle with hlt | heq
          · exact hlt
          · exfalso
            have hsl : g2FundChainSlice b' b = [] := by simp [g2FundChainSlice, heq]
            rw [hsl] at hweq
            exact List.cons_ne_nil _ _ hweq
        have hlt6 : b'.1 < 6 := by omega
        refine ⟨hlt6, ?_⟩
        rw [← g2FundChainSlice_head?_dec b' b hltb, ← hweq]
        rfl
      simp only [h2, ↓reduceIte]

lemma evalWordList_g2FundActF (v : Fˣ) (w : List (Fin 2)) (a a' : Fin 7) :
    evalWordList (g2FundActF v) w (Pi.single a 1) a' =
      if a ≤ a' ∧ w = g2FundChainSlice (g2FundRev a') (g2FundRev a) then
        g2FundCoeffF v a a'
      else 0 := by
  have hrev2 (y : Fin 7 → F) : g2FundRevLin (g2FundRevLin y) = y := by
    funext x; simp
  have hconj : evalWordList (g2FundActF v) w =
      g2FundRevLin ∘ₗ evalWordList (g2FundActE v) w ∘ₗ g2FundRevLin := by
    induction w with
    | nil => rw [evalWordList_nil, evalWordList_nil, LinearMap.id_comp, g2FundRevLin_comp_self]
    | cons i w ih =>
      rw [evalWordList_cons, evalWordList_cons, g2FundActF_def, ih]
      apply LinearMap.ext
      intro u
      funext x
      simp [LinearMap.comp_apply, hrev2]
  rw [hconj, LinearMap.comp_apply, LinearMap.comp_apply, g2FundRevLin_single, g2FundRevLin_apply,
    evalWordList_g2FundActE]
  have hle : g2FundRev a' ≤ g2FundRev a ↔ a ≤ a' := by
    change 6 - a'.1 ≤ 6 - a.1 ↔ a.1 ≤ a'.1; omega
  have hcf : g2FundCoeffE v (g2FundRev a') (g2FundRev a) = g2FundCoeffF v a a' := by
    unfold g2FundCoeffE g2FundCoeffF g2FundRev
    have hiff : (6 - a'.1 ≤ 2 ∧ 3 ≤ 6 - a.1) ↔ (a.1 ≤ 3 ∧ 4 ≤ a'.1) := by omega
    simp only [hiff]
  simp only [hle, hcf]

/-! ### 3. Exact `leftR`-Peeling Tower for the 15 Subwords of `[0, 1, 0, 0, 1, 0]` -/

/-- Sparse dual list for `[0]`. -/
def g2PeelList0 (v : Fˣ) : List (List (Fin 2) × F) := [([0], ((v : F) ^ 2 - 1) / (v : F))]

/-- Sparse dual list for `[1]`. -/
def g2PeelList1 (v : Fˣ) : List (List (Fin 2) × F) := [([1], ((v : F) ^ 6 - 1) / (v : F) ^ 3)]

/-- Sparse dual list for `[0, 0]`. -/
def g2PeelList00 (v : Fˣ) : List (List (Fin 2) × F) :=
  [([0, 0], (1 - 2 * (v : F) ^ 2 + (v : F) ^ 4) / ((v : F) ^ 2 + 1))]

/-- Sparse dual list for `[0, 1]`. -/
def g2PeelList01 (v : Fˣ) : List (List (Fin 2) × F) :=
  [([0, 1], (1 - (v : F) ^ 2) / (v : F) ^ 4), ([1, 0], (-1 + (v : F) ^ 2) / (v : F))]

/-- Sparse dual list for `[1, 0]`. -/
def g2PeelList10 (v : Fˣ) : List (List (Fin 2) × F) :=
  [([0, 1], (-1 + (v : F) ^ 2) / (v : F)), ([1, 0], (1 - (v : F) ^ 2) / (v : F) ^ 4)]

/-- Sparse dual list for `[0, 0, 1]`. -/
def g2PeelList001 (v : Fˣ) : List (List (Fin 2) × F) :=
  let t : F := (v : F); let q : F := t ^ 2 + 1
  [([0, 0, 1], (-1 + t ^ 2) / (t ^ 3 * q ^ 2)),
   ([0, 1, 0], (1 - t ^ 2) / (t ^ 2 * q)),
   ([1, 0, 0], (-t + t ^ 3) / q ^ 2)]

/-- Sparse dual list for `[0, 1, 0]`. -/
def g2PeelList010 (v : Fˣ) : List (List (Fin 2) × F) :=
  let t : F := (v : F); let q : F := t ^ 2 + 1
  [([0, 0, 1], (1 - t ^ 2) / (t ^ 2 * q)),
   ([0, 1, 0], (-1 + 2 * t ^ 2 - 2 * t ^ 4 + t ^ 6) / t ^ 5),
   ([1, 0, 0], (1 - t ^ 2) / (t ^ 2 * q))]

/-- Sparse dual list for `[1, 0, 0]`. -/
def g2PeelList100 (v : Fˣ) : List (List (Fin 2) × F) :=
  let t : F := (v : F); let q : F := t ^ 2 + 1
  [([0, 0, 1], (-t + t ^ 3) / q ^ 2),
   ([0, 1, 0], (1 - t ^ 2) / (t ^ 2 * q)),
   ([1, 0, 0], (-1 + t ^ 2) / (t ^ 3 * q ^ 2))]

/-- Sparse dual list for `[0, 0, 1, 0]`. -/
def g2PeelList0010 (v : Fˣ) : List (List (Fin 2) × F) :=
  let t : F := (v : F); let q : F := t ^ 2 + 1
  [([0, 0, 0, 1], (-1 + t ^ 2) / (t * q ^ 2)),
   ([0, 0, 1, 0], (1 - t ^ 2 + t ^ 4 - t ^ 8) / (t ^ 4 * q ^ 2)),
   ([0, 1, 0, 0], (-1 + t ^ 4 - t ^ 6 + t ^ 8) / (t ^ 3 * q ^ 2)),
   ([1, 0, 0, 0], (1 - t ^ 2) / q ^ 2)]

/-- Sparse dual list for `[0, 1, 0, 0]`. -/
def g2PeelList0100 (v : Fˣ) : List (List (Fin 2) × F) :=
  let t : F := (v : F); let q : F := t ^ 2 + 1
  [([0, 0, 0, 1], (1 - t ^ 2) / q ^ 2),
   ([0, 0, 1, 0], (-1 + t ^ 4 - t ^ 6 + t ^ 8) / (t ^ 3 * q ^ 2)),
   ([0, 1, 0, 0], (1 - t ^ 2 + t ^ 4 - t ^ 8) / (t ^ 4 * q ^ 2)),
   ([1, 0, 0, 0], (-1 + t ^ 2) / (t * q ^ 2))]

/-- Sparse dual list for `[1, 0, 0, 1]`. -/
def g2PeelList1001 (v : Fˣ) : List (List (Fin 2) × F) :=
  let t : F := (v : F); let q : F := t ^ 2 + 1
  [([0, 0, 1, 1], (1 - t ^ 2 - t ^ 6 + t ^ 8) / (t ^ 2 * q ^ 2)),
   ([0, 1, 0, 1], (-1 + t ^ 2 + t ^ 6 - 2 * t ^ 8 + 2 * t ^ 10 - t ^ 12) / (t ^ 5 * q)),
   ([0, 1, 1, 0], (1 - 2 * t ^ 2 + t ^ 4) / q),
   ([1, 0, 0, 1], (1 - t ^ 2 - t ^ 10 + t ^ 12) / (t ^ 6 * q ^ 2)),
   ([1, 0, 1, 0], (-1 + 2 * t ^ 2 - t ^ 4) / (t ^ 3 * q))]

/-- Sparse dual list for `[0, 1, 0, 0, 1]`. -/
def g2PeelList01001 (v : Fˣ) : List (List (Fin 2) × F) :=
  let t : F := (v : F); let q : F := t ^ 2 + 1
  [([0, 0, 0, 1, 1], (-1 + t ^ 2 + t ^ 6 - t ^ 8) / (t ^ 3 * q ^ 2)),
   ([0, 0, 1, 0, 1], (1 - t ^ 4 - t ^ 12 + t ^ 14) / (t ^ 6 * q ^ 2)),
   ([0, 0, 1, 1, 0], (-1 + t ^ 2) / (t * q ^ 2)),
   ([0, 1, 0, 0, 1], (-1 + t ^ 2 - t ^ 4 + t ^ 8) / (t ^ 7 * q ^ 2)),
   ([0, 1, 0, 1, 0], (1 - 2 * t ^ 2 + 3 * t ^ 4 - 3 * t ^ 6 + 2 * t ^ 8 - t ^ 10) /
     (t ^ 4 * q)),
   ([0, 1, 1, 0, 0], (-t ^ 3 + t ^ 5) / q ^ 2),
   ([1, 0, 0, 0, 1], (1 - t ^ 2 + t ^ 4 - t ^ 6) / (t ^ 4 * q ^ 2)),
   ([1, 0, 0, 1, 0], (-1 + t ^ 4 - t ^ 6 + t ^ 8) / (t ^ 3 * q ^ 2)),
   ([1, 0, 1, 0, 0], (1 - t ^ 2) / q ^ 2)]

/-- Sparse dual list for `[1, 0, 0, 1, 0]`. -/
def g2PeelList10010 (v : Fˣ) : List (List (Fin 2) × F) :=
  let t : F := (v : F); let q : F := t ^ 2 + 1
  [([0, 0, 1, 0, 1], (1 - t ^ 2) / q ^ 2),
   ([0, 0, 1, 1, 0], (-1 + t ^ 2) / (t ^ 3 * q ^ 2)),
   ([0, 1, 0, 0, 1], (-1 + t ^ 4 - t ^ 6 + t ^ 8) / (t ^ 3 * q ^ 2)),
   ([0, 1, 0, 1, 0], (1 - 2 * t ^ 2 + 2 * t ^ 4 - t ^ 6) / t ^ 6),
   ([0, 1, 1, 0, 0], (-1 + t ^ 2) / (t * q ^ 2)),
   ([1, 0, 0, 0, 1], (1 - t ^ 2 + t ^ 4 - t ^ 6) / (t ^ 4 * q ^ 2)),
   ([1, 0, 0, 1, 0], (-1 + t ^ 2 - t ^ 4 + t ^ 8) / (t ^ 7 * q ^ 2)),
   ([1, 0, 1, 0, 0], (1 - t ^ 2) / (t ^ 4 * q ^ 2))]

/-- Sparse dual list for `[0, 1, 0, 0, 1, 0]`. -/
def g2PeelList010010 (v : Fˣ) : List (List (Fin 2) × F) :=
  let t : F := (v : F); let q : F := t ^ 2 + 1
  [([0, 0, 0, 0, 1, 1], (1 - 2 * t ^ 2 + t ^ 4 - t ^ 6 + 2 * t ^ 8 - t ^ 10) /
     (t ^ 6 * q ^ 2)),
   ([0, 0, 0, 1, 0, 1],
     (-1 + 2 * t ^ 2 - 2 * t ^ 4 + 3 * t ^ 6 - 4 * t ^ 8 + 4 * t ^ 10 - 3 * t ^ 12 +
       t ^ 14) / (t ^ 9 * q)),
   ([0, 0, 0, 1, 1, 0], (1 - 2 * t ^ 2 + t ^ 4) / (t ^ 4 * q)),
   ([0, 0, 1, 0, 0, 1], (1 - t ^ 6 - 2 * t ^ 10 + t ^ 12 + t ^ 14) / (t ^ 10 * q ^ 3)),
   ([0, 0, 1, 0, 1, 0],
     (-1 + 2 * t ^ 4 - 2 * t ^ 6 + 2 * t ^ 8 - t ^ 10 + t ^ 12 - t ^ 14) / (t ^ 7 * q ^ 2)),
   ([0, 0, 1, 1, 0, 0], (1 - t ^ 2 - t ^ 6 + t ^ 8) / (t ^ 2 * q ^ 3)),
   ([0, 1, 0, 0, 0, 1],
     (-1 + t ^ 2 - t ^ 4 + 2 * t ^ 6 - t ^ 8 + t ^ 10 - t ^ 12) / (t ^ 9 * q ^ 2)),
   ([0, 1, 0, 0, 1, 0],
     (1 - 2 * t ^ 2 + 3 * t ^ 4 - 4 * t ^ 6 + 3 * t ^ 8 - 2 * t ^ 10 + t ^ 12) / (t ^ 8 * q)),
   ([0, 1, 0, 1, 0, 0], (-1 + 2 * t ^ 2 - 2 * t ^ 4 + 2 * t ^ 6 - t ^ 8) / (t ^ 5 * q ^ 2)),
   ([1, 0, 0, 0, 0, 1], (1 - t ^ 2 - t ^ 6 + t ^ 8) / (t ^ 6 * q ^ 3)),
   ([1, 0, 0, 0, 1, 0], (-1 + 2 * t ^ 2 - 2 * t ^ 4 + 2 * t ^ 6 - t ^ 8) / (t ^ 5 * q ^ 2)),
   ([1, 0, 0, 1, 0, 0], (1 - 2 * t ^ 2 + t ^ 4) / (t ^ 2 * q ^ 3))]

/-- Sparse coefficient list for the exact `leftR`-peeling dual element $y_w \in f'_{|w|}$
associated with each contiguous subword `w` of `[0, 1, 0, 0, 1, 0]`. -/
def g2FundPeelList (v : Fˣ) (w : List (Fin 2)) : List (List (Fin 2) × F) :=
  if w = [] then [([], 1)]
  else if w = [0] then g2PeelList0 v
  else if w = [1] then g2PeelList1 v
  else if w = [0, 0] then g2PeelList00 v
  else if w = [0, 1] then g2PeelList01 v
  else if w = [1, 0] then g2PeelList10 v
  else if w = [0, 0, 1] then g2PeelList001 v
  else if w = [0, 1, 0] then g2PeelList010 v
  else if w = [1, 0, 0] then g2PeelList100 v
  else if w = [0, 0, 1, 0] then g2PeelList0010 v
  else if w = [0, 1, 0, 0] then g2PeelList0100 v
  else if w = [1, 0, 0, 1] then g2PeelList1001 v
  else if w = [0, 1, 0, 0, 1] then g2PeelList01001 v
  else if w = [1, 0, 0, 1, 0] then g2PeelList10010 v
  else if w = [0, 1, 0, 0, 1, 0] then g2PeelList010010 v
  else []

/-- The exact `leftR`-peeling dual element $y_w \in f'_{|w|}$ for a contiguous subword `w` of
`[0, 1, 0, 0, 1, 0]`. -/
def g2FundPeel (v : Fˣ) (w : List (Fin 2)) : G2Free F (wordDeg w) :=
  g2Sparse (wordDeg w) (g2FundPeelList v w)

/-- Target value of `leftR v i μ (g2FundPeel v w) u`. -/
def g2FundPeelRhs (v : Fˣ) (w : List (Fin 2)) (i : Fin 2) (μ : ℕ × ℕ) (u : G2Word μ) : F :=
  match w with
  | j :: w' => if j = i then g2Denom v i * g2Sparse μ (g2FundPeelList v w') u else 0
  | [] => 0

/-- Predicate characterizing the 15 contiguous subwords of `[0, 1, 0, 0, 1, 0]`. -/
def IsFundSubword (w : List (Fin 2)) : Prop :=
  w ∈ [[], [0], [1], [0, 0], [0, 1], [1, 0], [0, 0, 1], [0, 1, 0], [1, 0, 0],
       [0, 0, 1, 0], [0, 1, 0, 0], [1, 0, 0, 1], [0, 1, 0, 0, 1], [1, 0, 0, 1, 0],
       [0, 1, 0, 0, 1, 0]]

lemma isFundSubword_chainSlice (b' b : Fin 7) (hle : b' ≤ b) :
    IsFundSubword (g2FundChainSlice b' b) := by
  fin_cases b' <;> fin_cases b <;>
    simp [IsFundSubword, g2FundChainSlice, g2FundChain] at hle ⊢

lemma isFundSubword_tail {i : Fin 2} {w : List (Fin 2)} (h : IsFundSubword (i :: w)) :
    IsFundSubword w := by
  simp only [IsFundSubword, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact (List.cons_ne_nil _ _ h).elim
  all_goals (injection h with _ hw; subst hw; simp)

private lemma g2FundPeelList_wordDeg (v : Fˣ) (w : List (Fin 2)) (hw : IsFundSubword w) :
    ∀ p ∈ g2FundPeelList v w, wordDeg p.1 = wordDeg w := by
  simp only [IsFundSubword, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl
  all_goals
    intro p hp
    simp only [g2FundPeelList, g2PeelList0, g2PeelList1, g2PeelList00, g2PeelList01, g2PeelList10,
      g2PeelList001, g2PeelList010, g2PeelList100, g2PeelList0010, g2PeelList0100, g2PeelList1001,
      g2PeelList01001, g2PeelList10010, g2PeelList010010, ↓reduceIte, List.cons.injEq,
      reduceCtorEq, Fin.isValue, Fin.reduceEq, and_false, and_true, List.mem_cons,
      List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals rfl

private lemma leftR_g2FundPeel_foldr {v : Fˣ} (w : List (Fin 2)) (hw : IsFundSubword w)
    (i : Fin 2) {μ : ℕ × ℕ} (hdeg : wordDeg w = g2UnitDeg i + μ) (u : G2Word μ) :
    leftR v i μ (g2FreeCast hdeg (g2FundPeel v w)) u =
      (g2FundPeelList v w).foldr (fun p acc ↦ p.2 * leftRCoeff v i p.1 u.1 + acc) 0 := by
  rw [g2FundPeel, g2FreeCast_g2Sparse, leftR_g2Sparse]
  have hall : ∀ p ∈ g2FundPeelList v w, wordDeg p.1 = g2UnitDeg i + μ :=
    fun p hp ↦ (g2FundPeelList_wordDeg v w hw p hp).trans hdeg
  generalize g2FundPeelList v w = terms at hall ⊢
  induction terms with
  | nil => rfl
  | cons p terms ih =>
    simp only [List.foldr_cons, hall p (List.mem_cons_self ..), ↓reduceIte]
    rw [ih (fun q hq ↦ hall q (List.mem_cons_of_mem _ hq))]

private lemma g2Word_mem_wordsList_val {μ : ℕ × ℕ} {u : List (Fin 2)} (hu : wordDeg u = μ) :
    u ∈ g2WordsList μ.1 μ.2 :=
  hu ▸ mem_g2WordsList_of_wordDeg u

private lemma leftR_peel_short {v : Fˣ} (hv2 : (v : F) ^ 2 + 1 ≠ 0)
    (w : List (Fin 2))
    (hw : w ∈ [[0], [1], [0, 0], [0, 1], [1, 0], [0, 0, 1], [0, 1, 0], [1, 0, 0]])
    (i : Fin 2) {μ : ℕ × ℕ} (hdeg : wordDeg w = g2UnitDeg i + μ) (u : G2Word μ) :
    leftR v i μ (g2FreeCast hdeg (g2FundPeel v w)) u = g2FundPeelRhs v w i μ u := by
  have hv0 : (v : F) ≠ 0 := v.ne_zero
  have hsub : IsFundSubword w := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [IsFundSubword]
  rw [leftR_g2FundPeel_foldr w hsub i hdeg u]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    rcases fin2_cases i with rfl | rfl
    all_goals
      try (
        exfalso
        have h1 := congrArg Prod.fst hdeg; have h2 := congrArg Prod.snd hdeg
        simp only [wordDeg_cons, wordDeg_nil, g2UnitDeg_zero, g2UnitDeg_one,
          Prod.fst_add, Prod.snd_add] at h1 h2
        omega)
    all_goals
      try (have hμ : μ = (0, 0) := eq_of_wordDeg_eq_add hdeg (by decide); subst hμ)
      try (have hμ : μ = (1, 0) := eq_of_wordDeg_eq_add hdeg (by decide); subst hμ)
      try (have hμ : μ = (0, 1) := eq_of_wordDeg_eq_add hdeg (by decide); subst hμ)
      try (have hμ : μ = (2, 0) := eq_of_wordDeg_eq_add hdeg (by decide); subst hμ)
      try (have hμ : μ = (1, 1) := eq_of_wordDeg_eq_add hdeg (by decide); subst hμ)
      rcases u with ⟨u, hu⟩
      have hum := g2Word_mem_wordsList_val hu
      simp only [g2WordsList, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false] at hum
      rcases hum with rfl | rfl | rfl
      all_goals
        simp only [g2FundPeelRhs, g2Sparse_apply, g2FundPeelList, g2PeelList0, g2PeelList1,
          g2PeelList00, g2PeelList01, g2PeelList10, g2PeelList001, g2PeelList010, g2PeelList100,
          List.foldr_cons, List.foldr_nil, leftRCoeff_cons, g2CartanDot_00, g2CartanDot_01,
          g2CartanDot_10, g2Denom_zero, g2Denom_one, neg_neg, zpow_neg, zpow_ofNat, Fin.isValue,
          ↓reduceIte, Fin.reduceEq, List.cons.injEq, reduceCtorEq, and_false, and_true, mul_zero,
          add_zero, zero_add, mul_one]
  all_goals field_simp
  all_goals ring

private lemma leftR_peel_len4 {v : Fˣ} (hv2 : (v : F) ^ 2 + 1 ≠ 0)
    (w : List (Fin 2)) (hw : w ∈ [[0, 0, 1, 0], [0, 1, 0, 0], [1, 0, 0, 1]])
    (i : Fin 2) {μ : ℕ × ℕ} (hdeg : wordDeg w = g2UnitDeg i + μ) (u : G2Word μ) :
    leftR v i μ (g2FreeCast hdeg (g2FundPeel v w)) u = g2FundPeelRhs v w i μ u := by
  have hv0 : (v : F) ≠ 0 := v.ne_zero
  have hsub : IsFundSubword w := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl <;> simp [IsFundSubword]
  rw [leftR_g2FundPeel_foldr w hsub i hdeg u]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  all_goals
    rcases fin2_cases i with rfl | rfl
    all_goals
      try (have hμ : μ = (2, 1) := eq_of_wordDeg_eq_add hdeg (by decide); subst hμ)
      try (have hμ : μ = (3, 0) := eq_of_wordDeg_eq_add hdeg (by decide); subst hμ)
      try (have hμ : μ = (1, 2) := eq_of_wordDeg_eq_add hdeg (by decide); subst hμ)
      rcases u with ⟨u, hu⟩
      have hum := g2Word_mem_wordsList_val hu
      simp only [g2WordsList, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false] at hum
      rcases hum with rfl | rfl | rfl
      all_goals
        simp only [g2FundPeelRhs, g2Sparse_apply, g2FundPeelList, g2PeelList001, g2PeelList010,
          g2PeelList100, g2PeelList0010, g2PeelList0100, g2PeelList1001, List.foldr_cons,
          List.foldr_nil, leftRCoeff_cons, g2CartanDot_00, g2CartanDot_01, g2CartanDot_10,
          g2CartanDot_11, g2Denom_zero, g2Denom_one, neg_neg, zpow_neg, zpow_ofNat, Fin.isValue,
          ↓reduceIte, Fin.reduceEq, List.cons.injEq, reduceCtorEq, and_false, and_true, mul_zero,
          add_zero, zero_add, mul_one]
        field_simp; ring

private lemma leftR_peel_01001 {v : Fˣ} (hv2 : (v : F) ^ 2 + 1 ≠ 0) (i : Fin 2) {μ : ℕ × ℕ}
    (hdeg : wordDeg [0, 1, 0, 0, 1] = g2UnitDeg i + μ) (u : G2Word μ) :
    leftR v i μ (g2FreeCast hdeg (g2FundPeel v [0, 1, 0, 0, 1])) u =
      g2FundPeelRhs v [0, 1, 0, 0, 1] i μ u := by
  have hv0 : (v : F) ≠ 0 := v.ne_zero
  rw [leftR_g2FundPeel_foldr _ (by simp [IsFundSubword]) i hdeg u]
  rcases fin2_cases i with rfl | rfl
  · have hμ : μ = (2, 2) := eq_of_wordDeg_eq_add hdeg (by decide); subst hμ
    rcases u with ⟨u, hu⟩
    have hum := g2Word_mem_wordsList_val hu
    simp only [g2WordsList, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hum
    rcases hum with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      simp only [g2FundPeelRhs, g2Sparse_apply, g2FundPeelList, g2PeelList1001, g2PeelList01001,
        List.foldr_cons, List.foldr_nil, leftRCoeff_cons, g2CartanDot_00, g2CartanDot_01,
        g2Denom_zero, neg_neg, zpow_neg, zpow_ofNat, Fin.isValue, ↓reduceIte, Fin.reduceEq,
        List.cons.injEq, reduceCtorEq, and_false, and_true, mul_zero, add_zero, zero_add, mul_one]
      field_simp; ring
  · have hμ : μ = (3, 1) := eq_of_wordDeg_eq_add hdeg (by decide); subst hμ
    rcases u with ⟨u, hu⟩
    have hum := g2Word_mem_wordsList_val hu
    simp only [g2WordsList, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hum
    rcases hum with rfl | rfl | rfl | rfl
    all_goals
      simp only [g2FundPeelRhs, g2FundPeelList, g2PeelList01001, List.foldr_cons, List.foldr_nil,
        leftRCoeff_cons, g2CartanDot_10, g2CartanDot_11, neg_neg, zpow_neg, zpow_ofNat,
        Fin.isValue, ↓reduceIte, Fin.reduceEq, List.cons.injEq, reduceCtorEq, and_false,
        and_true, mul_zero, add_zero, zero_add, mul_one]
      field_simp; ring

private lemma leftR_peel_10010 {v : Fˣ} (hv2 : (v : F) ^ 2 + 1 ≠ 0) (i : Fin 2) {μ : ℕ × ℕ}
    (hdeg : wordDeg [1, 0, 0, 1, 0] = g2UnitDeg i + μ) (u : G2Word μ) :
    leftR v i μ (g2FreeCast hdeg (g2FundPeel v [1, 0, 0, 1, 0])) u =
      g2FundPeelRhs v [1, 0, 0, 1, 0] i μ u := by
  have hv0 : (v : F) ≠ 0 := v.ne_zero
  rw [leftR_g2FundPeel_foldr _ (by simp [IsFundSubword]) i hdeg u]
  rcases fin2_cases i with rfl | rfl
  · have hμ : μ = (2, 2) := eq_of_wordDeg_eq_add hdeg (by decide); subst hμ
    rcases u with ⟨u, hu⟩
    have hum := g2Word_mem_wordsList_val hu
    simp only [g2WordsList, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hum
    rcases hum with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      simp only [g2FundPeelRhs, g2FundPeelList, g2PeelList10010, List.foldr_cons, List.foldr_nil,
        leftRCoeff_cons, g2CartanDot_00, g2CartanDot_01, neg_neg, zpow_neg, zpow_ofNat,
        Fin.isValue, ↓reduceIte, Fin.reduceEq, List.cons.injEq, reduceCtorEq, and_false,
        and_true, mul_zero, add_zero, zero_add, mul_one]
      field_simp; ring
  · have hμ : μ = (3, 1) := eq_of_wordDeg_eq_add hdeg (by decide); subst hμ
    rcases u with ⟨u, hu⟩
    have hum := g2Word_mem_wordsList_val hu
    simp only [g2WordsList, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hum
    rcases hum with rfl | rfl | rfl | rfl
    all_goals
      simp only [g2FundPeelRhs, g2Sparse_apply, g2FundPeelList, g2PeelList0010, g2PeelList10010,
        List.foldr_cons, List.foldr_nil, leftRCoeff_cons, g2CartanDot_10, g2CartanDot_11,
        g2Denom_one, neg_neg, zpow_neg, zpow_ofNat, Fin.isValue, ↓reduceIte, Fin.reduceEq,
        List.cons.injEq, reduceCtorEq, and_false, and_true, mul_zero, add_zero, zero_add, mul_one]
      field_simp; ring

private lemma leftR_peel_010010_0 {v : Fˣ} (hv2 : (v : F) ^ 2 + 1 ≠ 0)
    {μ : ℕ × ℕ} (hdeg : wordDeg [0, 1, 0, 0, 1, 0] = g2UnitDeg 0 + μ) (u : G2Word μ) :
    leftR v 0 μ (g2FreeCast hdeg (g2FundPeel v [0, 1, 0, 0, 1, 0])) u =
      g2FundPeelRhs v [0, 1, 0, 0, 1, 0] 0 μ u := by
  have hv0 : (v : F) ≠ 0 := v.ne_zero
  rw [leftR_g2FundPeel_foldr _ (by simp [IsFundSubword]) 0 hdeg u]
  have hμ : μ = (3, 2) := eq_of_wordDeg_eq_add hdeg (by decide); subst hμ
  rcases u with ⟨u, hu⟩
  have hum := g2Word_mem_wordsList_val hu
  simp only [g2WordsList, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at hum
  rcases hum with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [g2FundPeelRhs, g2Sparse_apply, g2FundPeelList, g2PeelList10010, g2PeelList010010,
      List.foldr_cons, List.foldr_nil, leftRCoeff_cons, g2CartanDot_00, g2CartanDot_01,
      g2Denom_zero, neg_neg, zpow_neg, zpow_ofNat, Fin.isValue, ↓reduceIte, Fin.reduceEq,
      List.cons.injEq, reduceCtorEq, and_false, and_true, mul_zero, add_zero, zero_add, mul_one]
  all_goals field_simp
  all_goals ring

private lemma leftR_peel_010010_1 {v : Fˣ} (hv2 : (v : F) ^ 2 + 1 ≠ 0)
    {μ : ℕ × ℕ} (hdeg : wordDeg [0, 1, 0, 0, 1, 0] = g2UnitDeg 1 + μ) (u : G2Word μ) :
    leftR v 1 μ (g2FreeCast hdeg (g2FundPeel v [0, 1, 0, 0, 1, 0])) u =
      g2FundPeelRhs v [0, 1, 0, 0, 1, 0] 1 μ u := by
  have hv0 : (v : F) ≠ 0 := v.ne_zero
  rw [leftR_g2FundPeel_foldr _ (by simp [IsFundSubword]) 1 hdeg u]
  have hμ : μ = (4, 1) := eq_of_wordDeg_eq_add hdeg (by decide); subst hμ
  rcases u with ⟨u, hu⟩
  have hum := g2Word_mem_wordsList_val hu
  simp only [g2WordsList, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at hum
  rcases hum with rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [g2FundPeelRhs, g2FundPeelList, g2PeelList010010, List.foldr_cons, List.foldr_nil,
      leftRCoeff_cons, g2CartanDot_10, g2CartanDot_11, neg_neg, zpow_neg, zpow_ofNat,
      Fin.isValue, ↓reduceIte, Fin.reduceEq, List.cons.injEq, reduceCtorEq, and_false, and_true,
      mul_zero, add_zero, zero_add, mul_one]
    field_simp; ring

private lemma leftR_g2FundPeel_eq {v : Fˣ} (hv2 : (v : F) ^ 2 + 1 ≠ 0)
    (w : List (Fin 2)) (hw : IsFundSubword w) (i : Fin 2) {μ : ℕ × ℕ}
    (hdeg : wordDeg w = g2UnitDeg i + μ) (u : G2Word μ) :
    leftR v i μ (g2FreeCast hdeg (g2FundPeel v w)) u = g2FundPeelRhs v w i μ u := by
  by_cases hs : w ∈ [[0], [1], [0, 0], [0, 1], [1, 0], [0, 0, 1], [0, 1, 0], [1, 0, 0]]
  · exact leftR_peel_short hv2 w hs i hdeg u
  by_cases h4 : w ∈ [[0, 0, 1, 0], [0, 1, 0, 0], [1, 0, 0, 1]]
  · exact leftR_peel_len4 hv2 w h4 i hdeg u
  simp only [IsFundSubword, List.mem_cons, List.not_mem_nil, or_false] at hw hs h4
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exfalso; rcases fin2_cases i with rfl | rfl
    · have h1 := congrArg Prod.fst hdeg
      simp only [wordDeg_nil, g2UnitDeg_zero, Prod.fst_add] at h1; omega
    · have h2 := congrArg Prod.snd hdeg
      simp only [wordDeg_nil, g2UnitDeg_one, Prod.snd_add] at h2; omega
  all_goals first
    | exact (hs (by decide)).elim
    | exact (h4 (by decide)).elim
    | exact leftR_peel_01001 hv2 i hdeg u
    | exact leftR_peel_10010 hv2 i hdeg u
    | (rcases fin2_cases i with rfl | rfl
       · exact leftR_peel_010010_0 hv2 hdeg u
       · exact leftR_peel_010010_1 hv2 hdeg u)

/-- **Exact pairing orthogonality of the peeling tower**: for every contiguous subword `w` of
`[0, 1, 0, 0, 1, 0]` and every word `u` of the same multidegree,
$\langle u, y_w \rangle = \delta_{u, w}$. -/
theorem g2Pair_basisVec_g2FundPeel {v : Fˣ} (hv : ValidParam v) (hv2 : (v : F) ^ 2 + 1 ≠ 0)
    (w : List (Fin 2)) (hw : IsFundSubword w) (u : G2Word (wordDeg w)) :
    g2Pair v (wordDeg w) (g2BasisVec u) (g2FundPeel v w) = if u.1 = w then 1 else 0 := by
  induction w with
  | nil =>
    have hu_eq : u = ⟨[], rfl⟩ := Subtype.ext (eq_nil_of_wordDeg_zero u.2); subst hu_eq
    rw [← g2Pair_freeCast wordDeg_nil, g2Pair_apply, Fintype.sum_unique, Fintype.sum_unique]
    have hdef : (default : G2Word (0, 0)) = ⟨[], rfl⟩ := rfl
    rw [hdef, g2FreeCast_apply, g2FreeCast_apply, g2BasisVec_apply, g2FundPeel, g2Sparse_apply,
      g2FundPeelList]; simp
  | cons j w' ih =>
    rcases u with ⟨ul, hul⟩
    cases ul with
    | nil =>
      exfalso; have hlen := wordDeg_length (j :: w'); rw [← hul] at hlen; simp at hlen
    | cons i u' =>
      let μ := g2PredDeg i (wordDeg (j :: w'))
      have hu'deg : wordDeg u' = μ := by
        have h1 : g2UnitDeg i + wordDeg u' = wordDeg (j :: w') := by rw [← wordDeg_cons, hul]
        dsimp only [μ]; rw [← h1, g2PredDeg_add]
      have hdeg : wordDeg (j :: w') = g2UnitDeg i + μ := by rw [← hu'deg, ← wordDeg_cons, hul]
      have hmul :
          g2FreeCast hdeg (g2BasisVec (F := F) ⟨i :: u', hul⟩) =
          mulFree (g2UnitDeg i) μ (g2BasisVec (G2Word.single i))
            (g2BasisVec ⟨u', hu'deg⟩) := by
        funext x; rw [g2FreeCast_apply, mulFree_basisVec, g2BasisVec_apply, g2BasisVec_apply]
        simp only [Subtype.ext_iff, G2Word.append_val, G2Word.single_val, List.singleton_append]
      rw [← g2Pair_freeCast hdeg, hmul, g2Pair_leftR]
      by_cases hji : j = i
      · subst hji
        have hpred : wordDeg w' = μ := by simp only [μ, wordDeg_cons, g2PredDeg_add]
        have hlr_eq :
            leftR v j μ (g2FreeCast hdeg (g2FundPeel v (j :: w'))) =
            g2Denom v j • g2FreeCast hpred (g2FundPeel v w') := by
          funext x; rw [leftR_g2FundPeel_eq hv2 (j :: w') hw j hdeg x]
          simp only [g2FundPeelRhs, ↓reduceIte, Pi.smul_apply, smul_eq_mul, g2FundPeel,
            g2FreeCast_g2Sparse]
        rw [hlr_eq, map_smul, smul_eq_mul, inv_mul_cancel_left₀ (hv.denom_ne_zero j)]
        have hbas :
            g2BasisVec (F := F) ⟨u', hu'deg⟩ =
            g2FreeCast hpred (g2BasisVec ⟨u', hu'deg.trans hpred.symm⟩) := by
          funext x; rw [g2FreeCast_apply, g2BasisVec_apply, g2BasisVec_apply]
          simp only [Subtype.ext_iff]
        rw [hbas, g2Pair_freeCast, ih (isFundSubword_tail hw) ⟨u', hu'deg.trans hpred.symm⟩]; simp
      · have hlr_zero : leftR v i μ (g2FreeCast hdeg (g2FundPeel v (j :: w'))) = 0 := by
          funext x; rw [leftR_g2FundPeel_eq hv2 (j :: w') hw i hdeg x]; simp [g2FundPeelRhs, hji]
        rw [hlr_zero, map_zero, mul_zero]; have hij : i ≠ j := Ne.symm hji; simp [hij]

lemma g2Pair_g2FundPeel_eq_coeff {v : Fˣ} (hv : ValidParam v) (hv2 : (v : F) ^ 2 + 1 ≠ 0)
    (w : List (Fin 2)) (hw : IsFundSubword w) (x : G2Free F (wordDeg w)) :
    g2Pair v (wordDeg w) x (g2FundPeel v w) = x ⟨w, rfl⟩ := by
  have hexp : x = ∑ u : G2Word (wordDeg w), x u • g2BasisVec u := by
    funext u; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, g2BasisVec_apply]
    rw [Finset.sum_eq_single u (fun _ _ hr ↦ by simp [hr.symm]) (by simp)]; simp
  conv_lhs => rw [hexp]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    g2Pair_basisVec_g2FundPeel hv hv2 w hw]
  rw [Finset.sum_eq_single ⟨w, rfl⟩
    (fun u _ hu ↦ by simp [show u.1 ≠ w from fun h ↦ hu (Subtype.ext h)]) (by simp)]; simp

lemma evalFree_g2FundActE_entry {v : Fˣ} (ν : ℕ × ℕ) (x : G2Free F ν) (b b' : Fin 7) :
    evalFree (g2FundActE v) ν x (Pi.single b 1) b' =
      if h : b' ≤ b ∧ wordDeg (g2FundChainSlice b' b) = ν then
        g2FundCoeffE v b' b * x ⟨g2FundChainSlice b' b, h.2⟩
      else 0 := by
  rw [evalFree_apply]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, evalWordList_g2FundActE]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨g2FundChainSlice b' b, h.2⟩
      (fun u _ hu ↦ by
        simp [show u.1 ≠ g2FundChainSlice b' b from fun e ↦ hu (Subtype.ext e)]) (by simp)]
    simp [h.1, mul_comm]
  · exact Finset.sum_eq_zero fun u _ ↦ by
      simp [show ¬ (b' ≤ b ∧ u.1 = g2FundChainSlice b' b) from
        fun ⟨hle, e⟩ ↦ h ⟨hle, e ▸ u.2⟩]

lemma evalFree_g2FundActF_entry {v : Fˣ} (ν : ℕ × ℕ) (x : G2Free F ν) (a a' : Fin 7) :
    evalFree (g2FundActF v) ν x (Pi.single a 1) a' =
      if h : a ≤ a' ∧ wordDeg (g2FundChainSlice (g2FundRev a') (g2FundRev a)) = ν then
        g2FundCoeffF v a a' * x ⟨g2FundChainSlice (g2FundRev a') (g2FundRev a), h.2⟩
      else 0 := by
  rw [evalFree_apply]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, evalWordList_g2FundActF]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨g2FundChainSlice (g2FundRev a') (g2FundRev a), h.2⟩
      (fun u _ hu ↦ by
        simp [show u.1 ≠ g2FundChainSlice (g2FundRev a') (g2FundRev a) from
          fun e ↦ hu (Subtype.ext e)])
      (by simp)]
    simp [h.1, mul_comm]
  · exact Finset.sum_eq_zero fun u _ ↦ by
      simp [show ¬ (a ≤ a' ∧ u.1 = g2FundChainSlice (g2FundRev a') (g2FundRev a)) from
        fun ⟨hle, e⟩ ↦ h ⟨hle, e ▸ u.2⟩]

/-- The 7-dimensional fundamental $U_v(\mathfrak{g}_2)$-module $V(\omega_1)$ over any field `F`
with parameter `v : Fˣ` satisfying `ValidParam v` and `(v : F) ^ 2 + 1 ≠ 0`. -/
def g2FundMod (v : Fˣ) (hv : ValidParam v) (hv2 : (v : F) ^ 2 + 1 ≠ 0) :
    G2WeightMod F v where
  ι := Fin 7; wt := g2FundWt; actE := g2FundActE v; actF := g2FundActF v
  actE_wt := g2FundActE_wt v; actF_wt := g2FundActF_wt v; actEF_comm := g2FundActEF_comm v hv
  actE_rad ν x hx := by
    refine linMap_ext_single fun b b' ↦ ?_; rw [evalFree_g2FundActE_entry]; split_ifs with h
    · rcases h with ⟨hle, rfl⟩
      have h0 := (mem_g2Rad_iff v).mp hx (g2FundPeel v (g2FundChainSlice b' b))
      rw [g2Pair_g2FundPeel_eq_coeff hv hv2 _ (isFundSubword_chainSlice b' b hle) x] at h0
      simp [h0]
    · rfl
  actF_rad ν x hx := by
    refine linMap_ext_single fun a a' ↦ ?_; rw [evalFree_g2FundActF_entry]; split_ifs with h
    · rcases h with ⟨hle, rfl⟩
      have hle' : g2FundRev a' ≤ g2FundRev a := by change 6 - a'.1 ≤ 6 - a.1; omega
      have h0 := (mem_g2Rad_iff v).mp hx
        (g2FundPeel v (g2FundChainSlice (g2FundRev a') (g2FundRev a)))
      rw [g2Pair_g2FundPeel_eq_coeff hv hv2 _ (isFundSubword_chainSlice _ _ hle') x] at h0
      simp [h0]
    · rfl

/-! ### 4. Closed-Form Quasi-$\mathcal{R}$-Matrix and Braiding on $V \otimes V$ -/

/-- Closed-form matrix entry of `g2ThetaTerm V V ν` via the peeling tower. -/
theorem g2ThetaTerm_g2FundMod_entry {v : Fˣ} (hv : ValidParam v) (hv2 : (v : F) ^ 2 + 1 ≠ 0)
    (ν : ℕ × ℕ) (a b a' b' : Fin 7) :
    g2ThetaTerm (g2FundMod v hv hv2) (g2FundMod v hv hv2) ν
        (Pi.single (a, b) (1 : F)) (a', b') =
      if h : b' ≤ b ∧ a ≤ a' ∧ wordDeg (g2FundChainSlice b' b) = ν ∧
          wordDeg (g2FundChainSlice (g2FundRev a') (g2FundRev a)) = ν then
        g2FundCoeffE v b' b * g2FundCoeffF v a a' *
          g2FundPeel v (g2FundChainSlice b' b)
            ⟨g2FundChainSlice (g2FundRev a') (g2FundRev a), h.2.2.2.trans h.2.2.1.symm⟩
      else 0 := by
  rw [g2ThetaTerm_def]
  simp only [LinearMap.sum_apply, Finset.sum_apply, G2WeightMod.evalE_def, G2WeightMod.evalF_def]
  change (∑ r : Fin (g2DualBasis v ν).dim,
    kronMap (evalFree (g2FundActF v) ν ((g2DualBasis v ν).b r))
      (evalFree (g2FundActE v) ν ((g2DualBasis v ν).bStar r))
      (Pi.single (a, b) (1 : F)) (a', b')) = _
  rw [Finset.sum_congr rfl fun r _ ↦ kronMap_single _ _ a b (a', b')]
  dsimp only
  by_cases hE : b' ≤ b ∧ wordDeg (g2FundChainSlice b' b) = ν
  · rcases hE with ⟨hleB, hdegB⟩; subst hdegB
    let wE := g2FundChainSlice b' b
    let φ : G2Free F (wordDeg wE) →ₗ[F] F :=
      { toFun := fun x ↦ evalFree (g2FundActE v) (wordDeg wE) x (Pi.single b 1) b'
        map_add' := fun _ _ ↦ by simp
        map_smul' := fun _ _ ↦ by simp }
    let β : G2Free F (wordDeg wE) →ₗ[F] F :=
      { toFun := fun x ↦ evalFree (g2FundActF v) (wordDeg wE) x (Pi.single a 1) a'
        map_add' := fun _ _ ↦ by simp
        map_smul' := fun _ _ ↦ by simp }
    have hβ_rad : ∀ x ∈ g2Rad v (wordDeg wE), β x = 0 := fun x hx ↦ by
      have hrad : evalFree (g2FundActF v) (wordDeg wE) x = 0 := (g2FundMod v hv hv2).actF_rad _ x hx
      change evalFree (g2FundActF v) (wordDeg wE) x (Pi.single a 1) a' = 0; rw [hrad]; rfl
    have hφ_pair : ∀ x : G2Free F (wordDeg wE),
        φ x = g2Pair v (wordDeg wE) x (g2FundCoeffE v b' b • g2FundPeel v wE) := fun x ↦ by
      change evalFree (g2FundActE v) (wordDeg wE) x (Pi.single b 1) b' = _
      rw [evalFree_g2FundActE_entry, map_smul, smul_eq_mul,
        g2Pair_g2FundPeel_eq_coeff hv hv2 wE (isFundSubword_chainSlice b' b hleB) x]
      simp [hleB, wE]
    have heval := g2DualBasis_eval_eq_of_pair (g2DualBasis v (wordDeg wE)).swap β hβ_rad φ
      (g2FundCoeffE v b' b • g2FundPeel v wE) hφ_pair
    have hsum :
        (∑ r : Fin (g2DualBasis v (wordDeg wE)).dim,
          evalFree (g2FundActF v) (wordDeg wE) ((g2DualBasis v (wordDeg wE)).b r)
            (Pi.single a 1) a' *
          evalFree (g2FundActE v) (wordDeg wE) ((g2DualBasis v (wordDeg wE)).bStar r)
            (Pi.single b 1) b') =
        ∑ r : Fin (g2DualBasis v (wordDeg wE)).swap.dim,
          φ ((g2DualBasis v (wordDeg wE)).swap.b r) •
            β ((g2DualBasis v (wordDeg wE)).swap.bStar r) :=
      Finset.sum_congr rfl fun r _ ↦ by
        simp only [G2DualBasis.swap_b, G2DualBasis.swap_bStar, smul_eq_mul, φ, β,
          LinearMap.coe_mk, AddHom.coe_mk]; ring
    rw [hsum, heval]
    change evalFree (g2FundActF v) (wordDeg wE) (g2FundCoeffE v b' b • g2FundPeel v wE)
        (Pi.single a 1) a' = _
    rw [map_smul, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, evalFree_g2FundActF_entry]
    split_ifs with h1 h2 h2
    · ring
    · exact (h2 ⟨hleB, h1.1, rfl, h1.2⟩).elim
    · exact (h1 ⟨h2.2.1, h2.2.2.2⟩).elim
    · ring
  · rw [Finset.sum_eq_zero fun r _ ↦ by rw [evalFree_g2FundActE_entry]; simp [hE]]
    have hneg : ¬ (b' ≤ b ∧ a ≤ a' ∧ wordDeg (g2FundChainSlice b' b) = ν ∧
        wordDeg (g2FundChainSlice (g2FundRev a') (g2FundRev a)) = ν) :=
      fun h ↦ hE ⟨h.1, h.2.2.1⟩
    simp only [hneg, ↓reduceDIte]

/-- **Closed-form formula for `g2Theta V V`**: every matrix entry is a single lookup into the
peeling tower `g2FundPeel`. -/
theorem g2Theta_g2FundMod_entry {v : Fˣ} (hv : ValidParam v) (hv2 : (v : F) ^ 2 + 1 ≠ 0)
    (a b a' b' : Fin 7) :
    g2Theta (g2FundMod v hv hv2) (g2FundMod v hv hv2)
        (Pi.single (a, b) (1 : F)) (a', b') =
      if h : b' ≤ b ∧ a ≤ a' ∧
          wordDeg (g2FundChainSlice (g2FundRev a') (g2FundRev a)) =
            wordDeg (g2FundChainSlice b' b) then
        g2FundCoeffE v b' b * g2FundCoeffF v a a' *
          g2FundPeel v (g2FundChainSlice b' b)
            ⟨g2FundChainSlice (g2FundRev a') (g2FundRev a), h.2.2⟩
      else 0 := by
  let B := max (g2FundMod v hv hv2).heightSpan 10
  have hB : min (g2FundMod v hv hv2).heightSpan (g2FundMod v hv hv2).heightSpan ≤ B :=
    le_max_of_le_left (min_le_left _ _)
  rw [g2Theta_eq_box (g2FundMod v hv hv2) (g2FundMod v hv hv2) (B := B) hB, g2ThetaBox_def]
  simp only [LinearMap.sum_apply, Finset.sum_apply]
  rw [Finset.sum_congr rfl fun ν _ ↦ g2ThetaTerm_g2FundMod_entry hv hv2 ν a b a' b']
  split_ifs with h
  · rcases h with ⟨hleB, hleA, hdegEq⟩
    let ν₀ := wordDeg (g2FundChainSlice b' b)
    have hmem10 : ν₀ ∈ g2DegBox 10 := by
      rw [mem_g2DegBox_iff]
      fin_cases b' <;> fin_cases b <;>
        simp only [ν₀, g2FundChainSlice, g2FundChain] at hleB ⊢ <;> decide
    have hmem : ν₀ ∈ g2DegBox B := g2DegBox_subset (le_max_right _ _) hmem10
    rw [Finset.sum_eq_single ν₀]
    · simp only [ν₀, hleB, hleA, hdegEq, and_self, ↓reduceDIte]
    · intro ν _ hne
      have hcond : ¬ (b' ≤ b ∧ a ≤ a' ∧ wordDeg (g2FundChainSlice b' b) = ν ∧
          wordDeg (g2FundChainSlice (g2FundRev a') (g2FundRev a)) = ν) :=
        fun h' ↦ hne h'.2.2.1.symm
      simp only [hcond, ↓reduceDIte]
    · intro hm; exact (hm hmem).elim
  · refine Finset.sum_eq_zero fun ν _ ↦ ?_
    have hcond : ¬ (b' ≤ b ∧ a ≤ a' ∧ wordDeg (g2FundChainSlice b' b) = ν ∧
        wordDeg (g2FundChainSlice (g2FundRev a') (g2FundRev a)) = ν) :=
      fun h' ↦ h ⟨h'.1, h'.2.1, h'.2.2.2.trans h'.2.2.1.symm⟩
    simp only [hcond, ↓reduceDIte]

/-- **Closed-form formula for `g2Braiding V V`**: direct evaluation on basis vectors of
$V \otimes V$. -/
theorem g2Braiding_g2FundMod_entry {v : Fˣ} (hv : ValidParam v) (hv2 : (v : F) ^ 2 + 1 ≠ 0)
    (a b c d : Fin 7) :
    g2Braiding (g2FundMod v hv hv2) (g2FundMod v hv hv2)
        (Pi.single (a, b) (1 : F)) (c, d) =
      (v : F) ^ g2WeightForm3 (g2FundWt d) (g2FundWt c) *
        if h : c ≤ b ∧ a ≤ d ∧
            wordDeg (g2FundChainSlice (g2FundRev d) (g2FundRev a)) =
              wordDeg (g2FundChainSlice c b) then
          g2FundCoeffE v c b * g2FundCoeffF v a d *
            g2FundPeel v (g2FundChainSlice c b)
              ⟨g2FundChainSlice (g2FundRev d) (g2FundRev a), h.2.2⟩
        else 0 := by
  simp only [g2Braiding_def, LinearMap.comp_apply, swapLin_apply, g2DiagD_def, diagEnd_apply]
  change (v : F) ^ g2WeightForm3 (g2FundWt d) (g2FundWt c) *
    g2Theta (g2FundMod v hv hv2) (g2FundMod v hv hv2) (Pi.single (a, b) 1) (d, c) = _
  rw [g2Theta_g2FundMod_entry hv hv2 a b d c]

/-! ### 5. API Lemmas and Weight-Block Evaluation of `g2Braiding V V` -/

lemma g2FundWt_def (a : Fin 7) :
    g2FundWt a = match a.1 with
      | 0 => (1, 0) | 1 => (-1, 1) | 2 => (2, -1) | 3 => (0, 0)
      | 4 => (-2, 1) | 5 => (1, -1) | _ => (-1, 0) := rfl

lemma g2FundRev_def (a : Fin 7) : g2FundRev a = ⟨6 - a.1, by omega⟩ := rfl

lemma g2FundMod_wt {v : Fˣ} (hv : ValidParam v) (hv2 : (v : F) ^ 2 + 1 ≠ 0) :
    (g2FundMod v hv hv2).wt = g2FundWt := rfl

lemma g2FundMod_actE {v : Fˣ} (hv : ValidParam v) (hv2 : (v : F) ^ 2 + 1 ≠ 0) :
    (g2FundMod v hv hv2).actE = g2FundActE v := rfl

lemma g2FundMod_actF {v : Fˣ} (hv : ValidParam v) (hv2 : (v : F) ^ 2 + 1 ≠ 0) :
    (g2FundMod v hv hv2).actF = g2FundActF v := rfl

/-- The 6 one-dimensional weight blocks of $V \otimes V$. -/
def g2B1Idx (k : Fin 6) : Fin 7 × Fin 7 :=
  match k.1 with
  | 0 => (0, 0) | 1 => (1, 1) | 2 => (2, 2) | 3 => (4, 4) | 4 => (5, 5) | _ => (6, 6)

lemma g2B1Idx_def (k : Fin 6) :
    g2B1Idx k = match k.1 with
      | 0 => (0, 0) | 1 => (1, 1) | 2 => (2, 2) | 3 => (4, 4) | 4 => (5, 5) | _ => (6, 6) := rfl

/-- The 6 two-dimensional weight blocks of $V \otimes V$ (long roots of $\mathfrak{g}_2$). -/
def g2B2Idx (k : Fin 6) (j : Fin 2) : Fin 7 × Fin 7 :=
  match k.1, j.1 with
  | 0, 0 => (0, 1) | 0, _ => (1, 0) | 1, 0 => (0, 2) | 1, _ => (2, 0)
  | 2, 0 => (1, 4) | 2, _ => (4, 1) | 3, 0 => (2, 5) | 3, _ => (5, 2)
  | 4, 0 => (4, 6) | 4, _ => (6, 4) | _, 0 => (5, 6) | _, _ => (6, 5)

lemma g2B2Idx_def (k : Fin 6) (j : Fin 2) :
    g2B2Idx k j = match k.1, j.1 with
      | 0, 0 => (0, 1) | 0, _ => (1, 0) | 1, 0 => (0, 2) | 1, _ => (2, 0)
      | 2, 0 => (1, 4) | 2, _ => (4, 1) | 3, 0 => (2, 5) | 3, _ => (5, 2)
      | 4, 0 => (4, 6) | 4, _ => (6, 4) | _, 0 => (5, 6) | _, _ => (6, 5) := rfl

/-- The 4 type-A four-dimensional weight blocks of $V \otimes V$. -/
def g2B4AIdx (k : Fin 4) (j : Fin 4) : Fin 7 × Fin 7 :=
  match k.1, j.1 with
  | 0, 0 => (1, 6) | 0, 1 => (3, 4) | 0, 2 => (4, 3) | 0, _ => (6, 1)
  | 1, 0 => (0, 4) | 1, 1 => (1, 3) | 1, 2 => (3, 1) | 1, _ => (4, 0)
  | 2, 0 => (2, 6) | 2, 1 => (3, 5) | 2, 2 => (5, 3) | 2, _ => (6, 2)
  | _, 0 => (0, 5) | _, 1 => (2, 3) | _, 2 => (3, 2) | _, _ => (5, 0)

lemma g2B4AIdx_def (k : Fin 4) (j : Fin 4) :
    g2B4AIdx k j = match k.1, j.1 with
      | 0, 0 => (1, 6) | 0, 1 => (3, 4) | 0, 2 => (4, 3) | 0, _ => (6, 1)
      | 1, 0 => (0, 4) | 1, 1 => (1, 3) | 1, 2 => (3, 1) | 1, _ => (4, 0)
      | 2, 0 => (2, 6) | 2, 1 => (3, 5) | 2, 2 => (5, 3) | 2, _ => (6, 2)
      | _, 0 => (0, 5) | _, 1 => (2, 3) | _, 2 => (3, 2) | _, _ => (5, 0) := rfl

/-- The 2 type-B four-dimensional weight blocks of $V \otimes V$. -/
def g2B4BIdx (k : Fin 2) (j : Fin 4) : Fin 7 × Fin 7 :=
  match k.1, j.1 with
  | 0, 0 => (3, 6) | 0, 1 => (4, 5) | 0, 2 => (5, 4) | 0, _ => (6, 3)
  | _, 0 => (0, 3) | _, 1 => (1, 2) | _, 2 => (2, 1) | _, _ => (3, 0)

lemma g2B4BIdx_def (k : Fin 2) (j : Fin 4) :
    g2B4BIdx k j = match k.1, j.1 with
      | 0, 0 => (3, 6) | 0, 1 => (4, 5) | 0, 2 => (5, 4) | 0, _ => (6, 3)
      | _, 0 => (0, 3) | _, 1 => (1, 2) | _, 2 => (2, 1) | _, _ => (3, 0) := rfl

/-- The 7-dimensional weight-$0$ block of $V \otimes V$. -/
def g2B7Idx (j : Fin 7) : Fin 7 × Fin 7 :=
  match j.1 with
  | 0 => (0, 6) | 1 => (1, 5) | 2 => (2, 4) | 3 => (3, 3)
  | 4 => (4, 2) | 5 => (5, 1) | _ => (6, 0)

lemma g2B7Idx_def (j : Fin 7) :
    g2B7Idx j = match j.1 with
      | 0 => (0, 6) | 1 => (1, 5) | 2 => (2, 4) | 3 => (3, 3)
      | 4 => (4, 2) | 5 => (5, 1) | _ => (6, 0) := rfl

/-- Entry formula for the 4×4 type-A block of `g2Braiding V V`. -/
def g2Mat4AEntry (t : F) (r c : Fin 4) : F :=
  t ^ (-6 : ℤ) * match r.1, c.1 with
    | 0, 0 => -1 + t ^ 4 - t ^ 6 + t ^ 8 | 0, 1 => t - t ^ 5
    | 0, 2 => -t ^ 3 + t ^ 7 | 0, 3 => t ^ 5
    | 1, 0 => t ^ 3 - t ^ 5 | 1, 1 => -t ^ 4 + t ^ 8 | 1, 2 => t ^ 6
    | 2, 0 => -t ^ 5 + t ^ 7 | 2, 1 => t ^ 6 | 3, 0 => t ^ 5 | _, _ => 0

lemma g2Mat4AEntry_def (t : F) (r c : Fin 4) :
    g2Mat4AEntry t r c = t ^ (-6 : ℤ) * match r.1, c.1 with
      | 0, 0 => -1 + t ^ 4 - t ^ 6 + t ^ 8 | 0, 1 => t - t ^ 5
      | 0, 2 => -t ^ 3 + t ^ 7 | 0, 3 => t ^ 5
      | 1, 0 => t ^ 3 - t ^ 5 | 1, 1 => -t ^ 4 + t ^ 8 | 1, 2 => t ^ 6
      | 2, 0 => -t ^ 5 + t ^ 7 | 2, 1 => t ^ 6 | 3, 0 => t ^ 5 | _, _ => 0 := rfl

/-- Entry formula for the 7×7 weight-$0$ block of `g2Braiding V V`. -/
def g2Mat7Entry (t : F) (r c : Fin 7) : F :=
  t ^ (-12 : ℤ) * match r.1, c.1 with
    | 0, 0 => 1 - t ^ 2 + t ^ 4 - t ^ 6 - t ^ 8 + t ^ 10 - t ^ 12 + t ^ 14
    | 0, 1 => -t + t ^ 3 - t ^ 5 + t ^ 9 | 0, 2 => t ^ 4 - t ^ 6 + t ^ 8 - t ^ 12
    | 0, 3 => -t ^ 3 + t ^ 7 - t ^ 9 + t ^ 13 | 0, 4 => t ^ 6 - t ^ 8
    | 0, 5 => -t ^ 9 + t ^ 11 | 0, 6 => t ^ 10
    | 1, 0 => -t + t ^ 3 - t ^ 5 + t ^ 9 | 1, 1 => t ^ 2 - t ^ 4 - t ^ 12 + t ^ 14
    | 1, 2 => -t ^ 5 + t ^ 7 | 1, 3 => t ^ 4 + t ^ 6 - t ^ 8 - t ^ 10
    | 1, 4 => -t ^ 7 + t ^ 13 | 1, 5 => t ^ 10
    | 2, 0 => t ^ 4 - t ^ 6 + t ^ 8 - t ^ 12 | 2, 1 => -t ^ 5 + t ^ 7
    | 2, 2 => t ^ 8 - t ^ 10 - t ^ 12 + t ^ 14 | 2, 3 => -t ^ 7 - t ^ 9 + t ^ 11 + t ^ 13
    | 2, 4 => t ^ 10 | 3, 0 => -t ^ 7 + 2 * t ^ 9 - 2 * t ^ 11 + t ^ 13
    | 3, 1 => t ^ 8 - t ^ 10 | 3, 2 => -t ^ 11 + t ^ 13 | 3, 3 => t ^ 12
    | 4, 0 => t ^ 6 - t ^ 8 | 4, 1 => -t ^ 7 + t ^ 13 | 4, 2 => t ^ 10
    | 5, 0 => -t ^ 9 + t ^ 11 | 5, 1 => t ^ 10 | 6, 0 => t ^ 10 | _, _ => 0

lemma g2Mat7Entry_def (t : F) (r c : Fin 7) :
    g2Mat7Entry t r c = t ^ (-12 : ℤ) * match r.1, c.1 with
      | 0, 0 => 1 - t ^ 2 + t ^ 4 - t ^ 6 - t ^ 8 + t ^ 10 - t ^ 12 + t ^ 14
      | 0, 1 => -t + t ^ 3 - t ^ 5 + t ^ 9 | 0, 2 => t ^ 4 - t ^ 6 + t ^ 8 - t ^ 12
      | 0, 3 => -t ^ 3 + t ^ 7 - t ^ 9 + t ^ 13 | 0, 4 => t ^ 6 - t ^ 8
      | 0, 5 => -t ^ 9 + t ^ 11 | 0, 6 => t ^ 10
      | 1, 0 => -t + t ^ 3 - t ^ 5 + t ^ 9 | 1, 1 => t ^ 2 - t ^ 4 - t ^ 12 + t ^ 14
      | 1, 2 => -t ^ 5 + t ^ 7 | 1, 3 => t ^ 4 + t ^ 6 - t ^ 8 - t ^ 10
      | 1, 4 => -t ^ 7 + t ^ 13 | 1, 5 => t ^ 10
      | 2, 0 => t ^ 4 - t ^ 6 + t ^ 8 - t ^ 12 | 2, 1 => -t ^ 5 + t ^ 7
      | 2, 2 => t ^ 8 - t ^ 10 - t ^ 12 + t ^ 14 | 2, 3 => -t ^ 7 - t ^ 9 + t ^ 11 + t ^ 13
      | 2, 4 => t ^ 10 | 3, 0 => -t ^ 7 + 2 * t ^ 9 - 2 * t ^ 11 + t ^ 13
      | 3, 1 => t ^ 8 - t ^ 10 | 3, 2 => -t ^ 11 + t ^ 13 | 3, 3 => t ^ 12
      | 4, 0 => t ^ 6 - t ^ 8 | 4, 1 => -t ^ 7 + t ^ 13 | 4, 2 => t ^ 10
      | 5, 0 => -t ^ 9 + t ^ 11 | 5, 1 => t ^ 10 | 6, 0 => t ^ 10 | _, _ => 0 := rfl

private theorem g2Braiding_g2FundMod_pair {v : Fˣ} (hv : ValidParam v)
    (hv2 : (v : F) ^ 2 + 1 ≠ 0) (p q : Fin 7 × Fin 7) :
    g2Braiding (g2FundMod v hv hv2) (g2FundMod v hv hv2) (Pi.single p (1 : F)) q =
      (v : F) ^ g2WeightForm3 (g2FundWt q.2) (g2FundWt q.1) *
        if q.1 ≤ p.2 ∧ p.1 ≤ q.2 ∧
            wordDeg (g2FundChainSlice (g2FundRev q.2) (g2FundRev p.1)) =
              wordDeg (g2FundChainSlice q.1 p.2) then
          g2FundCoeffE v q.1 p.2 * g2FundCoeffF v p.1 q.2 *
            (g2FundPeelList v (g2FundChainSlice q.1 p.2)).foldr
              (fun r acc ↦
                (if r.1 = g2FundChainSlice (g2FundRev q.2) (g2FundRev p.1) then r.2 else 0) + acc) 0
        else 0 := by
  refine (g2Braiding_g2FundMod_entry hv hv2 p.1 p.2 q.1 q.2).trans ?_
  split_ifs with h <;> simp only [g2FundPeel, g2Sparse_apply]

private lemma g2FundRev_eq (a : Fin 7) :
    g2FundRev a = match a.1 with
      | 0 => 6 | 1 => 5 | 2 => 4 | 3 => 3 | 4 => 2 | 5 => 1 | _ => 0 := by
  fin_cases a <;> decide

private lemma g2FundChainSlice_eq (b' b : Fin 7) :
    g2FundChainSlice b' b = match b'.1, b.1 with
      | 0, 1 => [0] | 0, 2 => [0, 1] | 0, 3 => [0, 1, 0] | 0, 4 => [0, 1, 0, 0]
      | 0, 5 => [0, 1, 0, 0, 1] | 0, 6 => [0, 1, 0, 0, 1, 0]
      | 1, 2 => [1] | 1, 3 => [1, 0] | 1, 4 => [1, 0, 0] | 1, 5 => [1, 0, 0, 1]
      | 1, 6 => [1, 0, 0, 1, 0] | 2, 3 => [0] | 2, 4 => [0, 0] | 2, 5 => [0, 0, 1]
      | 2, 6 => [0, 0, 1, 0] | 3, 4 => [0] | 3, 5 => [0, 1] | 3, 6 => [0, 1, 0]
      | 4, 5 => [1] | 4, 6 => [1, 0] | 5, 6 => [0] | _, _ => [] := by
  fin_cases b' <;> fin_cases b <;> decide

/-- Exact evaluation of `g2Braiding V V` on the 6 one-dimensional blocks. -/
theorem g2Braiding_fund_block1 {v : Fˣ} (hv : ValidParam v) (hv2 : (v : F) ^ 2 + 1 ≠ 0)
    (k : Fin 6) :
    g2Braiding (g2FundMod v hv hv2) (g2FundMod v hv hv2)
        (Pi.single (g2B1Idx k) (1 : F)) (g2B1Idx k) = (v : F) ^ 2 := by
  have hv0 : (v : F) ≠ 0 := v.ne_zero; rw [g2Braiding_g2FundMod_pair]; fin_cases k
  all_goals
    simp only [g2WeightForm3_eq, g2FundWt, g2FundRev_eq, g2FundChainSlice_eq, g2FundCoeffE,
      g2FundCoeffF, wordDeg_nil, Fin.isValue, Fin.coe_ofNat_eq_mod, Fin.le_iff_val_le_val, g2B1Idx]
    norm_num
    simp only [g2FundPeelList, List.foldr_cons, List.foldr_nil, ↓reduceIte]
    field_simp; ring

/-- Exact evaluation of `g2Braiding V V` on the 6 two-dimensional blocks. -/
theorem g2Braiding_fund_block2 {v : Fˣ} (hv : ValidParam v) (hv2 : (v : F) ^ 2 + 1 ≠ 0)
    (k : Fin 6) (r c : Fin 2) :
    g2Braiding (g2FundMod v hv hv2) (g2FundMod v hv hv2)
        (Pi.single (g2B2Idx k c) (1 : F)) (g2B2Idx k r) =
      match r.1, c.1 with
      | 0, 0 => (v : F) ^ 2 - 1 | 0, 1 => (v : F) | 1, 0 => (v : F) | _, _ => 0 := by
  have hv0 : (v : F) ≠ 0 := v.ne_zero; rw [g2Braiding_g2FundMod_pair]
  fin_cases k <;> fin_cases r <;> fin_cases c
  all_goals
    simp only [g2WeightForm3_eq, g2FundWt, g2FundRev_eq, g2FundChainSlice_eq, g2FundCoeffE,
      g2FundCoeffF, wordDeg_cons, wordDeg_nil, g2UnitDeg_zero, g2UnitDeg_one, Prod.mk_add_mk,
      Fin.isValue, Fin.coe_ofNat_eq_mod, Fin.le_iff_val_le_val, g2B2Idx]
  all_goals norm_num
  all_goals
    simp only [g2FundPeelList, List.foldr_cons, List.foldr_nil, List.cons.injEq, reduceCtorEq,
      Fin.isValue, Fin.reduceEq, and_false, and_true, ↓reduceIte, g2Q2_def, g2PeelList0,
      g2PeelList01, g2PeelList10, g2PeelList001, g2PeelList100]
  all_goals (field_simp; ring)

private theorem g2Braiding_fund_block4A_01 {v : Fˣ} (hv : ValidParam v)
    (hv2 : (v : F) ^ 2 + 1 ≠ 0) (k : Fin 2) (r c : Fin 4) :
    g2Braiding (g2FundMod v hv hv2) (g2FundMod v hv hv2)
        (Pi.single (g2B4AIdx ⟨k.1, by omega⟩ c) (1 : F)) (g2B4AIdx ⟨k.1, by omega⟩ r) =
      g2Mat4AEntry (v : F) r c := by
  have hv0 : (v : F) ≠ 0 := v.ne_zero; rw [g2Braiding_g2FundMod_pair, g2Mat4AEntry]
  fin_cases k <;> fin_cases r <;> fin_cases c
  all_goals
    simp only [g2WeightForm3_eq, g2FundWt, g2FundRev_eq, g2FundChainSlice_eq, g2FundCoeffE,
      g2FundCoeffF, wordDeg_cons, wordDeg_nil, g2UnitDeg_zero, g2UnitDeg_one, Prod.mk_add_mk,
      Fin.isValue, Fin.coe_ofNat_eq_mod, Fin.le_iff_val_le_val, g2B4AIdx]
  all_goals norm_num
  all_goals
    simp only [g2FundPeelList, List.foldr_cons, List.foldr_nil, List.cons.injEq, reduceCtorEq,
      Fin.isValue, Fin.reduceEq, and_false, and_true, ↓reduceIte, g2Q2_def, g2PeelList0,
      g2PeelList10, g2PeelList010, g2PeelList100, g2PeelList0100, g2PeelList10010]
  all_goals (field_simp; ring)

private theorem g2Braiding_fund_block4A_23 {v : Fˣ} (hv : ValidParam v)
    (hv2 : (v : F) ^ 2 + 1 ≠ 0) (k : Fin 2) (r c : Fin 4) :
    g2Braiding (g2FundMod v hv hv2) (g2FundMod v hv hv2)
        (Pi.single (g2B4AIdx ⟨k.1 + 2, by omega⟩ c) (1 : F)) (g2B4AIdx ⟨k.1 + 2, by omega⟩ r) =
      g2Mat4AEntry (v : F) r c := by
  have hv0 : (v : F) ≠ 0 := v.ne_zero; rw [g2Braiding_g2FundMod_pair, g2Mat4AEntry]
  fin_cases k <;> fin_cases r <;> fin_cases c
  all_goals
    simp only [g2WeightForm3_eq, g2FundWt, g2FundRev_eq, g2FundChainSlice_eq, g2FundCoeffE,
      g2FundCoeffF, wordDeg_cons, wordDeg_nil, g2UnitDeg_zero, g2UnitDeg_one, Prod.mk_add_mk,
      Fin.isValue, Fin.coe_ofNat_eq_mod, Fin.le_iff_val_le_val, g2B4AIdx]
  all_goals norm_num
  all_goals
    simp only [g2FundPeelList, List.foldr_cons, List.foldr_nil, List.cons.injEq, reduceCtorEq,
      Fin.isValue, Fin.reduceEq, and_false, and_true, ↓reduceIte, g2Q2_def, g2PeelList0,
      g2PeelList01, g2PeelList001, g2PeelList010, g2PeelList0010, g2PeelList01001]
  all_goals (field_simp; ring)

/-- Exact evaluation of `g2Braiding V V` on the 4 type-A four-dimensional blocks. -/
theorem g2Braiding_fund_block4A {v : Fˣ} (hv : ValidParam v) (hv2 : (v : F) ^ 2 + 1 ≠ 0)
    (k : Fin 4) (r c : Fin 4) :
    g2Braiding (g2FundMod v hv hv2) (g2FundMod v hv hv2)
        (Pi.single (g2B4AIdx k c) (1 : F)) (g2B4AIdx k r) = g2Mat4AEntry (v : F) r c := by
  fin_cases k; exacts [g2Braiding_fund_block4A_01 hv hv2 0 r c,
    g2Braiding_fund_block4A_01 hv hv2 1 r c, g2Braiding_fund_block4A_23 hv hv2 0 r c,
    g2Braiding_fund_block4A_23 hv hv2 1 r c]

/-- Exact evaluation of `g2Braiding V V` on the 2 type-B four-dimensional blocks. -/
theorem g2Braiding_fund_block4B {v : Fˣ} (hv : ValidParam v) (hv2 : (v : F) ^ 2 + 1 ≠ 0)
    (k : Fin 2) (r c : Fin 4) :
    g2Braiding (g2FundMod v hv hv2) (g2FundMod v hv hv2)
        (Pi.single (g2B4BIdx k c) (1 : F)) (g2B4BIdx k r) =
      let t : F := (v : F)
      t ^ (-6 : ℤ) * match r.1, c.1 with
        | 0, 0 => -1 + t ^ 2 - t ^ 6 + t ^ 8 | 0, 1 => t ^ 2 - t ^ 4
        | 0, 2 => -t ^ 5 + t ^ 7 | 0, 3 => t ^ 6
        | 1, 0 => 1 - t ^ 4 | 1, 1 => -t ^ 2 + t ^ 8 | 1, 2 => t ^ 5
        | 2, 0 => -t ^ 3 + t ^ 7 | 2, 1 => t ^ 5 | 3, 0 => t ^ 6 | _, _ => 0 := by
  have hv0 : (v : F) ≠ 0 := v.ne_zero; rw [g2Braiding_g2FundMod_pair]
  fin_cases k <;> fin_cases r <;> fin_cases c
  all_goals
    simp only [g2WeightForm3_eq, g2FundWt, g2FundRev_eq, g2FundChainSlice_eq, g2FundCoeffE,
      g2FundCoeffF, wordDeg_cons, wordDeg_nil, g2UnitDeg_zero, g2UnitDeg_one, Prod.mk_add_mk,
      Fin.isValue, Fin.coe_ofNat_eq_mod, Fin.le_iff_val_le_val, g2B4BIdx]
  all_goals norm_num
  all_goals
    simp only [g2FundPeelList, List.foldr_cons, List.foldr_nil, List.cons.injEq, reduceCtorEq,
      Fin.isValue, Fin.reduceEq, and_false, and_true, ↓reduceIte, g2Q2_def, g2PeelList0,
      g2PeelList1, g2PeelList01, g2PeelList10, g2PeelList010]
  all_goals (field_simp; ring)

private theorem g2Braiding_fund_block7_r01 {v : Fˣ} (hv : ValidParam v)
    (hv2 : (v : F) ^ 2 + 1 ≠ 0) (r : Fin 2) (c : Fin 7) :
    g2Braiding (g2FundMod v hv hv2) (g2FundMod v hv hv2)
        (Pi.single (g2B7Idx c) (1 : F)) (g2B7Idx ⟨r.1, by omega⟩) =
      g2Mat7Entry (v : F) ⟨r.1, by omega⟩ c := by
  have hv0 : (v : F) ≠ 0 := v.ne_zero; rw [g2Braiding_g2FundMod_pair, g2Mat7Entry]
  fin_cases r <;> fin_cases c
  all_goals
    simp only [g2WeightForm3_eq, g2FundWt, g2FundRev_eq, g2FundChainSlice_eq, g2FundCoeffE,
      g2FundCoeffF, wordDeg_cons, wordDeg_nil, g2UnitDeg_zero, g2UnitDeg_one, Prod.mk_add_mk,
      Fin.isValue, Fin.coe_ofNat_eq_mod, Fin.le_iff_val_le_val, g2B7Idx]
  all_goals norm_num
  all_goals
    simp only [g2FundPeelList, List.foldr_cons, List.foldr_nil, List.cons.injEq, reduceCtorEq,
      Fin.isValue, Fin.reduceEq, and_false, and_true, ↓reduceIte, g2Q2_def, g2PeelList0,
      g2PeelList1, g2PeelList01, g2PeelList10, g2PeelList010, g2PeelList100, g2PeelList0100,
      g2PeelList1001, g2PeelList01001, g2PeelList10010, g2PeelList010010]
  all_goals (field_simp; ring)

private theorem g2Braiding_fund_block7_r26 {v : Fˣ} (hv : ValidParam v)
    (hv2 : (v : F) ^ 2 + 1 ≠ 0) (r : Fin 5) (c : Fin 7) :
    g2Braiding (g2FundMod v hv hv2) (g2FundMod v hv hv2)
        (Pi.single (g2B7Idx c) (1 : F)) (g2B7Idx ⟨r.1 + 2, by omega⟩) =
      g2Mat7Entry (v : F) ⟨r.1 + 2, by omega⟩ c := by
  have hv0 : (v : F) ≠ 0 := v.ne_zero; rw [g2Braiding_g2FundMod_pair, g2Mat7Entry]
  fin_cases r <;> fin_cases c
  all_goals
    simp only [g2WeightForm3_eq, g2FundWt, g2FundRev_eq, g2FundChainSlice_eq, g2FundCoeffE,
      g2FundCoeffF, wordDeg_cons, wordDeg_nil, g2UnitDeg_zero, g2UnitDeg_one, Prod.mk_add_mk,
      Fin.isValue, Fin.coe_ofNat_eq_mod, Fin.le_iff_val_le_val, g2B7Idx]
  all_goals norm_num
  all_goals
    simp only [g2FundPeelList, List.foldr_cons, List.foldr_nil, List.cons.injEq, reduceCtorEq,
      Fin.isValue, Fin.reduceEq, and_false, and_true, ↓reduceIte, g2Q2_def, g2PeelList0,
      g2PeelList1, g2PeelList00, g2PeelList01, g2PeelList10, g2PeelList001, g2PeelList010,
      g2PeelList0010]
  all_goals (field_simp; ring)

/-- Exact evaluation of `g2Braiding V V` on the 7-dimensional weight-$0$ block. -/
theorem g2Braiding_fund_block7 {v : Fˣ} (hv : ValidParam v) (hv2 : (v : F) ^ 2 + 1 ≠ 0)
    (r c : Fin 7) :
    g2Braiding (g2FundMod v hv hv2) (g2FundMod v hv hv2)
        (Pi.single (g2B7Idx c) (1 : F)) (g2B7Idx r) = g2Mat7Entry (v : F) r c := by
  fin_cases r; exacts [g2Braiding_fund_block7_r01 hv hv2 0 c,
    g2Braiding_fund_block7_r01 hv hv2 1 c, g2Braiding_fund_block7_r26 hv hv2 0 c,
    g2Braiding_fund_block7_r26 hv hv2 1 c, g2Braiding_fund_block7_r26 hv hv2 2 c,
    g2Braiding_fund_block7_r26 hv hv2 3 c, g2Braiding_fund_block7_r26 hv hv2 4 c]

end FundamentalRep
end G2Quantum
end CategoryTheory
