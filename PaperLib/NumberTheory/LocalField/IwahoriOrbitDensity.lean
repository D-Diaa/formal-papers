module

public import PaperLib.NumberTheory.LocalField.IwahoriDensityInvariants
public import PaperLib.NumberTheory.LocalField.IwahoriBlockHensel

import Mathlib.Data.Finset.Sort
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Explicit Formula for Iwahori Local Stabilizer Densities on Symmetric Matrices

Over a non-dyadic nonarchimedean local field $F$ ($2 \in \mathcal{O}_F^\times$) with residue
cardinality $q = |\kappa_F|$, uniformizer $\varpi \in F^\times$, and non-square unit
$\delta \in \mathcal{O}_F^\times$, this module proves the closed-form formula of Hironaka and
Sato (Theorem 2.2) for the local stabilizer density $\alpha(\Gamma_0; S(\sigma, h, \varepsilon))$
of every canonical monomial representative $S(\sigma, h, \varepsilon)$:
\[
  \alpha(\Gamma_0; S(\sigma, h, \varepsilon))
  = 2^{c_1(\sigma)} (1 - q^{-1})^{c_2(\sigma)} q^{c(\sigma, h)}.
\]

The proof shifts $h \mapsto h - \min_i h_i$, selects the maximal zero-valuation index $p$ with
$h'_p = 0$, splits into the fixed-point case $\sigma(p) = p$ ($1 \times 1$ pivot block) and the
transposition case $\sigma(p) < p$ ($2 \times 2$ hyperbolic pivot block), and applies the block LDU
congruence factorization and Catalan nilpotent square-root lifting from
`IwahoriBlockHensel` together with the invariant recurrences from `IwahoriDensityInvariants`.

All results are proved under standard Lean axioms.
-/

public section

open Filter IsLocalRing MeasureTheory Measure Multiplicative Set Topology ValuativeRel
open scoped ENNReal Matrix NNRat NNReal Pointwise WithZero

namespace IsNonarchimedeanLocalField

section IntegralRepresentativesAndRows

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

private theorem perm_invol_apply {α : Type*} {σ : Equiv.Perm α} (hσ : σ * σ = 1) (i : α) :
    σ (σ i) = i := Equiv.Perm.ext_iff.mp hσ i

private noncomputable def repIntMat {n : ℕ} (ϖ₀ : 𝒪[F]) (σ : Equiv.Perm (Fin n)) (h : Fin n → ℤ)
    (ε : Fin n → 𝒪[F]ˣ) : Matrix (Fin n) (Fin n) 𝒪[F] :=
  fun i j ↦ if i = σ j then (ε i : 𝒪[F]) * ϖ₀ ^ (h i).toNat else 0

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem repIntMat_map_algebraMap {n : ℕ} {ϖ : Fˣ} {ϖ₀ : 𝒪[F]} (hϖ₀ : (ϖ₀ : F) = (ϖ : F))
    (σ : Equiv.Perm (Fin n)) {h : Fin n → ℤ} (hh : ∀ i, 0 ≤ h i) (ε : Fin n → 𝒪[F]ˣ) :
    (repIntMat ϖ₀ σ h ε).map (algebraMap 𝒪[F] F) = iwahoriRepMat ϖ σ h ε := by
  ext i j; simp only [Matrix.map_apply, repIntMat, iwahoriRepMat_apply]; split_ifs
  · simp only [map_mul, map_pow]
    change ((ε i : 𝒪[F]) : F) * (ϖ₀ : F) ^ (h i).toNat = ((ε i : 𝒪[F]) : F) * (ϖ : F) ^ (h i)
    rw [hϖ₀, ← zpow_natCast, Int.toNat_of_nonneg (hh i)]
  · simp

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem isSymm_repIntMat {n : ℕ} {δ : 𝒪[F]ˣ} {σ : Equiv.Perm (Fin n)} {h : Fin n → ℤ}
    {ε : Fin n → 𝒪[F]ˣ} (h_idx : IsIwahoriRepIndex δ σ h ε) (ϖ₀ : 𝒪[F]) :
    (repIntMat ϖ₀ σ h ε)ᵀ = repIntMat ϖ₀ σ h ε := by
  obtain ⟨hσ, hh, _, hε_one⟩ := isIwahoriRepIndex_iff.mp h_idx
  ext i j; simp only [Matrix.transpose_apply, repIntMat]
  have hiff : j = σ i ↔ i = σ j :=
    ⟨fun hji ↦ by rw [hji, perm_invol_apply hσ i], fun hij ↦ by rw [hij, perm_invol_apply hσ j]⟩
  by_cases hji : j = σ i
  · have hij : i = σ j := hiff.mp hji
    rw [ite_eq_left_iff.mpr fun h ↦ (h hji).elim, ite_eq_left_iff.mpr fun h ↦ (h hij).elim]
    have hε : ε j = ε i := by
      rw [hji]; by_cases hi : σ i = i
      · rw [hi]
      · have hσi : σ (σ i) ≠ σ i := fun heq ↦
          hi (by rw [perm_invol_apply hσ i] at heq; exact heq.symm)
        rw [hε_one (σ i) hσi, hε_one i hi]
    rw [hε, hji, hh i]
  · have hij : i ≠ σ j := fun h ↦ hji (hiff.mpr h)
    rw [ite_eq_right_iff.mpr fun h ↦ (hji h).elim, ite_eq_right_iff.mpr fun h ↦ (hij h).elim]

private theorem repIntMat_mem_maximalIdeal {n : ℕ} {ϖ₀ : 𝒪[F]} (hϖ₀ : ϖ₀ ∈ 𝓂[F])
    (σ : Equiv.Perm (Fin n)) {h : Fin n → ℤ} (ε : Fin n → 𝒪[F]ˣ) {i j : Fin n}
    (hi : 1 ≤ h i) : repIntMat ϖ₀ σ h ε i j ∈ 𝓂[F] := by
  simp only [repIntMat]; split_ifs
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, (h i).toNat = k + 1 := ⟨(h i).toNat - 1, by omega⟩
    rw [hk, pow_succ]; exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ hϖ₀)
  · exact Ideal.zero_mem _

private theorem exists_uniformizer_mem_maximalIdeal {ϖ : Fˣ}
    (hϖ : TauCeti.normalizedValuation F ϖ = .ofAdd 1) :
    ∃ ϖ₀ : 𝒪[F], ϖ₀ ∈ 𝓂[F] ∧ (ϖ₀ : F) = (ϖ : F) := by
  have hmem : (ϖ : F) ∈ ((↑) : 𝒪[F] → F) '' ↑(𝓂[F] ^ 1) := by
    rw [TauCeti.image_maximalIdeal_pow_eq_valuationBall 1, Nat.cast_one,
      TauCeti.valuationBall_eq_smul_integer hϖ 1, zpow_one]
    exact ⟨1, one_mem _, by dsimp only; rw [smul_eq_mul, mul_one]⟩
  obtain ⟨ϖ₀, hϖ₀_mem, hϖ₀_coe⟩ := hmem
  rw [pow_one] at hϖ₀_mem; exact ⟨ϖ₀, hϖ₀_mem, hϖ₀_coe⟩

private theorem iwahoriLocalDensity_eq_mod_of_nonneg [MeasurableSpace F] [BorelSpace F]
    (h2u : IsUnit (2 : 𝒪[F])) {n : ℕ} {δ : 𝒪[F]ˣ} {σ : Equiv.Perm (Fin n)} {h : Fin n → ℤ}
    {ε : Fin n → 𝒪[F]ˣ} (h_idx : IsIwahoriRepIndex δ σ h ε) (hh : ∀ i, 0 ≤ h i)
    {ϖ : Fˣ} {ϖ₀ : 𝒪[F]} (hϖ₀ : (ϖ₀ : F) = (ϖ : F)) :
    ∃ L : ℕ, 1 ≤ L ∧ ∀ l, L ≤ l →
      iwahoriLocalDensity F n (iwahoriRepSym ϖ h_idx) =
        (Nat.card 𝓀[F] : ℝ) ^ (-((l * (n * (n - 1) / 2) : ℕ) : ℤ)) *
          (Nat.card (iwahoriStabModSet F n l (repIntMat ϖ₀ σ h ε)) : ℝ) := by
  obtain ⟨m, hm⟩ := exists_iwahoriLocalDensity_stabilizes (F := F) h2u
    (iwahoriRepSym_mem_nondegSymSet ϖ h_idx)
  refine ⟨m + 1, by omega, fun l hl ↦ ?_⟩
  have hY : ∀ i j : Fin n, (iwahoriRepSym ϖ h_idx : Matrix (Fin n) (Fin n) F) i j ∈ 𝒪[F] := by
    rw [coe_iwahoriRepSym, ← repIntMat_map_algebraMap hϖ₀ σ hh ε]
    intro i j; exact (repIntMat ϖ₀ σ h ε i j).2
  have hmod := iwahoriLocalDensitySeq_eq_mod_count (F := F) (by omega : 1 ≤ l) hY
  have hY0 : (fun i j : Fin n ↦ ⟨(iwahoriRepSym ϖ h_idx : Matrix (Fin n) (Fin n) F) i j,
      hY i j⟩) = repIntMat ϖ₀ σ h ε := by
    ext i j; exact (congrFun (congrFun (coe_iwahoriRepSym ϖ h_idx) i) j).trans
      (congrFun (congrFun (repIntMat_map_algebraMap hϖ₀ σ hh ε).symm i) j)
  have hexp : -((l * (n * (n - 1) / 2) : ℕ) : ℤ) = -(l * (n * (n - 1) / 2) : ℤ) := by
    rw [Nat.cast_mul, Int.natCast_ediv, Nat.cast_mul, Nat.cast_ofNat]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [Nat.cast_sub hn, Nat.cast_one]
  dsimp only at hmod; rw [hY0] at hmod; rw [← hm l hl, hmod, hexp]

private theorem row_mem_modMaxIdeal_of_gt {n m l : ℕ} (hl : 1 ≤ l) (p : Fin n)
    {U : Finset (Fin n)} (eU : Fin m ≃o U) {gammaU SUbar : modMat F m m l}
    (hgammaU : gammaU ∈ iwahoriModSet F m l)
    (hSU : ∀ k : Fin m, p < (eU k).1 → ∀ x, SUbar k x ∈ modMaxIdeal F l)
    {i : Fin m} (hpi : p < (eU i).1) (x : Fin m) :
    (gammaU * SUbar) i x ∈ modMaxIdeal F l := by
  have hlow := ((mem_iwahoriModSet_iff_entries hl).mp hgammaU).1
  rw [Matrix.mul_apply]; refine Submodule.sum_mem _ fun k _ ↦ ?_
  rcases lt_or_ge k i with hki | hik
  · exact (modMaxIdeal F l).mul_mem_right _ (hlow i k hki)
  · exact (modMaxIdeal F l).mul_mem_left _ (hSU k (lt_of_lt_of_le hpi (eU.monotone hik)) x)

end IntegralRepresentativesAndRows

section BlockFibersAndConjugation

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

private theorem matrix_pow_mul_sym_eq {R : Type*} [CommRing R] {m : ℕ}
    (A S : Matrix (Fin m) (Fin m) R) (hAS : A * S = S * Aᵀ) (r : ℕ) :
    A ^ r * S = S * Aᵀ ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    calc A ^ (r + 1) * S = (A ^ r * A) * S := by rw [pow_succ]
      _ = A ^ r * (A * S) := by rw [Matrix.mul_assoc]
      _ = (A ^ r * S) * Aᵀ := by rw [hAS, ← Matrix.mul_assoc]
      _ = S * (Aᵀ ^ r * Aᵀ) := by rw [ih, Matrix.mul_assoc]
      _ = S * Aᵀ ^ (r + 1) := by rw [← pow_succ]

private theorem catalan_schur_card_eq {m k l : ℕ} (hl : 1 ≤ l) (h2u : IsUnit (2 : 𝒪[F]))
    {SUbar : modMat F m m l} {SPbar : modMat F k k l} {U₀ : modMat F k m l}
    (hSU_sym : SUbarᵀ = SUbar) (hSP_sym : SPbarᵀ = SPbar)
    (_hW_unit : IsUnit (SPbar + U₀ * SUbar * U₀ᵀ).det)
    (hA_tri : ∀ i r : Fin m, r ≤ i →
      (SUbar * U₀ᵀ * (SPbar + U₀ * SUbar * U₀ᵀ)⁻¹ * U₀) i r ∈ modMaxIdeal F l)
    {S_U_mat : Matrix (Fin m) (Fin m) 𝒪[F]}
    (hSU_eq : SUbar = S_U_mat.map (Ideal.Quotient.mk (𝓂[F] ^ l))) :
    Nat.card (iwahoriUUStabSet F SUbar SPbar U₀) = Nat.card (iwahoriStabModSet F m l S_U_mat) := by
  let modQ := Ideal.Quotient.mk (𝓂[F] ^ l)
  let W := (SPbar + U₀ * SUbar * U₀ᵀ)⁻¹
  let A : modMat F m m l := SUbar * U₀ᵀ * W * U₀
  have h2_unit : IsUnit (2 : modRing F l) := by
    simpa [map_ofNat] using h2u.map modQ
  let inv2 : modRing F l := (h2_unit.unit⁻¹ : (modRing F l)ˣ).val
  have h2 : (2 : modRing F l) * inv2 = 1 := h2_unit.unit.mul_inv
  have hWT : Wᵀ = W := by
    rw [Matrix.transpose_nonsing_inv, Matrix.transpose_add, hSP_sym, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose, hSU_sym, ← Matrix.mul_assoc]
  have hAS : A * SUbar = SUbar * Aᵀ := by
    have hAT : Aᵀ = U₀ᵀ * W * U₀ * SUbar := by
      simp only [A, Matrix.transpose_mul, Matrix.transpose_transpose, hWT, hSU_sym,
        Matrix.mul_assoc]
    rw [hAT]; simp only [A, Matrix.mul_assoc]
  let N := m * l + 1
  have hAN : A ^ N = 0 := upperTriMod_pow_add_one_eq_zero hA_tri
  obtain ⟨hRsq, h1R, hAS_comm⟩ := catalan_nilpotent_sqrt (R := modRing F l)
    (A := modMat F m m l) h2 (by omega : 1 ≤ N) hAN
  let S := catalanSum (inv2 ^ 2 • A) N
  let R := 1 - inv2 • (A * S)
  have hST_AT : Sᵀ * Aᵀ = Aᵀ * Sᵀ := by
    simpa [Matrix.transpose_mul] using congrArg Matrix.transpose hAS_comm
  have hRS_sym : R * SUbar = SUbar * Rᵀ := by
    have hS_sym : S * SUbar = SUbar * Sᵀ := by
      have hAS' : (inv2 ^ 2 • A) * SUbar = SUbar * (inv2 ^ 2 • A)ᵀ := by
        rw [Matrix.smul_mul, Matrix.transpose_smul, Matrix.mul_smul, hAS]
      dsimp only [S]; rw [catalanSum_def, Finset.sum_mul, Matrix.transpose_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Matrix.transpose_smul, Matrix.transpose_pow, Matrix.smul_mul, Matrix.mul_smul,
        matrix_pow_mul_sym_eq (inv2 ^ 2 • A) SUbar hAS' r]
    dsimp only [R]; rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul,
      Matrix.transpose_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, hS_sym, ← Matrix.mul_assoc, hAS,
      Matrix.mul_assoc, hST_AT]
  have hR_conj : R * SUbar * Rᵀ =
      SUbar - SUbar * U₀ᵀ * (SPbar + U₀ * SUbar * U₀ᵀ)⁻¹ * U₀ * SUbar := by
    calc R * SUbar * Rᵀ = R * (SUbar * Rᵀ) := by rw [Matrix.mul_assoc]
      _ = R * (R * SUbar) := by rw [hRS_sym]
      _ = R ^ 2 * SUbar := by rw [← Matrix.mul_assoc, ← sq]
      _ = (1 - A) * SUbar := by rw [hRsq]
      _ = SUbar - A * SUbar := by rw [Matrix.sub_mul, Matrix.one_mul]
      _ = SUbar - SUbar * U₀ᵀ * (SPbar + U₀ * SUbar * U₀ᵀ)⁻¹ * U₀ * SUbar := by
          simp only [A, W, Matrix.mul_assoc]
  have hAS_pow : ∀ k : ℕ, 1 ≤ k → ∀ i r : Fin m, r ≤ i →
      ((A * S) ^ k) i r ∈ modMaxIdeal F l := by
    intro k hk i r hri
    have hmem : ∀ a b : Fin m, b ≤ a → (A * S) a b ∈ modMaxIdeal F l := by
      intro a b hba; dsimp only [S]
      rw [catalanSum_def, Matrix.mul_sum, Matrix.sum_apply]
      refine Submodule.sum_mem _ fun d _ ↦ ?_
      rw [Matrix.mul_smul, Matrix.smul_apply, nsmul_eq_mul, smul_pow, Matrix.mul_smul,
        Matrix.smul_apply, smul_eq_mul, ← pow_succ']
      exact (modMaxIdeal F l).mul_mem_left _ ((modMaxIdeal F l).mul_mem_left _
        (upperTriMod_pow_mem_of_le (Nat.succ_pos d) hA_tri hba))
    exact upperTriMod_pow_mem_of_le hk hmem hri
  have hR_iwahori : R ∈ iwahoriModSet F m l :=
    (mem_iwahoriModSet_iff_entries hl).mpr ⟨fun i r hri ↦ by
      change (1 - inv2 • (A * S)) i r ∈ modMaxIdeal F l
      rw [Matrix.sub_apply, Matrix.one_apply_ne hri.ne', zero_sub, Matrix.smul_apply, smul_eq_mul]
      exact (modMaxIdeal F l).neg_mem
        ((modMaxIdeal F l).mul_mem_left _ (pow_one (A * S) ▸ hAS_pow 1 le_rfl i r hri.le)),
      fun i ↦ by
        change IsUnit ((1 - inv2 • (A * S)) i i)
        rw [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul]
        exact isUnit_sub_of_isUnit_of_mem_modMaxIdeal hl isUnit_one
          ((modMaxIdeal F l).mul_mem_left _ (pow_one (A * S) ▸ hAS_pow 1 le_rfl i i le_rfl))⟩
  have hcard := card_stab_congr_right hR_iwahori hR_conj
  have hset_eq : {M : modMat F m m l | M ∈ iwahoriModSet F m l ∧ M * SUbar * Mᵀ = SUbar} =
      iwahoriStabModSet F m l S_U_mat := by
    ext M; simp only [Set.mem_ofPred_eq, mem_iwahoriStabModSet_iff, hSU_eq]
  exact hcard.trans (congrArg (fun s : Set _ ↦ Nat.card s) hset_eq)

private theorem natCard_modRing_sq_eq_one {l : ℕ} (hl : 1 ≤ l) (h2u : IsUnit (2 : 𝒪[F])) :
    Nat.card {x : modRing F l // x ^ 2 = 1} = 2 := by
  classical
  let modQ := Ideal.Quotient.mk (𝓂[F] ^ l)
  have h2_unit : IsUnit (2 : modRing F l) := by simpa [map_ofNat] using h2u.map modQ
  have hnt : Nontrivial (modRing F l) := Ideal.Quotient.nontrivial_iff.mpr fun htop ↦ by
    have hle : 𝓂[F] ^ l ≤ 𝓂[F] := Ideal.pow_le_self (by omega)
    rw [htop] at hle
    exact (IsLocalRing.maximalIdeal.isMaximal 𝒪[F]).ne_top (top_unique hle)
  have e : {x : modRing F l // x ^ 2 = 1} ≃ Bool :=
    { toFun := fun x ↦ decide (x.1 - 1 ∈ modMaxIdeal F l)
      invFun := fun b ↦ if b then ⟨1, one_pow 2⟩ else ⟨-1, by norm_num⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        have hfac : (x - 1) * (x + 1) = 0 := by linear_combination hx
        by_cases hm : x - 1 ∈ modMaxIdeal F l
        · have hu : IsUnit (x + 1) := by
            rw [show x + 1 = 2 + (x - 1) by ring]
            exact isUnit_add_of_isUnit_of_mem_modMaxIdeal hl h2_unit hm
          have hx1 : x = 1 := sub_eq_zero.mp (hu.mul_left_eq_zero.mp hfac)
          apply Subtype.ext; dsimp only; simp only [decide_eq_true hm, ↓reduceIte]; exact hx1.symm
        · have hu : IsUnit (x - 1) := by rwa [mem_modMaxIdeal_iff_not_isUnit hl, not_not] at hm
          have hx1 : x = -1 := eq_neg_of_add_eq_zero_left (hu.mul_right_eq_zero.mp hfac)
          apply Subtype.ext; dsimp only
          simp only [decide_eq_false hm, Bool.false_eq_true, ↓reduceIte]; exact hx1.symm
      right_inv := fun b ↦ by
        cases b
        · have hm : ((-1 : modRing F l) - 1) ∉ modMaxIdeal F l := by
            rw [mem_modMaxIdeal_iff_not_isUnit hl, not_not,
              show (-1 : modRing F l) - 1 = -2 by ring]
            exact h2_unit.neg
          change decide ((-1 : modRing F l) - 1 ∈ modMaxIdeal F l) = false
          exact decide_eq_false hm
        · change decide ((1 : modRing F l) - 1 ∈ modMaxIdeal F l) = true
          exact decide_eq_true (by rw [sub_self]; exact (modMaxIdeal F l).zero_mem) }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]

private theorem ppStab_one_card_eq_two {m l : ℕ} (hl : 1 ≤ l) (h2u : IsUnit (2 : 𝒪[F]))
    {SUbar : modMat F m m l} {u₀ : modRing F l} (hu₀ : IsUnit u₀) {U₀ : modMat F 1 m l}
    (hZ : (U₀ * SUbar * U₀ᵀ) 0 0 ∈ modMaxIdeal F l) :
    Nat.card (iwahoriPPStabSet F SUbar !![u₀] U₀) = 2 := by
  let modQ := Ideal.Quotient.mk (𝓂[F] ^ l)
  have h2_unit : IsUnit (2 : modRing F l) := by simpa [map_ofNat] using h2u.map modQ
  let inv2 : modRing F l := (h2_unit.unit⁻¹ : (modRing F l)ˣ).val
  have h2 : (2 : modRing F l) * inv2 = 1 := h2_unit.unit.mul_inv
  let z := (U₀ * SUbar * U₀ᵀ) 0 0
  let u₀inv : modRing F l := (hu₀.unit⁻¹ : (modRing F l)ˣ).val
  have hu₀mul : u₀ * u₀inv = 1 := hu₀.unit.mul_inv
  let x := -(u₀inv * z)
  have hx_mem : x ∈ modMaxIdeal F l :=
    (modMaxIdeal F l).neg_mem ((modMaxIdeal F l).mul_mem_left u₀inv hZ)
  obtain ⟨hrsq, hr_mem, _⟩ := catalan_nilpotent_sqrt (R := modRing F l) (A := modRing F l)
    h2 hl (pow_eq_zero_of_mem_modMaxIdeal hx_mem)
  let S := catalanSum (inv2 ^ 2 • x) l
  let r := 1 - inv2 • (x * S)
  have hr_unit : IsUnit r := by
    change IsUnit (1 - inv2 • (x * S))
    rw [smul_eq_mul]
    exact isUnit_sub_of_isUnit_of_mem_modMaxIdeal hl isUnit_one
      ((modMaxIdeal F l).mul_mem_left inv2 ((modMaxIdeal F l).mul_mem_right S hx_mem))
  let Rbar : modMat F 1 1 l := !![r]
  have hR_iwahori : Rbar ∈ iwahoriModSet F 1 l :=
    (mem_iwahoriModSet_iff_entries hl).mpr ⟨fun i j hij ↦ by fin_cases i; fin_cases j; simp at hij,
      fun i ↦ by fin_cases i; exact hr_unit⟩
  have hR_conj : Rbar * !![u₀] * Rbarᵀ = !![u₀] + U₀ * SUbar * U₀ᵀ := by
    ext i j; fin_cases i; fin_cases j
    simp only [Rbar, Matrix.mul_apply, Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_fin_one, Matrix.transpose_apply, Matrix.add_apply]
    change r * u₀ * r = u₀ + z
    calc r * u₀ * r = r ^ 2 * u₀ := by ring
      _ = (1 - x) * u₀ := by rw [hrsq]
      _ = u₀ + (u₀ * u₀inv) * z := by dsimp only [x]; ring
      _ = u₀ + z := by rw [hu₀mul, one_mul]
  have hcard := card_stab_congr_right hR_iwahori hR_conj
  have e : {M : modMat F 1 1 l // M ∈ iwahoriModSet F 1 l ∧ M * !![u₀] * Mᵀ = !![u₀]} ≃
      {a : modRing F l // a ^ 2 = 1} :=
    { toFun := fun M ↦ ⟨M.1 0 0, by
        have h00 := congrFun (congrFun M.2.2 0) 0
        simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_fin_one, Matrix.transpose_apply] at h00
        have hfac : u₀ * (M.1 0 0) ^ 2 = u₀ * 1 := by linear_combination h00
        exact hu₀.mul_left_cancel hfac⟩
      invFun := fun a ↦ ⟨!![a.1],
        (mem_iwahoriModSet_iff_entries hl).mpr
          ⟨fun i j hij ↦ by fin_cases i; fin_cases j; simp at hij,
           fun i ↦ by fin_cases i; exact isUnit_iff_exists_inv.mpr ⟨a.1, by simp [← sq, a.2]⟩⟩,
        by ext i j; fin_cases i; fin_cases j
           simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val',
             Matrix.cons_val_fin_one, Matrix.transpose_apply]
           calc a.1 * u₀ * a.1 = a.1 ^ 2 * u₀ := by ring
             _ = u₀ := by rw [a.2, one_mul]⟩
      left_inv := fun M ↦ by apply Subtype.ext; ext i j; fin_cases i; fin_cases j; rfl
      right_inv := fun a ↦ by apply Subtype.ext; rfl }
  exact hcard.trans ((Nat.card_congr e).trans (natCard_modRing_sq_eq_one hl h2u))

private theorem fin_two_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  rcases i with ⟨_ | _ | _, h⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  · omega

private theorem inv_fin2_unit_entry00 {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R)
    (hdet : IsUnit M.det) : M⁻¹ 0 0 = (hdet.unit⁻¹ : Rˣ).val * M 1 1 := by
  let dinv : R := (hdet.unit⁻¹ : Rˣ).val
  let W : Matrix (Fin 2) (Fin 2) R := dinv • !![M 1 1, -M 0 1; -M 1 0, M 0 0]
  have hd_spec : M.det * dinv = 1 := hdet.unit.mul_inv
  have hMW : M * W = 1 := by
    ext i j
    rcases fin_two_cases i with rfl | rfl <;> rcases fin_two_cases j with rfl | rfl <;>
      simp only [W, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply, ite_true]
    · calc M 0 0 * (dinv * M 1 1) + M 0 1 * (dinv * -M 1 0)
          = (M 0 0 * M 1 1 - M 0 1 * M 1 0) * dinv := by ring
        _ = M.det * dinv := by rw [Matrix.det_fin_two]
        _ = 1 := hd_spec
    · rw [ite_eq_right_iff.mpr (by intro h; simp at h)]; ring
    · rw [ite_eq_right_iff.mpr (by intro h; simp at h)]; ring
    · calc M 1 0 * (dinv * -M 0 1) + M 1 1 * (dinv * M 0 0)
          = (M 0 0 * M 1 1 - M 0 1 * M 1 0) * dinv := by ring
        _ = M.det * dinv := by rw [Matrix.det_fin_two]
        _ = 1 := hd_spec
  rw [Matrix.inv_eq_right_inv hMW]; simp [W, dinv]

private theorem ppStab_hypTwo_card {m l : ℕ} (hl : 1 ≤ l) (h2u : IsUnit (2 : 𝒪[F]))
    {SUbar : modMat F m m l} (hSU_sym : SUbarᵀ = SUbar) {U₀ : modMat F 2 m l}
    (hZ01 : (U₀ * SUbar * U₀ᵀ) 0 1 ∈ modMaxIdeal F l)
    (hZ11 : (U₀ * SUbar * U₀ᵀ) 1 1 ∈ modMaxIdeal F l) :
    let J₂_O : Matrix (Fin 2) (Fin 2) 𝒪[F] := !![0, 1; 1, 0]
    let J₂ : modMat F 2 2 l := !![0, 1; 1, 0]
    IsUnit (J₂ + U₀ * SUbar * U₀ᵀ).det ∧
      Nat.card (iwahoriPPStabSet F SUbar J₂ U₀) = Nat.card (iwahoriStabModSet F 2 l J₂_O) := by
  intro J₂_O J₂
  let modQ := Ideal.Quotient.mk (𝓂[F] ^ l)
  let Z := U₀ * SUbar * U₀ᵀ
  have hZ_sym : Zᵀ = Z := by
    simp only [Z, Matrix.transpose_mul, Matrix.transpose_transpose, hSU_sym, Matrix.mul_assoc]
  have hZ10 : Z 1 0 = Z 0 1 := congrFun (congrFun hZ_sym 0) 1
  have hu : IsUnit (1 + Z 0 1) := isUnit_one_add_of_mem_modMaxIdeal hl hZ01
  have hdet : IsUnit (J₂ + Z).det := by
    have hdet_eq : (J₂ + Z).det = -((1 + Z 0 1) ^ 2) + Z 0 0 * Z 1 1 := by
      rw [Matrix.det_fin_two]; simp only [J₂, Matrix.add_apply, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hZ10]; ring
    rw [hdet_eq]
    exact isUnit_add_of_isUnit_of_mem_modMaxIdeal hl (hu.pow 2).neg
      ((modMaxIdeal F l).mul_mem_left _ hZ11)
  refine ⟨hdet, ?_⟩
  have h2_unit : IsUnit (2 : modRing F l) := by simpa [map_ofNat] using h2u.map modQ
  let inv2 : modRing F l := (h2_unit.unit⁻¹ : (modRing F l)ˣ).val
  have h2 : (2 : modRing F l) * inv2 = 1 := h2_unit.unit.mul_inv
  let c := inv2 * Z 0 0
  let u := 1 + Z 0 1
  let u_inv : modRing F l := (hu.unit⁻¹ : (modRing F l)ˣ).val
  have hu_mul : u * u_inv = 1 := hu.unit.mul_inv
  let b := inv2 * Z 1 1
  have hb_mem : b ∈ modMaxIdeal F l := (modMaxIdeal F l).mul_mem_left inv2 hZ11
  let t := c * u_inv ^ 2 * b
  have ht_mem : t ∈ modMaxIdeal F l := (modMaxIdeal F l).mul_mem_left _ hb_mem
  let S := catalanSum t l
  have hcat : 1 + t * S ^ 2 = S :=
    mul_catalanSum_sq_add_one hl (pow_eq_zero_of_mem_modMaxIdeal ht_mem)
  let x := u_inv * b * S
  have hx_mem : x ∈ modMaxIdeal F l :=
    (modMaxIdeal F l).mul_mem_right S ((modMaxIdeal F l).mul_mem_left u_inv hb_mem)
  have hux : u * x - c * x ^ 2 = b := by
    calc u * x - c * x ^ 2 = b * ((u * u_inv) * S - t * S ^ 2) := by dsimp only [x, t]; ring
      _ = b * (S - t * S ^ 2) := by rw [hu_mul, one_mul]
      _ = b := by nth_rw 1 [← hcat]; rw [add_sub_cancel_right, mul_one]
  have hdiag1 : IsUnit (u - c * x) :=
    isUnit_sub_of_isUnit_of_mem_modMaxIdeal hl hu ((modMaxIdeal F l).mul_mem_left c hx_mem)
  let Rbar : modMat F 2 2 l := !![1, c; x, u - c * x]
  have hR_iwahori : Rbar ∈ iwahoriModSet F 2 l := (mem_iwahoriModSet_iff_entries hl).mpr
    ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij; exact hx_mem,
     fun i ↦ by fin_cases i <;> [exact isUnit_one; exact hdiag1]⟩
  have hR_conj : Rbar * J₂ * Rbarᵀ = J₂ + Z := by
    ext i j
    rcases fin_two_cases i with rfl | rfl <;> rcases fin_two_cases j with rfl | rfl <;>
      simp only [Rbar, J₂, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.transpose_apply, Matrix.add_apply]
    · calc (1 * 0 + c * 1) * 1 + (1 * 1 + c * 0) * c = 2 * inv2 * Z 0 0 := by
            dsimp only [c]; ring
        _ = 0 + Z 0 0 := by rw [h2, one_mul, zero_add]
    · dsimp only [u]; ring
    · rw [hZ10]; dsimp only [u]; ring
    · calc (x * 0 + (u - c * x) * 1) * x + (x * 1 + (u - c * x) * 0) * (u - c * x)
          = 2 * (u * x - c * x ^ 2) := by ring
        _ = 2 * inv2 * Z 1 1 := by rw [hux]; dsimp only [b]; ring
        _ = 0 + Z 1 1 := by rw [h2, one_mul, zero_add]
  have hcard := card_stab_congr_right hR_iwahori hR_conj
  have hJ₂_map : J₂_O.map (Ideal.Quotient.mk (𝓂[F] ^ l)) = J₂ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [J₂_O, J₂]
  have hset_eq : {M : modMat F 2 2 l | M ∈ iwahoriModSet F 2 l ∧ M * J₂ * Mᵀ = J₂} =
      iwahoriStabModSet F 2 l J₂_O := by
    ext M; simp only [Set.mem_ofPred_eq, mem_iwahoriStabModSet_iff, hJ₂_map]
  exact hcard.trans (congrArg (fun s : Set _ ↦ Nat.card s) hset_eq)

end BlockFibersAndConjugation

section MainDensityFormula

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

private theorem density_step_fixed_case [MeasurableSpace F] [BorelSpace F]
    (h2u : IsUnit (2 : 𝒪[F])) {δ : 𝒪[F]ˣ} {ϖ : Fˣ}
    {ϖ₀ : 𝒪[F]} (hϖ₀_mem : ϖ₀ ∈ 𝓂[F])
    (hϖ₀_coe : (ϖ₀ : F) = (ϖ : F)) {n : ℕ} (hn : 1 ≤ n)
    {σ : Equiv.Perm (Fin n)} {h : Fin n → ℤ} {ε : Fin n → 𝒪[F]ˣ}
    (h_idx : IsIwahoriRepIndex δ σ h ε) (hh : ∀ i, 0 ≤ h i)
    {p : Fin n} (hp0 : h p = 0) (hp_max : ∀ i, h i = 0 → i ≤ p) (hσp : σ p = p)
    (ih : ∀ {σ' : Equiv.Perm (Fin (n - 1))} {h' : Fin (n - 1) → ℤ} {ε' : Fin (n - 1) → 𝒪[F]ˣ}
      (h_idx' : IsIwahoriRepIndex δ σ' h' ε'),
      iwahoriLocalDensity F (n - 1) (iwahoriRepSym ϖ h_idx') =
        (2 : ℝ) ^ iwahoriFixedCount σ' * (1 - (Nat.card 𝓀[F] : ℝ)⁻¹) ^ iwahoriPairCount σ' *
          (Nat.card 𝓀[F] : ℝ) ^ iwahoriDensityExponent σ' h') :
    iwahoriLocalDensity F n (iwahoriRepSym ϖ h_idx) =
      (2 : ℝ) ^ iwahoriFixedCount σ * (1 - (Nat.card 𝓀[F] : ℝ)⁻¹) ^ iwahoriPairCount σ *
        (Nat.card 𝓀[F] : ℝ) ^ iwahoriDensityExponent σ h := by
  have hσ := (isIwahoriRepIndex_iff.mp h_idx).1
  let U : Finset (Fin n) := Finset.univ.erase p
  let P : Finset (Fin n) := {p}
  have hdisj : Disjoint U P := Finset.disjoint_singleton_right.mpr (Finset.notMem_erase p _)
  have hcov : U ∪ P = Finset.univ := by ext x; by_cases hx : x = p <;> simp [U, P, hx]
  have hUcard : U.card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_fin]
  let eU : Fin (n - 1) ≃o U := U.orderIsoOfFin hUcard
  let eP : Fin 1 ≃o P := P.orderIsoOfFin (Finset.card_singleton p)
  have heP0 : (eP 0).1 = p := Finset.mem_singleton.mp (eP 0).2
  have hU_stab : ∀ x ∈ U, σ x ∈ U := fun x hx ↦ Finset.mem_erase.mpr
    ⟨fun heq ↦ (Finset.mem_erase.mp hx).1 (σ.injective (heq.trans hσp.symm)), Finset.mem_univ _⟩
  let σU := restrictPerm eU σ hσ hU_stab
  let hU : Fin (n - 1) → ℤ := fun i ↦ h (eU i).1
  let εU : Fin (n - 1) → 𝒪[F]ˣ := fun i ↦ ε (eU i).1
  have h_idxU := isIwahoriRepIndex_restrict eU h_idx hU_stab
  have hhU : ∀ i, 0 ≤ hU i := fun i ↦ hh _
  let S_mat := repIntMat ϖ₀ σ h ε
  let S_U_mat := repIntMat ϖ₀ σU hU εU
  let S_P_mat : Matrix (Fin 1) (Fin 1) 𝒪[F] := !![(ε p : 𝒪[F])]
  have hS_U_sym : S_U_matᵀ = S_U_mat := isSymm_repIntMat h_idxU ϖ₀
  have hS_P_sym : S_P_matᵀ = S_P_mat := by ext i j; fin_cases i; fin_cases j; rfl
  have hSU_max : ∀ k : Fin (n - 1), p < (eU k).1 → ∀ x, S_U_mat k x ∈ 𝓂[F] := fun k hk x ↦
    repIntMat_mem_maximalIdeal hϖ₀_mem σU εU (by
      have hne0 : hU k ≠ 0 := fun h0 ↦ not_le_of_gt hk (hp_max _ h0)
      have := hhU k; omega)
  have hS_blk_int : S_mat.submatrix (blockPartitionEquiv hdisj hcov eU eP)
      (blockPartitionEquiv hdisj hcov eU eP) = Matrix.fromBlocks S_U_mat 0 0 S_P_mat := by
    apply Matrix.ext; intro a b; rcases a with i | a <;> rcases b with j | b
    · simp only [Matrix.submatrix_apply, blockPartitionEquiv_inl, Matrix.fromBlocks_apply₁₁,
        S_mat, S_U_mat, repIntMat, hU, εU]
      have hiff : (eU i).1 = σ (eU j).1 ↔ i = σU j := by
        rw [← restrictPerm_coe eU σ hσ hU_stab j]
        exact ⟨fun heq ↦ eU.injective (Subtype.ext heq), fun heq ↦ congrArg (fun k ↦ (eU k).1) heq⟩
      by_cases hij : (eU i).1 = σ (eU j).1
      · rw [ite_eq_left hij, ite_eq_left (hiff.mp hij)]
      · rw [ite_eq_right hij, ite_eq_right (fun h ↦ hij (hiff.mpr h))]
    · obtain rfl : b = 0 := Subsingleton.elim _ _
      simp only [Matrix.submatrix_apply, blockPartitionEquiv_inl, blockPartitionEquiv_inr,
        Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, S_mat, repIntMat]
      rw [heP0, hσp]
      exact ite_eq_right (Finset.mem_erase.mp (eU i).2).1
    · obtain rfl : a = 0 := Subsingleton.elim _ _
      simp only [Matrix.submatrix_apply, blockPartitionEquiv_inr, blockPartitionEquiv_inl,
        Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, S_mat, repIntMat]
      rw [heP0]
      exact ite_eq_right fun heq ↦ (Finset.mem_erase.mp (eU j).2).1
        (σ.injective (heq.symm.trans hσp.symm))
    · obtain rfl : a = 0 := Subsingleton.elim _ _
      obtain rfl : b = 0 := Subsingleton.elim _ _
      simp only [Matrix.submatrix_apply, blockPartitionEquiv_inr, Matrix.fromBlocks_apply₂₂,
        S_mat, S_P_mat, repIntMat, Matrix.of_apply, Matrix.cons_val_zero]
      rw [heP0, hσp, ite_eq_left rfl, hp0, Int.toNat_zero, pow_zero, mul_one]
  obtain ⟨L₁, hL₁, hdens₁⟩ := iwahoriLocalDensity_eq_mod_of_nonneg h2u h_idx hh hϖ₀_coe
  obtain ⟨L₂, hL₂, hdens₂⟩ := iwahoriLocalDensity_eq_mod_of_nonneg h2u h_idxU hhU hϖ₀_coe
  let l := max L₁ L₂
  have hl : 1 ≤ l := le_trans hL₁ (le_max_left _ _)
  let modQ := Ideal.Quotient.mk (𝓂[F] ^ l)
  have hS_blk : (S_mat.map modQ).submatrix (blockPartitionEquiv hdisj hcov eU eP)
      (blockPartitionEquiv hdisj hcov eU eP) =
      Matrix.fromBlocks (S_U_mat.map modQ) 0 0 (S_P_mat.map modQ) := by
    have hm := congrArg (Matrix.map · modQ) hS_blk_int
    rwa [← Matrix.submatrix_map, Matrix.fromBlocks_map, Matrix.map_zero modQ (map_zero modQ),
      Matrix.map_zero modQ (map_zero modQ)] at hm
  have hSP_eq : S_P_mat.map modQ = !![modQ (ε p : 𝒪[F])] := by
    ext i j; fin_cases i; fin_cases j; rfl
  have hSP_det : IsUnit (S_P_mat.map modQ).det := by
    rw [hSP_eq, Matrix.det_fin_one]; exact (ε p).isUnit.map modQ
  have hZ_mem : ∀ (U₀ : iwahoriU0Set F eU eP l),
      (U₀.1 * (S_U_mat.map modQ) * U₀.1ᵀ) 0 0 ∈ modMaxIdeal F l := fun U₀ ↦ by
    rw [Matrix.mul_apply]; refine Submodule.sum_mem _ fun y _ ↦ ?_
    rw [Matrix.mul_apply, Finset.sum_mul]; refine Submodule.sum_mem _ fun x _ ↦ ?_
    have hne : (eU x).1 ≠ p := (Finset.mem_erase.mp (eU x).2).1
    rcases lt_or_gt_of_ne hne with hxp | hpx
    · exact (modMaxIdeal F l).mul_mem_right _ ((modMaxIdeal F l).mul_mem_right _
        (U₀.2 0 x (heP0.symm ▸ hxp)))
    · exact (modMaxIdeal F l).mul_mem_right _ ((modMaxIdeal F l).mul_mem_left _
        (by rw [Matrix.map_apply, mem_modMaxIdeal_mk_iff hl]; exact hSU_max x hpx y))
  have hV_auto : ∀ (U₀ : iwahoriU0Set F eU eP l)
      (M_PP : iwahoriPPStabSet F (S_U_mat.map modQ) (S_P_mat.map modQ) U₀.1)
      (gammaU : iwahoriUUStabSet F (S_U_mat.map modQ) (S_P_mat.map modQ) U₀.1),
      ∀ i b, (eP b).1 < (eU i).1 →
        (-(gammaU.1 * (S_U_mat.map modQ) * U₀.1ᵀ * M_PP.1ᵀ * (S_P_mat.map modQ)⁻¹)) i b ∈
          modMaxIdeal F l := fun U₀ M_PP gammaU i b hbi ↦ by
    obtain rfl : b = 0 := Subsingleton.elim _ _; rw [heP0] at hbi
    have hrow : ∀ y, (gammaU.1 * (S_U_mat.map modQ)) i y ∈ modMaxIdeal F l :=
      row_mem_modMaxIdeal_of_gt hl p eU gammaU.2.1
        (fun k hk x ↦ by rw [Matrix.map_apply, mem_modMaxIdeal_mk_iff hl]; exact hSU_max k hk x) hbi
    rw [Matrix.neg_apply]; apply (modMaxIdeal F l).neg_mem
    rw [show gammaU.1 * (S_U_mat.map modQ) * U₀.1ᵀ * M_PP.1ᵀ * (S_P_mat.map modQ)⁻¹ =
        (gammaU.1 * (S_U_mat.map modQ)) * (U₀.1ᵀ * M_PP.1ᵀ * (S_P_mat.map modQ)⁻¹) by
      simp only [Matrix.mul_assoc]]
    rw [Matrix.mul_apply]
    refine Submodule.sum_mem _ fun y _ ↦ (modMaxIdeal F l).mul_mem_right _ (hrow y)
  have h_card_PP : ∀ U₀ : iwahoriU0Set F eU eP l,
      Nat.card (iwahoriPPStabSet F (S_U_mat.map modQ) (S_P_mat.map modQ) U₀.1) = 2 := fun U₀ ↦ by
    rw [hSP_eq]; exact ppStab_one_card_eq_two hl h2u ((ε p).isUnit.map modQ) (hZ_mem U₀)
  have h_card_UU : ∀ U₀ : iwahoriU0Set F eU eP l,
      Nat.card (iwahoriUUStabSet F (S_U_mat.map modQ) (S_P_mat.map modQ) U₀.1) =
        Nat.card (iwahoriStabModSet F (n - 1) l S_U_mat) := fun U₀ ↦ by
    have hSU_sym : (S_U_mat.map modQ)ᵀ = S_U_mat.map modQ := by
      rw [← Matrix.transpose_map, hS_U_sym]
    have hSP_sym' : (S_P_mat.map modQ)ᵀ = S_P_mat.map modQ := by
      rw [← Matrix.transpose_map, hS_P_sym]
    have hW_unit : IsUnit (S_P_mat.map modQ + U₀.1 * (S_U_mat.map modQ) * U₀.1ᵀ).det := by
      rw [hSP_eq]; simp only [Matrix.det_fin_one, Matrix.add_apply, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_fin_one]
      exact isUnit_add_of_isUnit_of_mem_modMaxIdeal hl ((ε p).isUnit.map modQ) (hZ_mem U₀)
    have hA_tri : ∀ i r : Fin (n - 1), r ≤ i →
        ((S_U_mat.map modQ) * U₀.1ᵀ * (S_P_mat.map modQ + U₀.1 * (S_U_mat.map modQ) * U₀.1ᵀ)⁻¹ *
          U₀.1) i r ∈ modMaxIdeal F l := fun i r _ ↦ by
      rw [Matrix.mul_apply]; refine Submodule.sum_mem _ fun b _ ↦ ?_
      rw [Matrix.mul_apply, Finset.sum_mul]; refine Submodule.sum_mem _ fun a _ ↦ ?_
      rw [Matrix.mul_apply, Finset.sum_mul, Finset.sum_mul]
      refine Submodule.sum_mem _ fun x _ ↦ ?_
      obtain rfl : a = 0 := Subsingleton.elim _ _
      obtain rfl : b = 0 := Subsingleton.elim _ _
      have hne : (eU x).1 ≠ p := (Finset.mem_erase.mp (eU x).2).1
      rcases lt_or_gt_of_ne hne with hxp | hpx
      · exact (modMaxIdeal F l).mul_mem_right _ ((modMaxIdeal F l).mul_mem_right _
          ((modMaxIdeal F l).mul_mem_left _ (U₀.2 0 x (heP0.symm ▸ hxp))))
      · exact (modMaxIdeal F l).mul_mem_right _ ((modMaxIdeal F l).mul_mem_right _
          ((modMaxIdeal F l).mul_mem_right _ (by
            have hsym := congrFun (congrFun hSU_sym i) x
            rw [Matrix.transpose_apply] at hsym; rw [← hsym, Matrix.map_apply,
              mem_modMaxIdeal_mk_iff hl]
            exact hSU_max x hpx i)))
    exact catalan_schur_card_eq hl h2u hSU_sym hSP_sym' hW_unit hA_tri rfl
  have hblock := card_iwahoriStabModSet_block hl hdisj hcov eU eP S_mat S_U_mat S_P_mat hS_blk
    hS_U_sym hS_P_sym hSP_det hV_auto h_card_PP h_card_UU
  have hU0_cnt : (Finset.univ.filter fun q : Fin 1 × Fin (n - 1) ↦ (eU q.2).1 < (eP q.1).1).card =
      p.val := by
    rw [← Fin.card_Iio p]
    refine Finset.card_bij (fun q _ ↦ (eU q.2).1)
      (fun q hq ↦ Finset.mem_Iio.mpr (by
        rw [← heP0, ← Subsingleton.elim q.1 0]; exact (Finset.mem_filter.mp hq).2))
      (fun a _ b _ hab ↦ Prod.ext (Fin.ext (by omega)) (eU.injective (Subtype.ext hab)))
      (fun x hx ↦ by
        have hxp : x < p := Finset.mem_Iio.mp hx
        refine ⟨(0, eU.symm ⟨x, Finset.mem_erase.mpr ⟨hxp.ne, Finset.mem_univ _⟩⟩),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [heP0] using hxp⟩, by simp⟩)
  have hU0 := natCard_iwahoriU0Set (F := F) hl eU eP; rw [hU0_cnt, one_mul] at hU0
  have hq0 : (Nat.card 𝓀[F] : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hblockR : (Nat.card (iwahoriStabModSet F n l S_mat) : ℝ) =
      (Nat.card 𝓀[F] : ℝ) ^ (l * (n - 1) - p.val) * 2 *
        (Nat.card (iwahoriStabModSet F (n - 1) l S_U_mat) : ℝ) := by
    rw [hblock, hU0]; push_cast; rfl
  rw [hdens₁ l (le_max_left _ _), hblockR]
  have hp_le : p.val ≤ l * (n - 1) := by
    have := p.isLt; exact le_trans (by omega) (Nat.le_mul_of_pos_left (n - 1) hl)
  have hpow : (Nat.card 𝓀[F] : ℝ) ^ (-((l * (n * (n - 1) / 2) : ℕ) : ℤ)) =
      (Nat.card 𝓀[F] : ℝ) ^ (-((l * (n - 1) : ℕ) : ℤ)) *
        (Nat.card 𝓀[F] : ℝ) ^ (-((l * ((n - 1) * (n - 1 - 1) / 2) : ℕ) : ℤ)) := by
    rw [← zpow_add₀ hq0]; congr 1; rw [tri_succ_one hn]; push_cast; ring
  have hq_step : (Nat.card 𝓀[F] : ℝ) ^ (-((l * (n - 1) : ℕ) : ℤ)) *
      ((Nat.card 𝓀[F] : ℝ) ^ (l * (n - 1) - p.val) : ℝ) = (Nat.card 𝓀[F] : ℝ) ^ (-(p.val : ℤ)) := by
    rw [← zpow_natCast, ← zpow_add₀ hq0]; congr 1; zify [hp_le]; ring
  calc (Nat.card 𝓀[F] : ℝ) ^ (-((l * (n * (n - 1) / 2) : ℕ) : ℤ)) *
        ((Nat.card 𝓀[F] : ℝ) ^ (l * (n - 1) - p.val) * 2 *
          (Nat.card (iwahoriStabModSet F (n - 1) l S_U_mat) : ℝ))
      = 2 * ((Nat.card 𝓀[F] : ℝ) ^ (-((l * (n - 1) : ℕ) : ℤ)) *
            (Nat.card 𝓀[F] : ℝ) ^ (l * (n - 1) - p.val)) *
          ((Nat.card 𝓀[F] : ℝ) ^ (-((l * ((n - 1) * (n - 1 - 1) / 2) : ℕ) : ℤ)) *
            (Nat.card (iwahoriStabModSet F (n - 1) l S_U_mat) : ℝ)) := by
          rw [hpow]; ring
    _ = 2 * (Nat.card 𝓀[F] : ℝ) ^ (-(p.val : ℤ)) * iwahoriLocalDensity F (n - 1)
          (iwahoriRepSym ϖ h_idxU) := by
          rw [hq_step, show (Nat.card 𝓀[F] : ℝ) ^ (-((l * ((n - 1) * (n - 1 - 1) / 2) : ℕ) : ℤ)) *
              (Nat.card (iwahoriStabModSet F (n - 1) l S_U_mat) : ℝ) =
            iwahoriLocalDensity F (n - 1) (iwahoriRepSym ϖ h_idxU) from
              (hdens₂ l (le_max_right _ _)).symm]
    _ = (2 : ℝ) ^ (iwahoriFixedCount σU + 1) *
          (1 - (Nat.card 𝓀[F] : ℝ)⁻¹) ^ iwahoriPairCount σU *
          (Nat.card 𝓀[F] : ℝ) ^ (iwahoriDensityExponent σU hU - (p.val : ℤ)) := by
          rw [ih h_idxU, pow_succ',
            show iwahoriDensityExponent σU hU - (p.val : ℤ) =
              iwahoriDensityExponent σU hU + -(p.val : ℤ) from sub_eq_add_neg _ _,
            zpow_add₀ hq0]; ring
    _ = _ := by
          rw [← iwahoriFixedCount_restrictPerm_fixed hn hσ hσp rfl eU hU_stab,
            ← iwahoriPairCount_restrictPerm_fixed hσ hσp rfl eU hU_stab,
            ← densityExponent_step_fixed hn hσ hh (isIwahoriRepIndex_iff.mp h_idx).2.1 hp0
              hp_max hσp rfl eU hU_stab]

private theorem density_step_swap_case [MeasurableSpace F] [BorelSpace F]
    (h2u : IsUnit (2 : 𝒪[F])) {δ : 𝒪[F]ˣ} {ϖ : Fˣ}
    {ϖ₀ : 𝒪[F]} (hϖ₀_mem : ϖ₀ ∈ 𝓂[F])
    (hϖ₀_coe : (ϖ₀ : F) = (ϖ : F)) {n : ℕ} (hn : 2 ≤ n)
    {σ : Equiv.Perm (Fin n)} {h : Fin n → ℤ} {ε : Fin n → 𝒪[F]ˣ}
    (h_idx : IsIwahoriRepIndex δ σ h ε) (hh : ∀ i, 0 ≤ h i)
    {p : Fin n} (hp0 : h p = 0) (hp_max : ∀ i, h i = 0 → i ≤ p) (hσp : σ p < p)
    (ih : ∀ {σ' : Equiv.Perm (Fin (n - 2))} {h' : Fin (n - 2) → ℤ} {ε' : Fin (n - 2) → 𝒪[F]ˣ}
      (h_idx' : IsIwahoriRepIndex δ σ' h' ε'),
      iwahoriLocalDensity F (n - 2) (iwahoriRepSym ϖ h_idx') =
        (2 : ℝ) ^ iwahoriFixedCount σ' * (1 - (Nat.card 𝓀[F] : ℝ)⁻¹) ^ iwahoriPairCount σ' *
          (Nat.card 𝓀[F] : ℝ) ^ iwahoriDensityExponent σ' h') :
    iwahoriLocalDensity F n (iwahoriRepSym ϖ h_idx) =
      (2 : ℝ) ^ iwahoriFixedCount σ * (1 - (Nat.card 𝓀[F] : ℝ)⁻¹) ^ iwahoriPairCount σ *
        (Nat.card 𝓀[F] : ℝ) ^ iwahoriDensityExponent σ h := by
  have hσ := (isIwahoriRepIndex_iff.mp h_idx).1
  let q₀ := σ p
  have hσq₀ : σ q₀ = p := perm_invol_apply hσ p
  have hq₀0 : h q₀ = 0 := ((isIwahoriRepIndex_iff.mp h_idx).2.1 p).trans hp0
  have hεp1 : ε p = 1 := (isIwahoriRepIndex_iff.mp h_idx).2.2.2 p hσp.ne
  have hεq1 : ε q₀ = 1 := (isIwahoriRepIndex_iff.mp h_idx).2.2.2 q₀ (by rw [hσq₀]; exact hσp.ne')
  let U : Finset (Fin n) := (Finset.univ.erase p).erase q₀
  let P : Finset (Fin n) := {q₀, p}
  have hq₀_in : q₀ ∈ Finset.univ.erase p := Finset.mem_erase.mpr ⟨hσp.ne, Finset.mem_univ _⟩
  have hdisj : Disjoint U P := Finset.disjoint_insert_right.mpr
    ⟨Finset.notMem_erase q₀ _, Finset.disjoint_singleton_right.mpr
      (Finset.erase_subset _ _ |> fun s ↦ fun hm ↦ Finset.notMem_erase p _ (s hm))⟩
  have hcov : U ∪ P = Finset.univ := by
    ext x; by_cases hx1 : x = q₀ <;> by_cases hx2 : x = p <;> simp [U, P, hx1, hx2]
  have hUcard : U.card = n - 2 := by
    rw [Finset.card_erase_of_mem hq₀_in, Finset.card_erase_of_mem (Finset.mem_univ p),
      Finset.card_fin]; omega
  let eU : Fin (n - 2) ≃o U := U.orderIsoOfFin hUcard
  let eP : Fin 2 ≃o P := P.orderIsoOfFin (Finset.card_pair hσp.ne)
  have heP_vals : (eP 0).1 = q₀ ∧ (eP 1).1 = p := by
    have hlt : (eP 0).1 < (eP 1).1 := eP.strictMono (by decide : (0 : Fin 2) < 1)
    have hmem0 : (eP 0).1 = q₀ ∨ (eP 0).1 = p :=
      Finset.mem_insert.mp (eP 0).2 |> Or.imp_right Finset.mem_singleton.mp
    have hmem1 : (eP 1).1 = q₀ ∨ (eP 1).1 = p :=
      Finset.mem_insert.mp (eP 1).2 |> Or.imp_right Finset.mem_singleton.mp
    rcases hmem0 with h0 | h0 <;> rcases hmem1 with h1 | h1
    · rw [h0, h1] at hlt; exact False.elim (lt_irrefl _ hlt)
    · exact ⟨h0, h1⟩
    · rw [h0, h1] at hlt; exact False.elim (lt_asymm hσp hlt)
    · rw [h0, h1] at hlt; exact False.elim (lt_irrefl _ hlt)
  have heP0 : (eP 0).1 = q₀ := heP_vals.1
  have heP1 : (eP 1).1 = p := heP_vals.2
  have hU_stab : ∀ x ∈ U, σ x ∈ U := fun x hx ↦ by
    obtain ⟨hxq, hxp⟩ := Finset.mem_erase.mp hx
    refine Finset.mem_erase.mpr ⟨fun heq ↦ ?_, Finset.mem_erase.mpr ⟨fun heq ↦ ?_,
      Finset.mem_univ _⟩⟩
    · exact (Finset.mem_erase.mp hxp).1 (σ.injective heq)
    · rw [← hσq₀] at heq; exact hxq (σ.injective heq)
  let σU := restrictPerm eU σ hσ hU_stab
  let hU : Fin (n - 2) → ℤ := fun i ↦ h (eU i).1
  let εU : Fin (n - 2) → 𝒪[F]ˣ := fun i ↦ ε (eU i).1
  have h_idxU := isIwahoriRepIndex_restrict eU h_idx hU_stab
  have hhU : ∀ i, 0 ≤ hU i := fun i ↦ hh _
  let S_mat := repIntMat ϖ₀ σ h ε
  let S_U_mat := repIntMat ϖ₀ σU hU εU
  let S_P_mat : Matrix (Fin 2) (Fin 2) 𝒪[F] := !![0, 1; 1, 0]
  have hS_U_sym : S_U_matᵀ = S_U_mat := isSymm_repIntMat h_idxU ϖ₀
  have hS_P_sym : S_P_matᵀ = S_P_mat := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hSU_max : ∀ k : Fin (n - 2), p < (eU k).1 → ∀ x, S_U_mat k x ∈ 𝓂[F] := fun k hk x ↦
    repIntMat_mem_maximalIdeal hϖ₀_mem σU εU (by
      have hne0 : hU k ≠ 0 := fun h0 ↦ not_le_of_gt hk (hp_max _ h0)
      have := hhU k; omega)
  have hS_blk_int : S_mat.submatrix (blockPartitionEquiv hdisj hcov eU eP)
      (blockPartitionEquiv hdisj hcov eU eP) = Matrix.fromBlocks S_U_mat 0 0 S_P_mat := by
    apply Matrix.ext; intro a b; rcases a with i | a <;> rcases b with j | b
    · simp only [Matrix.submatrix_apply, blockPartitionEquiv_inl, Matrix.fromBlocks_apply₁₁,
        S_mat, S_U_mat, repIntMat, hU, εU]
      have hiff : (eU i).1 = σ (eU j).1 ↔ i = σU j := by
        rw [← restrictPerm_coe eU σ hσ hU_stab j]
        exact ⟨fun heq ↦ eU.injective (Subtype.ext heq), fun heq ↦ congrArg (fun k ↦ (eU k).1) heq⟩
      by_cases hij : (eU i).1 = σ (eU j).1
      · rw [ite_eq_left hij, ite_eq_left (hiff.mp hij)]
      · rw [ite_eq_right hij, ite_eq_right (fun h ↦ hij (hiff.mpr h))]
    · simp only [Matrix.submatrix_apply, blockPartitionEquiv_inl, blockPartitionEquiv_inr,
        Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, S_mat, repIntMat]
      exact ite_eq_right fun heq ↦ Finset.disjoint_left.mp hdisj (eU i).2
        (by rw [heq]; rcases fin_two_cases b with rfl | rfl <;>
          simp [heP0, heP1, hσq₀, P, q₀])
    · simp only [Matrix.submatrix_apply, blockPartitionEquiv_inr, blockPartitionEquiv_inl,
        Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, S_mat, repIntMat]
      exact ite_eq_right fun heq ↦ Finset.disjoint_left.mp hdisj (eU j).2
        (by have h := congrArg σ heq; rw [perm_invol_apply hσ] at h
            rw [← h]; rcases fin_two_cases a with rfl | rfl <;>
              simp [heP0, heP1, hσq₀, P, q₀])
    · rcases fin_two_cases a with rfl | rfl <;>
        rcases fin_two_cases b with rfl | rfl <;>
        simp only [Matrix.submatrix_apply, blockPartitionEquiv_inr, Matrix.fromBlocks_apply₂₂,
          S_mat, S_P_mat, repIntMat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      · rw [heP0, hσq₀, ite_eq_right hσp.ne]
      · rw [heP0, heP1, ite_eq_left rfl, hq₀0, Int.toNat_zero, pow_zero, mul_one, hεq1,
          Units.val_one]
      · rw [heP1, heP0, ite_eq_left hσq₀.symm, hp0, Int.toNat_zero, pow_zero, mul_one, hεp1,
          Units.val_one]
      · rw [heP1, ite_eq_right hσp.ne']
  obtain ⟨L₁, hL₁, hdens₁⟩ := iwahoriLocalDensity_eq_mod_of_nonneg h2u h_idx hh hϖ₀_coe
  obtain ⟨L₂, hL₂, hdens₂⟩ := iwahoriLocalDensity_eq_mod_of_nonneg h2u h_idxU hhU hϖ₀_coe
  let l := max L₁ L₂
  have hl : 1 ≤ l := le_trans hL₁ (le_max_left _ _)
  let modQ := Ideal.Quotient.mk (𝓂[F] ^ l)
  have hS_blk : (S_mat.map modQ).submatrix (blockPartitionEquiv hdisj hcov eU eP)
      (blockPartitionEquiv hdisj hcov eU eP) =
      Matrix.fromBlocks (S_U_mat.map modQ) 0 0 (S_P_mat.map modQ) := by
    have hm := congrArg (Matrix.map · modQ) hS_blk_int
    rwa [← Matrix.submatrix_map, Matrix.fromBlocks_map, Matrix.map_zero modQ (map_zero modQ),
      Matrix.map_zero modQ (map_zero modQ)] at hm
  have hSP_eq : S_P_mat.map modQ = !![0, 1; 1, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [S_P_mat]
  have hSP_det : IsUnit (S_P_mat.map modQ).det := by
    rw [hSP_eq, Matrix.det_fin_two]; simp [isUnit_one.neg]
  have hZ1_row : ∀ (U₀ : iwahoriU0Set F eU eP l) (x : Fin (n - 2)),
      (U₀.1 * (S_U_mat.map modQ)) 1 x ∈ modMaxIdeal F l := fun U₀ x ↦ by
    rw [Matrix.mul_apply]; refine Submodule.sum_mem _ fun y _ ↦ ?_
    have hne : (eU y).1 ≠ p := (Finset.mem_erase.mp (Finset.erase_subset _ _ (eU y).2)).1
    rcases lt_or_gt_of_ne hne with hyp | hpy
    · exact (modMaxIdeal F l).mul_mem_right _ (U₀.2 1 y (heP1.symm ▸ hyp))
    · exact (modMaxIdeal F l).mul_mem_left _
        (by rw [Matrix.map_apply, mem_modMaxIdeal_mk_iff hl]; exact hSU_max y hpy x)
  have hZ_mem : ∀ (U₀ : iwahoriU0Set F eU eP l),
      (U₀.1 * (S_U_mat.map modQ) * U₀.1ᵀ) 0 1 ∈ modMaxIdeal F l ∧
      (U₀.1 * (S_U_mat.map modQ) * U₀.1ᵀ) 1 1 ∈ modMaxIdeal F l := fun U₀ ↦ by
    have hZ_sym : (U₀.1 * (S_U_mat.map modQ) * U₀.1ᵀ)ᵀ = U₀.1 * (S_U_mat.map modQ) * U₀.1ᵀ := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        ← Matrix.transpose_map, hS_U_sym, Matrix.mul_assoc]
    have h11 : (U₀.1 * (S_U_mat.map modQ) * U₀.1ᵀ) 1 1 ∈ modMaxIdeal F l := by
      rw [Matrix.mul_apply]; exact Submodule.sum_mem _ fun y _ ↦
        (modMaxIdeal F l).mul_mem_right _ (hZ1_row U₀ y)
    have h10 : (U₀.1 * (S_U_mat.map modQ) * U₀.1ᵀ) 1 0 ∈ modMaxIdeal F l := by
      rw [Matrix.mul_apply]; exact Submodule.sum_mem _ fun y _ ↦
        (modMaxIdeal F l).mul_mem_right _ (hZ1_row U₀ y)
    have h01 : (U₀.1 * (S_U_mat.map modQ) * U₀.1ᵀ) 0 1 =
        (U₀.1 * (S_U_mat.map modQ) * U₀.1ᵀ) 1 0 := congrFun (congrFun hZ_sym 1) 0
    exact ⟨h01 ▸ h10, h11⟩
  have hSU_U1 : ∀ (U₀ : iwahoriU0Set F eU eP l) (x : Fin (n - 2)),
      ((S_U_mat.map modQ) * U₀.1ᵀ) x 1 ∈ modMaxIdeal F l := fun U₀ x ↦ by
    have hsym := congrFun (congrFun
      (show (U₀.1 * (S_U_mat.map modQ))ᵀ = (S_U_mat.map modQ) * U₀.1ᵀ by
        rw [Matrix.transpose_mul, ← Matrix.transpose_map, hS_U_sym]) x) 1
    rw [Matrix.transpose_apply] at hsym; rw [← hsym]; exact hZ1_row U₀ x
  have hV_auto : ∀ (U₀ : iwahoriU0Set F eU eP l)
      (M_PP : iwahoriPPStabSet F (S_U_mat.map modQ) (S_P_mat.map modQ) U₀.1)
      (gammaU : iwahoriUUStabSet F (S_U_mat.map modQ) (S_P_mat.map modQ) U₀.1),
      ∀ i b, (eP b).1 < (eU i).1 →
        (-(gammaU.1 * (S_U_mat.map modQ) * U₀.1ᵀ * M_PP.1ᵀ * (S_P_mat.map modQ)⁻¹)) i b ∈
          modMaxIdeal F l := fun U₀ M_PP gammaU i b hbi ↦ by
    rw [Matrix.neg_apply]; apply (modMaxIdeal F l).neg_mem
    rcases fin_two_cases b with rfl | rfl
    · have hM_PP := (mem_iwahoriModSet_iff_entries hl).mp M_PP.2.1
      have hSP_inv : (S_P_mat.map modQ)⁻¹ = !![0, 1; 1, 0] := by
        rw [hSP_eq]
        exact Matrix.inv_eq_right_inv (A := !![(0 : modRing F l), 1; 1, 0]) (B := !![0, 1; 1, 0])
          (by ext r c; rcases fin_two_cases r with rfl | rfl <;>
                rcases fin_two_cases c with rfl | rfl <;>
                simp [Matrix.mul_apply, Fin.sum_univ_two])
      rw [hSP_inv]
      have hcol0 : (gammaU.1 * (S_U_mat.map modQ) * U₀.1ᵀ * M_PP.1ᵀ *
            (!![(0 : modRing F l), 1; 1, 0] : modMat F 2 2 l)) i 0 =
          (gammaU.1 * (S_U_mat.map modQ) * U₀.1ᵀ) i 0 * M_PP.1 1 0 +
            (gammaU.1 * (S_U_mat.map modQ) * U₀.1ᵀ) i 1 * M_PP.1 1 1 := by
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.transpose_apply]
        ring
      rw [hcol0]
      refine (modMaxIdeal F l).add_mem ((modMaxIdeal F l).mul_mem_left _ (hM_PP.1 1 0 (by decide)))
        ((modMaxIdeal F l).mul_mem_right _ ?_)
      rw [Matrix.mul_assoc, Matrix.mul_apply]
      exact Submodule.sum_mem _ fun x _ ↦ (modMaxIdeal F l).mul_mem_left _ (hSU_U1 U₀ x)
    · rw [heP1] at hbi
      have hrow : ∀ y, (gammaU.1 * (S_U_mat.map modQ)) i y ∈ modMaxIdeal F l :=
        row_mem_modMaxIdeal_of_gt hl p eU gammaU.2.1
          (fun k hk x ↦ by rw [Matrix.map_apply, mem_modMaxIdeal_mk_iff hl]; exact hSU_max k hk x)
          hbi
      rw [show gammaU.1 * (S_U_mat.map modQ) * U₀.1ᵀ * M_PP.1ᵀ * (S_P_mat.map modQ)⁻¹ =
          (gammaU.1 * (S_U_mat.map modQ)) * (U₀.1ᵀ * M_PP.1ᵀ * (S_P_mat.map modQ)⁻¹) by
        simp only [Matrix.mul_assoc]]
      rw [Matrix.mul_apply]
      exact Submodule.sum_mem _ fun y _ ↦ (modMaxIdeal F l).mul_mem_right _ (hrow y)
  have hPP_all : ∀ U₀ : iwahoriU0Set F eU eP l,
      IsUnit (S_P_mat.map modQ + U₀.1 * (S_U_mat.map modQ) * U₀.1ᵀ).det ∧
        Nat.card (iwahoriPPStabSet F (S_U_mat.map modQ) (S_P_mat.map modQ) U₀.1) =
          Nat.card (iwahoriStabModSet F 2 l S_P_mat) := fun U₀ ↦ by
    have hSU_sym : (S_U_mat.map modQ)ᵀ = S_U_mat.map modQ := by
      rw [← Matrix.transpose_map, hS_U_sym]
    have hm := ppStab_hypTwo_card hl h2u hSU_sym (hZ_mem U₀).1 (hZ_mem U₀).2
    rw [← hSP_eq] at hm; exact hm
  have h_card_UU : ∀ U₀ : iwahoriU0Set F eU eP l,
      Nat.card (iwahoriUUStabSet F (S_U_mat.map modQ) (S_P_mat.map modQ) U₀.1) =
        Nat.card (iwahoriStabModSet F (n - 2) l S_U_mat) := fun U₀ ↦ by
    have hSU_sym : (S_U_mat.map modQ)ᵀ = S_U_mat.map modQ := by
      rw [← Matrix.transpose_map, hS_U_sym]
    have hSP_sym' : (S_P_mat.map modQ)ᵀ = S_P_mat.map modQ := by
      rw [← Matrix.transpose_map, hS_P_sym]
    have hW_unit := (hPP_all U₀).1
    have hW00 : (S_P_mat.map modQ + U₀.1 * (S_U_mat.map modQ) * U₀.1ᵀ)⁻¹ 0 0 ∈
        modMaxIdeal F l := by
      rw [inv_fin2_unit_entry00 _ hW_unit]
      refine (modMaxIdeal F l).mul_mem_left _ ?_
      simp only [hSP_eq, Matrix.add_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one,
        Matrix.cons_val_fin_one, zero_add]
      exact (hZ_mem U₀).2
    have hA_tri : ∀ i r : Fin (n - 2), r ≤ i →
        ((S_U_mat.map modQ) * U₀.1ᵀ * (S_P_mat.map modQ + U₀.1 * (S_U_mat.map modQ) * U₀.1ᵀ)⁻¹ *
          U₀.1) i r ∈ modMaxIdeal F l := fun i r hri ↦ by
      rw [Matrix.mul_apply]; refine Submodule.sum_mem _ fun b _ ↦ ?_
      rw [Matrix.mul_apply, Finset.sum_mul]; refine Submodule.sum_mem _ fun a _ ↦ ?_
      rw [Matrix.mul_apply, Finset.sum_mul, Finset.sum_mul]
      refine Submodule.sum_mem _ fun x _ ↦ ?_
      rcases fin_two_cases a with rfl | rfl <;>
        rcases fin_two_cases b with rfl | rfl
      · exact (modMaxIdeal F l).mul_mem_right _ ((modMaxIdeal F l).mul_mem_left _ hW00)
      · have hne : (eU r).1 ≠ p := (Finset.mem_erase.mp (Finset.erase_subset _ _ (eU r).2)).1
        rcases lt_or_gt_of_ne hne with hrp | hpr
        · exact (modMaxIdeal F l).mul_mem_left _ (U₀.2 1 r (heP1.symm ▸ hrp))
        · exact (modMaxIdeal F l).mul_mem_right _ ((modMaxIdeal F l).mul_mem_right _
            ((modMaxIdeal F l).mul_mem_right _ (by
              rw [Matrix.map_apply, mem_modMaxIdeal_mk_iff hl]
              exact hSU_max i (lt_of_lt_of_le hpr (eU.monotone hri)) x)))
      · have hne : (eU x).1 ≠ p := (Finset.mem_erase.mp (Finset.erase_subset _ _ (eU x).2)).1
        rcases lt_or_gt_of_ne hne with hxp | hpx
        · exact (modMaxIdeal F l).mul_mem_right _ ((modMaxIdeal F l).mul_mem_right _
            ((modMaxIdeal F l).mul_mem_left _ (U₀.2 1 x (heP1.symm ▸ hxp))))
        · exact (modMaxIdeal F l).mul_mem_right _ ((modMaxIdeal F l).mul_mem_right _
            ((modMaxIdeal F l).mul_mem_right _ (by
              have hsym := congrFun (congrFun hSU_sym i) x
              rw [Matrix.transpose_apply] at hsym; rw [← hsym, Matrix.map_apply,
                mem_modMaxIdeal_mk_iff hl]
              exact hSU_max x hpx i)))
      · have hne : (eU x).1 ≠ p := (Finset.mem_erase.mp (Finset.erase_subset _ _ (eU x).2)).1
        rcases lt_or_gt_of_ne hne with hxp | hpx
        · exact (modMaxIdeal F l).mul_mem_right _ ((modMaxIdeal F l).mul_mem_right _
            ((modMaxIdeal F l).mul_mem_left _ (U₀.2 1 x (heP1.symm ▸ hxp))))
        · exact (modMaxIdeal F l).mul_mem_right _ ((modMaxIdeal F l).mul_mem_right _
            ((modMaxIdeal F l).mul_mem_right _ (by
              have hsym := congrFun (congrFun hSU_sym i) x
              rw [Matrix.transpose_apply] at hsym; rw [← hsym, Matrix.map_apply,
                mem_modMaxIdeal_mk_iff hl]
              exact hSU_max x hpx i)))
    exact catalan_schur_card_eq hl h2u hSU_sym hSP_sym' hW_unit hA_tri rfl
  have hblock := card_iwahoriStabModSet_block hl hdisj hcov eU eP S_mat S_U_mat S_P_mat hS_blk
    hS_U_sym hS_P_sym hSP_det hV_auto (fun U₀ ↦ (hPP_all U₀).2) h_card_UU
  let Flt := Finset.univ.filter fun r : Fin 2 × Fin (n - 2) ↦ (eU r.2).1 < (eP r.1).1
  have hFlt_card : Flt.card = q₀.val + (p.val - 1) := by
    let F₀ := Flt.filter fun r ↦ r.1 = 0; let F₁ := Flt.filter fun r ↦ r.1 = 1
    have hun : Flt = F₀ ∪ F₁ := by
      ext ⟨a, j⟩; fin_cases a <;> simp [F₀, F₁]
    have hdisjF : Disjoint F₀ F₁ := Finset.disjoint_filter.mpr fun _ _ h0 h1 ↦ by omega
    have hF₀ : F₀.card = q₀.val := by
      rw [← Fin.card_Iio q₀]
      refine Finset.card_bij (fun r _ ↦ (eU r.2).1)
        (fun r hr ↦ Finset.mem_Iio.mpr (by
          have hr' := Finset.mem_filter.mp hr
          have hlt := (Finset.mem_filter.mp hr'.1).2; rw [hr'.2, heP0] at hlt; exact hlt))
        (fun a ha b hb hab ↦ Prod.ext ((Finset.mem_filter.mp ha).2.trans
          (Finset.mem_filter.mp hb).2.symm) (eU.injective (Subtype.ext hab)))
        (fun x hx ↦ by
          have hxq : x < q₀ := Finset.mem_Iio.mp hx
          have hxp : x < p := hxq.trans hσp
          refine ⟨(0, eU.symm ⟨x, Finset.mem_erase.mpr ⟨hxq.ne,
            Finset.mem_erase.mpr ⟨hxp.ne, Finset.mem_univ _⟩⟩⟩),
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              by simpa [heP0] using hxq⟩, rfl⟩, by simp⟩)
    have hF₁ : F₁.card = p.val - 1 := by
      have hq_mem : q₀ ∈ Finset.Iio p := Finset.mem_Iio.mpr hσp
      have hcard_er : ((Finset.Iio p).erase q₀).card = p.val - 1 := by
        rw [Finset.card_erase_of_mem hq_mem, Fin.card_Iio]
      rw [← hcard_er]
      refine Finset.card_bij (fun r _ ↦ (eU r.2).1)
        (fun r hr ↦ Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (eU r.2).2).1,
          Finset.mem_Iio.mpr (by
            have hr' := Finset.mem_filter.mp hr
            have hlt := (Finset.mem_filter.mp hr'.1).2; rw [hr'.2, heP1] at hlt; exact hlt)⟩)
        (fun a ha b hb hab ↦ Prod.ext ((Finset.mem_filter.mp ha).2.trans
          (Finset.mem_filter.mp hb).2.symm) (eU.injective (Subtype.ext hab)))
        (fun x hx ↦ by
          obtain ⟨hxq, hxp⟩ := Finset.mem_erase.mp hx
          have hxp' := Finset.mem_Iio.mp hxp
          refine ⟨(1, eU.symm ⟨x, Finset.mem_erase.mpr ⟨hxq,
            Finset.mem_erase.mpr ⟨hxp'.ne, Finset.mem_univ _⟩⟩⟩),
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              by simpa [heP1] using hxp'⟩, rfl⟩, by simp⟩)
    rw [hun, Finset.card_union_of_disjoint hdisjF, hF₀, hF₁]
  have hU0 := natCard_iwahoriU0Set (F := F) hl eU eP; change _ = _ ^ (_ - Flt.card) at hU0
  rw [hFlt_card] at hU0
  have hq0 : (Nat.card 𝓀[F] : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hhyp := natCard_iwahoriStabModSet_hyperbolicTwo h2u hl
  have hhyp' : (Nat.card (iwahoriStabModSet F 2 l S_P_mat) : ℝ) =
      (1 - (Nat.card 𝓀[F] : ℝ)⁻¹) * (Nat.card 𝓀[F] : ℝ) ^ (l : ℤ) := by
    have hq_inv : (Nat.card 𝓀[F] : ℝ) ^ (-(l : ℤ)) * (Nat.card 𝓀[F] : ℝ) ^ (l : ℤ) = 1 := by
      rw [← zpow_add₀ hq0, neg_add_cancel, zpow_zero]
    calc (Nat.card (iwahoriStabModSet F 2 l S_P_mat) : ℝ)
        = (Nat.card 𝓀[F] : ℝ) ^ (l : ℤ) * ((Nat.card 𝓀[F] : ℝ) ^ (-(l : ℤ)) *
            (Nat.card (iwahoriStabModSet F 2 l S_P_mat) : ℝ)) := by
            rw [← mul_assoc, mul_comm _ ((Nat.card 𝓀[F] : ℝ) ^ (-(l : ℤ))), hq_inv, one_mul]
      _ = (1 - (Nat.card 𝓀[F] : ℝ)⁻¹) * (Nat.card 𝓀[F] : ℝ) ^ (l : ℤ) := by rw [hhyp, mul_comm]
  have hFlt_le : q₀.val + (p.val - 1) ≤ l * (2 * (n - 2)) := by
    have hp_lt := p.isLt; have hq_lt : q₀.val < p.val := hσp
    rcases eq_or_lt_of_le hn with rfl | hn3
    · have : p.val = 1 := by omega
      have : q₀.val = 0 := by omega
      simp [*]
    · have h1 : q₀.val + (p.val - 1) ≤ 2 * (n - 2) := by omega
      exact le_trans h1 (Nat.le_mul_of_pos_left _ hl)
  have hpow : (Nat.card 𝓀[F] : ℝ) ^ (-((l * (n * (n - 1) / 2) : ℕ) : ℤ)) =
      (Nat.card 𝓀[F] : ℝ) ^ (-((l * (2 * n - 3) : ℕ) : ℤ)) *
        (Nat.card 𝓀[F] : ℝ) ^ (-((l * ((n - 2) * (n - 2 - 1) / 2) : ℕ) : ℤ)) := by
    rw [← zpow_add₀ hq0]; congr 1; rw [tri_succ_two hn]; push_cast; ring
  have hq_step : (Nat.card 𝓀[F] : ℝ) ^ (-((l * (2 * n - 3) : ℕ) : ℤ)) *
      ((Nat.card 𝓀[F] : ℝ) ^ (l * (2 * (n - 2)) - (q₀.val + (p.val - 1))) : ℝ) *
      (Nat.card 𝓀[F] : ℝ) ^ (l : ℤ) =
      (Nat.card 𝓀[F] : ℝ) ^ (1 - (p.val : ℤ) - (q₀.val : ℤ)) := by
    rw [← zpow_natCast, ← zpow_add₀ hq0, ← zpow_add₀ hq0]; congr 1
    have hq_pos : 1 ≤ p.val := by have : q₀.val < p.val := hσp; omega
    have h2n : 3 ≤ 2 * n := by omega
    zify [hFlt_le, hq_pos, h2n, hn]; ring
  have hblockR : (Nat.card (iwahoriStabModSet F n l S_mat) : ℝ) =
      (Nat.card 𝓀[F] : ℝ) ^ (l * (2 * (n - 2)) - (q₀.val + (p.val - 1))) *
        ((1 - (Nat.card 𝓀[F] : ℝ)⁻¹) * (Nat.card 𝓀[F] : ℝ) ^ (l : ℤ)) *
        (Nat.card (iwahoriStabModSet F (n - 2) l S_U_mat) : ℝ) := by
    rw [hblock, hU0]; push_cast; rw [hhyp']
  rw [hdens₁ l (le_max_left _ _), hblockR]
  calc (Nat.card 𝓀[F] : ℝ) ^ (-((l * (n * (n - 1) / 2) : ℕ) : ℤ)) *
        ((Nat.card 𝓀[F] : ℝ) ^ (l * (2 * (n - 2)) - (q₀.val + (p.val - 1))) *
          ((1 - (Nat.card 𝓀[F] : ℝ)⁻¹) * (Nat.card 𝓀[F] : ℝ) ^ (l : ℤ)) *
          (Nat.card (iwahoriStabModSet F (n - 2) l S_U_mat) : ℝ))
      = (1 - (Nat.card 𝓀[F] : ℝ)⁻¹) * ((Nat.card 𝓀[F] : ℝ) ^ (-((l * (2 * n - 3) : ℕ) : ℤ)) *
          (Nat.card 𝓀[F] : ℝ) ^ (l * (2 * (n - 2)) - (q₀.val + (p.val - 1))) *
          (Nat.card 𝓀[F] : ℝ) ^ (l : ℤ)) *
          ((Nat.card 𝓀[F] : ℝ) ^ (-((l * ((n - 2) * (n - 2 - 1) / 2) : ℕ) : ℤ)) *
            (Nat.card (iwahoriStabModSet F (n - 2) l S_U_mat) : ℝ)) := by
          rw [hpow]; ring
    _ = (1 - (Nat.card 𝓀[F] : ℝ)⁻¹) * (Nat.card 𝓀[F] : ℝ) ^ (1 - (p.val : ℤ) - (q₀.val : ℤ)) *
          iwahoriLocalDensity F (n - 2) (iwahoriRepSym ϖ h_idxU) := by
          rw [hq_step, show (Nat.card 𝓀[F] : ℝ) ^ (-((l * ((n - 2) * (n - 2 - 1) / 2) : ℕ) : ℤ)) *
              (Nat.card (iwahoriStabModSet F (n - 2) l S_U_mat) : ℝ) =
            iwahoriLocalDensity F (n - 2) (iwahoriRepSym ϖ h_idxU) from
              (hdens₂ l (le_max_right _ _)).symm]
    _ = (2 : ℝ) ^ iwahoriFixedCount σU *
          (1 - (Nat.card 𝓀[F] : ℝ)⁻¹) ^ (iwahoriPairCount σU + 1) *
          (Nat.card 𝓀[F] : ℝ) ^ (iwahoriDensityExponent σU hU +
            (1 - (p.val : ℤ) - (q₀.val : ℤ))) := by
          rw [ih h_idxU, pow_succ', zpow_add₀ hq0]; ring
    _ = _ := by
          rw [← iwahoriFixedCount_restrictPerm_swap hσ hσp rfl eU hU_stab,
            ← iwahoriPairCount_restrictPerm_swap hσ hσp rfl eU hU_stab,
            ← densityExponent_step_swap hn hσ hh (isIwahoriRepIndex_iff.mp h_idx).2.1 hp0
              hp_max hσp rfl eU hU_stab]

/-- **Hironaka--Sato Theorem 2.2:** explicit local stabilizer density
formula for every canonical monomial representative `iwahoriRepSym ϖ h_idx` over a non-dyadic
nonarchimedean local field:
$\alpha(\Gamma_0; S(\sigma, h, \varepsilon)) = 2^{c_1(\sigma)} (1 - q^{-1})^{c_2(\sigma)}
q^{c(\sigma, h)}$. -/
theorem iwahoriLocalDensity_iwahoriRepSym [MeasurableSpace F] [BorelSpace F]
    (h2u : IsUnit (2 : 𝒪[F])) {δ : 𝒪[F]ˣ} {ϖ : Fˣ}
    (hϖ : TauCeti.normalizedValuation F ϖ = .ofAdd 1)
    {n : ℕ} {σ : Equiv.Perm (Fin n)} {h : Fin n → ℤ} {ε : Fin n → 𝒪[F]ˣ}
    (h_idx : IsIwahoriRepIndex δ σ h ε) :
    iwahoriLocalDensity F n (iwahoriRepSym ϖ h_idx) =
      (2 : ℝ) ^ iwahoriFixedCount σ * (1 - (Nat.card 𝓀[F] : ℝ)⁻¹) ^ iwahoriPairCount σ *
        (Nat.card 𝓀[F] : ℝ) ^ iwahoriDensityExponent σ h := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hσ1 : σ = 1 := Subsingleton.elim _ _; subst hσ1
      rw [iwahoriLocalDensity_zero, iwahoriFixedCount_one, iwahoriPairCount_one,
        iwahoriDensityExponent_zero]
      simp
    · obtain ⟨ϖ₀, hϖ₀_mem, hϖ₀_coe⟩ := exists_uniformizer_mem_maximalIdeal hϖ
      have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
      let c : ℤ := Finset.univ.inf' Finset.univ_nonempty h
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty h
      let h' : Fin n → ℤ := fun i ↦ h i - c
      have hh' : ∀ i, 0 ≤ h' i := fun i ↦ sub_nonneg.mpr (Finset.inf'_le h (Finset.mem_univ i))
      have h_idx' : IsIwahoriRepIndex δ σ h' ε := by
        obtain ⟨hσ, hσh, hε1, hε2⟩ := isIwahoriRepIndex_iff.mp h_idx
        exact isIwahoriRepIndex_iff.mpr ⟨hσ, fun i ↦ by simp [h', hσh i], hε1, hε2⟩
      have hrep_shift : iwahoriRepSym ϖ h_idx = ((ϖ : F) ^ c) • iwahoriRepSym ϖ h_idx' := by
        apply Subtype.ext; ext i j
        simp only [coe_iwahoriRepSym, SetLike.val_smul, Matrix.smul_apply, smul_eq_mul,
          iwahoriRepMat_apply]
        split_ifs
        · rw [show h i = c + h' i by dsimp [h']; ring, zpow_add₀ ϖ.ne_zero]; ring
        · rw [mul_zero]
      have hdens_shift : iwahoriLocalDensity F n (iwahoriRepSym ϖ h_idx) =
          (Nat.card 𝓀[F] : ℝ) ^ (c * ((n * (n + 1) / 2 : ℕ) : ℤ)) *
            iwahoriLocalDensity F n (iwahoriRepSym ϖ h_idx') := by
        rw [hrep_shift]; exact iwahoriLocalDensity_smul_zpow h2u
          (iwahoriRepSym_mem_nondegSymSet ϖ h_idx') hϖ c
      have hexp_shift : iwahoriDensityExponent σ h =
          iwahoriDensityExponent σ h' + c * ((n * (n + 1) / 2 : ℕ) : ℤ) := by
        have heq : h = fun i ↦ h' i + c := funext fun i ↦ by dsimp [h']; ring
        rw [heq]; exact iwahoriDensityExponent_add_const σ h' c
      let Z₀ : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ h' i = 0
      have hZ₀ : Z₀.Nonempty :=
        ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [h', c, hi₀]⟩⟩
      let p : Fin n := Z₀.max' hZ₀
      have hp0 : h' p = 0 := (Finset.mem_filter.mp (Finset.max'_mem Z₀ hZ₀)).2
      have hp_max : ∀ i, h' i = 0 → i ≤ p := fun i hi0 ↦
        Finset.le_max' Z₀ i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi0⟩)
      have hσ := (isIwahoriRepIndex_iff.mp h_idx').1
      have hq0 : (Nat.card 𝓀[F] : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
      have hdens' : iwahoriLocalDensity F n (iwahoriRepSym ϖ h_idx') =
          (2 : ℝ) ^ iwahoriFixedCount σ * (1 - (Nat.card 𝓀[F] : ℝ)⁻¹) ^ iwahoriPairCount σ *
            (Nat.card 𝓀[F] : ℝ) ^ iwahoriDensityExponent σ h' := by
        by_cases hσp : σ p = p
        · exact density_step_fixed_case h2u hϖ₀_mem hϖ₀_coe hn h_idx' hh' hp0 hp_max hσp
            (ih (n - 1) (by omega))
        · have hσp_le : σ p ≤ p := hp_max (σ p) (((isIwahoriRepIndex_iff.mp h_idx').2.1 p).trans
            hp0)
          have hσp_lt : σ p < p := lt_of_le_of_ne hσp_le hσp
          have hn2 : 2 ≤ n := by
            by_contra hn1
            have : n = 1 := by omega
            subst this; exact hσp (Subsingleton.elim _ _)
          exact density_step_swap_case h2u hϖ₀_mem hϖ₀_coe hn2 h_idx' hh' hp0 hp_max hσp_lt
            (ih (n - 2) (by omega))
      rw [hdens_shift, hdens', hexp_shift, zpow_add₀ hq0]; ring

/-- Level-partition form of **Hironaka--Sato Theorem 2.2:** expresses
$c(\sigma, h)$ via `iwahoriLevelStep`, `iwahoriTailTriangular`, and the sorted level-set sums of
`iwahoriExpInvCount` and `iwahoriPermInvCount`. -/
theorem iwahoriLocalDensity_iwahoriRepSym_level [MeasurableSpace F] [BorelSpace F]
    (h2u : IsUnit (2 : 𝒪[F])) {δ : 𝒪[F]ˣ} {ϖ : Fˣ}
    (hϖ : TauCeti.normalizedValuation F ϖ = .ofAdd 1)
    {n : ℕ} {σ : Equiv.Perm (Fin n)} {h : Fin n → ℤ} {ε : Fin n → 𝒪[F]ˣ}
    (h_idx : IsIwahoriRepIndex δ σ h ε) :
    iwahoriLocalDensity F n (iwahoriRepSym ϖ h_idx) =
      (2 : ℝ) ^ iwahoriFixedCount σ * (1 - (Nat.card 𝓀[F] : ℝ)⁻¹) ^ iwahoriPairCount σ *
        (Nat.card 𝓀[F] : ℝ) ^
          (-((n * (n - 1) / 2 : ℕ) : ℤ) +
            (∑ l : Fin (Finset.univ.image h).card,
              ((iwahoriLevelPart h l ×ˢ
                (Finset.univ.filter fun j : Fin n ↦ ∃ k < l, j ∈ iwahoriLevelPart h k)).filter
                  fun p : Fin n × Fin n ↦ p.2 < p.1).card : ℤ) +
            (∑ l : Fin (Finset.univ.image h).card,
              ((iwahoriLevelPart h l ×ˢ iwahoriLevelPart h l).filter
                fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ p.2 < σ p.1 ∧ σ p.2 < σ p.1).card : ℤ) +
            (iwahoriPairCount σ : ℤ) +
            ∑ l : Fin (Finset.univ.image h).card,
              iwahoriLevelStep h l * (iwahoriTailTriangular h l : ℤ)) := by
  rw [iwahoriLocalDensity_iwahoriRepSym h2u hϖ h_idx, iwahoriDensityExponent_eq_level_sum]

/-- Orbit measure formula combining `symAddHaar_iwahoriOrbitSet` with Hironaka--Sato
Theorem 2.2 on `iwahoriRepSym ϖ h_idx`. -/
theorem symAddHaar_iwahoriOrbitSet_iwahoriRepSym [MeasurableSpace F] [BorelSpace F]
    (h2u : IsUnit (2 : 𝒪[F])) {δ : 𝒪[F]ˣ} {ϖ : Fˣ}
    (hϖ : TauCeti.normalizedValuation F ϖ = .ofAdd 1)
    {n : ℕ} {σ : Equiv.Perm (Fin n)} {h : Fin n → ℤ} {ε : Fin n → 𝒪[F]ˣ}
    (h_idx : IsIwahoriRepIndex δ σ h ε) :
    symAddHaar F n (iwahoriOrbitSet F n (iwahoriRepSym ϖ h_idx)) =
      ENNReal.ofReal
          (((2 : ℝ) ^ iwahoriFixedCount σ *
              (1 - (Nat.card 𝓀[F] : ℝ)⁻¹) ^ iwahoriPairCount σ *
              (Nat.card 𝓀[F] : ℝ) ^ iwahoriDensityExponent σ h)⁻¹) *
        matrixAddHaar F n (iwahoriSet F n) := by
  rw [symAddHaar_iwahoriOrbitSet h2u (iwahoriRepSym_mem_nondegSymSet ϖ h_idx),
    iwahoriLocalDensity_iwahoriRepSym h2u hϖ h_idx]

end MainDensityFormula

end IsNonarchimedeanLocalField
