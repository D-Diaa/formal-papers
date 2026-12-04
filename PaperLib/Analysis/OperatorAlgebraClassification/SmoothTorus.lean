module

public import PaperLib.Analysis.OperatorAlgebraClassification.DiffForms
public import PaperLib.Analysis.OperatorAlgebraClassification.TorusModel

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.PSeries
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Smooth Noncommutative Torus and Weyl-Moyal Embedding

Constructs the Schwartz-space smooth subalgebra `SmoothTorus n θ` of rapidly decaying Fourier
series on $\mathbb{Z}^n$ equipped with the antisymmetrized Moyal star product, proves its
`Ring`, `Algebra ℂ`, `StarRing`, `Nontrivial`, and `SmoothTraceAlg n` structures, constructs the
Weyl basis `weylBasis n θ` in `TorusModel n θ`, and proves that the canonical $*$-algebra
homomorphism `smoothToTorusModel hθ : SmoothTorus n θ →⋆ₐ[ℂ] TorusModel n θ` is contractive,
trace-preserving, injective, and has dense image.

## Main declarations

* Lattice weights and summability: `latLen`, `summable_inv_one_add_latLen_pow`.
* Smooth noncommutative torus and Moyal $*$-algebra: `skewForm`, `moyalPhase`, `SmoothTorus`,
  `SmoothTorus.ofBound`, `SmoothTorus.wNorm`, `SmoothTorus.l1Norm`, algebraic and $*$-algebra
  instances `SmoothTorus.inst*` (including `SmoothTorus.instNontrivial`), `SmoothTorus.basis`,
  `SmoothTorus.ofFinsupp`, `SmoothTorus.deriv`, `SmoothTorus.tr`, `SmoothTorus.smoothTraceAlg`,
  and `SmoothTorus.derivPow`.
* Weyl basis and faithful dense embedding: `weylHalfPhase`, `weylBasis`, `smoothToTorusModel`,
  `smoothToTorusModel_injective`, and `smoothToTorusModel_dense`.
-/

@[expose] public section

open scoped CStarAlgebra ComplexOrder

namespace CStarAlgebra

/-! ### Section 1: Lattice Weights and Sobolev Summability -/

section LatticeWeights

/-- $\ell^1$-length $|k|_1 = \sum_{a : \mathrm{Fin}\,n} |k_a|$ on the lattice $\mathbb{Z}^n$. -/
def latLen {n : ℕ} (k : Fin n → ℤ) : ℕ :=
  ∑ a : Fin n, (k a).natAbs

lemma latLen_def {n : ℕ} (k : Fin n → ℤ) :
    latLen k = ∑ a : Fin n, (k a).natAbs := rfl

@[simp] lemma latLen_zero {n : ℕ} : latLen (0 : Fin n → ℤ) = 0 := by
  simp [latLen]

@[simp] lemma latLen_neg {n : ℕ} (k : Fin n → ℤ) : latLen (-k) = latLen k := by
  simp [latLen]

lemma latLen_add_le {n : ℕ} (k l : Fin n → ℤ) :
    latLen (k + l) ≤ latLen k + latLen l := by
  simp only [latLen, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ ↦ Int.natAbs_add_le (k a) (l a)

lemma natAbs_le_latLen {n : ℕ} (k : Fin n → ℤ) (a : Fin n) :
    (k a).natAbs ≤ latLen k := by
  rw [latLen_def]
  exact Finset.single_le_sum (f := fun b : Fin n ↦ (k b).natAbs)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ a)

lemma one_add_latLen_pos {n : ℕ} (k : Fin n → ℤ) :
    (0 : ℝ) < 1 + (latLen k : ℝ) := by
  positivity

lemma one_le_one_add_latLen {n : ℕ} (k : Fin n → ℤ) :
    (1 : ℝ) ≤ 1 + (latLen k : ℝ) := by
  linarith [Nat.cast_nonneg (α := ℝ) (latLen k)]

lemma one_add_latLen_add_le {n : ℕ} (k l : Fin n → ℤ) :
    (1 + (latLen (k + l) : ℝ)) ≤ (1 + (latLen k : ℝ)) * (1 + (latLen l : ℝ)) := by
  have hlen : (latLen (k + l) : ℝ) ≤ (latLen k : ℝ) + (latLen l : ℝ) := by
    exact_mod_cast latLen_add_le k l
  have hk : (0 : ℝ) ≤ latLen k := Nat.cast_nonneg _
  have hl : (0 : ℝ) ≤ latLen l := Nat.cast_nonneg _
  nlinarith

lemma one_add_latLen_pow_add_le {n : ℕ} (d : ℕ) (k l : Fin n → ℤ) :
    (1 + (latLen (k + l) : ℝ)) ^ d ≤
      (1 + (latLen k : ℝ)) ^ d * (1 + (latLen l : ℝ)) ^ d := by
  rw [← mul_pow]
  exact pow_le_pow_left₀ (one_add_latLen_pos _).le (one_add_latLen_add_le k l) d

lemma one_add_latLen_pow_le_coord_sum {n : ℕ} (M : ℕ) (k : Fin n → ℤ) :
    (1 + (latLen k : ℝ)) ^ M ≤
      ((n + 1 : ℕ) : ℝ) ^ M * (1 + ∑ a : Fin n, ((k a).natAbs : ℝ) ^ M) := by
  let g : Fin (n + 1) → ℝ := Fin.lastCases (0 : ℝ) (fun a ↦ ((k a).natAbs : ℝ))
  let hne : (Finset.univ : Finset (Fin (n + 1))).Nonempty := ⟨0, Finset.mem_univ _⟩
  let x : ℝ := max 1 (Finset.univ.sup' hne g)
  have hx1 : (1 : ℝ) ≤ x := le_max_left _ _
  have hxa : ∀ a : Fin n, ((k a).natAbs : ℝ) ≤ x := fun a ↦ by
    refine le_trans ?_ (le_max_right _ _)
    have hle : g a.castSucc ≤ Finset.univ.sup' hne g :=
      Finset.le_sup' g (Finset.mem_univ a.castSucc)
    simpa only [g, Fin.lastCases_castSucc] using hle
  have hlen : 1 + (latLen k : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * x := by
    rw [latLen_def, Nat.cast_sum]
    have hsum : ∑ a : Fin n, ((k a).natAbs : ℝ) ≤ (n : ℝ) * x := by
      calc ∑ a : Fin n, ((k a).natAbs : ℝ) ≤ ∑ _a : Fin n, x :=
            Finset.sum_le_sum fun a _ ↦ hxa a
        _ = (n : ℝ) * x := by simp
    push_cast; linarith
  have hxpow : x ^ M ≤ 1 + ∑ a : Fin n, ((k a).natAbs : ℝ) ^ M := by
    have hx_eq : x = 1 ∨ ∃ a : Fin n, x = ((k a).natAbs : ℝ) := by
      rcases max_choice 1 (Finset.univ.sup' hne g) with h1 | h2
      · exact Or.inl h1
      · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' hne g
        refine Fin.lastCases (motive := fun j ↦ Finset.univ.sup' hne g = g j →
            x = 1 ∨ ∃ a : Fin n, x = ((k a).natAbs : ℝ)) ?_ ?_ i hi
        · intro hlast
          have h0 : x = 0 := h2.trans (by simpa only [g, Fin.lastCases_last] using hlast)
          linarith
        · intro a ha
          exact Or.inr ⟨a, h2.trans (by simpa only [g, Fin.lastCases_castSucc] using ha)⟩
    rcases hx_eq with h1 | ⟨a, ha⟩
    · rw [h1, one_pow]
      have hnn : (0 : ℝ) ≤ ∑ a : Fin n, ((k a).natAbs : ℝ) ^ M :=
        Finset.sum_nonneg fun _ _ ↦ by positivity
      linarith
    · rw [ha]
      have hle : ((k a).natAbs : ℝ) ^ M ≤ ∑ b : Fin n, ((k b).natAbs : ℝ) ^ M :=
        Finset.single_le_sum (f := fun b : Fin n ↦ ((k b).natAbs : ℝ) ^ M)
          (fun _ _ ↦ by positivity) (Finset.mem_univ a)
      linarith
  calc (1 + (latLen k : ℝ)) ^ M ≤ (((n + 1 : ℕ) : ℝ) * x) ^ M :=
        pow_le_pow_left₀ (one_add_latLen_pos k).le hlen M
    _ = ((n + 1 : ℕ) : ℝ) ^ M * x ^ M := mul_pow _ _ _
    _ ≤ ((n + 1 : ℕ) : ℝ) ^ M * (1 + ∑ a : Fin n, ((k a).natAbs : ℝ) ^ M) :=
        mul_le_mul_of_nonneg_left hxpow (by positivity)

private lemma summable_inv_one_add_natAbs_sq :
    Summable fun m : ℤ ↦ ((1 + (m.natAbs : ℝ)) ^ 2)⁻¹ := by
  have hnat : Summable fun m : ℕ ↦ ((1 + (m : ℝ)) ^ 2)⁻¹ := by
    have h2 : Summable fun m : ℕ ↦ ((m : ℝ) ^ 2)⁻¹ :=
      Real.summable_nat_pow_inv.mpr (by norm_num)
    have hsh := (summable_nat_add_iff 1).mpr h2
    refine hsh.congr fun m ↦ ?_
    simp [add_comm]
  have hpart : ∀ b : Bool, Summable fun m : {m : ℤ // decide (m < 0) = b} ↦
      ((1 + (m.1.natAbs : ℝ)) ^ 2)⁻¹ := by
    intro b
    cases b with
    | false =>
      let e : ℕ ≃ {m : ℤ // decide (m < 0) = false} :=
        { toFun := fun k ↦ ⟨(k : ℤ), by simp⟩
          invFun := fun m ↦ m.1.natAbs
          left_inv := fun k ↦ by simp
          right_inv := fun ⟨m, hm⟩ ↦ Subtype.ext (by
            have hge : 0 ≤ m := by simpa using hm
            exact Int.natAbs_of_nonneg hge) }
      rw [← e.summable_iff]
      refine hnat.congr fun k ↦ ?_
      simp [e]
    | true =>
      let e : ℕ ≃ {m : ℤ // decide (m < 0) = true} :=
        { toFun := fun k ↦ ⟨Int.negSucc k, by simp [Int.negSucc_lt_zero]⟩
          invFun := fun m ↦ m.1.natAbs - 1
          left_inv := fun k ↦ by simp [Int.natAbs_negSucc]
          right_inv := fun ⟨m, hm⟩ ↦ Subtype.ext (by
            cases m with
            | ofNat k =>
              have hlt : (k : ℤ) < 0 := by simpa using hm
              exact absurd hlt (not_lt.mpr (Int.natCast_nonneg k))
            | negSucc k => simp [Int.natAbs_negSucc]) }
      rw [← e.summable_iff]
      refine ((summable_nat_add_iff 1).mpr hnat).congr fun k ↦ ?_
      change ((1 + ((k + 1 : ℕ) : ℝ)) ^ 2)⁻¹ = ((1 + ((Int.negSucc k).natAbs : ℝ)) ^ 2)⁻¹
      rw [Int.natAbs_negSucc]
  have hsig : Summable fun p : Σ b : Bool, {m : ℤ // decide (m < 0) = b} ↦
      ((1 + (p.2.1.natAbs : ℝ)) ^ 2)⁻¹ :=
    (summable_sigma_of_nonneg fun _ ↦ by positivity).mpr
      ⟨hpart, summable_of_ne_finset_zero (s := Finset.univ) fun b hb ↦
        absurd (Finset.mem_univ b) hb⟩
  let eAll : (Σ b : Bool, {m : ℤ // decide (m < 0) = b}) ≃ ℤ :=
    { toFun := fun p ↦ p.2.1
      invFun := fun m ↦ ⟨decide (m < 0), ⟨m, rfl⟩⟩
      left_inv := fun ⟨b, ⟨m, hm⟩⟩ ↦ by subst hm; rfl
      right_inv := fun _ ↦ rfl }
  exact eAll.summable_iff.mp hsig

private lemma summable_prod_inv_one_add_sq : ∀ n : ℕ,
    Summable fun k : Fin n → ℤ ↦ ∏ a : Fin n, ((1 + ((k a).natAbs : ℝ)) ^ 2)⁻¹
  | 0 => summable_of_ne_finset_zero (s := Finset.univ) fun k hk ↦ absurd (Finset.mem_univ k) hk
  | n + 1 => by
    let e : (ℤ × (Fin n → ℤ)) ≃ (Fin (n + 1) → ℤ) :=
      { toFun := fun p ↦ Fin.cons (α := fun _ ↦ ℤ) p.1 p.2
        invFun := fun k ↦ (k 0, Fin.tail k)
        left_inv := fun ⟨m, f⟩ ↦ by ext <;> simp
        right_inv := fun k ↦ Fin.cons_self_tail k }
    rw [← e.summable_iff]
    have hmul : Summable fun p : ℤ × (Fin n → ℤ) ↦
        ((1 + (p.1.natAbs : ℝ)) ^ 2)⁻¹ *
          ∏ a : Fin n, ((1 + ((p.2 a).natAbs : ℝ)) ^ 2)⁻¹ :=
      Summable.mul_of_nonneg summable_inv_one_add_natAbs_sq
        (summable_prod_inv_one_add_sq n)
        (fun _ ↦ by positivity) (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity)
    refine hmul.congr fun p ↦ ?_
    change _ = ∏ a : Fin (n + 1),
      ((1 + ((Fin.cons (α := fun _ ↦ ℤ) p.1 p.2 a).natAbs : ℝ)) ^ 2)⁻¹
    rw [Fin.prod_univ_succ]
    simp

/-- Sobolev summability on $\mathbb{Z}^n$:
$\sum_{k \in \mathbb{Z}^n} (1 + |k|_1)^{-2n} < \infty$. -/
theorem summable_inv_one_add_latLen_pow (n : ℕ) :
    Summable fun k : Fin n → ℤ ↦ ((1 + (latLen k : ℝ)) ^ (2 * n))⁻¹ := by
  refine (summable_prod_inv_one_add_sq n).of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_
  have hpow : ((1 + (latLen k : ℝ)) ^ (2 * n))⁻¹ =
      ∏ _a : Fin n, ((1 + (latLen k : ℝ)) ^ 2)⁻¹ := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow, ← pow_mul]
  rw [hpow]
  gcongr with a _
  exact natAbs_le_latLen k a

end LatticeWeights

/-! ### Section 2: `SmoothTorus n θ`, Moyal Product, and `SmoothTraceAlg` -/

section SmoothTorusAlgebra

/-- Antisymmetrized bilinear form $\langle k, l \rangle_\theta =
\sum_{a, b} k_a \frac{\theta_{ab} - \theta_{ba}}{2} l_b$ on $\mathbb{Z}^n$. -/
noncomputable def skewForm {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℝ) (k l : Fin n → ℤ) : ℝ :=
  ∑ a : Fin n, ∑ b : Fin n, (k a : ℝ) * ((θ a b - θ b a) / 2) * (l b : ℝ)

lemma skewForm_eq_of_isAlternating {n : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ}
    (hθ : θ.IsAlternating) (k l : Fin n → ℤ) :
    skewForm θ k l = ∑ a : Fin n, ∑ b : Fin n, (k a : ℝ) * θ a b * (l b : ℝ) := by
  simp only [skewForm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [hθ.apply_symm b a]; ring

lemma skewForm_skew {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℝ) (k l : Fin n → ℤ) :
    skewForm θ l k = -skewForm θ k l := by
  simp only [skewForm, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

lemma skewForm_self {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℝ) (k : Fin n → ℤ) :
    skewForm θ k k = 0 := by
  have h := skewForm_skew θ k k
  linarith

lemma skewForm_zero_left {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℝ) (l : Fin n → ℤ) :
    skewForm θ 0 l = 0 := by
  simp [skewForm]

lemma skewForm_zero_right {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℝ) (k : Fin n → ℤ) :
    skewForm θ k 0 = 0 := by
  simp [skewForm]

lemma skewForm_add_left {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℝ) (k₁ k₂ l : Fin n → ℤ) :
    skewForm θ (k₁ + k₂) l = skewForm θ k₁ l + skewForm θ k₂ l := by
  simp only [skewForm, Pi.add_apply, Int.cast_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

lemma skewForm_add_right {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℝ) (k l₁ l₂ : Fin n → ℤ) :
    skewForm θ k (l₁ + l₂) = skewForm θ k l₁ + skewForm θ k l₂ := by
  simp only [skewForm, Pi.add_apply, Int.cast_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

lemma skewForm_neg_left {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℝ) (k l : Fin n → ℤ) :
    skewForm θ (-k) l = -skewForm θ k l := by
  simp only [skewForm, Pi.neg_apply, Int.cast_neg, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

lemma skewForm_neg_right {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℝ) (k l : Fin n → ℤ) :
    skewForm θ k (-l) = -skewForm θ k l := by
  simp only [skewForm, Pi.neg_apply, Int.cast_neg, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

lemma skewForm_sub_left {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℝ) (k₁ k₂ l : Fin n → ℤ) :
    skewForm θ (k₁ - k₂) l = skewForm θ k₁ l - skewForm θ k₂ l := by
  rw [sub_eq_add_neg, skewForm_add_left, skewForm_neg_left, sub_eq_add_neg]

lemma skewForm_sub_right {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℝ) (k l₁ l₂ : Fin n → ℤ) :
    skewForm θ k (l₁ - l₂) = skewForm θ k l₁ - skewForm θ k l₂ := by
  rw [sub_eq_add_neg, skewForm_add_right, skewForm_neg_right, sub_eq_add_neg]

lemma skewForm_smul {n : ℕ} (t : ℝ) (θ : Matrix (Fin n) (Fin n) ℝ) (k l : Fin n → ℤ) :
    skewForm (t • θ) k l = t * skewForm θ k l := by
  simp only [skewForm, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

/-- Moyal phase factor $\exp(\pi i \langle k, l \rangle_\theta)$ for the twisted convolution
product on `SmoothTorus n θ`. -/
noncomputable def moyalPhase {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℝ) (k l : Fin n → ℤ) : ℂ :=
  Complex.exp ((Real.pi : ℂ) * Complex.I * (skewForm θ k l : ℂ))

lemma moyalPhase_def {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℝ) (k l : Fin n → ℤ) :
    moyalPhase θ k l = Complex.exp ((Real.pi : ℂ) * Complex.I * (skewForm θ k l : ℂ)) := rfl

lemma norm_moyalPhase {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℝ) (k l : Fin n → ℤ) :
    ‖moyalPhase θ k l‖ = 1 := by
  rw [moyalPhase_def,
    show (Real.pi : ℂ) * Complex.I * (skewForm θ k l : ℂ) =
      (((Real.pi * skewForm θ k l : ℝ) : ℂ) * Complex.I) by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

@[simp] lemma moyalPhase_zero_left {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℝ) (l : Fin n → ℤ) :
    moyalPhase θ 0 l = 1 := by
  simp [moyalPhase, skewForm_zero_left]

@[simp] lemma moyalPhase_zero_right {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℝ) (k : Fin n → ℤ) :
    moyalPhase θ k 0 = 1 := by
  simp [moyalPhase, skewForm_zero_right]

@[simp] lemma moyalPhase_self {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℝ) (k : Fin n → ℤ) :
    moyalPhase θ k k = 1 := by
  simp [moyalPhase, skewForm_self]

@[simp] lemma moyalPhase_neg_right_self {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℝ) (k : Fin n → ℤ) :
    moyalPhase θ k (-k) = 1 := by
  simp [moyalPhase, skewForm_neg_right, skewForm_self]

lemma moyalPhase_add_left {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℝ) (k₁ k₂ l : Fin n → ℤ) :
    moyalPhase θ (k₁ + k₂) l = moyalPhase θ k₁ l * moyalPhase θ k₂ l := by
  rw [moyalPhase_def, moyalPhase_def, moyalPhase_def, ← Complex.exp_add, skewForm_add_left]
  congr 1; push_cast; ring

lemma moyalPhase_add_right {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℝ) (k l₁ l₂ : Fin n → ℤ) :
    moyalPhase θ k (l₁ + l₂) = moyalPhase θ k l₁ * moyalPhase θ k l₂ := by
  rw [moyalPhase_def, moyalPhase_def, moyalPhase_def, ← Complex.exp_add, skewForm_add_right]
  congr 1; push_cast; ring

lemma star_moyalPhase {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℝ) (k l : Fin n → ℤ) :
    star (moyalPhase θ k l) = moyalPhase θ l k := by
  rw [moyalPhase_def, moyalPhase_def, Complex.star_def, ← Complex.exp_conj, skewForm_skew]
  congr 1
  simp [Complex.conj_ofReal]

/-- The Schwartz smooth noncommutative torus $\mathcal{A}_\theta^\infty$ at skew parameter
$\theta \in M_n(\mathbb{R})$, consisting of rapidly decaying complex Fourier series on
$\mathbb{Z}^n$ equipped with the Moyal twisted convolution product. -/
@[ext]
structure SmoothTorus (n : ℕ) (θ : Matrix (Fin n) (Fin n) ℝ) : Type where
  /-- Fourier coefficient at lattice point $k \in \mathbb{Z}^n$. -/
  coeff : (Fin n → ℤ) → ℂ
  /-- Rapid decay: $\sum_k (1 + |k|_1)^d \|c_k\| < \infty$ for every $d \in \mathbb{N}$. -/
  summable_weight : ∀ d : ℕ, Summable fun k : Fin n → ℤ ↦ (1 + (latLen k : ℝ)) ^ d * ‖coeff k‖

namespace SmoothTorus

variable {n : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ}

/-- Construct an element of `SmoothTorus n θ` from polynomial decay bounds at every order. -/
noncomputable def ofBound (c : (Fin n → ℤ) → ℂ)
    (h : ∀ d : ℕ, ∃ C : ℝ, ∀ k : Fin n → ℤ, (1 + (latLen k : ℝ)) ^ d * ‖c k‖ ≤ C) :
    SmoothTorus n θ where
  coeff := c
  summable_weight d := by
    obtain ⟨C, hC⟩ := h (d + 2 * n)
    refine ((summable_inv_one_add_latLen_pow n).mul_left (max C 0)).of_nonneg_of_le
      (fun k ↦ by positivity) fun k ↦ ?_
    have hpos : (0 : ℝ) < (1 + (latLen k : ℝ)) ^ (2 * n) := by positivity
    have hbound : (1 + (latLen k : ℝ)) ^ (d + 2 * n) * ‖c k‖ ≤ max C 0 :=
      (hC k).trans (le_max_left C 0)
    rw [pow_add, mul_assoc, mul_comm ((1 + (latLen k : ℝ)) ^ (2 * n)), ← mul_assoc] at hbound
    calc (1 + (latLen k : ℝ)) ^ d * ‖c k‖
        = ((1 + (latLen k : ℝ)) ^ d * ‖c k‖ * (1 + (latLen k : ℝ)) ^ (2 * n)) *
            ((1 + (latLen k : ℝ)) ^ (2 * n))⁻¹ := by
          rw [mul_inv_cancel_right₀ hpos.ne']
      _ ≤ max C 0 * ((1 + (latLen k : ℝ)) ^ (2 * n))⁻¹ :=
          mul_le_mul_of_nonneg_right hbound (by positivity)

/-- Weighted $\ell^1$ Schwartz seminorm $\|f\|_d = \sum_k (1 + |k|_1)^d \|f_k\|$. -/
noncomputable def wNorm (d : ℕ) (f : SmoothTorus n θ) : ℝ :=
  ∑' k : Fin n → ℤ, (1 + (latLen k : ℝ)) ^ d * ‖f.coeff k‖

/-- Plain $\ell^1$ norm $\|f\|_{\ell^1} = \sum_k \|f_k\|$. -/
noncomputable def l1Norm (f : SmoothTorus n θ) : ℝ :=
  f.wNorm 0

lemma l1Norm_eq_tsum (f : SmoothTorus n θ) :
    f.l1Norm = ∑' k : Fin n → ℤ, ‖f.coeff k‖ := by
  simp [l1Norm, wNorm]

lemma summable_norm_coeff (f : SmoothTorus n θ) :
    Summable fun k : Fin n → ℤ ↦ ‖f.coeff k‖ := by
  simpa using f.summable_weight 0

lemma wNorm_nonneg (d : ℕ) (f : SmoothTorus n θ) : 0 ≤ f.wNorm d :=
  tsum_nonneg fun _ ↦ by positivity

lemma l1Norm_nonneg (f : SmoothTorus n θ) : 0 ≤ f.l1Norm :=
  f.wNorm_nonneg 0

lemma weight_mul_norm_coeff_le_wNorm (d : ℕ) (f : SmoothTorus n θ) (k : Fin n → ℤ) :
    (1 + (latLen k : ℝ)) ^ d * ‖f.coeff k‖ ≤ f.wNorm d :=
  (f.summable_weight d).le_tsum k (fun _ _ ↦ by positivity)

lemma norm_coeff_le_l1Norm (f : SmoothTorus n θ) (k : Fin n → ℤ) :
    ‖f.coeff k‖ ≤ f.l1Norm := by
  simpa [l1Norm] using f.weight_mul_norm_coeff_le_wNorm 0 k

lemma wNorm_mono {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) (f : SmoothTorus n θ) :
    f.wNorm d₁ ≤ f.wNorm d₂ :=
  (f.summable_weight d₁).tsum_le_tsum
    (fun k ↦ mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (one_le_one_add_latLen k) h) (norm_nonneg _))
    (f.summable_weight d₂)

/-- Zero element of `SmoothTorus n θ` with identically zero Fourier coefficients. -/
instance instZero : Zero (SmoothTorus n θ) where
  zero := ⟨0, fun _ ↦ by simp⟩

@[simp] lemma zero_coeff (k : Fin n → ℤ) : (0 : SmoothTorus n θ).coeff k = 0 := rfl

@[simp] lemma wNorm_zero (d : ℕ) : (0 : SmoothTorus n θ).wNorm d = 0 := by
  simp [wNorm]

@[simp] lemma l1Norm_zero : (0 : SmoothTorus n θ).l1Norm = 0 := wNorm_zero 0

/-- Coefficientwise addition on `SmoothTorus n θ`. -/
instance instAdd : Add (SmoothTorus n θ) where
  add f g :=
    ⟨fun k ↦ f.coeff k + g.coeff k, fun d ↦
      ((f.summable_weight d).add (g.summable_weight d)).of_nonneg_of_le
        (fun _ ↦ by positivity)
        (fun k ↦ by
          calc (1 + (latLen k : ℝ)) ^ d * ‖f.coeff k + g.coeff k‖
              ≤ (1 + (latLen k : ℝ)) ^ d * (‖f.coeff k‖ + ‖g.coeff k‖) :=
                mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
            _ = (1 + (latLen k : ℝ)) ^ d * ‖f.coeff k‖ +
                  (1 + (latLen k : ℝ)) ^ d * ‖g.coeff k‖ := mul_add _ _ _)⟩

@[simp] lemma add_coeff (f g : SmoothTorus n θ) (k : Fin n → ℤ) :
    (f + g).coeff k = f.coeff k + g.coeff k := rfl

/-- Triangle inequality for the weighted Schwartz seminorm `wNorm d`. -/
lemma wNorm_add_le (d : ℕ) (f g : SmoothTorus n θ) :
    (f + g).wNorm d ≤ f.wNorm d + g.wNorm d := by
  rw [wNorm, wNorm, wNorm, ← (f.summable_weight d).tsum_add (g.summable_weight d)]
  refine ((f + g).summable_weight d).tsum_le_tsum (fun k ↦ ?_)
    ((f.summable_weight d).add (g.summable_weight d))
  calc (1 + (latLen k : ℝ)) ^ d * ‖f.coeff k + g.coeff k‖
      ≤ (1 + (latLen k : ℝ)) ^ d * (‖f.coeff k‖ + ‖g.coeff k‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
    _ = (1 + (latLen k : ℝ)) ^ d * ‖f.coeff k‖ + (1 + (latLen k : ℝ)) ^ d * ‖g.coeff k‖ :=
        mul_add _ _ _

/-- Coefficientwise negation on `SmoothTorus n θ`. -/
instance instNeg : Neg (SmoothTorus n θ) where
  neg f := ⟨fun k ↦ -f.coeff k, fun d ↦ by simpa using f.summable_weight d⟩

@[simp] lemma neg_coeff (f : SmoothTorus n θ) (k : Fin n → ℤ) :
    (-f).coeff k = -f.coeff k := rfl

@[simp] lemma wNorm_neg (d : ℕ) (f : SmoothTorus n θ) : (-f).wNorm d = f.wNorm d := by
  simp [wNorm]

/-- Coefficientwise subtraction on `SmoothTorus n θ`. -/
instance instSub : Sub (SmoothTorus n θ) where
  sub f g := f + -g

@[simp] lemma sub_coeff (f g : SmoothTorus n θ) (k : Fin n → ℤ) :
    (f - g).coeff k = f.coeff k - g.coeff k := by
  change f.coeff k + -g.coeff k = _; rw [sub_eq_add_neg]

/-- Additive commutative group structure on `SmoothTorus n θ`. -/
instance instAddCommGroup : AddCommGroup (SmoothTorus n θ) where
  add_assoc a b c := by ext k; simp [add_assoc]
  zero_add a := by ext k; simp
  add_zero a := by ext k; simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext k; simp
  add_comm a b := by ext k; simp [add_comm]
  sub_eq_add_neg _ _ := rfl

lemma sum_coeff {ι : Type*} (s : Finset ι) (f : ι → SmoothTorus n θ) (k : Fin n → ℤ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t ha ih => rw [Finset.sum_cons, Finset.sum_cons, add_coeff, ih]

/-- Complex scalar multiplication on `SmoothTorus n θ`. -/
instance instSMul : SMul ℂ (SmoothTorus n θ) where
  smul c f :=
    ⟨fun k ↦ c * f.coeff k, fun d ↦ by
      have h := (f.summable_weight d).mul_left ‖c‖
      refine h.congr fun k ↦ ?_
      rw [norm_mul]; ring⟩

@[simp] lemma smul_coeff (c : ℂ) (f : SmoothTorus n θ) (k : Fin n → ℤ) :
    (c • f).coeff k = c * f.coeff k := rfl

/-- Homogeneity of the weighted Schwartz seminorm `wNorm d` under scalar multiplication. -/
lemma wNorm_smul (d : ℕ) (c : ℂ) (f : SmoothTorus n θ) :
    (c • f).wNorm d = ‖c‖ * f.wNorm d := by
  rw [wNorm, wNorm, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rw [smul_coeff, norm_mul]; ring

/-- Complex vector space structure on `SmoothTorus n θ`. -/
instance instModule : Module ℂ (SmoothTorus n θ) where
  one_smul f := by ext k; simp
  mul_smul c₁ c₂ f := by ext k; simp [mul_assoc]
  smul_zero c := by ext k; simp
  smul_add c f g := by ext k; simp [mul_add]
  add_smul c₁ c₂ f := by ext k; simp [add_mul]
  zero_smul f := by ext k; simp

/-- Multiplicative unit of `SmoothTorus n θ`, supported at the origin $0 \in \mathbb{Z}^n$. -/
instance instOne : One (SmoothTorus n θ) where
  one := ⟨fun k ↦ if k = 0 then 1 else 0, fun d ↦
    summable_of_ne_finset_zero (s := {0}) fun k hk ↦ by
      have hne : k ≠ 0 := by simpa using hk
      simp [hne]⟩

@[simp] lemma one_coeff (k : Fin n → ℤ) :
    (1 : SmoothTorus n θ).coeff k = if k = 0 then 1 else 0 := rfl

/-- Non-vacuity witness showing `SmoothTorus n θ` is nontrivial ($0 \ne 1$). -/
instance instNontrivial : Nontrivial (SmoothTorus n θ) :=
  ⟨⟨0, 1, fun h ↦ by simpa using congrArg (fun f ↦ f.coeff 0) h⟩⟩

lemma summable_moyalTerm (f g : SmoothTorus n θ) (k : Fin n → ℤ) :
    Summable fun j : Fin n → ℤ ↦ ‖moyalPhase θ j (k - j) * f.coeff j * g.coeff (k - j)‖ := by
  refine (f.summable_norm_coeff.mul_right g.l1Norm).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    fun j ↦ ?_
  rw [norm_mul, norm_mul, norm_moyalPhase, one_mul]
  exact mul_le_mul_of_nonneg_left (g.norm_coeff_le_l1Norm (k - j)) (norm_nonneg _)

lemma summable_moyalTerm_weight (d : ℕ) (f g : SmoothTorus n θ) :
    Summable fun p : (Fin n → ℤ) × (Fin n → ℤ) ↦
      (1 + (latLen p.1 : ℝ)) ^ d * ‖moyalPhase θ p.2 (p.1 - p.2) * f.coeff p.2 *
        g.coeff (p.1 - p.2)‖ := by
  let e : ((Fin n → ℤ) × (Fin n → ℤ)) ≃ ((Fin n → ℤ) × (Fin n → ℤ)) :=
    { toFun := fun p ↦ (p.1 + p.2, p.1)
      invFun := fun p ↦ (p.2, p.1 - p.2)
      left_inv := fun ⟨a, b⟩ ↦ Prod.ext rfl (add_sub_cancel_left a b)
      right_inv := fun ⟨k, j⟩ ↦ Prod.ext (add_sub_cancel j k) rfl }
  rw [← e.summable_iff]
  have hprod : Summable fun p : (Fin n → ℤ) × (Fin n → ℤ) ↦
      ((1 + (latLen p.1 : ℝ)) ^ d * ‖f.coeff p.1‖) *
        ((1 + (latLen p.2 : ℝ)) ^ d * ‖g.coeff p.2‖) :=
    Summable.mul_of_nonneg (f.summable_weight d) (g.summable_weight d)
      (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  change Summable fun p : (Fin n → ℤ) × (Fin n → ℤ) ↦
    (1 + (latLen (p.1 + p.2) : ℝ)) ^ d *
      ‖moyalPhase θ p.1 (p.1 + p.2 - p.1) * f.coeff p.1 * g.coeff (p.1 + p.2 - p.1)‖
  refine hprod.of_nonneg_of_le (fun _ ↦ by positivity) fun ⟨a, b⟩ ↦ ?_
  change (1 + (latLen (a + b) : ℝ)) ^ d *
      ‖moyalPhase θ a (a + b - a) * f.coeff a * g.coeff (a + b - a)‖ ≤ _
  rw [add_sub_cancel_left, norm_mul, norm_mul, norm_moyalPhase, one_mul]
  calc (1 + (latLen (a + b) : ℝ)) ^ d * (‖f.coeff a‖ * ‖g.coeff b‖)
      ≤ ((1 + (latLen a : ℝ)) ^ d * (1 + (latLen b : ℝ)) ^ d) *
          (‖f.coeff a‖ * ‖g.coeff b‖) :=
        mul_le_mul_of_nonneg_right (one_add_latLen_pow_add_le d a b) (by positivity)
    _ = ((1 + (latLen a : ℝ)) ^ d * ‖f.coeff a‖) *
          ((1 + (latLen b : ℝ)) ^ d * ‖g.coeff b‖) := by ring

/-- Moyal twisted convolution product on `SmoothTorus n θ`. -/
noncomputable instance instMul : Mul (SmoothTorus n θ) where
  mul f g :=
    ⟨fun k ↦ ∑' j : Fin n → ℤ, moyalPhase θ j (k - j) * f.coeff j * g.coeff (k - j), fun d ↦ by
      have hprod := (summable_prod_of_nonneg fun _ ↦ by positivity).mp
        (summable_moyalTerm_weight d f g)
      refine hprod.2.of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_
      calc (1 + (latLen k : ℝ)) ^ d *
              ‖∑' j : Fin n → ℤ, moyalPhase θ j (k - j) * f.coeff j * g.coeff (k - j)‖
          ≤ (1 + (latLen k : ℝ)) ^ d *
              ∑' j : Fin n → ℤ, ‖moyalPhase θ j (k - j) * f.coeff j * g.coeff (k - j)‖ :=
            mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm (summable_moyalTerm f g k))
              (by positivity)
        _ = ∑' j : Fin n → ℤ, (1 + (latLen k : ℝ)) ^ d *
              ‖moyalPhase θ j (k - j) * f.coeff j * g.coeff (k - j)‖ := tsum_mul_left.symm⟩

lemma mul_coeff (f g : SmoothTorus n θ) (k : Fin n → ℤ) :
    (f * g).coeff k = ∑' j : Fin n → ℤ, moyalPhase θ j (k - j) * f.coeff j * g.coeff (k - j) :=
  rfl

/-- Submultiplicativity of the weighted Schwartz seminorm `wNorm d` under Moyal multiplication. -/
lemma wNorm_mul_le (d : ℕ) (f g : SmoothTorus n θ) :
    (f * g).wNorm d ≤ f.wNorm d * g.wNorm d := by
  have hprod := summable_moyalTerm_weight d f g
  have hiter := (summable_prod_of_nonneg fun _ ↦ by positivity).mp hprod
  let e : ((Fin n → ℤ) × (Fin n → ℤ)) ≃ ((Fin n → ℤ) × (Fin n → ℤ)) :=
    { toFun := fun p ↦ (p.1 + p.2, p.1)
      invFun := fun p ↦ (p.2, p.1 - p.2)
      left_inv := fun ⟨a, b⟩ ↦ Prod.ext rfl (add_sub_cancel_left a b)
      right_inv := fun ⟨k, j⟩ ↦ Prod.ext (add_sub_cancel j k) rfl }
  have hsum_fg : Summable fun p : (Fin n → ℤ) × (Fin n → ℤ) ↦
      ((1 + (latLen p.1 : ℝ)) ^ d * ‖f.coeff p.1‖) *
        ((1 + (latLen p.2 : ℝ)) ^ d * ‖g.coeff p.2‖) :=
    Summable.mul_of_nonneg (f.summable_weight d) (g.summable_weight d)
      (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  calc (f * g).wNorm d
      ≤ ∑' k : Fin n → ℤ, ∑' j : Fin n → ℤ, (1 + (latLen k : ℝ)) ^ d *
          ‖moyalPhase θ j (k - j) * f.coeff j * g.coeff (k - j)‖ := by
        refine ((f * g).summable_weight d).tsum_le_tsum (fun k ↦ ?_) hiter.2
        calc (1 + (latLen k : ℝ)) ^ d *
                ‖∑' j : Fin n → ℤ, moyalPhase θ j (k - j) * f.coeff j * g.coeff (k - j)‖
            ≤ (1 + (latLen k : ℝ)) ^ d *
                ∑' j : Fin n → ℤ, ‖moyalPhase θ j (k - j) * f.coeff j * g.coeff (k - j)‖ :=
              mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm (summable_moyalTerm f g k))
                (by positivity)
          _ = ∑' j : Fin n → ℤ, (1 + (latLen k : ℝ)) ^ d *
                ‖moyalPhase θ j (k - j) * f.coeff j * g.coeff (k - j)‖ := tsum_mul_left.symm
    _ = ∑' p : (Fin n → ℤ) × (Fin n → ℤ), (1 + (latLen p.1 : ℝ)) ^ d *
          ‖moyalPhase θ p.2 (p.1 - p.2) * f.coeff p.2 * g.coeff (p.1 - p.2)‖ :=
        (hprod.tsum_prod).symm
    _ = ∑' p : (Fin n → ℤ) × (Fin n → ℤ), (1 + (latLen (p.1 + p.2) : ℝ)) ^ d *
          ‖moyalPhase θ p.1 p.2 * f.coeff p.1 * g.coeff p.2‖ := by
        rw [← e.tsum_eq]
        refine tsum_congr fun ⟨a, b⟩ ↦ by simp [e]
    _ ≤ ∑' p : (Fin n → ℤ) × (Fin n → ℤ),
          ((1 + (latLen p.1 : ℝ)) ^ d * ‖f.coeff p.1‖) *
            ((1 + (latLen p.2 : ℝ)) ^ d * ‖g.coeff p.2‖) := by
        refine (e.summable_iff.mpr hprod |>.congr fun ⟨a, b⟩ ↦ by simp [e]).tsum_le_tsum
          (fun ⟨a, b⟩ ↦ ?_) hsum_fg
        rw [norm_mul, norm_mul, norm_moyalPhase, one_mul]
        calc (1 + (latLen (a + b) : ℝ)) ^ d * (‖f.coeff a‖ * ‖g.coeff b‖)
            ≤ ((1 + (latLen a : ℝ)) ^ d * (1 + (latLen b : ℝ)) ^ d) *
                (‖f.coeff a‖ * ‖g.coeff b‖) :=
              mul_le_mul_of_nonneg_right (one_add_latLen_pow_add_le d a b) (by positivity)
          _ = ((1 + (latLen a : ℝ)) ^ d * ‖f.coeff a‖) *
                ((1 + (latLen b : ℝ)) ^ d * ‖g.coeff b‖) := by ring
    _ = f.wNorm d * g.wNorm d := by
        have hf_norm : Summable fun k ↦ ‖(1 + (latLen k : ℝ)) ^ d * ‖f.coeff k‖‖ :=
          (f.summable_weight d).congr fun k ↦ (Real.norm_of_nonneg (by positivity)).symm
        have hg_norm : Summable fun k ↦ ‖(1 + (latLen k : ℝ)) ^ d * ‖g.coeff k‖‖ :=
          (g.summable_weight d).congr fun k ↦ (Real.norm_of_nonneg (by positivity)).symm
        rw [wNorm, wNorm, tsum_mul_tsum_of_summable_norm hf_norm hg_norm]

/-- Submultiplicativity of the plain $\ell^1$ norm `l1Norm` under Moyal multiplication. -/
lemma l1Norm_mul_le (f g : SmoothTorus n θ) :
    (f * g).l1Norm ≤ f.l1Norm * g.l1Norm :=
  wNorm_mul_le 0 f g

/-- Unital associative ring structure on `SmoothTorus n θ` under Moyal multiplication. -/
noncomputable instance instRing : Ring (SmoothTorus n θ) where
  left_distrib a b c := by
    ext k
    simp only [mul_coeff, add_coeff, mul_add]
    exact ((summable_moyalTerm a b k).of_norm.tsum_add
      (summable_moyalTerm a c k).of_norm).symm ▸ rfl
  right_distrib a b c := by
    ext k
    simp only [mul_coeff, add_coeff, mul_add, add_mul]
    exact ((summable_moyalTerm a c k).of_norm.tsum_add
      (summable_moyalTerm b c k).of_norm).symm ▸ rfl
  zero_mul a := by ext k; simp [mul_coeff]
  mul_zero a := by ext k; simp [mul_coeff]
  one_mul a := by
    ext k
    rw [mul_coeff, tsum_eq_single (0 : Fin n → ℤ)]
    · simp
    · intro j hj; simp [hj]
  mul_one a := by
    ext k
    rw [mul_coeff, tsum_eq_single k]
    · simp
    · intro j hj
      have hne : k - j ≠ 0 := sub_ne_zero.mpr (Ne.symm hj)
      simp [hne]
  mul_assoc a b c := by
    ext k
    let F : (Fin n → ℤ) × (Fin n → ℤ) → ℂ := fun p ↦
      moyalPhase θ p.1 p.2 * moyalPhase θ (p.1 + p.2) (k - (p.1 + p.2)) *
        a.coeff p.1 * b.coeff p.2 * c.coeff (k - (p.1 + p.2))
    have hF_norm : Summable fun p ↦ ‖F p‖ := by
      have hprod : Summable fun p : (Fin n → ℤ) × (Fin n → ℤ) ↦
          (‖a.coeff p.1‖ * ‖b.coeff p.2‖) * c.l1Norm :=
        (Summable.mul_of_nonneg a.summable_norm_coeff b.summable_norm_coeff
          (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)).mul_right c.l1Norm
      refine hprod.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun ⟨x, y⟩ ↦ ?_
      dsimp only [F]
      simp only [norm_mul, norm_moyalPhase, one_mul]
      exact mul_le_mul_of_nonneg_left (c.norm_coeff_le_l1Norm _) (by positivity)
    have hF : Summable F := hF_norm.of_norm
    let eL : ((Fin n → ℤ) × (Fin n → ℤ)) ≃ ((Fin n → ℤ) × (Fin n → ℤ)) :=
      { toFun := fun p ↦ (p.2, p.1 - p.2)
        invFun := fun p ↦ (p.1 + p.2, p.1)
        left_inv := fun ⟨u, v⟩ ↦ Prod.ext (add_sub_cancel v u) rfl
        right_inv := fun ⟨x, y⟩ ↦ Prod.ext rfl (add_sub_cancel_left x y) }
    have hLHS : ((a * b) * c).coeff k = ∑' p, F p := by
      have hFe : Summable (fun p ↦ F (eL p)) := eL.summable_iff.mpr hF
      rw [← eL.tsum_eq F, hFe.tsum_prod, mul_coeff]
      refine tsum_congr fun u ↦ ?_
      rw [mul_coeff, ← tsum_mul_left, ← tsum_mul_right]
      refine tsum_congr fun v ↦ ?_
      have hsum : v + (u - v) = u := add_sub_cancel v u
      simp only [F, eL, Equiv.coe_fn_mk]
      rw [hsum]; ring
    have hRHS : (a * (b * c)).coeff k = ∑' p, F p := by
      rw [hF.tsum_prod, mul_coeff]
      refine tsum_congr fun x ↦ ?_
      rw [mul_coeff, ← tsum_mul_left]
      refine tsum_congr fun y ↦ ?_
      have hph : moyalPhase θ x (k - x) * moyalPhase θ y (k - (x + y)) =
          moyalPhase θ x y * moyalPhase θ (x + y) (k - (x + y)) := by
        have hkx : k - x = y + (k - (x + y)) := by abel
        rw [hkx, moyalPhase_add_right, moyalPhase_add_left]
        ring
      have hkxy : k - x - y = k - (x + y) := by abel
      dsimp only [F]
      rw [hkxy]
      calc moyalPhase θ x (k - x) * a.coeff x *
              (moyalPhase θ y (k - (x + y)) * b.coeff y * c.coeff (k - (x + y)))
          = (moyalPhase θ x (k - x) * moyalPhase θ y (k - (x + y))) *
              (a.coeff x * b.coeff y * c.coeff (k - (x + y))) := by ring
        _ = (moyalPhase θ x y * moyalPhase θ (x + y) (k - (x + y))) *
              (a.coeff x * b.coeff y * c.coeff (k - (x + y))) := by rw [hph]
        _ = _ := by ring
    exact hLHS.trans hRHS.symm

/-- Complex algebra structure on `SmoothTorus n θ`. -/
noncomputable instance instAlgebra : Algebra ℂ (SmoothTorus n θ) :=
  Algebra.ofModule
    (fun c f g ↦ by
      ext k
      simp only [mul_coeff, smul_coeff, ← tsum_mul_left]
      refine tsum_congr fun j ↦ by ring)
    (fun c f g ↦ by
      ext k
      simp only [mul_coeff, smul_coeff, ← tsum_mul_left]
      refine tsum_congr fun j ↦ by ring)

@[simp] lemma algebraMap_coeff (c : ℂ) (k : Fin n → ℤ) :
    (algebraMap ℂ (SmoothTorus n θ) c).coeff k = if k = 0 then c else 0 := by
  rw [Algebra.algebraMap_eq_smul_one, smul_coeff, one_coeff]
  split_ifs <;> simp

/-- Involution on `SmoothTorus n θ` sending Fourier coefficient $f_k$ to $\overline{f_{-k}}$. -/
instance instStar : Star (SmoothTorus n θ) where
  star f :=
    ⟨fun k ↦ star (f.coeff (-k)), fun d ↦ by
      let e : (Fin n → ℤ) ≃ (Fin n → ℤ) := Equiv.neg _
      rw [← e.summable_iff]
      refine (f.summable_weight d).congr fun k ↦ ?_
      simp [e]⟩

@[simp] lemma star_coeff (f : SmoothTorus n θ) (k : Fin n → ℤ) :
    (star f).coeff k = star (f.coeff (-k)) := rfl

@[simp] lemma wNorm_star (d : ℕ) (f : SmoothTorus n θ) :
    (star f).wNorm d = f.wNorm d := by
  let e : (Fin n → ℤ) ≃ (Fin n → ℤ) := Equiv.neg _
  rw [wNorm, wNorm, ← e.tsum_eq]
  refine tsum_congr fun k ↦ ?_
  simp [e]

/-- Star ring structure on `SmoothTorus n θ`. -/
instance instStarRing : StarRing (SmoothTorus n θ) where
  star_involutive f := by ext k; simp
  star_mul f g := by
    ext k
    rw [star_coeff, mul_coeff, mul_coeff]
    have hconj : star (∑' j : Fin n → ℤ, moyalPhase θ j (-k - j) * f.coeff j * g.coeff (-k - j)) =
        ∑' j : Fin n → ℤ,
          star (moyalPhase θ j (-k - j) * f.coeff j * g.coeff (-k - j)) :=
      ((summable_moyalTerm f g (-k)).of_norm.hasSum.map
        Complex.conjCLE.toAddMonoidHom Complex.conjCLE.continuous).tsum_eq.symm
    rw [hconj]
    let e : (Fin n → ℤ) ≃ (Fin n → ℤ) :=
      { toFun := fun r ↦ r - k
        invFun := fun j ↦ j + k
        left_inv := fun r ↦ sub_add_cancel r k
        right_inv := fun j ↦ add_sub_cancel_right j k }
    rw [← e.tsum_eq]
    refine tsum_congr fun r ↦ ?_
    change star (moyalPhase θ (r - k) (-k - (r - k)) * f.coeff (r - k) * g.coeff (-k - (r - k))) =
      moyalPhase θ r (k - r) * star (g.coeff (-r)) * star (f.coeff (-(k - r)))
    have h1 : -k - (r - k) = -r := by abel
    have h2 : -(k - r) = r - k := by abel
    have hph : star (moyalPhase θ (r - k) (-r)) = moyalPhase θ r (k - r) := by
      rw [star_moyalPhase, moyalPhase_def, moyalPhase_def]
      congr 2
      have hsk : skewForm θ (-r) (r - k) = skewForm θ r (k - r) := by
        rw [skewForm_neg_left, skewForm_sub_right, skewForm_self, zero_sub, neg_neg,
          skewForm_sub_right, skewForm_self, sub_zero]
      exact congrArg Complex.ofReal hsk
    rw [h1, h2, star_mul, star_mul, hph]
    ring
  star_add f g := by ext k; simp

/-- Compatibility of the involution on `SmoothTorus n θ` with complex scalar multiplication. -/
instance instStarModule : StarModule ℂ (SmoothTorus n θ) where
  star_smul c f := by ext k; simp

/-- Single Fourier mode $e_k \in \mathcal{A}_\theta^\infty$. -/
def basis (k : Fin n → ℤ) : SmoothTorus n θ where
  coeff j := if j = k then 1 else 0
  summable_weight d :=
    summable_of_ne_finset_zero (s := {k}) fun j hj ↦ by
      have hne : j ≠ k := by simpa using hj
      simp [hne]

@[simp] lemma basis_coeff (k j : Fin n → ℤ) :
    (basis (θ := θ) k).coeff j = if j = k then 1 else 0 := rfl

lemma basis_zero : (basis (θ := θ) 0 : SmoothTorus n θ) = 1 := by
  ext j; simp

/-- Moyal multiplication law for single Fourier basis modes. -/
lemma basis_mul_basis (k l : Fin n → ℤ) :
    (basis (θ := θ) k) * (basis (θ := θ) l) = moyalPhase θ k l • basis (k + l) := by
  ext j
  rw [mul_coeff, tsum_eq_single k]
  · simp only [basis_coeff, ↓reduceIte, mul_one, smul_coeff]
    by_cases h : j = k + l
    · subst h; simp
    · have hne : j - k ≠ l := fun heq ↦ h (by rw [← heq]; abel)
      simp [h, hne]
  · intro m hm; simp [hm]

/-- Adjoint of a single Fourier basis mode $e_k^* = e_{-k}$. -/
lemma star_basis (k : Fin n → ℤ) :
    star (basis (θ := θ) k) = basis (-k) := by
  ext j
  simp only [star_coeff, basis_coeff]
  by_cases h : j = -k
  · subst h; simp
  · have hne : -j ≠ k := fun heq ↦ h (by rw [← heq, neg_neg])
    simp [h, hne]

lemma wNorm_basis (d : ℕ) (k : Fin n → ℤ) :
    (basis (θ := θ) k).wNorm d = (1 + (latLen k : ℝ)) ^ d := by
  rw [wNorm, tsum_eq_single k]
  · simp
  · intro j hj; simp [hj]

/-- Trigonometric polynomial constructor from a finitely supported coefficient function. -/
def ofFinsupp (c : (Fin n → ℤ) →₀ ℂ) : SmoothTorus n θ where
  coeff k := c k
  summable_weight d :=
    summable_of_ne_finset_zero (s := c.support) fun k hk ↦ by
      rw [Finsupp.notMem_support_iff.mp hk, norm_zero, mul_zero]

@[simp] lemma ofFinsupp_coeff (c : (Fin n → ℤ) →₀ ℂ) (k : Fin n → ℤ) :
    (ofFinsupp (θ := θ) c).coeff k = c k := rfl

lemma ofFinsupp_eq_sum (c : (Fin n → ℤ) →₀ ℂ) :
    ofFinsupp (θ := θ) c = c.sum fun k z ↦ z • basis k := by
  ext j
  rw [Finsupp.sum, sum_coeff, ofFinsupp_coeff]
  simp only [smul_coeff, basis_coeff, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  split_ifs with hj
  · rfl
  · exact Finsupp.notMem_support_iff.mp hj

/-- Coordinate derivation $\delta_a$ multiplying the $k$-th Fourier mode by $k_a$. -/
noncomputable def deriv (a : Fin n) : SmoothTorus n θ →ₗ[ℂ] SmoothTorus n θ where
  toFun f :=
    ⟨fun k ↦ (k a : ℂ) * f.coeff k, fun d ↦ by
      refine (f.summable_weight (d + 1)).of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_
      rw [norm_mul, Complex.norm_intCast]
      have ha : |(k a : ℝ)| = ((k a).natAbs : ℝ) := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      have hle : ((k a).natAbs : ℝ) ≤ (latLen k : ℝ) := by exact_mod_cast natAbs_le_latLen k a
      have hk1 : |(k a : ℝ)| ≤ 1 + (latLen k : ℝ) := by linarith
      calc (1 + (latLen k : ℝ)) ^ d * (|(k a : ℝ)| * ‖f.coeff k‖)
          ≤ (1 + (latLen k : ℝ)) ^ d * ((1 + (latLen k : ℝ)) * ‖f.coeff k‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hk1 (norm_nonneg _)) (by positivity)
        _ = (1 + (latLen k : ℝ)) ^ (d + 1) * ‖f.coeff k‖ := by rw [pow_succ]; ring⟩
  map_add' f g := by ext k; simp [mul_add]
  map_smul' c f := by
    ext k
    change (k a : ℂ) * (c * f.coeff k) = c * ((k a : ℂ) * f.coeff k)
    ring

@[simp] lemma deriv_coeff (a : Fin n) (f : SmoothTorus n θ) (k : Fin n → ℤ) :
    (deriv a f).coeff k = (k a : ℂ) * f.coeff k := by
  simp [deriv]

/-- Leibniz rule for the coordinate derivation $\delta_a$ under Moyal multiplication. -/
lemma deriv_mul (a : Fin n) (f g : SmoothTorus n θ) :
    deriv a (f * g) = deriv a f * g + f * deriv a g := by
  ext k
  rw [deriv_coeff, mul_coeff, add_coeff, mul_coeff, mul_coeff, ← tsum_mul_left]
  rw [← (summable_moyalTerm (deriv a f) g k).of_norm.tsum_add
    (summable_moyalTerm f (deriv a g) k).of_norm]
  refine tsum_congr fun j ↦ ?_
  simp only [deriv_coeff, Pi.sub_apply, Int.cast_sub]
  ring

/-- Pairwise commutativity of coordinate derivations $\delta_a$ and $\delta_b$. -/
lemma deriv_comm (a b : Fin n) (f : SmoothTorus n θ) :
    deriv a (deriv b f) = deriv b (deriv a f) := by
  ext k; simp only [deriv_coeff]; ring

/-- Skew-adjointness of coordinate derivation $\delta_a$ with respect to the $*$-involution. -/
lemma deriv_star (a : Fin n) (f : SmoothTorus n θ) :
    deriv a (star f) = -star (deriv a f) := by
  ext k
  simp only [deriv_coeff, neg_coeff, star_coeff, Pi.neg_apply, Int.cast_neg, star_mul',
    Complex.star_def, map_neg, map_intCast]
  ring

/-- Canonical trace $\tau(f) = f_0$ on `SmoothTorus n θ`. -/
def tr : SmoothTorus n θ →ₗ[ℂ] ℂ where
  toFun f := f.coeff 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma tr_apply (f : SmoothTorus n θ) : tr f = f.coeff 0 := rfl

/-- Traciality of `SmoothTorus.tr` with respect to Moyal multiplication. -/
lemma tr_mul_comm (f g : SmoothTorus n θ) : tr (f * g) = tr (g * f) := by
  simp only [tr_apply, mul_coeff, zero_sub, moyalPhase_neg_right_self, one_mul]
  let e : (Fin n → ℤ) ≃ (Fin n → ℤ) := Equiv.neg _
  rw [← e.tsum_eq]
  refine tsum_congr fun j ↦ by simp [e, mul_comm]

/-- Closedness of the canonical trace: $\tau(\delta_a f) = 0$. -/
lemma tr_deriv (a : Fin n) (f : SmoothTorus n θ) : tr (deriv a f) = 0 := by
  simp

/-- Canonical differential trace algebra structure on `SmoothTorus n θ`. -/
noncomputable def smoothTraceAlg (n : ℕ) (θ : Matrix (Fin n) (Fin n) ℝ) :
    SmoothTraceAlg n (SmoothTorus n θ) where
  deriv := deriv
  deriv_mul := deriv_mul
  deriv_comm := deriv_comm
  tr := tr
  tr_mul_comm := tr_mul_comm
  tr_deriv := tr_deriv

@[simp] lemma smoothTraceAlg_deriv (a : Fin n) (f : SmoothTorus n θ) :
    (smoothTraceAlg n θ).deriv a f = deriv a f := rfl

@[simp] lemma smoothTraceAlg_tr (f : SmoothTorus n θ) :
    (smoothTraceAlg n θ).tr f = f.coeff 0 := rfl

/-- Iterated single-coordinate derivation $\delta_a^m$ on `SmoothTorus n θ`. -/
noncomputable def derivPow (a : Fin n) : ℕ → SmoothTorus n θ →ₗ[ℂ] SmoothTorus n θ
  | 0 => LinearMap.id
  | m + 1 => (deriv a).comp (derivPow a m)

@[simp] lemma derivPow_zero (a : Fin n) (f : SmoothTorus n θ) :
    derivPow a 0 f = f := rfl

@[simp] lemma derivPow_succ (a : Fin n) (m : ℕ) (f : SmoothTorus n θ) :
    derivPow a (m + 1) f = deriv a (derivPow a m f) := rfl

lemma derivPow_coeff (a : Fin n) : ∀ (m : ℕ) (f : SmoothTorus n θ) (k : Fin n → ℤ),
    (derivPow a m f).coeff k = (k a : ℂ) ^ m * f.coeff k
  | 0, f, k => by simp
  | m + 1, f, k => by
    rw [derivPow_succ, deriv_coeff, derivPow_coeff a m f k, pow_succ', mul_assoc]

/-- Higher-order Leibniz rule for the iterated coordinate derivation $\delta_a^m$. -/
lemma derivPow_mul (a : Fin n) : ∀ (m : ℕ) (f g : SmoothTorus n θ),
    derivPow a m (f * g) =
      ∑ r ∈ Finset.range (m + 1), (m.choose r : ℂ) • (derivPow a r f * derivPow a (m - r) g)
  | 0, f, g => by simp
  | m + 1, f, g => by
    rw [derivPow_succ, derivPow_mul a m f g, map_sum]
    simp_rw [map_smul, deriv_mul, smul_add, Finset.sum_add_distrib]
    have hL : ∑ r ∈ Finset.range (m + 1),
        (m.choose r : ℂ) • (derivPow a (r + 1) f * derivPow a (m - r) g) =
        ∑ r ∈ Finset.range (m + 1),
          (m.choose r : ℂ) • (derivPow a (r + 1) f * derivPow a (m + 1 - (r + 1)) g) := by
      refine Finset.sum_congr rfl fun r _ ↦ by rw [Nat.succ_sub_succ_eq_sub]
    have hsum1 : ∑ r ∈ Finset.range (m + 1),
        (m.choose r : ℂ) • (deriv a (derivPow a r f) * derivPow a (m - r) g) =
        ∑ j ∈ Finset.range (m + 2),
          (if j = 0 then (0 : ℂ) else (m.choose (j - 1) : ℂ)) •
            (derivPow a j f * derivPow a (m + 1 - j) g) := by
      symm
      rw [Finset.sum_range_succ']
      simp only [↓reduceIte, zero_smul, add_zero, Nat.succ_ne_zero, Nat.add_sub_cancel,
        derivPow_succ]
      exact hL.symm
    have hsum2 : ∑ r ∈ Finset.range (m + 1),
        (m.choose r : ℂ) • (derivPow a r f * deriv a (derivPow a (m - r) g)) =
        ∑ j ∈ Finset.range (m + 2),
          (if j = m + 1 then (0 : ℂ) else (m.choose j : ℂ)) •
            (derivPow a j f * derivPow a (m + 1 - j) g) := by
      symm
      rw [Finset.sum_range_succ]
      simp only [↓reduceIte, zero_smul, add_zero]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjm : j < m + 1 := Finset.mem_range.mp hj
      have hne : j ≠ m + 1 := hjm.ne
      have hsub : m + 1 - j = (m - j) + 1 := by omega
      simp only [hne, ↓reduceIte, hsub, derivPow_succ]
    rw [hsum1, hsum2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [← add_smul]
    congr 1
    have hle : j ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    cases j with
    | zero => simp
    | succ r =>
      by_cases hr : r = m
      · subst hr; simp
      · have hne : r + 1 ≠ m + 1 := by omega
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hne,
          Nat.choose_succ_succ, Nat.cast_add]

end SmoothTorus

end SmoothTorusAlgebra

/-! ### Section 3: Weyl Basis and Faithful Embedding into `TorusModel n θ` -/

section WeylEmbedding

private lemma torusPhase_eq_exp (r : ℝ) :
    torusPhase r = Complex.exp (2 * Real.pi * Complex.I * (r : ℂ)) := rfl

private lemma torusMonomial_mul {n : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ}
    (hθ : θ.IsAlternating) (k l : Fin n → ℤ) :
    torusMonomial n θ k * torusMonomial n θ l =
      torusPhase (-∑ a : Fin n, ∑ b : Fin n,
          if a < b then (k b : ℝ) * (l a : ℝ) * θ a b else 0) •
        torusMonomial n θ (k + l) := by
  induction n with
  | zero =>
    have h0 : k + l = 0 := Subsingleton.elim _ _
    have hk : k = 0 := Subsingleton.elim _ _
    have hl : l = 0 := Subsingleton.elim _ _
    rw [h0, hk, hl, torusMonomial_zero]
    simp
  | succ n ih =>
    let θ' := torusSubMat θ
    have hθ' : θ'.IsAlternating := torusSubMat_isAlternating hθ
    let k' : Fin n → ℤ := fun i ↦ k i.castSucc
    let l' : Fin n → ℤ := fun i ↦ l i.castSucc
    rw [torusMonomial_succ, torusMonomial_succ, torusMonomial_succ]
    have hswap :
        ((torusGen (n + 1) θ (Fin.last n) ^ k (Fin.last n) :
            unitary (TorusModel (n + 1) θ)) : TorusModel (n + 1) θ) *
          torusStepIncl θ (torusMonomial n θ' l') =
        torusPhase (∑ i : Fin n, (l' i : ℝ) * ((k (Fin.last n) : ℝ) * θ (Fin.last n) i.castSucc)) •
          (torusStepIncl θ (torusMonomial n θ' l') *
            ((torusGen (n + 1) θ (Fin.last n) ^ k (Fin.last n) :
              unitary (TorusModel (n + 1) θ)) : TorusModel (n + 1) θ)) := by
      rw [torusGen_last_zpow_mul_incl, autPow_torusGauge, torusGauge_monomial, map_smul,
        smul_mul_assoc]
      rfl
    have hstep :
        torusStepIncl θ (torusMonomial n θ' k') * torusStepIncl θ (torusMonomial n θ' l') =
        torusPhase (-∑ i : Fin n, ∑ j : Fin n,
            if i < j then (k' j : ℝ) * (l' i : ℝ) * θ' i j else 0) •
          torusStepIncl θ (torusMonomial n θ' (k' + l')) := by
      rw [← map_mul, ih hθ' k' l', map_smul]
    calc (torusStepIncl θ (torusMonomial n θ' k') *
            ((torusGen (n + 1) θ (Fin.last n) ^ k (Fin.last n) : unitary _) : _)) *
          (torusStepIncl θ (torusMonomial n θ' l') *
            ((torusGen (n + 1) θ (Fin.last n) ^ l (Fin.last n) : unitary _) : _))
        = torusStepIncl θ (torusMonomial n θ' k') *
            (((torusGen (n + 1) θ (Fin.last n) ^ k (Fin.last n) : unitary _) : _) *
              torusStepIncl θ (torusMonomial n θ' l')) *
            ((torusGen (n + 1) θ (Fin.last n) ^ l (Fin.last n) : unitary _) : _) := by
          simp only [mul_assoc]
      _ = torusPhase (∑ i : Fin n,
              (l' i : ℝ) * ((k (Fin.last n) : ℝ) * θ (Fin.last n) i.castSucc)) •
            ((torusStepIncl θ (torusMonomial n θ' k') *
                torusStepIncl θ (torusMonomial n θ' l')) *
              (((torusGen (n + 1) θ (Fin.last n) ^ k (Fin.last n) : unitary _) : _) *
                ((torusGen (n + 1) θ (Fin.last n) ^ l (Fin.last n) : unitary _) : _))) := by
          rw [hswap, mul_smul_comm, smul_mul_assoc]; simp only [mul_assoc]
      _ = torusPhase ((∑ i : Fin n,
              (l' i : ℝ) * ((k (Fin.last n) : ℝ) * θ (Fin.last n) i.castSucc)) +
            (-∑ i : Fin n, ∑ j : Fin n,
              if i < j then (k' j : ℝ) * (l' i : ℝ) * θ' i j else 0)) •
            (torusStepIncl θ (torusMonomial n θ' (k' + l')) *
              ((torusGen (n + 1) θ (Fin.last n) ^ (k (Fin.last n) + l (Fin.last n)) :
                unitary _) : _)) := by
          rw [hstep, smul_mul_assoc, smul_smul, ← torusPhase_add, ← Submonoid.coe_mul, ← zpow_add]
      _ = _ := by
          congr 2
          rw [Fin.sum_univ_castSucc]
          have hlast0 : ∑ b : Fin (n + 1),
              (if Fin.last n < b then (k b : ℝ) * (l (Fin.last n) : ℝ) * θ (Fin.last n) b
                else 0) = 0 :=
            Finset.sum_eq_zero fun b _ ↦ by
              have hnot : ¬(Fin.last n < b) := not_lt.mpr (Fin.le_last b)
              simp [hnot]
          rw [hlast0, add_zero]
          simp_rw [Fin.sum_univ_castSucc]
          rw [Finset.sum_add_distrib, neg_add, add_comm]
          have h1 : ∑ i : Fin n, (l' i : ℝ) * ((k (Fin.last n) : ℝ) * θ (Fin.last n) i.castSucc) =
              -∑ i : Fin n, if i.castSucc < Fin.last n then
                (k (Fin.last n) : ℝ) * (l i.castSucc : ℝ) * θ i.castSucc (Fin.last n) else 0 := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hlt : i.castSucc < Fin.last n := Fin.castSucc_lt_last i
            simp only [hlt, ↓reduceIte, l', hθ.apply_symm (Fin.last n) i.castSucc]
            ring
          have h2 : ∑ i : Fin n, ∑ j : Fin n,
              (if i < j then (k' j : ℝ) * (l' i : ℝ) * θ' i j else 0) =
              ∑ i : Fin n, ∑ j : Fin n, if i.castSucc < j.castSucc then
                (k j.castSucc : ℝ) * (l i.castSucc : ℝ) * θ i.castSucc j.castSucc else 0 := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            have hθ'_eq : θ' i j = θ i.castSucc j.castSucc := rfl
            simp [Fin.castSucc_lt_castSucc_iff, k', l', hθ'_eq]
          rw [h1, h2]

private lemma torusMonomial_star {n : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ}
    (hθ : θ.IsAlternating) (k : Fin n → ℤ) :
    star (torusMonomial n θ k) =
      torusPhase (-∑ a : Fin n, ∑ b : Fin n,
          if a < b then (k a : ℝ) * (k b : ℝ) * θ a b else 0) •
        torusMonomial n θ (-k) := by
  let p : ℂ := torusPhase (-∑ a : Fin n, ∑ b : Fin n,
    if a < b then (k a : ℝ) * (k b : ℝ) * θ a b else 0)
  have hmul : torusMonomial n θ k * (p • torusMonomial n θ (-k)) = 1 := by
    rw [mul_smul_comm, torusMonomial_mul hθ k (-k), add_neg_cancel, torusMonomial_zero,
      smul_smul, ← torusPhase_add]
    have h0 : (-∑ a : Fin n, ∑ b : Fin n, if a < b then (k a : ℝ) * (k b : ℝ) * θ a b else 0) +
        (-∑ a : Fin n, ∑ b : Fin n, if a < b then (k b : ℝ) * ((-k) a : ℝ) * θ a b else 0) = 0 := by
      have hneg : ∑ a : Fin n, ∑ b : Fin n,
          (if a < b then (k b : ℝ) * ((-k) a : ℝ) * θ a b else 0) =
          -∑ a : Fin n, ∑ b : Fin n,
            (if a < b then (k a : ℝ) * (k b : ℝ) * θ a b else 0) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        split_ifs <;> simp [Pi.neg_apply, mul_comm]
      rw [hneg]; ring
    rw [h0, torusPhase_zero, one_smul]
  have hu : star (torusMonomial n θ k) * torusMonomial n θ k = 1 := by
    rw [torusMonomial_def]
    exact Unitary.star_mul_self_of_mem
      (List.ofFn fun j : Fin n ↦ (torusGen n θ j ^ k j : unitary (TorusModel n θ))).prod.2
  calc star (torusMonomial n θ k)
      = star (torusMonomial n θ k) * 1 := (mul_one _).symm
    _ = star (torusMonomial n θ k) * (torusMonomial n θ k * (p • torusMonomial n θ (-k))) := by
        rw [hmul]
    _ = (star (torusMonomial n θ k) * torusMonomial n θ k) * (p • torusMonomial n θ (-k)) := by
        rw [mul_assoc]
    _ = p • torusMonomial n θ (-k) := by rw [hu, one_mul]

/-- Half-phase $\exp(-\pi i \sum_{a < b} k_a k_b \theta_{ab})$ normalizing ordered monomials to
the Weyl basis. -/
noncomputable def weylHalfPhase {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℝ) (k : Fin n → ℤ) : ℂ :=
  Complex.exp (-(Real.pi : ℂ) * Complex.I *
    ((∑ a : Fin n, ∑ b : Fin n, if a < b then (k a : ℝ) * (k b : ℝ) * θ a b else 0 : ℝ) : ℂ))

lemma norm_weylHalfPhase {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℝ) (k : Fin n → ℤ) :
    ‖weylHalfPhase θ k‖ = 1 := by
  let S : ℝ := -(Real.pi * ∑ a : Fin n, ∑ b : Fin n,
    if a < b then (k a : ℝ) * (k b : ℝ) * θ a b else 0)
  have h : -(Real.pi : ℂ) * Complex.I *
      ((∑ a : Fin n, ∑ b : Fin n, if a < b then (k a : ℝ) * (k b : ℝ) * θ a b else 0 : ℝ) : ℂ) =
      (S : ℂ) * Complex.I := by
    simp only [S, Complex.ofReal_neg, Complex.ofReal_mul]
    ring
  rw [weylHalfPhase, h, Complex.norm_exp_ofReal_mul_I]

/-- Weyl-normalized unitary basis $W(k) = e^{-\pi i \sum_{a < b} k_a k_b \theta_{ab}} M(k)$ of
`TorusModel n θ`. -/
noncomputable def weylBasis (n : ℕ) (θ : Matrix (Fin n) (Fin n) ℝ) (k : Fin n → ℤ) :
    TorusModel n θ :=
  weylHalfPhase θ k • torusMonomial n θ k

lemma weylBasis_zero (n : ℕ) (θ : Matrix (Fin n) (Fin n) ℝ) :
    weylBasis n θ 0 = 1 := by
  simp [weylBasis, weylHalfPhase, torusMonomial_zero]

lemma norm_weylBasis_le_one (n : ℕ) (θ : Matrix (Fin n) (Fin n) ℝ) (k : Fin n → ℤ) :
    ‖weylBasis n θ k‖ ≤ 1 := by
  rw [weylBasis, norm_smul, norm_weylHalfPhase, one_mul, torusMonomial_def]
  let u : unitary (TorusModel n θ) :=
    (List.ofFn fun j : Fin n ↦ (torusGen n θ j ^ k j : unitary (TorusModel n θ))).prod
  have h1 : ‖(1 : TorusModel n θ)‖ ≤ 1 := by
    have hs : ‖(1 : TorusModel n θ)‖ * ‖(1 : TorusModel n θ)‖ = ‖(1 : TorusModel n θ)‖ := by
      simpa using (CStarRing.norm_star_mul_self (x := (1 : TorusModel n θ))).symm
    nlinarith [norm_nonneg (1 : TorusModel n θ)]
  have hu : ‖(u : TorusModel n θ)‖ * ‖(u : TorusModel n θ)‖ = ‖(1 : TorusModel n θ)‖ := by
    rw [← CStarRing.norm_star_mul_self, Unitary.star_mul_self_of_mem u.2]
  nlinarith [norm_nonneg (u : TorusModel n θ)]

/-- Moyal multiplication law for the Weyl basis elements of `TorusModel n θ`. -/
lemma weylBasis_mul {n : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ} (hθ : θ.IsAlternating)
    (k l : Fin n → ℤ) :
    weylBasis n θ k * weylBasis n θ l = moyalPhase θ k l • weylBasis n θ (k + l) := by
  rw [weylBasis, weylBasis, weylBasis, smul_mul_smul_comm, torusMonomial_mul hθ k l,
    smul_smul, smul_smul]
  congr 1
  simp only [weylHalfPhase, torusPhase_eq_exp, moyalPhase, ← Complex.exp_add]
  congr 1
  rw [skewForm_eq_of_isAlternating hθ]
  have hsplit : ∑ a : Fin n, ∑ b : Fin n, (k a : ℝ) * θ a b * (l b : ℝ) =
      ∑ a : Fin n, ∑ b : Fin n,
        if a < b then ((k a : ℝ) * (l b : ℝ) - (k b : ℝ) * (l a : ℝ)) * θ a b else 0 := by
    have hdiag : ∀ a : Fin n, (k a : ℝ) * θ a a * (l a : ℝ) = 0 := fun a ↦ by
      rw [hθ.diag_eq_zero a]; ring
    have hgt : ∑ a : Fin n, ∑ b : Fin n,
        (if b < a then (k a : ℝ) * θ a b * (l b : ℝ) else 0) =
        ∑ a : Fin n, ∑ b : Fin n,
          (if a < b then -(k b : ℝ) * (l a : ℝ) * θ a b else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      split_ifs with h
      · rw [hθ.apply_symm b a]; ring
      · rfl
    have hall : ∀ a b : Fin n, (k a : ℝ) * θ a b * (l b : ℝ) =
        (if a < b then (k a : ℝ) * θ a b * (l b : ℝ) else 0) +
        (if b < a then (k a : ℝ) * θ a b * (l b : ℝ) else 0) := fun a b ↦ by
      rcases lt_trichotomy a b with hlt | rfl | hgt'
      · simp [hlt, not_lt.mpr hlt.le]
      · simp [hdiag a]
      · simp [hgt', not_lt.mpr hgt'.le]
    calc ∑ a : Fin n, ∑ b : Fin n, (k a : ℝ) * θ a b * (l b : ℝ)
        = ∑ a : Fin n, ∑ b : Fin n,
            ((if a < b then (k a : ℝ) * θ a b * (l b : ℝ) else 0) +
              (if b < a then (k a : ℝ) * θ a b * (l b : ℝ) else 0)) :=
          Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ hall a b
      _ = (∑ a : Fin n, ∑ b : Fin n, if a < b then (k a : ℝ) * θ a b * (l b : ℝ) else 0) +
            (∑ a : Fin n, ∑ b : Fin n, if b < a then (k a : ℝ) * θ a b * (l b : ℝ) else 0) := by
          simp_rw [Finset.sum_add_distrib]
      _ = _ := by
          rw [hgt, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          split_ifs <;> ring
  have hreal :
      -(∑ a : Fin n, ∑ b : Fin n, if a < b then (k a : ℝ) * (k b : ℝ) * θ a b else 0) +
      -(∑ a : Fin n, ∑ b : Fin n, if a < b then (l a : ℝ) * (l b : ℝ) * θ a b else 0) +
      2 * -(∑ a : Fin n, ∑ b : Fin n, if a < b then (k b : ℝ) * (l a : ℝ) * θ a b else 0) =
      (∑ a : Fin n, ∑ b : Fin n, (k a : ℝ) * θ a b * (l b : ℝ)) +
      -(∑ a : Fin n, ∑ b : Fin n,
          if a < b then ((k + l) a : ℝ) * ((k + l) b : ℝ) * θ a b else 0) := by
    rw [hsplit]
    have hcomb : ∑ a : Fin n, ∑ b : Fin n,
        (if a < b then ((k + l) a : ℝ) * ((k + l) b : ℝ) * θ a b else 0) =
        (∑ a : Fin n, ∑ b : Fin n, if a < b then (k a : ℝ) * (k b : ℝ) * θ a b else 0) +
        (∑ a : Fin n, ∑ b : Fin n, if a < b then (l a : ℝ) * (l b : ℝ) * θ a b else 0) +
        (∑ a : Fin n, ∑ b : Fin n, if a < b then (k a : ℝ) * (l b : ℝ) * θ a b else 0) +
        (∑ a : Fin n, ∑ b : Fin n, if a < b then (k b : ℝ) * (l a : ℝ) * θ a b else 0) := by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      split_ifs
      · simp only [Pi.add_apply, Int.cast_add]; ring
      · ring
    have hdiff : ∑ a : Fin n, ∑ b : Fin n,
        (if a < b then ((k a : ℝ) * (l b : ℝ) - (k b : ℝ) * (l a : ℝ)) * θ a b else 0) =
        (∑ a : Fin n, ∑ b : Fin n, if a < b then (k a : ℝ) * (l b : ℝ) * θ a b else 0) -
        (∑ a : Fin n, ∑ b : Fin n, if a < b then (k b : ℝ) * (l a : ℝ) * θ a b else 0) := by
      simp_rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      split_ifs <;> ring
    rw [hcomb, hdiff]; ring
  have hcast := congrArg (fun r : ℝ ↦ (Real.pi : ℂ) * Complex.I * (r : ℂ)) hreal
  simp only [Complex.ofReal_add, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_ofNat]
    at hcast ⊢
  linear_combination hcast

/-- Adjoint identity $W(k)^* = W(-k)$ for the Weyl basis of `TorusModel n θ`. -/
lemma weylBasis_star {n : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ} (hθ : θ.IsAlternating)
    (k : Fin n → ℤ) :
    star (weylBasis n θ k) = weylBasis n θ (-k) := by
  rw [weylBasis, weylBasis, star_smul, torusMonomial_star hθ k, smul_smul]
  congr 1
  simp only [weylHalfPhase, torusPhase_eq_exp, Complex.star_def, ← Complex.exp_conj,
    ← Complex.exp_add]
  congr 1
  have hneg : ∑ a : Fin n, ∑ b : Fin n,
      (if a < b then ((-k) a : ℝ) * ((-k) b : ℝ) * θ a b else 0) =
      ∑ a : Fin n, ∑ b : Fin n,
        (if a < b then (k a : ℝ) * (k b : ℝ) * θ a b else 0) := by
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    split_ifs <;> simp [Pi.neg_apply]
  rw [hneg]
  simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
  ring

/-- Canonical trace of a Weyl basis element: $\tau(W(k)) = \delta_{k, 0}$. -/
lemma torusTrace_weylBasis (n : ℕ) (θ : Matrix (Fin n) (Fin n) ℝ) (k : Fin n → ℤ) :
    torusTrace n θ (weylBasis n θ k) = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst hk; rw [weylBasis_zero, torusTrace_one]; simp
  · rw [weylBasis, map_smul, torusTrace_monomial_eq_zero θ hk, smul_zero]; simp [hk]

private lemma summable_weylTerm {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℝ) (f : SmoothTorus n θ) :
    Summable fun k : Fin n → ℤ ↦ ‖f.coeff k • weylBasis n θ k‖ :=
  f.summable_norm_coeff.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ by
    rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_weylBasis_le_one n θ k)

/-- Canonical $*$-algebra embedding $\iota_\theta : \mathcal{A}_\theta^\infty \to A_\theta$
sending $f \mapsto \sum_{k \in \mathbb{Z}^n} f_k W(k)$. -/
noncomputable def smoothToTorusModel {n : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ}
    (hθ : θ.IsAlternating) : SmoothTorus n θ →⋆ₐ[ℂ] TorusModel n θ where
  toFun f := ∑' k : Fin n → ℤ, f.coeff k • weylBasis n θ k
  map_one' := by
    rw [tsum_eq_single (0 : Fin n → ℤ)]
    · simp [weylBasis_zero]
    · intro k hk; simp [hk]
  map_mul' f g := by
    rw [tsum_mul_tsum_of_summable_norm (summable_weylTerm θ f) (summable_weylTerm θ g)]
    let G : (Fin n → ℤ) × (Fin n → ℤ) → TorusModel n θ :=
      fun p ↦ (moyalPhase θ p.2 (p.1 - p.2) * f.coeff p.2 * g.coeff (p.1 - p.2)) •
        weylBasis n θ p.1
    have hG_norm : Summable fun p ↦ ‖G p‖ := by
      have h0 := SmoothTorus.summable_moyalTerm_weight 0 f g
      refine h0.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun p ↦ ?_
      simp only [G, norm_smul, pow_zero, one_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (norm_weylBasis_le_one n θ p.1)
    have hG : Summable G := hG_norm.of_norm
    let e : ((Fin n → ℤ) × (Fin n → ℤ)) ≃ ((Fin n → ℤ) × (Fin n → ℤ)) :=
      { toFun := fun p ↦ (p.1 + p.2, p.1)
        invFun := fun p ↦ (p.2, p.1 - p.2)
        left_inv := fun ⟨a, b⟩ ↦ Prod.ext rfl (add_sub_cancel_left a b)
        right_inv := fun ⟨k, j⟩ ↦ Prod.ext (add_sub_cancel j k) rfl }
    have hreidx : (∑' p : (Fin n → ℤ) × (Fin n → ℤ),
        (f.coeff p.1 • weylBasis n θ p.1) * (g.coeff p.2 • weylBasis n θ p.2)) =
        ∑' p : (Fin n → ℤ) × (Fin n → ℤ), G p := by
      symm
      rw [← e.tsum_eq G]
      refine tsum_congr fun ⟨a, b⟩ ↦ ?_
      simp only [G, e, Equiv.coe_fn_mk]
      rw [add_sub_cancel_left, smul_mul_smul_comm, weylBasis_mul hθ a b, smul_smul]
      congr 1; ring
    rw [hreidx, hG.tsum_prod]
    refine tsum_congr fun k ↦ ?_
    rw [SmoothTorus.mul_coeff]
    exact ((SmoothTorus.summable_moyalTerm f g k).of_norm.hasSum.smul_const
      (weylBasis n θ k)).tsum_eq.symm
  map_zero' := by simp
  map_add' f g := by
    simp only [SmoothTorus.add_coeff, add_smul]
    exact (summable_weylTerm θ f).of_norm.tsum_add (summable_weylTerm θ g).of_norm
  commutes' c := by
    rw [tsum_eq_single (0 : Fin n → ℤ)]
    · simp [weylBasis_zero, Algebra.algebraMap_eq_smul_one]
    · intro k hk; simp [hk]
  map_star' f := by
    have hstar : star (∑' k : Fin n → ℤ, f.coeff k • weylBasis n θ k) =
        ∑' k : Fin n → ℤ, star (f.coeff k • weylBasis n θ k) :=
      ((summable_weylTerm θ f).of_norm.hasSum.map
        (starAddEquiv (R := TorusModel n θ)).toAddMonoidHom continuous_star).tsum_eq.symm
    rw [hstar]
    let e : (Fin n → ℤ) ≃ (Fin n → ℤ) := Equiv.neg _
    rw [← e.tsum_eq]
    refine tsum_congr fun k ↦ ?_
    simp only [e, Equiv.neg_apply, SmoothTorus.star_coeff, star_smul, weylBasis_star hθ, neg_neg]

lemma smoothToTorusModel_apply {n : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ} (hθ : θ.IsAlternating)
    (f : SmoothTorus n θ) :
    smoothToTorusModel hθ f = ∑' k : Fin n → ℤ, f.coeff k • weylBasis n θ k := rfl

/-- The Weyl embedding sends the Fourier basis mode $e_k$ to the Weyl basis element $W(k)$. -/
lemma smoothToTorusModel_basis {n : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ} (hθ : θ.IsAlternating)
    (k : Fin n → ℤ) :
    smoothToTorusModel hθ (SmoothTorus.basis k) = weylBasis n θ k := by
  rw [smoothToTorusModel_apply, tsum_eq_single k]
  · simp
  · intro j hj; simp [hj]

/-- Contractivity of the Weyl embedding: $\|\iota_\theta(f)\| \le \|f\|_{\ell^1}$. -/
lemma norm_smoothToTorusModel_le {n : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ} (hθ : θ.IsAlternating)
    (f : SmoothTorus n θ) :
    ‖smoothToTorusModel hθ f‖ ≤ f.l1Norm := by
  rw [smoothToTorusModel_apply, SmoothTorus.l1Norm_eq_tsum]
  refine (norm_tsum_le_tsum_norm (summable_weylTerm θ f)).trans ?_
  exact (summable_weylTerm θ f).tsum_le_tsum
    (fun k ↦ by
      rw [norm_smul]
      exact mul_le_of_le_one_right (norm_nonneg _) (norm_weylBasis_le_one n θ k))
    f.summable_norm_coeff

/-- The Weyl embedding intertwines `torusTrace` with the constant Fourier coefficient $f_0$. -/
lemma torusTrace_smoothToTorusModel {n : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ}
    (hθ : θ.IsAlternating) (f : SmoothTorus n θ) :
    torusTrace n θ (smoothToTorusModel hθ f) = f.coeff 0 := by
  have htr : torusTrace n θ (∑' k : Fin n → ℤ, f.coeff k • weylBasis n θ k) =
      ∑' k : Fin n → ℤ, torusTrace n θ (f.coeff k • weylBasis n θ k) :=
    ((summable_weylTerm θ f).of_norm.hasSum.map
      (torusTrace n θ).toAddMonoidHom (continuous_torusTrace n θ)).tsum_eq.symm
  rw [smoothToTorusModel_apply, htr, tsum_eq_single (0 : Fin n → ℤ)]
  · simp [torusTrace_weylBasis]
  · intro k hk; simp [torusTrace_weylBasis, hk]

/-- Fourier coefficient extraction via the canonical trace and Weyl basis. -/
lemma coeff_eq_torusTrace_mul_weylBasis {n : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ}
    (hθ : θ.IsAlternating) (f : SmoothTorus n θ) (k : Fin n → ℤ) :
    f.coeff k = torusTrace n θ (smoothToTorusModel hθ f * weylBasis n θ (-k)) := by
  rw [← smoothToTorusModel_basis hθ (-k), ← map_mul, torusTrace_smoothToTorusModel hθ,
    SmoothTorus.mul_coeff, tsum_eq_single k]
  · simp
  · intro j hj; simp [hj]

/-- Faithfulness (injectivity) of the Weyl embedding `smoothToTorusModel hθ`. -/
theorem smoothToTorusModel_injective {n : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ}
    (hθ : θ.IsAlternating) : Function.Injective (smoothToTorusModel hθ) := by
  intro f g hfg
  ext k
  rw [coeff_eq_torusTrace_mul_weylBasis hθ f k, coeff_eq_torusTrace_mul_weylBasis hθ g k, hfg]

/-- Each Fourier coefficient of `f` satisfies `‖f.coeff k‖ ≤ ‖smoothToTorusModel hθ f‖`. -/
lemma norm_coeff_le_norm_smoothToTorusModel {n : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ}
    (hθ : θ.IsAlternating) (f : SmoothTorus n θ) (k : Fin n → ℤ) :
    ‖f.coeff k‖ ≤ ‖smoothToTorusModel hθ f‖ := by
  rw [coeff_eq_torusTrace_mul_weylBasis hθ f k]
  calc ‖torusTrace n θ (smoothToTorusModel hθ f * weylBasis n θ (-k))‖
      ≤ ‖smoothToTorusModel hθ f * weylBasis n θ (-k)‖ := norm_torusTrace_le n θ _
    _ ≤ ‖smoothToTorusModel hθ f‖ * ‖weylBasis n θ (-k)‖ := norm_mul_le _ _
    _ ≤ ‖smoothToTorusModel hθ f‖ :=
        mul_le_of_le_one_right (norm_nonneg _) (norm_weylBasis_le_one n θ (-k))

/-- Finite trigonometric polynomials in `SmoothTorus n θ` are dense in `TorusModel n θ`. -/
theorem smoothToTorusModel_dense {n : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ} (hθ : θ.IsAlternating)
    (x : TorusModel n θ) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : SmoothTorus n θ, ‖x - smoothToTorusModel hθ f‖ < ε := by
  obtain ⟨c, hc⟩ := torusMonomial_dense θ x hε
  let c' : (Fin n → ℤ) →₀ ℂ :=
    Finsupp.onFinset c.support (fun k ↦ c k * (weylHalfPhase θ k)⁻¹) fun k hk ↦ by
      rw [Finsupp.mem_support_iff]
      intro h0
      exact hk (by simp [h0])
  refine ⟨SmoothTorus.ofFinsupp c', ?_⟩
  have heq : smoothToTorusModel hθ (SmoothTorus.ofFinsupp c') =
      c.sum fun k z ↦ z • torusMonomial n θ k := by
    rw [SmoothTorus.ofFinsupp_eq_sum, Finsupp.sum, map_sum, Finsupp.sum]
    have hsupp : c'.support = c.support := by
      ext k
      simp only [Finsupp.mem_support_iff, c', Finsupp.onFinset_apply, ne_eq,
        mul_eq_zero, inv_eq_zero, weylHalfPhase, Complex.exp_ne_zero, or_false]
    rw [hsupp]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, smoothToTorusModel_basis hθ k, weylBasis, smul_smul]
    simp only [c', Finsupp.onFinset_apply]
    rw [mul_assoc, inv_mul_cancel₀ (by rw [weylHalfPhase]; exact Complex.exp_ne_zero _), mul_one]
  rwa [heq]

end WeylEmbedding

end CStarAlgebra
