module

public import PaperLib.Analysis.OrthogonalPolynomials.MultipleOrthogonal.NearestNeighbor
public import PaperLib.Analysis.OrthogonalPolynomials.MultipleOrthogonal.Recurrence

/-!
# Christoffel–Darboux Formula for Multiple Orthogonal Polynomials

Christoffel–Darboux kernels, reproducing property, general-`r` Daems–Kuijlaars identity, and
explicit `r = 2` stepline and root-polynomial formulas for Type I and Type II multiple orthogonal
polynomials (`Polynomial.typeIIMOP`, `Polynomial.typeIMOP`):

1. **Christoffel–Darboux kernel & reproducing property (`Polynomial.mopChristoffelDarbouxKernel`,
   `Polynomial.typeIPairing_mopChristoffelDarbouxKernel`,
   `Polynomial.mopChristoffelDarbouxKernel_eq_of_path_eq`)**:
   definition along any nearest-neighbor path `path : ℕ → Fin r → ℕ`, exact reproducing identity
   `⟨K_n(x), q⟩_μ = q(x)` on `Polynomial.degreeLT ℝ n`, and independence of the path from `0` to
   `path n`.
2. **General `r` Daems–Kuijlaars identity (`Polynomial.christoffelDarboux_typeI`,
   `Polynomial.christoffelDarboux_typeIFunction`)**:
   expression of `(x - y) ∑_{k < N} P_{path k}(x) A_{path (k + 1), i}(y)` in terms of
   `P_n(x) A_{n, i}(y)` and nearest-neighbor off-diagonal terms `nnCoeffA μ n j`.
3. **Explicit `r = 2` stepline and root identities
   (`Polynomial.stepline_christoffelDarboux_two_poly`,
   `Polynomial.stepline_christoffelDarboux_two`,
   `Polynomial.stepline_christoffelDarboux_typeIFunction_two`,
   `Polynomial.stepline_christoffelDarboux_linear_poly`,
   `Polynomial.stepline_christoffelDarboux_root_divByMonic`,
   `Polynomial.stepline_christoffelDarboux_root_diag`)**:
   telescoped four-term stepline Christoffel–Darboux formulas for all `N : ℕ`, linear
   combinations of `A_k, B_k`, and root specializations at roots of `P_N` and common eigenvectors.

## Main declarations

* `Polynomial.mopChristoffelDarbouxKernel`, `Polynomial.mopChristoffelDarbouxKernel_def`,
  `Polynomial.mopChristoffelDarbouxKernel_zero`,
  `Polynomial.typeIPairing_mopChristoffelDarbouxKernel`,
  `Polynomial.mopChristoffelDarbouxKernel_eq_of_path_eq`.
* `Polynomial.christoffelDarboux_typeI`, `Polynomial.christoffelDarboux_typeIFunction`.
* `Polynomial.stepline_christoffelDarboux_two_poly`, `Polynomial.stepline_christoffelDarboux_two`,
  `Polynomial.stepline_christoffelDarboux_typeIFunction_two`,
  `Polynomial.stepline_christoffelDarboux_linear_poly`,
  `Polynomial.stepline_christoffelDarboux_root_divByMonic`,
  `Polynomial.stepline_christoffelDarboux_root_diag`.
-/

public section
noncomputable section

open Finset MeasureTheory

namespace Polynomial

/-! ### Private helpers -/

private lemma eq_zero_of_mem_degreeLT_zero {p : ℝ[X]} (hp : p ∈ Polynomial.degreeLT ℝ 0) :
    p = 0 := by
  rw [Polynomial.mem_degreeLT, Nat.cast_zero] at hp
  by_contra hne
  rw [Polynomial.degree_eq_natDegree hne] at hp
  exact absurd hp (not_lt.mpr (by exact_mod_cast Nat.zero_le _))

private lemma C_mul_mem_degreeLT {m : ℕ} (c : ℝ) {p : ℝ[X]}
    (hp : p ∈ Polynomial.degreeLT ℝ m) : C c * p ∈ Polynomial.degreeLT ℝ m := by
  rw [← Polynomial.smul_eq_C_mul]
  exact Submodule.smul_mem _ c hp

private lemma integrable_eval_mul_pow_of_moments {μ : Measure ℝ} (hμ : HasFiniteMoments μ)
    (P : ℝ[X]) (k : ℕ) : Integrable (fun x : ℝ ↦ P.eval x * x ^ k) μ := by
  simpa only [eval_X_pow] using integrable_mul_eval_of_hasFiniteMoments hμ P (X ^ k)

private lemma sub_single_add_single {r : ℕ} {n : Fin r → ℕ} {j : Fin r} (hnj : 1 ≤ n j) :
    (n - Pi.single j 1) + Pi.single j 1 = n := by
  ext i
  by_cases hi : i = j
  · subst hi; simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]; omega
  · simp [hi]

private lemma multiIndexNorm_sub_single {r : ℕ} {n : Fin r → ℕ} {j : Fin r} (hnj : 1 ≤ n j) :
    multiIndexNorm (n - Pi.single j 1) + 1 = multiIndexNorm n := by
  conv_rhs => rw [← sub_single_add_single hnj, multiIndexNorm_add, multiIndexNorm_single]

private lemma mem_degreeLT_of_degree_le_of_coeff_zero {p : ℝ[X]} {m : ℕ}
    (hdeg : p.degree ≤ (m : WithBot ℕ)) (hcoeff : p.coeff m = 0) :
    p ∈ Polynomial.degreeLT ℝ m := by
  rw [Polynomial.mem_degreeLT]
  by_cases hp0 : p = 0
  · rw [hp0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
  · have hle : p.natDegree ≤ m := by
      rwa [Polynomial.degree_eq_natDegree hp0, Nat.cast_le] at hdeg
    have hne : p.natDegree ≠ m := fun heq ↦ by
      have hc := Polynomial.leadingCoeff_ne_zero.mpr hp0
      rw [Polynomial.leadingCoeff, heq, hcoeff] at hc
      exact hc rfl
    rw [Polynomial.degree_eq_natDegree hp0, Nat.cast_lt]
    exact lt_of_le_of_ne hle hne

private lemma degree_X_mul_le_of_mem_degreeLT {p : ℝ[X]} {m : ℕ}
    (hp : p ∈ Polynomial.degreeLT ℝ m) : (X * p).degree ≤ (m : WithBot ℕ) := by
  by_cases hp0 : p = 0
  · simp [hp0]
  · have hlt : p.natDegree < m := by
      have h := Polynomial.mem_degreeLT.mp hp
      rwa [Polynomial.degree_eq_natDegree hp0, Nat.cast_lt] at h
    refine (Polynomial.degree_mul_le _ _).trans ?_
    rw [Polynomial.degree_X, Polynomial.degree_eq_natDegree hp0]
    exact_mod_cast (by omega : 1 + p.natDegree ≤ m)

private lemma eq_zero_of_degreeLT_of_typeIPairing_pow {r : ℕ} {μ : Fin r → Measure ℝ}
    {n : Fin r → ℕ} (hn : IsNormalMultiIndex μ n) (hpos : 1 ≤ multiIndexNorm n)
    {E : Fin r → ℝ[X]} (hdeg : ∀ j : Fin r, E j ∈ Polynomial.degreeLT ℝ (n j))
    (hpair : ∀ t < multiIndexNorm n, typeIPairing μ E (X ^ t : ℝ[X]).eval = 0) :
    E = 0 := by
  have hμ := (isNormalMultiIndex_iff.mp hn).1
  have hE_typeI : IsTypeIMOP μ n E := by
    rw [isTypeIMOP_iff_of_hasFiniteMoments hμ]
    refine ⟨hdeg, fun t ht ↦ ?_⟩
    have hrew : ∑ j : Fin r, ∫ x : ℝ, (E j).eval x * x ^ t ∂(μ j) =
        typeIPairing μ E (X ^ t : ℝ[X]).eval := by
      rw [typeIPairing_def]
      exact Finset.sum_congr rfl fun j _ ↦ by congr 1; ext x; simp; ring
    rw [hrew]
    exact hpair t (by omega)
  have hE_top : typeIPairing μ E (fun x : ℝ ↦ x ^ (multiIndexNorm n - 1)) = 0 := by
    have hrew : typeIPairing μ E (fun x : ℝ ↦ x ^ (multiIndexNorm n - 1)) =
        typeIPairing μ E (X ^ (multiIndexNorm n - 1) : ℝ[X]).eval := by
      simp only [eval_X_pow]
    rw [hrew]
    exact hpair (multiIndexNorm n - 1) (by omega)
  have h13 := (isNormalMultiIndex_tfae_of_one_le hμ hpos).out 1 3
  exact h13.mp (isNormalMultiIndex_iff.mp hn).2 E hE_typeI hE_top

private lemma multiIndexNorm_of_path {r : ℕ} {path : ℕ → Fin r → ℕ} {n : ℕ}
    (h0 : path 0 = 0)
    (hstep : ∀ k < n, ∃ j : Fin r, path (k + 1) = path k + Pi.single j 1) :
    ∀ {k : ℕ}, k ≤ n → multiIndexNorm (path k) = k := by
  intro k hk
  induction k with
  | zero => rw [h0, multiIndexNorm_zero]
  | succ k ih =>
      obtain ⟨j, hj⟩ := hstep k (by omega)
      rw [hj, multiIndexNorm_add, multiIndexNorm_single, ih (by omega)]

private lemma path_mono {r : ℕ} {path : ℕ → Fin r → ℕ} {n : ℕ}
    (hstep : ∀ k < n, ∃ j : Fin r, path (k + 1) = path k + Pi.single j 1) :
    ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ → k₂ ≤ n → ∀ j : Fin r, path k₁ j ≤ path k₂ j := by
  intro k₁ k₂ h12 h2n j
  induction k₂ with
  | zero =>
      have hk1 : k₁ = 0 := by omega
      subst hk1; exact le_rfl
  | succ k₂ ih =>
      rcases Nat.eq_or_lt_of_le h12 with rfl | hlt
      · exact le_rfl
      · obtain ⟨i, hi⟩ := hstep k₂ (by omega)
        refine (ih (by omega) (by omega)).trans ?_
        rw [hi]
        exact Nat.le_add_right _ _

private lemma exists_sum_typeIIMOP_eq_of_path_mem_degreeLT {r : ℕ} (μ : Fin r → Measure ℝ)
    {path : ℕ → Fin r → ℕ} {n : ℕ} (h0 : path 0 = 0)
    (hstep : ∀ k < n, ∃ j : Fin r, path (k + 1) = path k + Pi.single j 1)
    {q : ℝ[X]} (hq : q ∈ Polynomial.degreeLT ℝ n) :
    ∃ α : ℕ → ℝ, q = ∑ k ∈ Finset.range n, C (α k) * typeIIMOP μ (path k) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · exact ⟨fun _ ↦ 0, by simp [eq_zero_of_mem_degreeLT_zero hq]⟩
  · obtain ⟨j₀, _⟩ := hstep 0 hn_pos
    let extPath : ℕ → Fin r → ℕ := fun k ↦
      if k ≤ n then path k else path n + Pi.single j₀ (k - n)
    have hext_norm : ∀ k : ℕ, multiIndexNorm (extPath k) = k := by
      intro k
      by_cases hk : k ≤ n
      · simp only [extPath, hk, ↓reduceIte]
        exact multiIndexNorm_of_path h0 hstep hk
      · simp only [extPath, hk, ↓reduceIte, multiIndexNorm_add, multiIndexNorm_single,
          multiIndexNorm_of_path h0 hstep le_rfl]
        omega
    obtain ⟨α, hα⟩ := exists_sum_typeIIMOP_eq_of_mem_degreeLT μ extPath hext_norm hq
    refine ⟨α, ?_⟩
    rw [hα]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ n := (Finset.mem_range.mp hk).le
    simp [extPath, hk_le]

private lemma typeIPairing_path {r : ℕ} {μ : Fin r → Measure ℝ} {path : ℕ → Fin r → ℕ} {n : ℕ}
    (h0 : path 0 = 0)
    (hstep : ∀ k < n, ∃ j : Fin r, path (k + 1) = path k + Pi.single j 1)
    (hn : ∀ k ≤ n, IsNormalMultiIndex μ (path k))
    {k ℓ : ℕ} (hk : k < n) (hℓ1 : 1 ≤ ℓ) (hℓn : ℓ ≤ n) :
    typeIPairing μ (typeIMOP μ (path ℓ)) (typeIIMOP μ (path k)).eval =
      if ℓ = k + 1 then 1 else 0 := by
  rcases lt_trichotomy ℓ (k + 1) with hlt | rfl | hgt
  · simp only [hlt.ne, ↓reduceIte]
    exact typeIPairing_typeIMOP_typeIIMOP_of_le (hn k (by omega))
      (fun j ↦ path_mono hstep (by omega) hk.le j)
  · simp only [↓reduceIte]
    exact typeIPairing_typeIMOP_typeIIMOP_of_add_one_eq (hn (k + 1) hℓn) (by
      rw [multiIndexNorm_of_path h0 hstep (by omega), multiIndexNorm_of_path h0 hstep hℓn])
  · simp only [hgt.ne', ↓reduceIte]
    exact typeIPairing_typeIMOP_typeIIMOP_of_add_one_lt (hn ℓ hℓn) (by
      rw [multiIndexNorm_of_path h0 hstep (by omega), multiIndexNorm_of_path h0 hstep hℓn]
      exact hgt)

/-! ### Section 1: Christoffel–Darboux Kernel and Reproducing Property -/

/-- The Christoffel–Darboux kernel vector `K_n(x) : Fin r → ℝ[X]` along a path
`path : ℕ → Fin r → ℕ`, given componentwise by
`K_n(x)_j = ∑ k ∈ range n, P_{path k}(x) * A_{path (k + 1), j}`. -/
def mopChristoffelDarbouxKernel {r : ℕ} (μ : Fin r → Measure ℝ) (path : ℕ → Fin r → ℕ)
    (n : ℕ) (x : ℝ) : Fin r → ℝ[X] :=
  fun j ↦ ∑ k ∈ Finset.range n,
    C ((typeIIMOP μ (path k)).eval x) * typeIMOP μ (path (k + 1)) j

/-- Definitional unfolding of `Polynomial.mopChristoffelDarbouxKernel`. -/
lemma mopChristoffelDarbouxKernel_def {r : ℕ} (μ : Fin r → Measure ℝ) (path : ℕ → Fin r → ℕ)
    (n : ℕ) (x : ℝ) :
    mopChristoffelDarbouxKernel μ path n x =
      fun j ↦ ∑ k ∈ Finset.range n,
        C ((typeIIMOP μ (path k)).eval x) * typeIMOP μ (path (k + 1)) j := by
  rfl

/-- At order `0`, the Christoffel–Darboux kernel vanishes identically. -/
@[simp, grind =]
lemma mopChristoffelDarbouxKernel_zero {r : ℕ} (μ : Fin r → Measure ℝ) (path : ℕ → Fin r → ℕ)
    (x : ℝ) : mopChristoffelDarbouxKernel μ path 0 x = 0 := by
  ext j
  simp [mopChristoffelDarbouxKernel_def]

private lemma mopChristoffelDarbouxKernel_mem_degreeLT {r : ℕ} (μ : Fin r → Measure ℝ)
    {path : ℕ → Fin r → ℕ} {n : ℕ}
    (hstep : ∀ k < n, ∃ j : Fin r, path (k + 1) = path k + Pi.single j 1)
    (x : ℝ) (j : Fin r) :
    mopChristoffelDarbouxKernel μ path n x j ∈ Polynomial.degreeLT ℝ (path n j) := by
  rw [mopChristoffelDarbouxKernel_def]
  refine Submodule.sum_mem _ fun k hk ↦ C_mul_mem_degreeLT _ ?_
  have hk_lt : k < n := Finset.mem_range.mp hk
  exact Polynomial.degreeLT_mono (path_mono hstep (by omega) le_rfl j)
    (typeIMOP_mem_degreeLT μ (path (k + 1)) j)

/-- **Reproducing property of the Christoffel–Darboux kernel**: along any normal nearest-neighbor
path from `0` to `path n`,
`typeIPairing μ (mopChristoffelDarbouxKernel μ path n x) q.eval = q.eval x`
for every polynomial `q ∈ Polynomial.degreeLT ℝ n`. -/
theorem typeIPairing_mopChristoffelDarbouxKernel {r : ℕ} {μ : Fin r → Measure ℝ}
    {path : ℕ → Fin r → ℕ} {n : ℕ} (h0 : path 0 = 0)
    (hstep : ∀ k < n, ∃ j : Fin r, path (k + 1) = path k + Pi.single j 1)
    (hn : ∀ k ≤ n, IsNormalMultiIndex μ (path k)) (x : ℝ) {q : ℝ[X]}
    (hq : q ∈ Polynomial.degreeLT ℝ n) :
    typeIPairing μ (mopChristoffelDarbouxKernel μ path n x) q.eval = q.eval x := by
  rcases Nat.eq_zero_or_pos n with rfl | _
  · simp [eq_zero_of_mem_degreeLT_zero hq]
  · have hμ := (isNormalMultiIndex_iff.mp (hn 0 (Nat.zero_le _))).1
    obtain ⟨α, hα⟩ := exists_sum_typeIIMOP_eq_of_path_mem_degreeLT μ h0 hstep hq
    have hterm (m : ℕ) (hm : m < n) :
        typeIPairing μ (mopChristoffelDarbouxKernel μ path n x) (typeIIMOP μ (path m)).eval =
          (typeIIMOP μ (path m)).eval x := by
      rw [mopChristoffelDarbouxKernel_def, typeIPairing_sum_eval hμ]
      have hsingle : ∀ k ∈ Finset.range n,
          typeIPairing μ (fun j ↦ C ((typeIIMOP μ (path k)).eval x) *
              typeIMOP μ (path (k + 1)) j) (typeIIMOP μ (path m)).eval =
            if k = m then (typeIIMOP μ (path m)).eval x else 0 := by
        intro k hk
        have hk_lt : k < n := Finset.mem_range.mp hk
        rw [typeIPairing_C_mul_eval, typeIPairing_path h0 hstep hn hm (by omega) hk_lt]
        by_cases hkm : k = m
        · subst hkm; simp
        · simp [hkm]
      rw [Finset.sum_congr rfl hsingle, Finset.sum_ite_eq',
        ite_eq_left (Finset.mem_range.mpr hm)]
    rw [hα, typeIPairing_right_sum_eval hμ]
    simp_rw [typeIPairing_right_C_mul_eval]
    simp only [eval_finsetSum, eval_mul, eval_C]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [hterm m (Finset.mem_range.mp hm)]

/-- **Path independence of the Christoffel–Darboux kernel**: any two normal nearest-neighbor paths
from `0` ending at the same multi-index `path₁ n = path₂ n` yield the same Christoffel–Darboux
kernel `mopChristoffelDarbouxKernel μ path₁ n x = mopChristoffelDarbouxKernel μ path₂ n x`. -/
theorem mopChristoffelDarbouxKernel_eq_of_path_eq {r : ℕ} {μ : Fin r → Measure ℝ}
    {path₁ path₂ : ℕ → Fin r → ℕ} {n : ℕ}
    (h0₁ : path₁ 0 = 0)
    (hstep₁ : ∀ k < n, ∃ j : Fin r, path₁ (k + 1) = path₁ k + Pi.single j 1)
    (hn₁ : ∀ k ≤ n, IsNormalMultiIndex μ (path₁ k))
    (h0₂ : path₂ 0 = 0)
    (hstep₂ : ∀ k < n, ∃ j : Fin r, path₂ (k + 1) = path₂ k + Pi.single j 1)
    (hn₂ : ∀ k ≤ n, IsNormalMultiIndex μ (path₂ k))
    (heq : path₁ n = path₂ n) (x : ℝ) :
    mopChristoffelDarbouxKernel μ path₁ n x = mopChristoffelDarbouxKernel μ path₂ n x := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp
  · have hμ := (isNormalMultiIndex_iff.mp (hn₁ 0 (Nat.zero_le _))).1
    let K₁ := mopChristoffelDarbouxKernel μ path₁ n x
    let K₂ := mopChristoffelDarbouxKernel μ path₂ n x
    let D : Fin r → ℝ[X] := fun j ↦ K₁ j - K₂ j
    have hD_deg : ∀ j : Fin r, D j ∈ Polynomial.degreeLT ℝ (path₁ n j) := fun j ↦
      Submodule.sub_mem _ (mopChristoffelDarbouxKernel_mem_degreeLT μ hstep₁ x j)
        (heq ▸ mopChristoffelDarbouxKernel_mem_degreeLT μ hstep₂ x j)
    have hD_pair : ∀ t < multiIndexNorm (path₁ n), typeIPairing μ D (X ^ t : ℝ[X]).eval = 0 := by
      intro t ht
      rw [multiIndexNorm_of_path h0₁ hstep₁ le_rfl] at ht
      have hXt : (X ^ t : ℝ[X]) ∈ Polynomial.degreeLT ℝ n := by
        rw [Polynomial.mem_degreeLT]
        exact (Polynomial.degree_X_pow_le t).trans_lt (Nat.cast_lt.mpr ht)
      rw [typeIPairing_sub_eval hμ K₁ K₂ (X ^ t),
        typeIPairing_mopChristoffelDarbouxKernel h0₁ hstep₁ hn₁ x hXt,
        typeIPairing_mopChristoffelDarbouxKernel h0₂ hstep₂ hn₂ x hXt, sub_self]
    have hnorm : multiIndexNorm (path₁ n) = n := multiIndexNorm_of_path h0₁ hstep₁ le_rfl
    have hD0 := eq_zero_of_degreeLT_of_typeIPairing_pow (hn₁ n le_rfl) (by omega) hD_deg hD_pair
    funext j
    exact sub_eq_zero.mp (congrFun hD0 j)

/-! ### Section 2: General `r` Daems–Kuijlaars Christoffel–Darboux Formula -/

private lemma christoffelDarboux_typeI_pair_mem_degreeLT {r : ℕ} {μ : Fin r → Measure ℝ}
    {path : ℕ → Fin r → ℕ} {N : ℕ} (h0 : path 0 = 0)
    (hstep : ∀ k < N, ∃ j : Fin r, path (k + 1) = path k + Pi.single j 1)
    (hn : ∀ k ≤ N, IsNormalMultiIndex μ (path k))
    (hnj : ∀ j : Fin r, IsNormalMultiIndex μ (path N + Pi.single j 1))
    (hmi : ∀ j : Fin r, 1 ≤ path N j → IsNormalMultiIndex μ (path N - Pi.single j 1))
    (x : ℝ) (s : Fin r) :
    C (nnCoeffA μ (path N) s * (typeIIMOP μ (path N - Pi.single s 1)).eval x) *
        typeIMOP μ (path N + Pi.single s 1) s -
      X * mopChristoffelDarbouxKernel μ path N x s ∈
      Polynomial.degreeLT ℝ (path N s) := by
  let n := path N
  let K := mopChristoffelDarbouxKernel μ path N x
  have hμ := (isNormalMultiIndex_iff.mp (hn 0 (Nat.zero_le _))).1
  have hn_norm : multiIndexNorm n = N := multiIndexNorm_of_path h0 hstep le_rfl
  have hK_mem : K s ∈ Polynomial.degreeLT ℝ (n s) :=
    mopChristoffelDarbouxKernel_mem_degreeLT μ hstep x s
  by_cases hns : 1 ≤ n s
  · let m := n - Pi.single s 1
    let A1 := typeIMOP μ (n + Pi.single s 1) s
    let I0 := ∫ t : ℝ, (typeIIMOP μ m).eval t * t ^ (n s - 1) ∂(μ s)
    let I1 := ∫ t : ℝ, (typeIIMOP μ n).eval t * t ^ n s ∂(μ s)
    have hI0_ne : I0 ≠ 0 := by
      have hm_s : m s = n s - 1 := by simp [m]
      dsimp only [I0]
      rw [← hm_s]
      exact integral_typeIIMOP_mul_pow_ne_zero (hmi s hns)
        (by rw [show m + Pi.single s 1 = n from sub_single_add_single hns]; exact hn N le_rfl)
    have hPm_lt : typeIIMOP μ m ∈ Polynomial.degreeLT ℝ N := by
      rw [Polynomial.mem_degreeLT, Polynomial.degree_eq_natDegree (ne_zero_typeIIMOP μ m),
        natDegree_typeIIMOP, Nat.cast_lt]
      have hm_norm : multiIndexNorm m + 1 = multiIndexNorm n := multiIndexNorm_sub_single hns
      omega
    have hK_pair : typeIPairing μ K (typeIIMOP μ m).eval = (typeIIMOP μ m).eval x :=
      typeIPairing_mopChristoffelDarbouxKernel h0 hstep hn x hPm_lt
    have hother : ∀ j : Fin r, j ≠ s →
        ∫ t : ℝ, (typeIIMOP μ m).eval t * (K j).eval t ∂(μ j) = 0 := by
      intro j hjs
      have hKj : K j ∈ Polynomial.degreeLT ℝ (m j) := by
        rw [show m j = n j by simp [m, hjs]]
        exact mopChristoffelDarbouxKernel_mem_degreeLT μ hstep x j
      exact ((isTypeIIMOP_typeIIMOP (hmi s hns)).integral_eval_mul_eq_zero_of_mem_degreeLT hKj).2
    let remK : ℝ[X] := K s - C ((K s).coeff (n s - 1)) * X ^ (n s - 1)
    have hremK_lt : remK ∈ Polynomial.degreeLT ℝ (m s) := by
      have hKs_deg : (K s).degree ≤ ((n s - 1 : ℕ) : WithBot ℕ) := by
        have hlt := Polynomial.mem_degreeLT.mp hK_mem
        rw [show n s = (n s - 1) + 1 from (Nat.sub_add_cancel hns).symm, Nat.cast_succ] at hlt
        exact Order.le_of_lt_succ hlt
      have hremK_deg : remK.degree ≤ ((n s - 1 : ℕ) : WithBot ℕ) :=
        (Polynomial.degree_sub_le _ _).trans (max_le hKs_deg
          ((Polynomial.degree_C_mul_X_pow_le _ _).trans (by simp)))
      rw [show m s = n s - 1 by simp [m]]
      exact mem_degreeLT_of_degree_le_of_coeff_zero hremK_deg (by simp [remK])
    have hremK_zero : ∫ t : ℝ, (typeIIMOP μ m).eval t * remK.eval t ∂(μ s) = 0 :=
      ((isTypeIIMOP_typeIIMOP (hmi s hns)).integral_eval_mul_eq_zero_of_mem_degreeLT hremK_lt).2
    have hs_int : ∫ t : ℝ, (typeIIMOP μ m).eval t * (K s).eval t ∂(μ s) =
        (K s).coeff (n s - 1) * I0 := by
      have hfun : (fun t : ℝ ↦ (typeIIMOP μ m).eval t * (K s).eval t) =
          fun t : ℝ ↦ (K s).coeff (n s - 1) * ((typeIIMOP μ m).eval t * t ^ (n s - 1)) +
            (typeIIMOP μ m).eval t * remK.eval t := by
        ext t; simp [remK]; ring
      have hint1 : Integrable (fun t : ℝ ↦ (K s).coeff (n s - 1) *
          ((typeIIMOP μ m).eval t * t ^ (n s - 1))) (μ s) :=
        (integrable_eval_mul_pow_of_moments (hμ s) _ _).const_mul _
      have hint2 : Integrable (fun t : ℝ ↦ (typeIIMOP μ m).eval t * remK.eval t) (μ s) :=
        ((isTypeIIMOP_typeIIMOP (hmi s hns)).integral_eval_mul_eq_zero_of_mem_degreeLT hremK_lt).1
      rw [hfun, integral_add hint1 hint2, hremK_zero, add_zero, integral_const_mul]
    have hK_coeff_eq : (K s).coeff (n s - 1) * I0 = (typeIIMOP μ m).eval x := by
      rw [typeIPairing_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s),
        Finset.sum_eq_zero (fun j hj ↦ hother j (Finset.mem_erase.mp hj).1), add_zero,
        hs_int] at hK_pair
      exact hK_pair
    have hA1_int : A1.coeff (n s) * I1 = 1 := by
      have h := typeIMOP_coeff_mul_integral (n := n + Pi.single s 1) (i := s) (by simp)
        (by rw [show n + Pi.single s 1 - Pi.single s 1 = n by ext j; simp]; exact hn N le_rfl)
        (hnj s)
      simpa [A1, I1, show n + Pi.single s 1 - Pi.single s 1 = n by ext j; simp] using h
    have hnn_eq : nnCoeffA μ n s * I0 = I1 := by
      rw [nnCoeffA_def, ite_eq_left hns]
      exact div_mul_cancel₀ _ hI0_ne
    have htop_eq :
        nnCoeffA μ n s * (typeIIMOP μ m).eval x * A1.coeff (n s) = (K s).coeff (n s - 1) := by
      have hmul : (nnCoeffA μ n s * (typeIIMOP μ m).eval x * A1.coeff (n s) -
          (K s).coeff (n s - 1)) * I0 = 0 := by
        calc
          (nnCoeffA μ n s * (typeIIMOP μ m).eval x * A1.coeff (n s) -
              (K s).coeff (n s - 1)) * I0
              = (nnCoeffA μ n s * I0) * (typeIIMOP μ m).eval x * A1.coeff (n s) -
                  (K s).coeff (n s - 1) * I0 := by ring
          _ = (typeIIMOP μ m).eval x * (A1.coeff (n s) * I1) -
                (typeIIMOP μ m).eval x := by rw [hnn_eq, hK_coeff_eq]; ring
          _ = 0 := by rw [hA1_int, mul_one, sub_self]
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hI0_ne)
    let D := C (nnCoeffA μ n s * (typeIIMOP μ m).eval x) * A1 - X * K s
    have hA1_le : (C (nnCoeffA μ n s * (typeIIMOP μ m).eval x) * A1).degree ≤
        (n s : WithBot ℕ) := by
      have hlt : A1.degree < ((n s : WithBot ℕ) + 1) := by
        have hm := Polynomial.mem_degreeLT.mp (typeIMOP_mem_degreeLT μ (n + Pi.single s 1) s)
        rwa [Pi.add_apply, Pi.single_eq_same, Nat.cast_add, Nat.cast_one] at hm
      exact (Polynomial.degree_mul_le _ _).trans
        ((add_le_add Polynomial.degree_C_le (Order.le_of_lt_succ hlt)).trans_eq (zero_add _))
    have hD_deg : D.degree ≤ (n s : WithBot ℕ) :=
      (Polynomial.degree_sub_le _ _).trans (max_le hA1_le (degree_X_mul_le_of_mem_degreeLT hK_mem))
    have hD_coeff : D.coeff (n s) = 0 := by
      have hexp : n s = (n s - 1) + 1 := (Nat.sub_add_cancel hns).symm
      have hXK : (X * K s).coeff (n s) = (K s).coeff (n s - 1) := by
        conv_lhs => rw [hexp, mul_comm X (K s), Polynomial.coeff_mul_X]
      simp only [D, Polynomial.coeff_sub, Polynomial.coeff_C_mul, hXK, htop_eq, sub_self]
    exact mem_degreeLT_of_degree_le_of_coeff_zero hD_deg hD_coeff
  · have hns0 : n s = 0 := by omega
    have hK0 : K s = 0 := eq_zero_of_mem_degreeLT_zero (hns0 ▸ hK_mem)
    simp [n, K, hK0, nnCoeffA_of_eq_zero μ hns0]

private lemma christoffelDarboux_typeI_pairing_pow {r : ℕ} {μ : Fin r → Measure ℝ}
    {path : ℕ → Fin r → ℕ} {N : ℕ} (hN_pos : 0 < N) (h0 : path 0 = 0)
    (hstep : ∀ k < N, ∃ j : Fin r, path (k + 1) = path k + Pi.single j 1)
    (hn : ∀ k ≤ N, IsNormalMultiIndex μ (path k))
    (hnj : ∀ j : Fin r, IsNormalMultiIndex μ (path N + Pi.single j 1))
    (x : ℝ) {t : ℕ} (ht : t < multiIndexNorm (path N)) :
    typeIPairing μ (fun s ↦
        (C x - X) * mopChristoffelDarbouxKernel μ path N x s -
          (C ((typeIIMOP μ (path N)).eval x) * typeIMOP μ (path N) s -
            ∑ j : Fin r,
              C (nnCoeffA μ (path N) j * (typeIIMOP μ (path N - Pi.single j 1)).eval x) *
                typeIMOP μ (path N + Pi.single j 1) s))
      (X ^ t : ℝ[X]).eval = 0 := by
  let n := path N
  let K := mopChristoffelDarbouxKernel μ path N x
  let E : Fin r → ℝ[X] := fun s ↦
    (C x - X) * K s - (C ((typeIIMOP μ n).eval x) * typeIMOP μ n s -
      ∑ j : Fin r, C (nnCoeffA μ n j * (typeIIMOP μ (n - Pi.single j 1)).eval x) *
        typeIMOP μ (n + Pi.single j 1) s)
  have hμ := (isNormalMultiIndex_iff.mp (hn 0 (Nat.zero_le _))).1
  have hn_norm : multiIndexNorm n = N := multiIndexNorm_of_path h0 hstep le_rfl
  have hN_le : 1 ≤ multiIndexNorm n := by omega
  rw [hn_norm] at ht
  let q : ℝ[X] := X ^ t
  have hq_lt : q ∈ Polynomial.degreeLT ℝ N := by
    rw [Polynomial.mem_degreeLT]
    exact (Polynomial.degree_X_pow_le t).trans_lt (Nat.cast_lt.mpr ht)
  let c : ℝ := -q.coeff (N - 1)
  let rem := (C x - X) * q - C c * typeIIMOP μ n
  have hrem_lt : rem ∈ Polynomial.degreeLT ℝ N := by
    have hCxq_le : (C x * q).degree ≤ (N : WithBot ℕ) :=
      (Polynomial.degree_mul_le _ _).trans
        ((add_le_add Polynomial.degree_C_le (Polynomial.mem_degreeLT.mp hq_lt).le).trans_eq
          (zero_add _))
    have hXq_le : (X * q).degree ≤ (N : WithBot ℕ) := degree_X_mul_le_of_mem_degreeLT hq_lt
    have hLHS_le : ((C x - X) * q).degree ≤ (N : WithBot ℕ) := by
      rw [sub_mul]
      exact (Polynomial.degree_sub_le _ _).trans (max_le hCxq_le hXq_le)
    have hPn_le : (C c * typeIIMOP μ n).degree ≤ (N : WithBot ℕ) := by
      have hP_d : (typeIIMOP μ n).degree ≤ (N : WithBot ℕ) := by
        rw [Polynomial.degree_eq_natDegree (ne_zero_typeIIMOP μ n), natDegree_typeIIMOP, hn_norm]
      exact (Polynomial.degree_mul_le _ _).trans
        ((add_le_add Polynomial.degree_C_le hP_d).trans_eq (zero_add _))
    have hrem_deg : rem.degree ≤ (N : WithBot ℕ) :=
      (Polynomial.degree_sub_le _ _).trans (max_le hLHS_le hPn_le)
    have hqN : q.coeff N = 0 :=
      Polynomial.coeff_eq_zero_of_degree_lt (Polynomial.mem_degreeLT.mp hq_lt)
    have hXqN : (X * q).coeff N = q.coeff (N - 1) := by
      conv_lhs => rw [show N = (N - 1) + 1 by omega, mul_comm X q, Polynomial.coeff_mul_X]
    have hPnN : (typeIIMOP μ n).coeff N = 1 := by
      simpa [natDegree_typeIIMOP, hn_norm] using (monic_typeIIMOP μ n).coeff_natDegree
    have hrem_coeff : rem.coeff N = 0 := by
      simp only [rem, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul, hqN, mul_zero,
        hXqN, hPnN, mul_one, c]
      ring
    exact mem_degreeLT_of_degree_le_of_coeff_zero hrem_deg hrem_coeff
  have hK_mul : typeIPairing μ (fun s ↦ (C x - X) * K s) q.eval =
      typeIPairing μ K ((C x - X) * q).eval := by
    simp only [typeIPairing_def]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    congr 1; ext z; simp; ring
  have hK_Pn : typeIPairing μ K (typeIIMOP μ n).eval = 0 := by
    rw [show K = mopChristoffelDarbouxKernel μ path N x from rfl,
      mopChristoffelDarbouxKernel_def, typeIPairing_sum_eval hμ]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk_lt : k < N := Finset.mem_range.mp hk
    rw [typeIPairing_C_mul_eval, typeIPairing_typeIMOP_typeIIMOP_of_le (hn N le_rfl)
      (fun j ↦ path_mono hstep (by omega) le_rfl j), mul_zero]
  have hK_left : typeIPairing μ (fun s ↦ (C x - X) * K s) q.eval = -c * (typeIIMOP μ n).eval x := by
    have hsplit : (C x - X) * q = C c * typeIIMOP μ n + rem := by simp [rem]
    rw [hK_mul, hsplit, typeIPairing_right_add_eval hμ, typeIPairing_right_C_mul_eval, hK_Pn,
      mul_zero, zero_add, typeIPairing_mopChristoffelDarbouxKernel h0 hstep hn x hrem_lt]
    simp [rem]
  have hAn_q : typeIPairing μ (typeIMOP μ n) q.eval = q.coeff (N - 1) := by
    let q_rem : ℝ[X] := q - C (q.coeff (N - 1)) * X ^ (N - 1)
    have hq_rem_lt : q_rem ∈ Polynomial.degreeLT ℝ (N - 1) := by
      have hq_le : q.degree ≤ ((N - 1 : ℕ) : WithBot ℕ) := by
        have hlt := Polynomial.mem_degreeLT.mp hq_lt
        rw [show N = (N - 1) + 1 from (Nat.sub_add_cancel hN_pos).symm, Nat.cast_succ] at hlt
        exact Order.le_of_lt_succ hlt
      have hdeg : q_rem.degree ≤ ((N - 1 : ℕ) : WithBot ℕ) :=
        (Polynomial.degree_sub_le _ _).trans (max_le hq_le
          ((Polynomial.degree_C_mul_X_pow_le _ _).trans (by simp)))
      exact mem_degreeLT_of_degree_le_of_coeff_zero hdeg (by simp [q_rem])
    have hq_split : q = C (q.coeff (N - 1)) * X ^ (N - 1) + q_rem := by simp [q_rem]
    have hn_norm' : multiIndexNorm (path N) = N := hn_norm
    have hAn_top : typeIPairing μ (typeIMOP μ n) (X ^ (N - 1) : ℝ[X]).eval = 1 :=
      (isNormalizedTypeIMOP_typeIMOP (hn N le_rfl)
        hN_le).typeIPairing_eval_eq_one_of_monic_natDegree (Polynomial.monic_X_pow (N - 1))
        (by rw [hn_norm']; simp)
    have hAn_rem : typeIPairing μ (typeIMOP μ n) q_rem.eval = 0 :=
      (isTypeIMOP_typeIMOP (hn N le_rfl) hN_le).typeIPairing_eval_eq_zero_of_mem_degreeLT
        (by rw [hn_norm']; exact hq_rem_lt)
    conv_lhs => rw [hq_split]
    rw [typeIPairing_right_add_eval hμ, typeIPairing_right_C_mul_eval, hAn_top,
      hAn_rem, mul_one, add_zero]
  have hAj_q (j : Fin r) : typeIPairing μ (typeIMOP μ (n + Pi.single j 1)) q.eval = 0 := by
    refine (isTypeIMOP_typeIMOP (hnj j) (by simp)).typeIPairing_eval_eq_zero_of_mem_degreeLT ?_
    have hn_norm' : multiIndexNorm (path N) = N := hn_norm
    rwa [multiIndexNorm_add, multiIndexNorm_single, hn_norm', Nat.add_sub_cancel]
  have hE_expand : typeIPairing μ E q.eval =
      typeIPairing μ (fun s ↦ (C x - X) * K s) q.eval -
        ((typeIIMOP μ n).eval x * typeIPairing μ (typeIMOP μ n) q.eval -
          ∑ j : Fin r, nnCoeffA μ n j * (typeIIMOP μ (n - Pi.single j 1)).eval x *
            typeIPairing μ (typeIMOP μ (n + Pi.single j 1)) q.eval) := by
    simp only [E]
    rw [typeIPairing_sub_eval hμ, typeIPairing_sub_eval hμ, typeIPairing_C_mul_eval,
      typeIPairing_sum_eval hμ]
    congr 2
    exact Finset.sum_congr rfl fun j _ ↦ typeIPairing_C_mul_eval _ _ q
  change typeIPairing μ E q.eval = 0
  rw [hE_expand, hK_left, hAn_q]
  simp_rw [hAj_q, mul_zero, Finset.sum_const_zero, sub_zero]
  dsimp only [c]
  ring

/-- **General `r` Daems–Kuijlaars Christoffel–Darboux identity**: along any normal nearest-neighbor
path from `0` to `n = path N` such that every neighbor `n + e_j` and every positive predecessor
`n - e_j` (`1 ≤ n j`) is normal,
`(x - y) ∑_{k < N} P_{path k}(x) A_{path (k + 1), i}(y) = P_n(x) A_{n, i}(y) -
∑ j, a_{n, j} P_{n - e_j}(x) A_{n + e_j, i}(y)`. -/
theorem christoffelDarboux_typeI {r : ℕ} {μ : Fin r → Measure ℝ} {path : ℕ → Fin r → ℕ}
    {N : ℕ} (h0 : path 0 = 0)
    (hstep : ∀ k < N, ∃ j : Fin r, path (k + 1) = path k + Pi.single j 1)
    (hn : ∀ k ≤ N, IsNormalMultiIndex μ (path k))
    (hnj : ∀ j : Fin r, IsNormalMultiIndex μ (path N + Pi.single j 1))
    (hmi : ∀ j : Fin r, 1 ≤ path N j → IsNormalMultiIndex μ (path N - Pi.single j 1))
    (i : Fin r) (x y : ℝ) :
    (x - y) * ∑ k ∈ Finset.range N,
        (typeIIMOP μ (path k)).eval x * (typeIMOP μ (path (k + 1)) i).eval y =
      (typeIIMOP μ (path N)).eval x * (typeIMOP μ (path N) i).eval y -
        ∑ j : Fin r, nnCoeffA μ (path N) j *
          (typeIIMOP μ (path N - Pi.single j 1)).eval x *
          (typeIMOP μ (path N + Pi.single j 1) i).eval y := by
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · simp [h0]
  · let n := path N
    let K := mopChristoffelDarbouxKernel μ path N x
    have hn_norm : multiIndexNorm n = N := multiIndexNorm_of_path h0 hstep le_rfl
    have hN_le : 1 ≤ multiIndexNorm n := by omega
    let E : Fin r → ℝ[X] := fun s ↦
      (C x - X) * K s - (C ((typeIIMOP μ n).eval x) * typeIMOP μ n s -
        ∑ j : Fin r, C (nnCoeffA μ n j * (typeIIMOP μ (n - Pi.single j 1)).eval x) *
          typeIMOP μ (n + Pi.single j 1) s)
    have hE_deg : ∀ s : Fin r, E s ∈ Polynomial.degreeLT ℝ (n s) := by
      intro s
      have hK_mem : K s ∈ Polynomial.degreeLT ℝ (n s) :=
        mopChristoffelDarbouxKernel_mem_degreeLT μ hstep x s
      have hAn_mem : C ((typeIIMOP μ n).eval x) * typeIMOP μ n s ∈ Polynomial.degreeLT ℝ (n s) :=
        C_mul_mem_degreeLT _ (typeIMOP_mem_degreeLT μ n s)
      have hsum_ne : ∑ j ∈ Finset.univ.erase s,
          C (nnCoeffA μ n j * (typeIIMOP μ (n - Pi.single j 1)).eval x) *
            typeIMOP μ (n + Pi.single j 1) s ∈ Polynomial.degreeLT ℝ (n s) := by
        refine Submodule.sum_mem _ fun j hj ↦ C_mul_mem_degreeLT _ ?_
        have hjs : s ≠ j := (Finset.mem_erase.mp hj).1.symm
        exact Polynomial.degreeLT_mono (by simp [hjs])
          (typeIMOP_mem_degreeLT μ (n + Pi.single j 1) s)
      have hpair_mem := christoffelDarboux_typeI_pair_mem_degreeLT h0 hstep hn hnj hmi x s
      have hCxK_mem : C x * K s ∈ Polynomial.degreeLT ℝ (n s) := C_mul_mem_degreeLT x hK_mem
      have hE_rew : E s =
          (C (nnCoeffA μ n s * (typeIIMOP μ (n - Pi.single s 1)).eval x) *
              typeIMOP μ (n + Pi.single s 1) s - X * K s) +
            C x * K s - C ((typeIIMOP μ n).eval x) * typeIMOP μ n s +
            ∑ j ∈ Finset.univ.erase s,
              C (nnCoeffA μ n j * (typeIIMOP μ (n - Pi.single j 1)).eval x) *
                typeIMOP μ (n + Pi.single j 1) s := by
        simp only [E]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s)]
        ring
      rw [hE_rew]
      exact Submodule.add_mem _
        (Submodule.sub_mem _ (Submodule.add_mem _ hpair_mem hCxK_mem) hAn_mem) hsum_ne
    have hE_pair : ∀ t < multiIndexNorm n, typeIPairing μ E (X ^ t : ℝ[X]).eval = 0 :=
      fun _ ht ↦ christoffelDarboux_typeI_pairing_pow hN_pos h0 hstep hn hnj x ht
    have hE0 := eq_zero_of_degreeLT_of_typeIPairing_pow (hn N le_rfl) hN_le hE_deg hE_pair
    have hi := congrArg (eval y) (congrFun hE0 i)
    simp only [E, K, mopChristoffelDarbouxKernel_def, Pi.zero_apply, eval_sub, eval_mul, eval_C,
      eval_X, eval_finsetSum, eval_zero] at hi
    exact sub_eq_zero.mp hi

/-- **Type I function Daems–Kuijlaars Christoffel–Darboux identity**: pointwise corollary of
`Polynomial.christoffelDarboux_typeI` for `Q_n(y) = ∑ i, A_{n, i}(y) w_i(y)`. -/
theorem christoffelDarboux_typeIFunction {r : ℕ} {μ : Fin r → Measure ℝ}
    (w : Fin r → ℝ → ℝ) {path : ℕ → Fin r → ℕ} {N : ℕ} (h0 : path 0 = 0)
    (hstep : ∀ k < N, ∃ j : Fin r, path (k + 1) = path k + Pi.single j 1)
    (hn : ∀ k ≤ N, IsNormalMultiIndex μ (path k))
    (hnj : ∀ j : Fin r, IsNormalMultiIndex μ (path N + Pi.single j 1))
    (hmi : ∀ j : Fin r, 1 ≤ path N j → IsNormalMultiIndex μ (path N - Pi.single j 1))
    (x y : ℝ) :
    (x - y) * ∑ k ∈ Finset.range N,
        (typeIIMOP μ (path k)).eval x * typeIFunction w (typeIMOP μ (path (k + 1))) y =
      (typeIIMOP μ (path N)).eval x * typeIFunction w (typeIMOP μ (path N)) y -
        ∑ j : Fin r, nnCoeffA μ (path N) j *
          (typeIIMOP μ (path N - Pi.single j 1)).eval x *
          typeIFunction w (typeIMOP μ (path N + Pi.single j 1)) y := by
  simp only [typeIFunction_def, Finset.mul_sum]
  have hterm : ∑ i : Fin r, (x - y) * ∑ k ∈ Finset.range N,
      (typeIIMOP μ (path k)).eval x * ((typeIMOP μ (path (k + 1)) i).eval y * w i y) =
      ∑ i : Fin r, ((typeIIMOP μ (path N)).eval x * ((typeIMOP μ (path N) i).eval y * w i y) -
        ∑ j : Fin r, nnCoeffA μ (path N) j *
          (typeIIMOP μ (path N - Pi.single j 1)).eval x *
          ((typeIMOP μ (path N + Pi.single j 1) i).eval y * w i y)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcd := congrArg (· * w i y)
      (christoffelDarboux_typeI h0 hstep hn hnj hmi i x y)
    calc
      (x - y) * ∑ k ∈ Finset.range N,
          (typeIIMOP μ (path k)).eval x * ((typeIMOP μ (path (k + 1)) i).eval y * w i y)
          = ((x - y) * ∑ k ∈ Finset.range N,
              (typeIIMOP μ (path k)).eval x * (typeIMOP μ (path (k + 1)) i).eval y) * w i y := by
            simp only [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
            ring
      _ = ((typeIIMOP μ (path N)).eval x * (typeIMOP μ (path N) i).eval y) * w i y -
            ∑ j : Fin r, (nnCoeffA μ (path N) j *
              (typeIIMOP μ (path N - Pi.single j 1)).eval x *
              (typeIMOP μ (path N + Pi.single j 1) i).eval y) * w i y := by
            simpa only [sub_mul, Finset.sum_mul] using hcd
      _ = _ := by
            congr 1
            · ring
            · refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
  calc
    ∑ k ∈ Finset.range N, ∑ i : Fin r,
        (x - y) * ((typeIIMOP μ (path k)).eval x * ((typeIMOP μ (path (k + 1)) i).eval y * w i y))
        = ∑ i : Fin r, (x - y) * ∑ k ∈ Finset.range N,
            (typeIIMOP μ (path k)).eval x * ((typeIMOP μ (path (k + 1)) i).eval y * w i y) := by
          rw [Finset.sum_comm]; simp only [Finset.mul_sum]
    _ = ∑ i : Fin r, ((typeIIMOP μ (path N)).eval x * ((typeIMOP μ (path N) i).eval y * w i y) -
          ∑ j : Fin r, nnCoeffA μ (path N) j *
            (typeIIMOP μ (path N - Pi.single j 1)).eval x *
            ((typeIMOP μ (path N + Pi.single j 1) i).eval y * w i y)) := hterm
    _ = _ := by
          rw [Finset.sum_sub_distrib]
          congr 1
          rw [Finset.sum_comm]

/-! ### Section 3: Explicit `r = 2` Stepline Christoffel–Darboux and Root Identities -/

/-- **Two-measure stepline Christoffel–Darboux polynomial identity**: for every `N : ℕ` (including
`N = 0, 1`), under stepline normality up to `N + 2`,
`(X - C y) ∑_{k < N} A_{k+1, i}(y) P_k = A_{N, i}(y) P_N - c_N A_{N+1, i}(y) P_{N-1} -
d_N A_{N+1, i}(y) P_{N-2} - d_{N+1} A_{N+2, i}(y) P_{N-1}` in `ℝ[X]`. -/
theorem stepline_christoffelDarboux_two_poly {μ : Fin 2 → Measure ℝ} (N : ℕ)
    (hn : ∀ m ≤ N + 2, IsNormalMultiIndex μ (steplineIndex 2 m)) (i : Fin 2) (y : ℝ) :
    (X - C y) * ∑ k ∈ Finset.range N,
        C ((typeIMOP μ (steplineIndex 2 (k + 1)) i).eval y) *
          typeIIMOP μ (steplineIndex 2 k) =
      C ((typeIMOP μ (steplineIndex 2 N) i).eval y) * typeIIMOP μ (steplineIndex 2 N) -
        C (steplineRecCoeff μ N 1 * (typeIMOP μ (steplineIndex 2 (N + 1)) i).eval y) *
          typeIIMOP μ (steplineIndex 2 (N - 1)) -
        C (steplineRecCoeff μ N 2 * (typeIMOP μ (steplineIndex 2 (N + 1)) i).eval y) *
          typeIIMOP μ (steplineIndex 2 (N - 2)) -
        C (steplineRecCoeff μ (N + 1) 2 * (typeIMOP μ (steplineIndex 2 (N + 2)) i).eval y) *
          typeIIMOP μ (steplineIndex 2 (N - 1)) := by
  let P : ℕ → ℝ[X] := fun m ↦ typeIIMOP μ (steplineIndex 2 m)
  let a : ℕ → ℝ := fun m ↦ (typeIMOP μ (steplineIndex 2 m) i).eval y
  let c : ℕ → ℕ → ℝ := steplineRecCoeff μ
  have h_ind : ∀ M ≤ N,
      (X - C y) * ∑ k ∈ Finset.range M, C (a (k + 1)) * P k =
        C (a M) * P M - C (c M 1 * a (M + 1)) * P (M - 1) -
          C (c M 2 * a (M + 1)) * P (M - 2) - C (c (M + 1) 2 * a (M + 2)) * P (M - 1) := by
    intro M hM
    induction M with
    | zero =>
        have ha0 : a 0 = 0 := by simp [a]
        have hc01 : c 0 1 = 0 := steplineRecCoeff_of_lt μ (by omega)
        have hc02 : c 0 2 = 0 := steplineRecCoeff_of_lt μ (by omega)
        have hc12 : c 1 2 = 0 := steplineRecCoeff_of_lt μ (by omega)
        simp [ha0, hc01, hc02, hc12]
    | succ M ih =>
        have hM_le : M ≤ N := by omega
        have hrecII := stepline_recurrence_typeII (r := 2) (by omega) M (fun m hm ↦ hn m (by omega))
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          Nat.sub_zero, ← add_assoc] at hrecII
        have hrecI := congrArg (eval y)
          (congrFun (stepline_recurrence_typeI (r := 2) (by omega) (n := M + 1) (by omega)
            (fun m hm ↦ hn m (by omega))) i)
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          Nat.add_sub_cancel, eval_add, eval_mul, eval_X, eval_C, ← add_assoc] at hrecI
        have hterm : (X - C y) * (C (a (M + 1)) * P M) =
            C (a (M + 1)) * (X * P M) - C (y * a (M + 1)) * P M := by
          simp only [map_mul]; ring
        rw [Finset.sum_range_succ, mul_add, ih hM_le, hterm]
        dsimp only [P, a, c]
        change _ = C ((typeIMOP μ (steplineIndex 2 (M + 1)) i).eval y) *
            typeIIMOP μ (steplineIndex 2 (M + 1)) -
          C (steplineRecCoeff μ (M + 1) 1 *
              (typeIMOP μ (steplineIndex 2 (M + 2)) i).eval y) *
            typeIIMOP μ (steplineIndex 2 M) -
          C (steplineRecCoeff μ (M + 1) 2 *
              (typeIMOP μ (steplineIndex 2 (M + 2)) i).eval y) *
            typeIIMOP μ (steplineIndex 2 (M + 1 - 2)) -
          C (steplineRecCoeff μ (M + 2) 2 *
              (typeIMOP μ (steplineIndex 2 (M + 3)) i).eval y) *
            typeIIMOP μ (steplineIndex 2 M)
        have hrecI' : y * (typeIMOP μ (steplineIndex 2 (M + 1)) i).eval y =
            (typeIMOP μ (steplineIndex 2 M) i).eval y +
              steplineRecCoeff μ M 0 * (typeIMOP μ (steplineIndex 2 (M + 1)) i).eval y +
              steplineRecCoeff μ (M + 1) 1 * (typeIMOP μ (steplineIndex 2 (M + 2)) i).eval y +
              steplineRecCoeff μ (M + 2) 2 * (typeIMOP μ (steplineIndex 2 (M + 3)) i).eval y := by
          simpa only [Nat.add_zero, show M + 1 + 1 = M + 2 by omega,
            show M + 1 + 2 = M + 3 by omega, show M + 3 - 1 = M + 2 by omega,
            Nat.add_sub_cancel] using hrecI
        rw [hrecII, hrecI']
        simp only [map_add, map_mul]
        rcases M with rfl | M
        · have hc12 : steplineRecCoeff μ 1 2 = 0 := steplineRecCoeff_of_lt μ (by omega)
          simp only [hc12, map_zero, zero_mul, sub_zero]
          ring
        · have hsub1 : M + 1 + 1 - 2 = M + 1 - 1 := by omega
          rw [hsub1]
          ring
  exact h_ind N le_rfl

/-- **Two-measure stepline Christoffel–Darboux identity (pointwise)**: evaluation of
`Polynomial.stepline_christoffelDarboux_two_poly` at `x`. -/
theorem stepline_christoffelDarboux_two {μ : Fin 2 → Measure ℝ} (N : ℕ)
    (hn : ∀ m ≤ N + 2, IsNormalMultiIndex μ (steplineIndex 2 m)) (i : Fin 2) (x y : ℝ) :
    (x - y) * ∑ k ∈ Finset.range N,
        (typeIIMOP μ (steplineIndex 2 k)).eval x *
          (typeIMOP μ (steplineIndex 2 (k + 1)) i).eval y =
      (typeIIMOP μ (steplineIndex 2 N)).eval x * (typeIMOP μ (steplineIndex 2 N) i).eval y -
        steplineRecCoeff μ N 1 * (typeIIMOP μ (steplineIndex 2 (N - 1))).eval x *
          (typeIMOP μ (steplineIndex 2 (N + 1)) i).eval y -
        steplineRecCoeff μ N 2 * (typeIIMOP μ (steplineIndex 2 (N - 2))).eval x *
          (typeIMOP μ (steplineIndex 2 (N + 1)) i).eval y -
        steplineRecCoeff μ (N + 1) 2 * (typeIIMOP μ (steplineIndex 2 (N - 1))).eval x *
          (typeIMOP μ (steplineIndex 2 (N + 2)) i).eval y := by
  have hev := congrArg (eval x) (stepline_christoffelDarboux_two_poly N hn i y)
  simp only [eval_sub, eval_mul, eval_X, eval_C, eval_finsetSum] at hev
  calc
    (x - y) * ∑ k ∈ Finset.range N,
        (typeIIMOP μ (steplineIndex 2 k)).eval x *
          (typeIMOP μ (steplineIndex 2 (k + 1)) i).eval y
        = (x - y) * ∑ k ∈ Finset.range N,
            (typeIMOP μ (steplineIndex 2 (k + 1)) i).eval y *
              (typeIIMOP μ (steplineIndex 2 k)).eval x := by
          congr 1; refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    _ = _ := by rw [hev]; ring

/-- **Two-measure Type I function stepline Christoffel–Darboux identity**: pointwise
specialization of `Polynomial.stepline_christoffelDarboux_two` to `Q_n = ∑ i, A_{n, i} w_i`. -/
theorem stepline_christoffelDarboux_typeIFunction_two {μ : Fin 2 → Measure ℝ}
    (w : Fin 2 → ℝ → ℝ) (N : ℕ)
    (hn : ∀ m ≤ N + 2, IsNormalMultiIndex μ (steplineIndex 2 m)) (x y : ℝ) :
    (x - y) * ∑ k ∈ Finset.range N,
        (typeIIMOP μ (steplineIndex 2 k)).eval x *
          typeIFunction w (typeIMOP μ (steplineIndex 2 (k + 1))) y =
      (typeIIMOP μ (steplineIndex 2 N)).eval x *
          typeIFunction w (typeIMOP μ (steplineIndex 2 N)) y -
        steplineRecCoeff μ N 1 * (typeIIMOP μ (steplineIndex 2 (N - 1))).eval x *
          typeIFunction w (typeIMOP μ (steplineIndex 2 (N + 1))) y -
        steplineRecCoeff μ N 2 * (typeIIMOP μ (steplineIndex 2 (N - 2))).eval x *
          typeIFunction w (typeIMOP μ (steplineIndex 2 (N + 1))) y -
        steplineRecCoeff μ (N + 1) 2 * (typeIIMOP μ (steplineIndex 2 (N - 1))).eval x *
          typeIFunction w (typeIMOP μ (steplineIndex 2 (N + 2))) y := by
  have h0 := congrArg (· * w 0 y) (stepline_christoffelDarboux_two N hn 0 x y)
  have h1 := congrArg (· * w 1 y) (stepline_christoffelDarboux_two N hn 1 x y)
  simp only [typeIFunction_def, Fin.sum_univ_two]
  calc
    (x - y) * ∑ k ∈ Finset.range N,
        (typeIIMOP μ (steplineIndex 2 k)).eval x *
          ((typeIMOP μ (steplineIndex 2 (k + 1)) 0).eval y * w 0 y +
            (typeIMOP μ (steplineIndex 2 (k + 1)) 1).eval y * w 1 y)
        = ((x - y) * ∑ k ∈ Finset.range N,
            (typeIIMOP μ (steplineIndex 2 k)).eval x *
              (typeIMOP μ (steplineIndex 2 (k + 1)) 0).eval y) * w 0 y +
          ((x - y) * ∑ k ∈ Finset.range N,
            (typeIIMOP μ (steplineIndex 2 k)).eval x *
              (typeIMOP μ (steplineIndex 2 (k + 1)) 1).eval y) * w 1 y := by
          simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
          congr 1 <;> refine Finset.sum_congr rfl fun k _ ↦ by ring
    _ = _ := by rw [h0, h1]; ring

/-- **Linear-combination two-measure stepline Christoffel–Darboux identity**: polynomial identity
in `ℝ[X]` for any real linear combination `C₁ * A_{m, 0}(y) + C₂ * A_{m, 1}(y)`. -/
theorem stepline_christoffelDarboux_linear_poly {μ : Fin 2 → Measure ℝ} (N : ℕ)
    (hn : ∀ m ≤ N + 2, IsNormalMultiIndex μ (steplineIndex 2 m)) (C₁ C₂ y : ℝ) :
    (X - C y) * ∑ k ∈ Finset.range N,
        C (C₁ * (typeIMOP μ (steplineIndex 2 (k + 1)) 0).eval y +
          C₂ * (typeIMOP μ (steplineIndex 2 (k + 1)) 1).eval y) *
          typeIIMOP μ (steplineIndex 2 k) =
      C (C₁ * (typeIMOP μ (steplineIndex 2 N) 0).eval y +
          C₂ * (typeIMOP μ (steplineIndex 2 N) 1).eval y) *
          typeIIMOP μ (steplineIndex 2 N) -
        C (steplineRecCoeff μ N 1 *
            (C₁ * (typeIMOP μ (steplineIndex 2 (N + 1)) 0).eval y +
              C₂ * (typeIMOP μ (steplineIndex 2 (N + 1)) 1).eval y)) *
          typeIIMOP μ (steplineIndex 2 (N - 1)) -
        C (steplineRecCoeff μ N 2 *
            (C₁ * (typeIMOP μ (steplineIndex 2 (N + 1)) 0).eval y +
              C₂ * (typeIMOP μ (steplineIndex 2 (N + 1)) 1).eval y)) *
          typeIIMOP μ (steplineIndex 2 (N - 2)) -
        C (steplineRecCoeff μ (N + 1) 2 *
            (C₁ * (typeIMOP μ (steplineIndex 2 (N + 2)) 0).eval y +
              C₂ * (typeIMOP μ (steplineIndex 2 (N + 2)) 1).eval y)) *
          typeIIMOP μ (steplineIndex 2 (N - 1)) := by
  have h0 := congrArg (C C₁ * ·) (stepline_christoffelDarboux_two_poly N hn 0 y)
  have h1 := congrArg (C C₂ * ·) (stepline_christoffelDarboux_two_poly N hn 1 y)
  simp only [map_add, map_mul] at h0 h1 ⊢
  calc
    (X - C y) * ∑ k ∈ Finset.range N,
        (C C₁ * C ((typeIMOP μ (steplineIndex 2 (k + 1)) 0).eval y) +
          C C₂ * C ((typeIMOP μ (steplineIndex 2 (k + 1)) 1).eval y)) *
          typeIIMOP μ (steplineIndex 2 k)
        = C C₁ * ((X - C y) * ∑ k ∈ Finset.range N,
            C ((typeIMOP μ (steplineIndex 2 (k + 1)) 0).eval y) *
              typeIIMOP μ (steplineIndex 2 k)) +
          C C₂ * ((X - C y) * ∑ k ∈ Finset.range N,
            C ((typeIMOP μ (steplineIndex 2 (k + 1)) 1).eval y) *
              typeIIMOP μ (steplineIndex 2 k)) := by
          simp only [add_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
          congr 1 <;> refine Finset.sum_congr rfl fun k _ ↦ by ring
    _ = _ := by rw [h0, h1]; ring

/-- **Divided Christoffel–Darboux polynomial identity at a root**: when `P_N(y) = 0` and
`(C₁, C₂)` satisfies the boundary vanishing conditions at `N + 1` and `N + 2`, the weighted
Christoffel–Darboux polynomial equals `(C₁ A_{N, 0}(y) + C₂ A_{N, 1}(y)) * (P_N /ₘ (X - C y))`. -/
theorem stepline_christoffelDarboux_root_divByMonic {μ : Fin 2 → Measure ℝ} (N : ℕ)
    (hn : ∀ m ≤ N + 2, IsNormalMultiIndex μ (steplineIndex 2 m)) {C₁ C₂ y : ℝ}
    (hyP : (typeIIMOP μ (steplineIndex 2 N)).eval y = 0)
    (hy1 : C₁ * (typeIMOP μ (steplineIndex 2 (N + 1)) 0).eval y +
      C₂ * (typeIMOP μ (steplineIndex 2 (N + 1)) 1).eval y = 0)
    (hy2 : C₁ * (typeIMOP μ (steplineIndex 2 (N + 2)) 0).eval y +
      C₂ * (typeIMOP μ (steplineIndex 2 (N + 2)) 1).eval y = 0) :
    ∑ k ∈ Finset.range N,
        C (C₁ * (typeIMOP μ (steplineIndex 2 (k + 1)) 0).eval y +
          C₂ * (typeIMOP μ (steplineIndex 2 (k + 1)) 1).eval y) *
          typeIIMOP μ (steplineIndex 2 k) =
      C (C₁ * (typeIMOP μ (steplineIndex 2 N) 0).eval y +
          C₂ * (typeIMOP μ (steplineIndex 2 N) 1).eval y) *
        (typeIIMOP μ (steplineIndex 2 N) /ₘ (X - C y)) := by
  have hlin := stepline_christoffelDarboux_linear_poly N hn C₁ C₂ y
  rw [hy1, hy2] at hlin
  simp only [mul_zero, map_zero, zero_mul, sub_zero] at hlin
  have hdiv : (X - C y) * (typeIIMOP μ (steplineIndex 2 N) /ₘ (X - C y)) =
      typeIIMOP μ (steplineIndex 2 N) :=
    Polynomial.mul_divByMonic_eq_iff_isRoot.mpr hyP
  refine mul_left_cancel₀ (Polynomial.monic_X_sub_C y).ne_zero ?_
  calc
    (X - C y) * ∑ k ∈ Finset.range N,
        C (C₁ * (typeIMOP μ (steplineIndex 2 (k + 1)) 0).eval y +
          C₂ * (typeIMOP μ (steplineIndex 2 (k + 1)) 1).eval y) *
          typeIIMOP μ (steplineIndex 2 k)
        = C (C₁ * (typeIMOP μ (steplineIndex 2 N) 0).eval y +
            C₂ * (typeIMOP μ (steplineIndex 2 N) 1).eval y) *
            ((X - C y) * (typeIIMOP μ (steplineIndex 2 N) /ₘ (X - C y))) := by
          rw [hlin, hdiv]
    _ = _ := by ring

/-- **Diagonal root Christoffel–Darboux derivative formula**: under the root and eigenvector
vanishing hypotheses of `Polynomial.stepline_christoffelDarboux_root_divByMonic`, evaluating at `y`
yields `∑_{k < N} P_k(y) (C₁ A_{k+1, 0}(y) + C₂ A_{k+1, 1}(y)) =
P_N'(y) (C₁ A_{N, 0}(y) + C₂ A_{N, 1}(y))`. -/
theorem stepline_christoffelDarboux_root_diag {μ : Fin 2 → Measure ℝ} (N : ℕ)
    (hn : ∀ m ≤ N + 2, IsNormalMultiIndex μ (steplineIndex 2 m)) {C₁ C₂ y : ℝ}
    (hyP : (typeIIMOP μ (steplineIndex 2 N)).eval y = 0)
    (hy1 : C₁ * (typeIMOP μ (steplineIndex 2 (N + 1)) 0).eval y +
      C₂ * (typeIMOP μ (steplineIndex 2 (N + 1)) 1).eval y = 0)
    (hy2 : C₁ * (typeIMOP μ (steplineIndex 2 (N + 2)) 0).eval y +
      C₂ * (typeIMOP μ (steplineIndex 2 (N + 2)) 1).eval y = 0) :
    ∑ k ∈ Finset.range N,
        (typeIIMOP μ (steplineIndex 2 k)).eval y *
          (C₁ * (typeIMOP μ (steplineIndex 2 (k + 1)) 0).eval y +
            C₂ * (typeIMOP μ (steplineIndex 2 (k + 1)) 1).eval y) =
      (typeIIMOP μ (steplineIndex 2 N)).derivative.eval y *
        (C₁ * (typeIMOP μ (steplineIndex 2 N) 0).eval y +
          C₂ * (typeIMOP μ (steplineIndex 2 N) 1).eval y) := by
  let Q := typeIIMOP μ (steplineIndex 2 N) /ₘ (X - C y)
  have hdiv : (X - C y) * Q = typeIIMOP μ (steplineIndex 2 N) :=
    Polynomial.mul_divByMonic_eq_iff_isRoot.mpr hyP
  have hderiv := congrArg Polynomial.derivative hdiv
  rw [Polynomial.derivative_mul, Polynomial.derivative_X_sub_C, one_mul] at hderiv
  have hQ_eval : Q.eval y = (typeIIMOP μ (steplineIndex 2 N)).derivative.eval y := by
    have hev := congrArg (eval y) hderiv
    simpa only [eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero]
      using hev
  have hcd := congrArg (eval y) (stepline_christoffelDarboux_root_divByMonic N hn hyP hy1 hy2)
  simp only [eval_finsetSum, eval_mul, eval_C] at hcd
  change _ = (C₁ * (typeIMOP μ (steplineIndex 2 N) 0).eval y +
    C₂ * (typeIMOP μ (steplineIndex 2 N) 1).eval y) * Q.eval y at hcd
  rw [hQ_eval] at hcd
  calc
    ∑ k ∈ Finset.range N,
        (typeIIMOP μ (steplineIndex 2 k)).eval y *
          (C₁ * (typeIMOP μ (steplineIndex 2 (k + 1)) 0).eval y +
            C₂ * (typeIMOP μ (steplineIndex 2 (k + 1)) 1).eval y)
        = ∑ k ∈ Finset.range N,
            (C₁ * (typeIMOP μ (steplineIndex 2 (k + 1)) 0).eval y +
              C₂ * (typeIMOP μ (steplineIndex 2 (k + 1)) 1).eval y) *
              (typeIIMOP μ (steplineIndex 2 k)).eval y :=
          Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    _ = _ := by rw [hcd]; ring

end Polynomial
