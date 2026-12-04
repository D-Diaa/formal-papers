module

public import PaperLib.RepresentationTheory.Padic.CasselmanShalika.RankinSelbergEuler
public import PaperLib.RepresentationTheory.Padic.LocalRankinSelberg.FractionalIdeal
public import PaperLib.RepresentationTheory.ZelevinskySegmentLanglands.SupercuspidalSegments
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Div

/-!
# Local Rankin--Selberg Integrals, JPSS Fractional Ideals, and Explicit Local $L$-Factors

Formalization (under standard Lean axioms) of the JPSS (1983, §§2--3, §§7--8) local
Rankin--Selberg integrals for $\mathrm{GL}_n(F) \times \mathrm{GL}_m(F)$ over a non-Archimedean
local field $F$, their fractional $\mathbb{C}[X, X^{-1}]$-ideal structure (`JPSSIntegralFamily`
and the asymptotic-expansion denominator theorem), and explicit canonical GCD Euler polynomials
and local $L$-factors for unramified $\mathrm{GL}_n \times \mathrm{GL}_m$, $\mathrm{GL}_1 \times
\mathrm{GL}_1$ (Tate), $\mathrm{GL}_2 \times \mathrm{GL}_1$ (principal series, twisted Steinberg,
supercuspidal), and $\mathrm{GL}_2 \times \mathrm{GL}_2$ (principal series vs. unitary and
$|\det|^{1/2}$-shifted Steinberg).
-/

public section

open Filter Matrix MeasureTheory Polynomial Topology ValuativeRel
open ValueDistribution (evalRatFunc evalRatFunc_def evalRatFunc_zero evalRatFunc_one
  evalRatFunc_algebraMap)
open scoped ENNReal NNReal NNRat Pointwise

namespace PaperLib.LocalRankinSelberg
universe u

/-! ### Section 1: JPSS equal-rank ($m = n$) and unequal-rank ($m < n$) integrands & integrals -/
section JPSSIntegrals
private lemma genericUnipotentChar_ne_zero {F : Type u} [Field F] [TopologicalSpace F] {n : ℕ}
    {ψ : AddChar F ℂ} (hψ : ZelevinskyLanglands.IsSmoothUnitaryChar ψ)
    (u : AutomorphicForm.maxUnipotentSubgroup F n) :
    PaperLib.ZelevinskyLanglands.genericUnipotentChar F n ψ u ≠ 0 := by
  rw [PaperLib.ZelevinskyLanglands.genericUnipotentChar_apply]
  exact norm_pos_iff.mp
    (by rw [((ZelevinskyLanglands.isSmoothUnitaryChar_def ψ).mp hψ).2.1]; norm_num)
private lemma nuComplexChar_maxUnipotent {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {n : ℕ} (s : ℂ)
    (u : AutomorphicForm.maxUnipotentSubgroup F n) :
    (PaperLib.ZelevinskyLanglands.nuComplexChar F n s (u : GL (Fin n) F) : ℂ) = 1 := by
  have hu : (u : GL (Fin n) F) ∈ TauCeti.upperUnitriangularGroup (Fin n) F := by
    rw [← CasselmanShalika.maxUnipotentSubgroup_eq_upperUnitriangularGroup]; exact u.2
  let u' : TauCeti.upperUnitriangularGroup (Fin n) F := ⟨u.1, hu⟩
  have hdet : ((u : GL (Fin n) F).det : F) = 1 := by
    change (u' : GL (Fin n) F).val.det = 1
    rw [Matrix.det_of_isUpperTriangular (TauCeti.UpperUnitriangularGroup.isUpperTriangular u')]
    exact Finset.prod_eq_one fun i _ ↦ TauCeti.UpperUnitriangularGroup.apply_diag u' i
  rw [PaperLib.ZelevinskyLanglands.coe_nuComplexChar, PaperLib.ZelevinskyLanglands.nuChar_apply]
  change (((TauCeti.normalizedAbsoluteValue F ((u : GL (Fin n) F).det : F) : ℚ≥0) : ℝ) : ℂ) ^ s = 1
  rw [hdet, map_one, NNRat.cast_one, Complex.ofReal_one, Complex.one_cpow]
private lemma vecMul_lastBasisRow_maxUnipotent {R : Type*} [CommRing R] {n : ℕ} (hn : 0 < n)
    (u : AutomorphicForm.maxUnipotentSubgroup R n) :
    Matrix.vecMul (CasselmanShalika.lastBasisRow R hn) (u : GL (Fin n) R).val =
      CasselmanShalika.lastBasisRow R hn :=
  CasselmanShalika.vecMul_lastBasisRow_upperUnitriangular hn
    ⟨u.1, CasselmanShalika.maxUnipotentSubgroup_eq_upperUnitriangularGroup R n ▸ u.2⟩
section LocalFieldIntegrals
variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
/-- Equal-rank ($m = n$) JPSS integrand $g \mapsto W_1(g) W_2(g) \Phi(e_n g) |\det g|_F^s$. -/
noncomputable def jpssEqualRankIntegrand {n : ℕ} (hn : 0 < n) (W₁ W₂ : GL (Fin n) F → ℂ)
    (Φ : (Fin n → F) → ℂ) (s : ℂ) (g : GL (Fin n) F) : ℂ :=
  W₁ g * W₂ g * Φ (Matrix.vecMul (CasselmanShalika.lastBasisRow F hn) g.val) *
    (PaperLib.ZelevinskyLanglands.nuComplexChar F n s g : ℂ)
@[simp, grind =] theorem jpssEqualRankIntegrand_apply {n : ℕ} (hn : 0 < n)
    (W₁ W₂ : GL (Fin n) F → ℂ) (Φ : (Fin n → F) → ℂ) (s : ℂ) (g : GL (Fin n) F) :
    jpssEqualRankIntegrand F hn W₁ W₂ Φ s g =
      W₁ g * W₂ g * Φ (Matrix.vecMul (CasselmanShalika.lastBasisRow F hn) g.val) *
        (PaperLib.ZelevinskyLanglands.nuComplexChar F n s g : ℂ) := by rfl
/-- Equal-rank ($m = n$) JPSS integral over $N_n(F) \backslash \mathrm{GL}_n(F)$. -/
@[expose] noncomputable def jpssEqualRankIntegral {n : ℕ} (hn : 0 < n)
    [MeasurableSpace (AutomorphicForm.RightCosetQuotient
      (AutomorphicForm.maxUnipotentSubgroup F n))]
    (μ : Measure (AutomorphicForm.RightCosetQuotient (AutomorphicForm.maxUnipotentSubgroup F n)))
    (W₁ W₂ : GL (Fin n) F → ℂ) (Φ : (Fin n → F) → ℂ) (s : ℂ) : ℂ :=
  ∫ z : AutomorphicForm.RightCosetQuotient (AutomorphicForm.maxUnipotentSubgroup F n),
    AutomorphicForm.leftCosetEval (AutomorphicForm.maxUnipotentSubgroup F n)
      (jpssEqualRankIntegrand F hn W₁ W₂ Φ s) z ∂μ
variable {F}
/-- Left $N_n(F)$-invariance of `jpssEqualRankIntegrand`. -/
theorem jpssEqualRankIntegrand_left_unipotent {n : ℕ} (hn : 0 < n) {ψ : AddChar F ℂ}
    (hψ : ZelevinskyLanglands.IsSmoothUnitaryChar ψ) {W₁ W₂ : GL (Fin n) F → ℂ}
    (hW₁ : ∀ (u : AutomorphicForm.maxUnipotentSubgroup F n) (g : GL (Fin n) F),
      W₁ ((u : GL (Fin n) F) * g) =
        PaperLib.ZelevinskyLanglands.genericUnipotentChar F n ψ u * W₁ g)
    (hW₂ : ∀ (u : AutomorphicForm.maxUnipotentSubgroup F n) (g : GL (Fin n) F),
      W₂ ((u : GL (Fin n) F) * g) =
        (PaperLib.ZelevinskyLanglands.genericUnipotentChar F n ψ u)⁻¹ * W₂ g)
    (Φ : (Fin n → F) → ℂ) (s : ℂ) (u : AutomorphicForm.maxUnipotentSubgroup F n)
    (g : GL (Fin n) F) :
    jpssEqualRankIntegrand F hn W₁ W₂ Φ s ((u : GL (Fin n) F) * g) =
      jpssEqualRankIntegrand F hn W₁ W₂ Φ s g := by
  have hne := genericUnipotentChar_ne_zero hψ u
  simp only [jpssEqualRankIntegrand, hW₁ u g, hW₂ u g, Units.val_mul, ← Matrix.vecMul_vecMul,
    vecMul_lastBasisRow_maxUnipotent hn u, map_mul, nuComplexChar_maxUnipotent s u, one_mul]
  field_simp [hne]
/-- Central-shift scaling of `jpssEqualRankIntegrand` under $g \mapsto (z I_n) g$. -/
theorem jpssEqualRankIntegrand_scalar_mul {n : ℕ} (hn : 0 < n)
    {W₁ W₂ : GL (Fin n) F → ℂ} {ω₁ ω₂ : Fˣ → ℂ}
    (hω₁ : ∀ (z : Fˣ) (g : GL (Fin n) F),
      W₁ (ZelevinskyLanglands.scalarGL n z * g) = ω₁ z * W₁ g)
    (hω₂ : ∀ (z : Fˣ) (g : GL (Fin n) F),
      W₂ (ZelevinskyLanglands.scalarGL n z * g) = ω₂ z * W₂ g)
    (Φ : (Fin n → F) → ℂ) (s : ℂ) (z : Fˣ) (g : GL (Fin n) F) :
    jpssEqualRankIntegrand F hn W₁ W₂ Φ s (ZelevinskyLanglands.scalarGL n z * g) =
      ω₁ z * ω₂ z * ((TauCeti.normalizedAbsoluteValue F (z : F) : ℝ) : ℂ) ^ ((n : ℂ) * s) *
        jpssEqualRankIntegrand F hn W₁ W₂ (fun v ↦ Φ ((z : F) • v)) s g := by
  have hvec : Matrix.vecMul (CasselmanShalika.lastBasisRow F hn)
        ((ZelevinskyLanglands.scalarGL n z * g).val) =
      (z : F) • Matrix.vecMul (CasselmanShalika.lastBasisRow F hn) g.val := by
    rw [Units.val_mul, ← Matrix.vecMul_vecMul, ZelevinskyLanglands.scalarGL_val,
      show Matrix.vecMul (CasselmanShalika.lastBasisRow F hn)
          (Matrix.diagonal fun _ : Fin n ↦ (z : F)) =
        (z : F) • CasselmanShalika.lastBasisRow F hn from
          funext fun i ↦ by simp [Matrix.vecMul_diagonal, mul_comm], Matrix.smul_vecMul]
  have hnu :
      (PaperLib.ZelevinskyLanglands.nuComplexChar F n s
        (ZelevinskyLanglands.scalarGL n z) : ℂ) =
      ((TauCeti.normalizedAbsoluteValue F (z : F) : ℝ) : ℂ) ^ ((n : ℂ) * s) := by
    rw [PaperLib.ZelevinskyLanglands.coe_nuComplexChar, PaperLib.ZelevinskyLanglands.nuChar_apply,
      ZelevinskyLanglands.det_scalarGL, map_pow, NNRat.cast_pow, NNReal.coe_pow]
    set a : ℝ := (TauCeti.normalizedAbsoluteValue F (z : F) : ℝ)
    have ha : (0 : ℝ) < a := NNRat.cast_pos.mpr ((TauCeti.normalizedAbsoluteValue F).pos z.ne_zero)
    change ((a ^ n : ℝ) : ℂ) ^ s = (a : ℂ) ^ ((n : ℂ) * s)
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (pow_pos ha n).ne'),
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne'),
      ← Complex.ofReal_log (pow_pos ha n).le, Real.log_pow, ← Complex.ofReal_log ha.le]
    congr 1; push_cast; ring
  rw [jpssEqualRankIntegrand, jpssEqualRankIntegrand, hω₁ z g, hω₂ z g, hvec, map_mul,
    Units.val_mul, hnu]; ring
end LocalFieldIntegrals
private def shearNilpMat {R : Type*} [CommRing R] {m j n : ℕ} (_hmn : m + j ≤ n)
    (X : Matrix (Fin j) (Fin m) R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun r c ↦ if hr : m ≤ r.1 ∧ r.1 < m + j then
    if hc : c.1 < m then X ⟨r.1 - m, by omega⟩ ⟨c.1, hc⟩ else 0 else 0
private lemma shearNilpMat_mul_zero {R : Type*} [CommRing R] {m j n : ℕ} (hmn : m + j ≤ n)
    (X Y : Matrix (Fin j) (Fin m) R) : shearNilpMat hmn X * shearNilpMat hmn Y = 0 := by
  ext r c; rw [Matrix.mul_apply, Matrix.zero_apply]; refine Finset.sum_eq_zero fun k _ ↦ ?_
  simp only [shearNilpMat, Matrix.of_apply]
  by_cases hk : k.1 < m
  · simp [show ¬ (m ≤ k.1 ∧ k.1 < m + j) by omega]
  · simp [hk]
private lemma shearNilpMat_add {R : Type*} [CommRing R] {m j n : ℕ} (hmn : m + j ≤ n)
    (X Y : Matrix (Fin j) (Fin m) R) :
    shearNilpMat hmn X + shearNilpMat hmn Y = shearNilpMat hmn (X + Y) := by
  ext r c; simp only [Matrix.add_apply, shearNilpMat, Matrix.of_apply]; split_ifs <;> simp
private lemma shearNilpMat_zero {R : Type*} [CommRing R] {m j n : ℕ} (hmn : m + j ≤ n) :
    shearNilpMat hmn (0 : Matrix (Fin j) (Fin m) R) = 0 := by
  ext r c; simp only [shearNilpMat, Matrix.of_apply, Matrix.zero_apply]; split_ifs <;> rfl
private def shearUnipotent {R : Type*} [CommRing R] {m j n : ℕ} (hmn : m + j ≤ n)
    (X : Matrix (Fin j) (Fin m) R) : GL (Fin n) R :=
  ⟨1 + shearNilpMat hmn X, 1 + shearNilpMat hmn (-X),
    by simp only [mul_add, add_mul, one_mul, mul_one, shearNilpMat_mul_zero, add_zero, add_assoc,
      shearNilpMat_add, add_neg_cancel, shearNilpMat_zero],
    by simp only [mul_add, add_mul, one_mul, mul_one, shearNilpMat_mul_zero, add_zero, add_assoc,
      shearNilpMat_add, neg_add_cancel, shearNilpMat_zero]⟩
/-- JPSS unequal-rank ($m + j < n$) shear embedding
$(h, x) \mapsto \begin{pmatrix} h & 0 & 0 \\ x & I_j & 0 \\ 0 & 0 & I_{n-m-j} \end{pmatrix}$. -/
def jpssShearEmbed {R : Type*} [CommRing R] {m j n : ℕ} (hmn : m + j < n)
    (h : GL (Fin m) R) (x : Matrix (Fin j) (Fin m) R) : GL (Fin n) R :=
  CasselmanShalika.embedUpperLeft (by omega : m ≤ n) h * shearUnipotent hmn.le x
/-- Explicit block-matrix entries of `jpssShearEmbed`. -/
theorem jpssShearEmbed_apply {R : Type*} [CommRing R] {m j n : ℕ} (hmn : m + j < n)
    (h : GL (Fin m) R) (x : Matrix (Fin j) (Fin m) R) (r c : Fin n) :
    (jpssShearEmbed hmn h x).val r c =
      if hr : r.1 < m then if hc : c.1 < m then h.val ⟨r.1, hr⟩ ⟨c.1, hc⟩ else 0
      else if hrj : r.1 < m + j then
        if hc : c.1 < m then x ⟨r.1 - m, by omega⟩ ⟨c.1, hc⟩ else if r = c then 1 else 0
      else if r = c then 1 else 0 := by
  have hmul : (CasselmanShalika.embedUpperLeft (by omega : m ≤ n) h : GL (Fin n) R).val *
      shearNilpMat hmn.le x = shearNilpMat hmn.le x := by
    ext i k; rw [Matrix.mul_apply]
    by_cases hi : i.1 < m
    · simp only [shearNilpMat, Matrix.of_apply, show ¬ (m ≤ i.1 ∧ i.1 < m + j) by omega,
        ↓reduceDIte]
      refine Finset.sum_eq_zero fun t _ ↦ ?_; rw [CasselmanShalika.embedUpperLeft_apply]
      by_cases ht : t.1 < m
      · simp [show ¬ (m ≤ t.1 ∧ t.1 < m + j) by omega]
      · simp [hi, ht]
    · rw [Finset.sum_eq_single i]
      · rw [CasselmanShalika.embedUpperLeft_apply]; simp [hi]
      · intro t _ hti; rw [CasselmanShalika.embedUpperLeft_apply]; simp [hi, hti.symm]
      · exact fun hn ↦ absurd (Finset.mem_univ _) hn
  change ((CasselmanShalika.embedUpperLeft (by omega : m ≤ n) h : GL (Fin n) R).val *
    (1 + shearNilpMat hmn.le x)) r c = _
  rw [mul_add, mul_one, hmul, Matrix.add_apply, CasselmanShalika.embedUpperLeft_apply,
    shearNilpMat, Matrix.of_apply]
  by_cases hr : r.1 < m
  · simp [hr, show ¬ (m ≤ r.1 ∧ r.1 < m + j) by omega]
  · have hge : m ≤ r.1 := by omega
    by_cases hrj : r.1 < m + j
    · by_cases hc : c.1 < m
      · simp [hr, hge, hrj, hc, show r ≠ c from fun h' ↦ hr (h' ▸ hc)]
      · simp [hr, hge, hrj, hc]
    · simp [hr, hrj]
/-- At $j = 0$, `jpssShearEmbed` reduces identically to `CasselmanShalika.embedUpperLeft`. -/
theorem jpssShearEmbed_zero {R : Type*} [CommRing R] {m n : ℕ} (hmn : m + 0 < n)
    (h : GL (Fin m) R) (x : Matrix (Fin 0) (Fin m) R) :
    jpssShearEmbed hmn h x = CasselmanShalika.embedUpperLeft (by omega : m ≤ n) h := by
  have hx : shearUnipotent hmn.le x = 1 := Units.ext (by
    change (1 : Matrix (Fin n) (Fin n) R) + shearNilpMat hmn.le x = 1
    rw [show shearNilpMat hmn.le x = 0 from Matrix.ext fun r c ↦ by simp [shearNilpMat], add_zero])
  rw [jpssShearEmbed, hx, mul_one]
section UnequalRankIntegrals
variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
/-- Unequal-rank ($m + j < n$) JPSS integrand $W_1(\iota(h, x)) W_2(h) |\det h|_F^{s-(n-m)/2}$. -/
noncomputable def jpssUnequalRankIntegrand {m j n : ℕ} (hmn : m + j < n)
    (W₁ : GL (Fin n) F → ℂ) (W₂ : GL (Fin m) F → ℂ) (s : ℂ)
    (x : Matrix (Fin j) (Fin m) F) (h : GL (Fin m) F) : ℂ :=
  W₁ (jpssShearEmbed hmn h x) * W₂ h *
    (PaperLib.ZelevinskyLanglands.nuComplexChar F m (s - ((n - m : ℕ) : ℂ) / 2) h : ℂ)
@[simp, grind =] theorem jpssUnequalRankIntegrand_apply {m j n : ℕ} (hmn : m + j < n)
    (W₁ : GL (Fin n) F → ℂ) (W₂ : GL (Fin m) F → ℂ) (s : ℂ)
    (x : Matrix (Fin j) (Fin m) F) (h : GL (Fin m) F) :
    jpssUnequalRankIntegrand F hmn W₁ W₂ s x h = W₁ (jpssShearEmbed hmn h x) * W₂ h *
      (PaperLib.ZelevinskyLanglands.nuComplexChar F m (s - ((n - m : ℕ) : ℂ) / 2) h : ℂ) := by
  rfl
/-- The $j = 0$ unequal-rank ($m < n$) JPSS integral over $N_m(F) \backslash \mathrm{GL}_m(F)$. -/
@[expose] noncomputable def jpssUnequalRankIntegral {m n : ℕ} (hmn : m < n)
    [MeasurableSpace (AutomorphicForm.RightCosetQuotient
      (AutomorphicForm.maxUnipotentSubgroup F m))]
    (μ : Measure (AutomorphicForm.RightCosetQuotient (AutomorphicForm.maxUnipotentSubgroup F m)))
    (W₁ : GL (Fin n) F → ℂ) (W₂ : GL (Fin m) F → ℂ) (s : ℂ) : ℂ :=
  ∫ z : AutomorphicForm.RightCosetQuotient (AutomorphicForm.maxUnipotentSubgroup F m),
    AutomorphicForm.leftCosetEval (AutomorphicForm.maxUnipotentSubgroup F m)
      (jpssUnequalRankIntegrand F (j := 0) (by omega) W₁ W₂ s 0) z ∂μ
theorem jpssUnequalRankIntegral_def {m n : ℕ} (hmn : m < n)
    [MeasurableSpace (AutomorphicForm.RightCosetQuotient
      (AutomorphicForm.maxUnipotentSubgroup F m))]
    (μ : Measure (AutomorphicForm.RightCosetQuotient (AutomorphicForm.maxUnipotentSubgroup F m)))
    (W₁ : GL (Fin n) F → ℂ) (W₂ : GL (Fin m) F → ℂ) (s : ℂ) :
    jpssUnequalRankIntegral F hmn μ W₁ W₂ s =
      ∫ z : AutomorphicForm.RightCosetQuotient (AutomorphicForm.maxUnipotentSubgroup F m),
        AutomorphicForm.leftCosetEval (AutomorphicForm.maxUnipotentSubgroup F m)
          (jpssUnequalRankIntegrand F (j := 0) (by omega) W₁ W₂ s 0) z ∂μ := rfl
variable {F}
theorem jpssUnequalRankIntegrand_zero {m n : ℕ} (hmn : m + 0 < n) (W₁ : GL (Fin n) F → ℂ)
    (W₂ : GL (Fin m) F → ℂ) (s : ℂ) (x : Matrix (Fin 0) (Fin m) F) (h : GL (Fin m) F) :
    jpssUnequalRankIntegrand F hmn W₁ W₂ s x h =
      W₁ (CasselmanShalika.embedUpperLeft (by omega : m ≤ n) h) * W₂ h *
        (PaperLib.ZelevinskyLanglands.nuComplexChar F m (s - ((n - m : ℕ) : ℂ) / 2) h : ℂ) := by
  simp only [jpssUnequalRankIntegrand, jpssShearEmbed_zero]
/-- Left $N_m(F)$-invariance of the $j = 0$ unequal-rank JPSS integrand. -/
theorem jpssUnequalRankIntegrand_zero_left_unipotent {m n : ℕ} (hmn : m + 0 < n)
    {ψ : AddChar F ℂ} (hψ : ZelevinskyLanglands.IsSmoothUnitaryChar ψ)
    {W₁ : GL (Fin n) F → ℂ} {W₂ : GL (Fin m) F → ℂ}
    (hW₁ : ∀ (u : AutomorphicForm.maxUnipotentSubgroup F n) (g : GL (Fin n) F),
      W₁ ((u : GL (Fin n) F) * g) =
        PaperLib.ZelevinskyLanglands.genericUnipotentChar F n ψ u * W₁ g)
    (hW₂ : ∀ (u : AutomorphicForm.maxUnipotentSubgroup F m) (h : GL (Fin m) F),
      W₂ ((u : GL (Fin m) F) * h) =
        (PaperLib.ZelevinskyLanglands.genericUnipotentChar F m ψ u)⁻¹ * W₂ h)
    (s : ℂ) (x : Matrix (Fin 0) (Fin m) F) (u : AutomorphicForm.maxUnipotentSubgroup F m)
    (h : GL (Fin m) F) :
    jpssUnequalRankIntegrand F hmn W₁ W₂ s x ((u : GL (Fin m) F) * h) =
      jpssUnequalRankIntegrand F hmn W₁ W₂ s x h := by
  have hle : m ≤ n := by omega
  have hu' : (u : GL (Fin m) F) ∈ TauCeti.upperUnitriangularGroup (Fin m) F := by
    rw [← CasselmanShalika.maxUnipotentSubgroup_eq_upperUnitriangularGroup]; exact u.2
  have hu_emb : CasselmanShalika.embedUpperLeft hle (u : GL (Fin m) F) ∈
      AutomorphicForm.maxUnipotentSubgroup F n := by
    rw [CasselmanShalika.maxUnipotentSubgroup_eq_upperUnitriangularGroup]
    exact CasselmanShalika.embedUpperLeft_mem_upperUnitriangular hle ⟨u.1, hu'⟩
  have hchar : PaperLib.ZelevinskyLanglands.genericUnipotentChar F n ψ ⟨_, hu_emb⟩ =
      PaperLib.ZelevinskyLanglands.genericUnipotentChar F m ψ u := by
    simpa [PaperLib.ZelevinskyLanglands.genericUnipotentChar_apply,
      CasselmanShalika.genericUnipotentChar_apply] using
      CasselmanShalika.genericUnipotentChar_embedUpperLeft hle ψ ⟨u.1, hu'⟩
  have hne := genericUnipotentChar_ne_zero hψ u
  rw [jpssUnequalRankIntegrand_zero, jpssUnequalRankIntegrand_zero, map_mul]
  change W₁ ((⟨CasselmanShalika.embedUpperLeft hle (u : GL (Fin m) F), hu_emb⟩ :
      AutomorphicForm.maxUnipotentSubgroup F n) * CasselmanShalika.embedUpperLeft hle h) *
    W₂ ((u : GL (Fin m) F) * h) * _ = _
  rw [hW₁ ⟨_, hu_emb⟩, hchar, hW₂ u h, map_mul, Units.val_mul,
    nuComplexChar_maxUnipotent (s - ((n - m : ℕ) : ℂ) / 2) u, one_mul]; field_simp [hne]
end UnequalRankIntegrals
end JPSSIntegrals

/-! ### Section 2: JPSS fractional ideal family & asymptotic-expansion denominator theorem -/
section JPSSFractionalIdealFamily
/-- A **JPSS integral family**: a $\mathbb{C}[X, X^{-1}]$-submodule of `RatFunc ℂ` containing $1$
with a uniform nonzero polynomial denominator. -/
structure JPSSIntegralFamily where
  /-- Rational functions in $\mathbb{C}(X)$ realized by local JPSS integrals. -/
  integrals : Set (RatFunc ℂ)
  /-- Contains $0$. -/
  zero_mem : (0 : RatFunc ℂ) ∈ integrals
  /-- Closed under addition. -/
  add_mem : ∀ {f g}, f ∈ integrals → g ∈ integrals → f + g ∈ integrals
  /-- Closed under multiplication by $\mathbb{C}[X, X^{-1}]$. -/
  laurent_mul_mem : ∀ {a f}, a ∈ laurentSubring → f ∈ integrals → a * f ∈ integrals
  /-- Contains the constant function $1$. -/
  one_mem : (1 : RatFunc ℂ) ∈ integrals
  /-- Uniform nonzero polynomial denominator. -/
  exists_denom : ∃ D : Polynomial ℂ, D ≠ 0 ∧
    ∀ f ∈ integrals, algebraMap (Polynomial ℂ) (RatFunc ℂ) D * f ∈ laurentSubring
namespace JPSSIntegralFamily
/-- View a `JPSSIntegralFamily` as a `LaurentFractionalIdeal`. -/
def toLaurentFractionalIdeal (ℱ : JPSSIntegralFamily) : LaurentFractionalIdeal :=
  ⟨ℱ.integrals, ℱ.zero_mem, ℱ.add_mem, ℱ.laurent_mul_mem, ℱ.exists_denom, ℱ.one_mem⟩
/-- Package a `LaurentFractionalIdeal` as a `JPSSIntegralFamily`. -/
def ofLaurentFractionalIdeal (I : LaurentFractionalIdeal) : JPSSIntegralFamily :=
  ⟨I.carrier, I.zero_mem, I.add_mem, I.laurent_mul_mem, I.one_mem, I.exists_denom⟩
/-- Normalized Euler polynomial $P_{\mathcal{F}}(X) \in \mathbb{C}[X]$ ($P_{\mathcal{F}}(0)=1$). -/
noncomputable def eulerPoly (ℱ : JPSSIntegralFamily) : Polynomial ℂ :=
  normalizedEulerPoly ℱ.toLaurentFractionalIdeal
/-- Canonical GCD local $L$-factor as a rational function $P_{\mathcal{F}}(X)^{-1}$. -/
@[expose] noncomputable def lFactorRatFunc (ℱ : JPSSIntegralFamily) : RatFunc ℂ :=
  localLFactorRatFunc ℱ.toLaurentFractionalIdeal
/-- Canonical GCD local $L$-factor $L(s, \mathcal{F}) = P_{\mathcal{F}}(q^{-s})^{-1}$. -/
@[expose] noncomputable def lFactor (q : ℝ) (ℱ : JPSSIntegralFamily) (s : ℂ) : ℂ :=
  localLFactor q ℱ.toLaurentFractionalIdeal s
@[simp, grind =] theorem eval_zero_eulerPoly (ℱ : JPSSIntegralFamily) :
    ℱ.eulerPoly.eval 0 = 1 := eval_zero_normalizedEulerPoly ℱ.toLaurentFractionalIdeal
theorem mem_iff_mul_eulerPoly (ℱ : JPSSIntegralFamily) (f : RatFunc ℂ) :
    f ∈ ℱ.integrals ↔ algebraMap (Polynomial ℂ) (RatFunc ℂ) ℱ.eulerPoly * f ∈ laurentSubring :=
  mem_iff_mul_normalizedEulerPoly ℱ.toLaurentFractionalIdeal f
theorem lFactorRatFunc_mem (ℱ : JPSSIntegralFamily) : ℱ.lFactorRatFunc ∈ ℱ.integrals :=
  localLFactorRatFunc_mem ℱ.toLaurentFractionalIdeal
end JPSSIntegralFamily
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
/-- Normalized denominator polynomial clearing `mellinRatFunc t`: $(1 - \chi(\varpi) X)^{d+1}$
when $\chi$ is unramified and $1$ otherwise. -/
noncomputable def finiteTermDenomPoly (t : FiniteFuncTerm F) : Polynomial ℂ := by
  classical
  exact if t.char.IsUnramified then
    (1 - Polynomial.C (t.char.frobParam : ℂ) * Polynomial.X) ^ (t.deg + 1) else 1
private lemma finiteTermDenomPoly_of_isUnramified {t : FiniteFuncTerm F} (h : t.char.IsUnramified) :
    finiteTermDenomPoly t =
      (1 - Polynomial.C (t.char.frobParam : ℂ) * Polynomial.X) ^ (t.deg + 1) := by
  unfold finiteTermDenomPoly; simp only [h, ↓reduceIte]
@[simp, grind =] theorem eval_zero_finiteTermDenomPoly (t : FiniteFuncTerm F) :
    (finiteTermDenomPoly t).eval 0 = 1 := by
  by_cases h : t.char.IsUnramified
  · rw [finiteTermDenomPoly_of_isUnramified h]; simp
  · rw [show finiteTermDenomPoly t =
    1 by unfold finiteTermDenomPoly; simp only [h, ↓reduceIte]]; simp
/-- `finiteTermDenomPoly t` clears `mellinRatFunc t` into `laurentSubring`. -/
theorem finiteTermDenomPoly_clears_mellinRatFunc (t : FiniteFuncTerm F) :
    algebraMap (Polynomial ℂ) (RatFunc ℂ) (finiteTermDenomPoly t) * mellinRatFunc t ∈
      laurentSubring := by
  by_cases h : t.char.IsUnramified
  · rw [finiteTermDenomPoly_of_isUnramified h, mellinRatFunc_of_isUnramified h, mul_left_comm]
    obtain ⟨p, hp⟩ := shiftedEulerRatFunc_mul_denom_mem_poly t.deg t.cutoff t.char.frobParam.ne_zero
    exact laurentSubring.mul_mem (ratFuncC_mem_laurentSubring t.coeff)
      (mem_laurentSubring_iff.mpr ⟨t.cutoff.toNat, p, by rwa [← mul_assoc, ← map_mul]⟩)
  · rw [mellinRatFunc_of_not_isUnramified h, mul_zero]; exact laurentSubring.zero_mem
private lemma mul_one_mem_laurent (D : Polynomial ℂ) {f : RatFunc ℂ} (h : f = 1) :
    algebraMap (Polynomial ℂ) (RatFunc ℂ) D * f ∈ laurentSubring := by
  rw [h, mul_one]; exact algebraMap_mem_laurentSubring D
private lemma finset_prod_clears {ι : Type*} (S : Finset ι) (D : ι → Polynomial ℂ)
    (f : ι → RatFunc ℂ)
    (hD : ∀ i ∈ S, algebraMap (Polynomial ℂ) (RatFunc ℂ) (D i) * f i ∈ laurentSubring)
    {i : ι} (hi : i ∈ S) :
    algebraMap (Polynomial ℂ) (RatFunc ℂ) (∏ j ∈ S, D j) * f i ∈ laurentSubring := by
  classical
  rcases Finset.dvd_prod_of_mem D hi with ⟨Q, hQ⟩
  rw [hQ, map_mul, mul_comm (algebraMap _ _ (D i)), mul_assoc]
  exact laurentSubring.mul_mem (algebraMap_mem_laurentSubring Q) (hD i hi)
/-- Product normalized denominator polynomial for `S : Finset (FiniteFuncTerm F)`. -/
noncomputable def finsetFiniteTermDenomPoly (S : Finset (FiniteFuncTerm F)) : Polynomial ℂ :=
  ∏ t ∈ S, finiteTermDenomPoly t
@[simp, grind =] theorem eval_zero_finsetFiniteTermDenomPoly (S : Finset (FiniteFuncTerm F)) :
    (finsetFiniteTermDenomPoly S).eval 0 = 1 := by
  rw [finsetFiniteTermDenomPoly, Polynomial.eval_prod]
  exact Finset.prod_eq_one fun t _ ↦ eval_zero_finiteTermDenomPoly t
theorem finsetFiniteTermDenomPoly_clears_mellinRatFunc (S : Finset (FiniteFuncTerm F))
    {t : FiniteFuncTerm F} (ht : t ∈ S) :
    algebraMap (Polynomial ℂ) (RatFunc ℂ) (finsetFiniteTermDenomPoly S) * mellinRatFunc t ∈
      laurentSubring :=
  finset_prod_clears S finiteTermDenomPoly mellinRatFunc
    (fun s _ ↦ finiteTermDenomPoly_clears_mellinRatFunc s) ht
/-- Fractional ideal generated by $\{1\} \cup \{\mathrm{mellin}(t) \mid t \in S\}$. -/
noncomputable def finiteFuncTermsFractionalIdeal (S : Finset (FiniteFuncTerm F)) :
    LaurentFractionalIdeal :=
  spanFractionalIdeal ({1} ∪ mellinRatFunc '' (S : Set (FiniteFuncTerm F)))
    (Set.mem_union_left _ rfl)
    ⟨finsetFiniteTermDenomPoly S,
      fun h ↦ by have h0 := eval_zero_finsetFiniteTermDenomPoly S; simp [h] at h0,
      fun _ hf ↦ Or.elim hf (mul_one_mem_laurent _)
        (fun ⟨_, ht, h⟩ ↦ h ▸ finsetFiniteTermDenomPoly_clears_mellinRatFunc S ht)⟩
theorem normalizedEulerPoly_finiteFuncTermsFractionalIdeal_dvd (S : Finset (FiniteFuncTerm F)) :
    normalizedEulerPoly (finiteFuncTermsFractionalIdeal S) ∣ finsetFiniteTermDenomPoly S :=
  (normalizedEulerPoly_span_dvd_iff _ _ (eval_zero_finsetFiniteTermDenomPoly S)).mpr fun _ hf ↦
    Or.elim hf (mul_one_mem_laurent _)
      (fun ⟨_, ht, h⟩ ↦ h ▸ finsetFiniteTermDenomPoly_clears_mellinRatFunc S ht)
private lemma substMonomialRatFunc_algebraMap (c : ℂ) (hc : c ≠ 0) (k : ℕ) (hk : 1 ≤ k)
    (p : Polynomial ℂ) :
    TorusFiniteTerm.substMonomialRatFunc c hc k hk (algebraMap (Polynomial ℂ) (RatFunc ℂ) p) =
      algebraMap (Polynomial ℂ) (RatFunc ℂ) (p.comp (Polynomial.C c * Polynomial.X ^ k)) := by
  refine ratFunc_eq_of_eval_eq_rightHalfPlane (q := 2) (by norm_num) 0 fun s _ ↦ ?_
  rw [evalRatFunc_substMonomialRatFunc hc hk (by rw [RatFunc.denom_algebraMap]; simp),
    evalRatFunc_algebraMap, evalRatFunc_algebraMap, Polynomial.eval_comp]; simp
private lemma substMonomialRatFunc_clears {c : ℂ} (hc : c ≠ 0) {k : ℕ} (hk : 1 ≤ k)
    {D : Polynomial ℂ} {f : RatFunc ℂ}
    (hD : algebraMap (Polynomial ℂ) (RatFunc ℂ) D * f ∈ laurentSubring) :
    algebraMap (Polynomial ℂ) (RatFunc ℂ) (D.comp (Polynomial.C c * Polynomial.X ^ k)) *
      TorusFiniteTerm.substMonomialRatFunc c hc k hk f ∈ laurentSubring := by
  obtain ⟨r, p, hp⟩ := mem_laurentSubring_iff.mp hD
  have hphi := congrArg (TorusFiniteTerm.substMonomialRatFunc c hc k hk) hp
  simp only [map_mul, substMonomialRatFunc_algebraMap] at hphi
  rw [show (Polynomial.X ^ r : Polynomial ℂ).comp (Polynomial.C c * Polynomial.X ^ k) =
      Polynomial.C (c ^ r) * Polynomial.X ^ (k * r) by
    rw [Polynomial.pow_comp, Polynomial.X_comp, mul_pow, ← map_pow, ← pow_mul],
    map_mul, RatFunc.algebraMap_C] at hphi
  refine mem_laurentSubring_iff.mpr
    ⟨k * r, Polynomial.C (c ^ r)⁻¹ * p.comp (Polynomial.C c * Polynomial.X ^ k), ?_⟩
  have hcr : RatFunc.C (c ^ r)⁻¹ * RatFunc.C (c ^ r) = 1 := by
    rw [← map_mul, inv_mul_cancel₀ (pow_ne_zero r hc), map_one]
  rw [map_mul, RatFunc.algebraMap_C, ← hphi]; linear_combination
    algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.X ^ (k * r)) *
      (algebraMap (Polynomial ℂ) (RatFunc ℂ) (D.comp (Polynomial.C c * Polynomial.X ^ k)) *
        TorusFiniteTerm.substMonomialRatFunc c hc k hk f) * (-hcr)
/-- Normalized denominator polynomial clearing `T.torusMellinRatFunc hn`. -/
noncomputable def torusTermDenomPoly {n : ℕ} (_hn : 1 ≤ n) (T : TorusFiniteTerm F n) :
    Polynomial ℂ :=
  (finiteTermDenomPoly T.centralTerm).comp (Polynomial.C (1 : ℂ) * Polynomial.X ^ n) *
    ∏ i : Fin (n - 1), (finiteTermDenomPoly (T.rootTerms i)).comp
      (Polynomial.C ((Nat.card 𝓀[F] : ℂ) ^ ((i.1 + 1) * (n - 1 - i.1))) * Polynomial.X ^ (i.1 + 1))
@[simp, grind =] theorem eval_zero_torusTermDenomPoly {n : ℕ} (hn : 1 ≤ n)
    (T : TorusFiniteTerm F n) : (torusTermDenomPoly hn T).eval 0 = 1 := by
  rw [torusTermDenomPoly, Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, zero_pow (by omega : n ≠ 0),
    mul_zero, eval_zero_finiteTermDenomPoly, one_mul, Polynomial.eval_prod]
  exact Finset.prod_eq_one fun i _ ↦ by
    rw [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, zero_pow (Nat.succ_ne_zero _), mul_zero, eval_zero_finiteTermDenomPoly]
/-- **Single-Term Torus Asymptotic Denominator Theorem**:
`torusTermDenomPoly hn T` clears `T.torusMellinRatFunc hn` into $\mathbb{C}[X, X^{-1}]$. -/
theorem torusTermDenomPoly_clears_torusMellinRatFunc {n : ℕ} (hn : 1 ≤ n)
    (T : TorusFiniteTerm F n) :
    algebraMap (Polynomial ℂ) (RatFunc ℂ) (torusTermDenomPoly hn T) *
      T.torusMellinRatFunc hn ∈ laurentSubring := by
  have hq : (Nat.card 𝓀[F] : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Finite.card_pos (α := 𝓀[F])).ne'
  let Dc := (finiteTermDenomPoly T.centralTerm).comp (Polynomial.C (1 : ℂ) * Polynomial.X ^ n)
  let fc := TorusFiniteTerm.substMonomialRatFunc 1 one_ne_zero n hn (mellinRatFunc T.centralTerm)
  let Dr : Fin (n - 1) → Polynomial ℂ := fun i ↦ (finiteTermDenomPoly (T.rootTerms i)).comp
    (Polynomial.C ((Nat.card 𝓀[F] : ℂ) ^ ((i.1 + 1) * (n - 1 - i.1))) * Polynomial.X ^ (i.1 + 1))
  let fr : Fin (n - 1) → RatFunc ℂ := fun i ↦
    TorusFiniteTerm.substMonomialRatFunc ((Nat.card 𝓀[F] : ℂ) ^ ((i.1 + 1) * (n - 1 - i.1)))
      (pow_ne_zero _ hq) (i.1 + 1) (Nat.succ_pos _) (mellinRatFunc (T.rootTerms i))
  have hc : algebraMap (Polynomial ℂ) (RatFunc ℂ) Dc * fc ∈ laurentSubring :=
    substMonomialRatFunc_clears one_ne_zero hn (finiteTermDenomPoly_clears_mellinRatFunc _)
  have hp : algebraMap (Polynomial ℂ) (RatFunc ℂ) (∏ i, Dr i) * (∏ i, fr i) ∈ laurentSubring := by
    rw [map_prod, ← Finset.prod_mul_distrib]
    exact Subring.prod_mem laurentSubring fun i _ ↦ substMonomialRatFunc_clears (pow_ne_zero _ hq)
      (Nat.succ_pos _) (finiteTermDenomPoly_clears_mellinRatFunc _)
  rw [show algebraMap (Polynomial ℂ) (RatFunc ℂ) (torusTermDenomPoly hn T) *
        T.torusMellinRatFunc hn =
      RatFunc.C T.coeff * (algebraMap (Polynomial ℂ) (RatFunc ℂ) Dc * fc) *
        (algebraMap (Polynomial ℂ) (RatFunc ℂ) (∏ i, Dr i) * (∏ i, fr i)) by
    rw [torusTermDenomPoly, TorusFiniteTerm.torusMellinRatFunc_def, map_mul]; ring]
  exact laurentSubring.mul_mem (laurentSubring.mul_mem (ratFuncC_mem_laurentSubring _) hc) hp
/-- Product normalized denominator polynomial for `S : Finset (TorusFiniteTerm F n)`. -/
noncomputable def finsetTorusTermDenomPoly {n : ℕ} (hn : 1 ≤ n)
    (S : Finset (TorusFiniteTerm F n)) : Polynomial ℂ := ∏ T ∈ S, torusTermDenomPoly hn T
@[simp, grind =] theorem eval_zero_finsetTorusTermDenomPoly {n : ℕ} (hn : 1 ≤ n)
    (S : Finset (TorusFiniteTerm F n)) : (finsetTorusTermDenomPoly hn S).eval 0 = 1 := by
  rw [finsetTorusTermDenomPoly, Polynomial.eval_prod]
  exact Finset.prod_eq_one fun T _ ↦ eval_zero_torusTermDenomPoly hn T
/-- **Asymptotic-Expansion Denominator Theorem (JPSS 1983, §2.7)**:
`finsetTorusTermDenomPoly hn S` clears `T.torusMellinRatFunc hn` for every $T \in S$. -/
theorem finsetTorusTermDenomPoly_clears_torusMellinRatFunc {n : ℕ} (hn : 1 ≤ n)
    (S : Finset (TorusFiniteTerm F n)) {T : TorusFiniteTerm F n} (hT : T ∈ S) :
    algebraMap (Polynomial ℂ) (RatFunc ℂ) (finsetTorusTermDenomPoly hn S) *
        T.torusMellinRatFunc hn ∈ laurentSubring :=
  finset_prod_clears S (torusTermDenomPoly hn) (fun T ↦ T.torusMellinRatFunc hn)
    (fun s _ ↦ torusTermDenomPoly_clears_torusMellinRatFunc hn s) hT
/-- Fractional ideal generated by $\{1\} \cup \{\mathrm{mellin}(T) \mid T \in S\}$. -/
noncomputable def torusTermsFractionalIdeal {n : ℕ} (hn : 1 ≤ n)
    (S : Finset (TorusFiniteTerm F n)) : LaurentFractionalIdeal :=
  spanFractionalIdeal
    ({1} ∪ (fun T : TorusFiniteTerm F n ↦ T.torusMellinRatFunc hn) '' (S : Set _))
    (Set.mem_union_left _ rfl)
    ⟨finsetTorusTermDenomPoly hn S,
      fun h ↦ by have h0 := eval_zero_finsetTorusTermDenomPoly hn S; simp [h] at h0,
      fun _ hf ↦ Or.elim hf (mul_one_mem_laurent _)
        (fun ⟨_, hT, h⟩ ↦ h ▸ finsetTorusTermDenomPoly_clears_torusMellinRatFunc hn S hT)⟩
/-- Package `torusTermsFractionalIdeal hn S` as a `JPSSIntegralFamily`. -/
noncomputable def torusTermsJPSSFamily {n : ℕ} (hn : 1 ≤ n)
    (S : Finset (TorusFiniteTerm F n)) : JPSSIntegralFamily :=
  JPSSIntegralFamily.ofLaurentFractionalIdeal (torusTermsFractionalIdeal hn S)
@[simp, grind =] theorem eulerPoly_torusTermsJPSSFamily {n : ℕ} (hn : 1 ≤ n)
    (S : Finset (TorusFiniteTerm F n)) :
    (torusTermsJPSSFamily hn S).eulerPoly = normalizedEulerPoly (torusTermsFractionalIdeal hn S) :=
  by rfl
theorem normalizedEulerPoly_torusTermsFractionalIdeal_dvd {n : ℕ} (hn : 1 ≤ n)
    (S : Finset (TorusFiniteTerm F n)) :
    normalizedEulerPoly (torusTermsFractionalIdeal hn S) ∣ finsetTorusTermDenomPoly hn S :=
  (normalizedEulerPoly_span_dvd_iff _ _ (eval_zero_finsetTorusTermDenomPoly hn S)).mpr fun _ hf ↦
    Or.elim hf (mul_one_mem_laurent _)
      (fun ⟨_, hT, h⟩ ↦ h ▸ finsetTorusTermDenomPoly_clears_torusMellinRatFunc hn S hT)
end JPSSFractionalIdealFamily
/-! ### Section 3: Explicit fractional-ideal & canonical $L$-factor computations -/
section ExplicitComputations
private lemma mem_spanFractionalIdeal_of_mem {S : Set (RatFunc ℂ)} (h1 : (1 : RatFunc ℂ) ∈ S)
    (hD : ∃ D : Polynomial ℂ, D ≠ 0 ∧
      ∀ f ∈ S, algebraMap (Polynomial ℂ) (RatFunc ℂ) D * f ∈ laurentSubring)
    {f : RatFunc ℂ} (hf : f ∈ S) : f ∈ spanFractionalIdeal S h1 hD := by
  rw [mem_iff_mul_normalizedEulerPoly]
  exact ((normalizedEulerPoly_span_dvd_iff h1 hD (eval_zero_normalizedEulerPoly _)).mp dvd_rfl) f hf
private lemma linearEulerFactor_ne_zero (c : ℂ) :
    (1 - Polynomial.C c * Polynomial.X : Polynomial ℂ) ≠ 0 := fun h ↦ by
  have := congrArg (Polynomial.eval 0) h; simp at this
private lemma natDegree_linearEulerFactor {c : ℂ} (hc : c ≠ 0) :
    (1 - Polynomial.C c * Polynomial.X : Polynomial ℂ).natDegree = 1 := by
  have hd : (Polynomial.C c * Polynomial.X : Polynomial ℂ).natDegree = 1 := by
    rw [Polynomial.natDegree_C_mul hc, Polynomial.natDegree_X]
  rw [Polynomial.natDegree_sub_eq_right_of_natDegree_lt
    (by rw [Polynomial.natDegree_one, hd]; exact zero_lt_one), hd]
private lemma isCoprime_linearEulerFactor {c₁ c₂ : ℂ} (hne : c₁ ≠ c₂) :
    IsCoprime (1 - Polynomial.C c₁ * Polynomial.X) (1 - Polynomial.C c₂ * Polynomial.X) := by
  have hsub : c₂ - c₁ ≠ 0 := sub_ne_zero.mpr hne.symm
  refine ⟨Polynomial.C (c₂ * (c₂ - c₁)⁻¹), Polynomial.C (-c₁ * (c₂ - c₁)⁻¹), ?_⟩
  rw [show Polynomial.C (c₂ * (c₂ - c₁)⁻¹) * (1 - Polynomial.C c₁ * Polynomial.X) +
      Polynomial.C (-c₁ * (c₂ - c₁)⁻¹) * (1 - Polynomial.C c₂ * Polynomial.X) =
      Polynomial.C ((c₂ - c₁) * (c₂ - c₁)⁻¹) by simp only [map_mul, map_sub, map_neg]; ring,
    mul_inv_cancel₀ hsub, map_one]
/-! #### Case 1: Unramified $\mathrm{GL}_n \times \mathrm{GL}_m$ -/
/-- Unramified $\mathrm{GL}_n \times \mathrm{GL}_m$ Euler polynomial
$P_{\alpha,\beta}(X) = \prod_{i,j} (1 - \alpha_i \beta_j X)$. -/
noncomputable def unramifiedEulerPoly {n m : ℕ} (α : Fin n → ℂˣ) (β : Fin m → ℂˣ) :
    Polynomial ℂ :=
  ∏ i : Fin n, ∏ j : Fin m, (1 - Polynomial.C ((α i : ℂ) * (β j : ℂ)) * Polynomial.X)
theorem unramifiedEulerPoly_def {n m : ℕ} (α : Fin n → ℂˣ) (β : Fin m → ℂˣ) :
    unramifiedEulerPoly α β =
      ∏ i : Fin n, ∏ j : Fin m, (1 - Polynomial.C ((α i : ℂ) * (β j : ℂ)) * Polynomial.X) := by
  rfl
@[simp, grind =] theorem eval_zero_unramifiedEulerPoly {n m : ℕ} (α : Fin n → ℂˣ)
    (β : Fin m → ℂˣ) : (unramifiedEulerPoly α β).eval 0 = 1 := by
  simp [unramifiedEulerPoly, Polynomial.eval_prod]
/-- Exact degree: $\deg P_{\alpha,\beta} = n \cdot m$. -/
theorem natDegree_unramifiedEulerPoly {n m : ℕ} (α : Fin n → ℂˣ) (β : Fin m → ℂˣ) :
    (unramifiedEulerPoly α β).natDegree = n * m := by
  rw [unramifiedEulerPoly, Polynomial.natDegree_prod Finset.univ _ (fun i _ ↦
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ linearEulerFactor_ne_zero _)]
  trans ∑ _i : Fin n, m
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Polynomial.natDegree_prod Finset.univ _ (fun j _ ↦ linearEulerFactor_ne_zero _)]
    trans ∑ _j : Fin m, 1
    · exact Finset.sum_congr rfl fun j _ ↦
        natDegree_linearEulerFactor (mul_ne_zero (α i).ne_zero (β j).ne_zero)
    · simp
  · simp
/-- Principal fractional ideal generated by `unramifiedEulerPoly α β`. -/
noncomputable def unramifiedFractionalIdeal {n m : ℕ} (α : Fin n → ℂˣ) (β : Fin m → ℂˣ) :
    LaurentFractionalIdeal :=
  principalFractionalIdeal (unramifiedEulerPoly α β) (eval_zero_unramifiedEulerPoly α β)
@[simp, grind =] theorem normalizedEulerPoly_unramifiedFractionalIdeal {n m : ℕ}
    (α : Fin n → ℂˣ) (β : Fin m → ℂˣ) :
    normalizedEulerPoly (unramifiedFractionalIdeal α β) = unramifiedEulerPoly α β :=
  normalizedEulerPoly_principalFractionalIdeal _ _

section LocalFieldCases
private lemma localLFactor_eq (q : ℝ) (I : LaurentFractionalIdeal) (s : ℂ) :
    localLFactor q I s = ((normalizedEulerPoly I).eval ((q : ℂ) ^ (-s)))⁻¹ := by rfl
variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
/-- `localLFactor` of `unramifiedFractionalIdeal α β` equals `rankinSelbergEulerFactor`. -/
theorem localLFactor_unramifiedFractionalIdeal {n m : ℕ} (α : Fin n → ℂˣ) (β : Fin m → ℂˣ)
    (s : ℂ) :
    localLFactor (Nat.card 𝓀[F] : ℝ) (unramifiedFractionalIdeal α β) s =
      CasselmanShalika.rankinSelbergEulerFactor F α β s := by
  rw [localLFactor_eq, unramifiedFractionalIdeal, normalizedEulerPoly_principalFractionalIdeal,
    unramifiedEulerPoly, CasselmanShalika.rankinSelbergEulerFactor_def, Polynomial.eval_prod,
    ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Polynomial.eval_prod, ← Finset.prod_inv_distrib]
  exact Finset.prod_congr rfl fun j _ ↦ by simp
variable {F}
theorem SmoothMulChar.IsUnramified.frobParam_mul {χ₁ χ₂ : SmoothMulChar F}
    (h₁ : χ₁.IsUnramified) (h₂ : χ₂.IsUnramified) :
    (χ₁.mul χ₂).frobParam = χ₁.frobParam * χ₂.frobParam := Units.ext (by
  rw [Units.val_mul, (h₁.mul h₂).frobParam_eq_eval_of_uniformizer
    (SmoothMulChar.normalizedValuation_uniformizer F),
    h₁.frobParam_eq_eval_of_uniformizer (SmoothMulChar.normalizedValuation_uniformizer F),
    h₂.frobParam_eq_eval_of_uniformizer (SmoothMulChar.normalizedValuation_uniformizer F),
    SmoothMulChar.eval_mul_char])
/-- Equal-rank ($m = n$) unramified JPSS integral evaluation via `localLFactor`. -/
theorem unramified_jpss_integral_eq_localLFactor_eq_rank {n : ℕ} (hn : 0 < n) {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) {ψ : AddChar F ℂ}
    (hψ : CasselmanShalika.IsUnramifiedAddChar F ψ) {α β : Fin n → ℂˣ} {s : ℂ}
    (hconv : ∀ i j, ‖(α i : ℂ) * (β j : ℂ) * (Nat.card 𝓀[F] : ℂ) ^ (-s)‖ < 1) :
    CasselmanShalika.iwasawaQuotientIntegral F π
        (CasselmanShalika.glnRankinSelbergIntegrand F π ψ hn α β s) =
      localLFactor (Nat.card 𝓀[F] : ℝ) (unramifiedFractionalIdeal α β) s := by
  rw [CasselmanShalika.iwasawaQuotientIntegral_gln_rankinSelberg hn hπ hψ hconv,
    localLFactor_unramifiedFractionalIdeal]
/-- Unequal-rank ($m < n$) unramified JPSS integral evaluation via `localLFactor`. -/
theorem unramified_jpss_integral_eq_localLFactor_lt {m n : ℕ} (hmn : m < n) {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) {ψ : AddChar F ℂ}
    (hψ : CasselmanShalika.IsUnramifiedAddChar F ψ) {α : Fin n → ℂˣ} {β : Fin m → ℂˣ} {s : ℂ}
    (hconv : ∀ i j, ‖(α i : ℂ) * (β j : ℂ) * (Nat.card 𝓀[F] : ℂ) ^ (-s)‖ < 1) :
    CasselmanShalika.iwasawaQuotientIntegral F π
        (CasselmanShalika.glnmRankinSelbergIntegrand F π ψ hmn.le α β s) =
      localLFactor (Nat.card 𝓀[F] : ℝ) (unramifiedFractionalIdeal α β) s := by
  rw [CasselmanShalika.iwasawaQuotientIntegral_glnm_rankinSelberg hmn hπ hψ hconv,
    localLFactor_unramifiedFractionalIdeal]
/-! #### Case 2: $\mathrm{GL}_1 \times \mathrm{GL}_1$ (Tate) -/
/-- Tate ($\mathrm{GL}_1 \times \mathrm{GL}_1$) fractional ideal generated by $\{1\}$ and all
degree-$0$ Mellin rational functions of $\chi_1 \chi_2$. -/
noncomputable def tateGL1xGL1FractionalIdeal (χ₁ χ₂ : SmoothMulChar F) : LaurentFractionalIdeal :=
  spanFractionalIdeal
    ({1} ∪ {f : RatFunc ℂ | ∃ t : FiniteFuncTerm F,
      t.char = χ₁.mul χ₂ ∧ t.deg = 0 ∧ f = mellinRatFunc t}) (Set.mem_union_left _ rfl)
    ⟨1 - Polynomial.C ((χ₁.mul χ₂).frobParam : ℂ) * Polynomial.X, linearEulerFactor_ne_zero _,
      fun _ hf ↦ Or.elim hf (mul_one_mem_laurent _) (fun ⟨t, hc, hd, h⟩ ↦ by
        rw [h]; by_cases hu : (χ₁.mul χ₂).IsUnramified
        · have hcl := finiteTermDenomPoly_clears_mellinRatFunc t
          rw [finiteTermDenomPoly_of_isUnramified (hc.symm ▸ hu), hc, hd] at hcl
          simpa only [zero_add, pow_one] using hcl
        · rw [mellinRatFunc_of_not_isUnramified (hc.symm ▸ hu), mul_zero]
          exact laurentSubring.zero_mem)⟩
theorem normalizedEulerPoly_tateGL1xGL1FractionalIdeal_of_isUnramified {χ₁ χ₂ : SmoothMulChar F}
    (h : (χ₁.mul χ₂).IsUnramified) :
    normalizedEulerPoly (tateGL1xGL1FractionalIdeal χ₁ χ₂) =
      1 - Polynomial.C ((χ₁.mul χ₂).frobParam : ℂ) * Polynomial.X := by
  set P : Polynomial ℂ := 1 - Polynomial.C ((χ₁.mul χ₂).frobParam : ℂ) * Polynomial.X
  have hP0 : P.eval 0 = 1 := by simp [P]
  have hdvd1 : normalizedEulerPoly (tateGL1xGL1FractionalIdeal χ₁ χ₂) ∣ P :=
    (normalizedEulerPoly_span_dvd_iff _ _ hP0).mpr fun _ hf ↦ Or.elim hf (mul_one_mem_laurent P)
      (fun ⟨t, hc, hd, h'⟩ ↦ by
        have hcl := finiteTermDenomPoly_clears_mellinRatFunc t
        rw [finiteTermDenomPoly_of_isUnramified (hc.symm ▸ h), hc, hd] at hcl
        simpa only [h', P, zero_add, pow_one] using hcl)
  have hdvd2 : P ∣ normalizedEulerPoly (tateGL1xGL1FractionalIdeal χ₁ χ₂) := by
    let t₀ : FiniteFuncTerm F := ⟨1, χ₁.mul χ₂, 0, 0⟩
    have hmem : mellinRatFunc t₀ ∈ tateGL1xGL1FractionalIdeal χ₁ χ₂ :=
      mem_spanFractionalIdeal_of_mem _ _ (Set.mem_union_right _ ⟨t₀, rfl, rfl, rfl⟩)
    rw [mem_iff_mul_normalizedEulerPoly, mellinRatFunc_deg_zero_cutoff_zero 1 (χ₁.mul χ₂) h,
      map_one, mul_one_div] at hmem
    exact dvd_of_div_mem_laurentSubring (by rw [hP0]; exact one_ne_zero) hmem
  exact eq_of_dvd_of_eval_zero_eq_one (eval_zero_normalizedEulerPoly _) hP0 hdvd1 hdvd2
theorem localLFactor_tateGL1xGL1FractionalIdeal_of_isUnramified {χ₁ χ₂ : SmoothMulChar F}
    (h : (χ₁.mul χ₂).IsUnramified) (s : ℂ) :
    localLFactor (Nat.card 𝓀[F] : ℝ) (tateGL1xGL1FractionalIdeal χ₁ χ₂) s =
      (1 - ((χ₁.mul χ₂).frobParam : ℂ) * (Nat.card 𝓀[F] : ℂ) ^ (-s))⁻¹ := by
  rw [localLFactor_eq, normalizedEulerPoly_tateGL1xGL1FractionalIdeal_of_isUnramified h]; simp
theorem normalizedEulerPoly_tateGL1xGL1FractionalIdeal_of_not_isUnramified {χ₁ χ₂ : SmoothMulChar F}
    (h : ¬ (χ₁.mul χ₂).IsUnramified) :
    normalizedEulerPoly (tateGL1xGL1FractionalIdeal χ₁ χ₂) = 1 :=
  eq_of_dvd_of_eval_zero_eq_one (eval_zero_normalizedEulerPoly _) Polynomial.eval_one
    ((normalizedEulerPoly_span_dvd_iff _ _ Polynomial.eval_one).mpr fun f hf ↦ Or.elim hf
      (fun h' ↦ by rw [h', map_one, mul_one]; exact laurentSubring.one_mem)
      (fun ⟨t, hc, _, h'⟩ ↦ by
        rw [h', mellinRatFunc_of_not_isUnramified (hc.symm ▸ h), mul_zero]
        exact laurentSubring.zero_mem)) (one_dvd _)
theorem localLFactor_tateGL1xGL1FractionalIdeal_of_not_isUnramified {χ₁ χ₂ : SmoothMulChar F}
    (h : ¬ (χ₁.mul χ₂).IsUnramified) (s : ℂ) :
    localLFactor (Nat.card 𝓀[F] : ℝ) (tateGL1xGL1FractionalIdeal χ₁ χ₂) s = 1 := by
  rw [localLFactor_eq, normalizedEulerPoly_tateGL1xGL1FractionalIdeal_of_not_isUnramified h]; simp
/-! #### Case 3: $\mathrm{GL}_2 \times \mathrm{GL}_1$ (Jacquet--Langlands) -/
/-- Fractional ideal of $\mathrm{Ind}(\chi_1, \chi_2) \times \eta$ on
$\mathrm{GL}_2(F) \times \mathrm{GL}_1(F)$. -/
noncomputable def principalSeriesGL2xGL1FractionalIdeal (χ₁ χ₂ η : SmoothMulChar F) :
    LaurentFractionalIdeal :=
  mulFractionalIdeal (tateGL1xGL1FractionalIdeal χ₁ η) (tateGL1xGL1FractionalIdeal χ₂ η)
theorem normalizedEulerPoly_principalSeriesGL2xGL1FractionalIdeal {χ₁ χ₂ η : SmoothMulChar F}
    (h₁ : χ₁.IsUnramified) (h₂ : χ₂.IsUnramified) (hη : η.IsUnramified) :
    normalizedEulerPoly (principalSeriesGL2xGL1FractionalIdeal χ₁ χ₂ η) =
      (1 - Polynomial.C ((χ₁.frobParam : ℂ) * (η.frobParam : ℂ)) * Polynomial.X) *
        (1 - Polynomial.C ((χ₂.frobParam : ℂ) * (η.frobParam : ℂ)) * Polynomial.X) := by
  rw [principalSeriesGL2xGL1FractionalIdeal, normalizedEulerPoly_mulFractionalIdeal,
    normalizedEulerPoly_tateGL1xGL1FractionalIdeal_of_isUnramified (h₁.mul hη),
    normalizedEulerPoly_tateGL1xGL1FractionalIdeal_of_isUnramified (h₂.mul hη),
    h₁.frobParam_mul hη, h₂.frobParam_mul hη, Units.val_mul, Units.val_mul]
theorem natDegree_principalSeriesGL2xGL1FractionalIdeal {χ₁ χ₂ η : SmoothMulChar F}
    (h₁ : χ₁.IsUnramified) (h₂ : χ₂.IsUnramified) (hη : η.IsUnramified) :
    (normalizedEulerPoly (principalSeriesGL2xGL1FractionalIdeal χ₁ χ₂ η)).natDegree = 2 := by
  rw [normalizedEulerPoly_principalSeriesGL2xGL1FractionalIdeal h₁ h₂ hη,
    Polynomial.natDegree_mul (linearEulerFactor_ne_zero _) (linearEulerFactor_ne_zero _),
    natDegree_linearEulerFactor (mul_ne_zero χ₁.frobParam.ne_zero η.frobParam.ne_zero),
    natDegree_linearEulerFactor (mul_ne_zero χ₂.frobParam.ne_zero η.frobParam.ne_zero)]
/-- When $\chi_1(\varpi) \neq \chi_2(\varpi)$, the principal-series fractional ideal equals the
additive span of the two Tate fractional ideals. -/
theorem principalSeriesGL2xGL1FractionalIdeal_eq_add_of_frobParam_ne {χ₁ χ₂ η : SmoothMulChar F}
    (h₁ : χ₁.IsUnramified) (h₂ : χ₂.IsUnramified) (hη : η.IsUnramified)
    (hne : χ₁.frobParam ≠ χ₂.frobParam) :
    principalSeriesGL2xGL1FractionalIdeal χ₁ χ₂ η =
      addFractionalIdeal (tateGL1xGL1FractionalIdeal χ₁ η) (tateGL1xGL1FractionalIdeal χ₂ η) := by
  rw [eq_iff_normalizedEulerPoly_eq]
  set P₁ := normalizedEulerPoly (tateGL1xGL1FractionalIdeal χ₁ η)
  set P₂ := normalizedEulerPoly (tateGL1xGL1FractionalIdeal χ₂ η)
  set Q := normalizedEulerPoly
    (addFractionalIdeal (tateGL1xGL1FractionalIdeal χ₁ η) (tateGL1xGL1FractionalIdeal χ₂ η))
  have hcop : IsCoprime P₁ P₂ := by
    rw [show P₁ = 1 - Polynomial.C ((χ₁.frobParam : ℂ) * (η.frobParam : ℂ)) * Polynomial.X by
        rw [show P₁ = _ from
          normalizedEulerPoly_tateGL1xGL1FractionalIdeal_of_isUnramified (h₁.mul hη),
          h₁.frobParam_mul hη, Units.val_mul],
      show P₂ = 1 - Polynomial.C ((χ₂.frobParam : ℂ) * (η.frobParam : ℂ)) * Polynomial.X by
        rw [show P₂ = _ from
          normalizedEulerPoly_tateGL1xGL1FractionalIdeal_of_isUnramified (h₂.mul hη),
          h₂.frobParam_mul hη, Units.val_mul]]
    exact isCoprime_linearEulerFactor fun h ↦
      hne (Units.ext (mul_right_cancel₀ η.frobParam.ne_zero h))
  have h12 : Q ∣ P₁ * P₂ := (normalizedEulerPoly_add_dvd_iff _ _ (by simp [P₁, P₂])).mpr
    ⟨dvd_mul_right P₁ P₂, dvd_mul_left P₂ P₁⟩
  have hQ := (normalizedEulerPoly_add_dvd_iff (tateGL1xGL1FractionalIdeal χ₁ η)
    (tateGL1xGL1FractionalIdeal χ₂ η) (eval_zero_normalizedEulerPoly _)).mp dvd_rfl
  rw [principalSeriesGL2xGL1FractionalIdeal, normalizedEulerPoly_mulFractionalIdeal]
  exact eq_of_dvd_of_eval_zero_eq_one (by rw [Polynomial.eval_mul]; simp)
    (eval_zero_normalizedEulerPoly _) (hcop.mul_dvd hQ.1 hQ.2) h12
variable (F)
/-- The unramified character $|\cdot|_F^{1/2}$ sending $\varpi \mapsto q^{-1/2}$. -/
noncomputable def absHalfChar : SmoothMulChar F :=
  SmoothMulChar.unramifiedOfVal F (Units.mk0 ((Real.sqrt (Nat.card 𝓀[F] : ℝ) : ℂ)⁻¹)
    (inv_ne_zero (Complex.ofReal_ne_zero.mpr
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Finite.card_pos (α := 𝓀[F])))).ne')))
theorem isUnramified_absHalfChar : (absHalfChar F).IsUnramified :=
  SmoothMulChar.isUnramified_unramifiedOfVal _
theorem frobParam_absHalfChar :
    ((absHalfChar F).frobParam : ℂ) = (Real.sqrt (Nat.card 𝓀[F] : ℝ) : ℂ)⁻¹ := by
  rw [absHalfChar, SmoothMulChar.frobParam_unramifiedOfVal]; rfl
private lemma sqrt_inv_eq_cpow_neg_half :
    ((Real.sqrt (Nat.card 𝓀[F] : ℝ) : ℂ)⁻¹) = (Nat.card 𝓀[F] : ℂ) ^ (-(1 / 2 : ℂ)) := by
  have hq : (0 : ℝ) < (Nat.card 𝓀[F] : ℝ) := Nat.cast_pos.mpr (Finite.card_pos (α := 𝓀[F]))
  rw [Complex.cpow_neg, show (Nat.card 𝓀[F] : ℂ) = ((Nat.card 𝓀[F] : ℝ) : ℂ) by simp,
    show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_cpow hq.le,
    ← Real.sqrt_eq_rpow]
variable {F}
/-- Fractional ideal of twisted Steinberg $\mathrm{St}_2(\chi) \times \eta$. -/
noncomputable def steinbergGL2xGL1FractionalIdeal (χ η : SmoothMulChar F) :
    LaurentFractionalIdeal := tateGL1xGL1FractionalIdeal (χ.mul η) (absHalfChar F)
private lemma isUnramified_mul_absHalfChar_iff (χ : SmoothMulChar F) :
    (χ.mul (absHalfChar F)).IsUnramified ↔ χ.IsUnramified := by
  rw [SmoothMulChar.isUnramified_iff, SmoothMulChar.isUnramified_iff]
  have hh := (SmoothMulChar.isUnramified_iff _).mp (isUnramified_absHalfChar F)
  constructor <;> intro h u hu
  · have h1 := h u hu; change χ.toMonoidHom u * (absHalfChar F).toMonoidHom u = 1 at h1
    rwa [hh u hu, mul_one] at h1
  · change χ.toMonoidHom u * (absHalfChar F).toMonoidHom u = 1; rw [h u hu, hh u hu, mul_one]
theorem normalizedEulerPoly_steinbergGL2xGL1FractionalIdeal_of_isUnramified {χ η : SmoothMulChar F}
    (h : (χ.mul η).IsUnramified) :
    normalizedEulerPoly (steinbergGL2xGL1FractionalIdeal χ η) =
      1 - Polynomial.C (((χ.mul η).frobParam : ℂ) *
        (Real.sqrt (Nat.card 𝓀[F] : ℝ) : ℂ)⁻¹) * Polynomial.X := by
  rw [steinbergGL2xGL1FractionalIdeal,
    normalizedEulerPoly_tateGL1xGL1FractionalIdeal_of_isUnramified
      ((isUnramified_mul_absHalfChar_iff _).mpr h),
    h.frobParam_mul (isUnramified_absHalfChar F), Units.val_mul, frobParam_absHalfChar]
theorem localLFactor_steinbergGL2xGL1FractionalIdeal_of_isUnramified {χ η : SmoothMulChar F}
    (h : (χ.mul η).IsUnramified) (s : ℂ) :
    localLFactor (Nat.card 𝓀[F] : ℝ) (steinbergGL2xGL1FractionalIdeal χ η) s =
      (1 - ((χ.mul η).frobParam : ℂ) * (Nat.card 𝓀[F] : ℂ) ^ (-(s + 1 / 2)))⁻¹ := by
  have hq : (Nat.card 𝓀[F] : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Finite.card_pos (α := 𝓀[F])).ne'
  rw [localLFactor_eq, normalizedEulerPoly_steinbergGL2xGL1FractionalIdeal_of_isUnramified h]
  simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Complex.ofReal_natCast, sqrt_inv_eq_cpow_neg_half, mul_assoc,
    ← Complex.cpow_add _ _ hq]
  congr 3; ring
theorem normalizedEulerPoly_steinbergGL2xGL1FractionalIdeal_of_not_isUnramified
    {χ η : SmoothMulChar F} (h : ¬ (χ.mul η).IsUnramified) :
    normalizedEulerPoly (steinbergGL2xGL1FractionalIdeal χ η) = 1 :=
  normalizedEulerPoly_tateGL1xGL1FractionalIdeal_of_not_isUnramified
    (mt (isUnramified_mul_absHalfChar_iff _).mp h)
theorem localLFactor_steinbergGL2xGL1FractionalIdeal_of_not_isUnramified {χ η : SmoothMulChar F}
    (h : ¬ (χ.mul η).IsUnramified) (s : ℂ) :
    localLFactor (Nat.card 𝓀[F] : ℝ) (steinbergGL2xGL1FractionalIdeal χ η) s = 1 := by
  rw [localLFactor_eq,
    normalizedEulerPoly_steinbergGL2xGL1FractionalIdeal_of_not_isUnramified h]; simp
variable (F)
/-- Valuation-shell Mellin monomial $c_r X^r \in \mathbb{C}[X, X^{-1}]$. -/
noncomputable def shellMellinRatFunc [MeasurableSpace Fˣ] [BorelSpace Fˣ]
    (η : SmoothMulChar F) (φ : Fˣ → ℂ) (r : ℤ) : RatFunc ℂ :=
  RatFunc.C (∫ x in valuationUnitShell F r, φ x * η.eval x ∂(localMulHaar F)) *
    (RatFunc.X : RatFunc ℂ) ^ r
theorem shellMellinRatFunc_mem_laurentSubring [MeasurableSpace Fˣ] [BorelSpace Fˣ]
    (η : SmoothMulChar F) (φ : Fˣ → ℂ) (r : ℤ) : shellMellinRatFunc F η φ r ∈ laurentSubring :=
  laurentSubring.mul_mem (ratFuncC_mem_laurentSubring _) (ratFuncX_zpow_mem_laurentSubring r)
private lemma mem_valuationUnitShell_iff (r : ℤ) (x : Fˣ) :
    x ∈ valuationUnitShell F r ↔ (TauCeti.normalizedValuation F x).toAdd = r := by rfl
private lemma isOpen_valuationUnitShell_local (r : ℤ) : IsOpen (valuationUnitShell F r) := by
  have hEq : valuationUnitShell F r =
      (fun u : Fˣ ↦ SmoothMulChar.uniformizer F ^ r * u) ''
        (TauCeti.unitFiltration F 0 : Set Fˣ) := by
    ext x; rw [mem_valuationUnitShell_iff]; simp only [Set.mem_image, SetLike.mem_coe]
    exact ⟨fun hx ↦ ⟨x * SmoothMulChar.uniformizer F ^ (-r),
        by have hu := mul_zpow_neg_mem_unitFiltration_zero
             (SmoothMulChar.normalizedValuation_uniformizer F) x; rwa [hx] at hu,
        by rw [mul_comm (SmoothMulChar.uniformizer F ^ r), mul_assoc, ← _root_.zpow_add,
             neg_add_cancel, zpow_zero, mul_one]⟩,
      fun ⟨u, hu, h⟩ ↦ by
        have hu1 : TauCeti.normalizedValuation F u = 1 :=
          MonoidHom.mem_ker.mp (TauCeti.ker_normalizedValuation F ▸ hu)
        rw [← h]; simp [map_mul, map_zpow, SmoothMulChar.normalizedValuation_uniformizer F, hu1]⟩
  rw [hEq]; exact (Homeomorph.mulLeft _).isOpenMap _ (TauCeti.isOpen_unitFiltration 0)
/-- Exact evaluation of a valuation-shell Mellin integral as an entire Laurent monomial. -/
theorem mellinIntegral_shell_eq_evalRatFunc [MeasurableSpace Fˣ] [BorelSpace Fˣ]
    (η : SmoothMulChar F) (φ : Fˣ → ℂ) (r : ℤ) (s : ℂ) :
    ∫ x in valuationUnitShell F r,
        φ x * η.eval x * ((TauCeti.normalizedAbsoluteValue F (x : F) : ℝ) : ℂ) ^ s
        ∂(localMulHaar F) =
      evalRatFunc (shellMellinRatFunc F η φ r) ((Nat.card 𝓀[F] : ℂ) ^ (-s)) := by
  have hqs : (Nat.card 𝓀[F] : ℂ) ^ (-s) ≠ 0 := Complex.cpow_ne_zero_iff.mpr
    (Or.inl (Nat.cast_ne_zero.mpr (Finite.card_pos (α := 𝓀[F])).ne'))
  have hconst : ∀ x ∈ valuationUnitShell F r,
      φ x * η.eval x * ((TauCeti.normalizedAbsoluteValue F (x : F) : ℝ) : ℂ) ^ s =
        (φ x * η.eval x) * ((Nat.card 𝓀[F] : ℂ) ^ (-s)) ^ r := fun x hx ↦ by
    congr 1; rw [mem_valuationUnitShell_iff] at hx
    rw [show ((TauCeti.normalizedAbsoluteValue F (x : F) : ℚ≥0) : ℝ) =
      (Nat.card 𝓀[F] : ℝ) ^ (-r) by rw [TauCeti.normalizedAbsoluteValue_coe, hx]; push_cast; rfl]
    exact (CasselmanShalika.absDetPow_eq_cpow_norm F s r).symm
  rw [MeasureTheory.setIntegral_congr_fun
      (isOpen_valuationUnitShell_local F r).measurableSet hconst,
    MeasureTheory.integral_mul_const, shellMellinRatFunc]
  cases r with
  | ofNat k =>
    have hX : (RatFunc.X : RatFunc ℂ) ^ (Int.ofNat k) =
        algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.X ^ k) := by
      rw [Int.ofNat_eq_natCast, zpow_natCast, map_pow, RatFunc.algebraMap_X]
    rw [hX, evalRatFunc_smul (by rw [RatFunc.denom_algebraMap]; simp), evalRatFunc_algebraMap,
      Polynomial.eval_pow, Polynomial.eval_X, Int.ofNat_eq_natCast, zpow_natCast]
  | negSucc k =>
    have hX : (RatFunc.X : RatFunc ℂ) ^ (Int.negSucc k) =
        algebraMap (Polynomial ℂ) (RatFunc ℂ) 1 /
          algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.X ^ (k + 1)) := by
      rw [zpow_negSucc, ← one_div, map_one, map_pow, RatFunc.algebraMap_X]
    have hp : (Polynomial.X ^ (k + 1) : Polynomial ℂ).eval ((Nat.card 𝓀[F] : ℂ) ^ (-s)) ≠ 0 := by
      rw [Polynomial.eval_pow, Polynomial.eval_X]; exact pow_ne_zero _ hqs
    have hd := denom_eval_ne_zero_of_dvd
      ((RatFunc.denom_dvd (pow_ne_zero (k + 1) Polynomial.X_ne_zero)).mpr ⟨1, hX⟩) hp
    rw [evalRatFunc_smul hd, hX, evalRatFunc_div_algebraMap hp, Polynomial.eval_one,
      Polynomial.eval_pow, Polynomial.eval_X, one_div, zpow_negSucc]
/-- Supercuspidal $\mathrm{GL}_2 \times \mathrm{GL}_1$ fractional ideal generated by $\{1\}$ and
finite valuation-shell Mellin sums. -/
noncomputable def supercuspidalGL2xGL1FractionalIdeal [MeasurableSpace Fˣ] [BorelSpace Fˣ]
    (η : SmoothMulChar F) : LaurentFractionalIdeal :=
  spanFractionalIdeal
    ({1} ∪ {f : RatFunc ℂ | ∃ (R : Finset ℤ) (φ : Fˣ → ℂ),
      f = ∑ r ∈ R, shellMellinRatFunc F η φ r}) (Set.mem_union_left _ rfl)
    ⟨1, one_ne_zero, fun f hf ↦ by
      rw [map_one, one_mul]; exact Or.elim hf (fun h ↦ h ▸ laurentSubring.one_mem)
        (fun ⟨R, φ, h⟩ ↦ h ▸ Subring.sum_mem laurentSubring
          fun r _ ↦ shellMellinRatFunc_mem_laurentSubring F η φ r)⟩
theorem normalizedEulerPoly_supercuspidalGL2xGL1FractionalIdeal [MeasurableSpace Fˣ]
    [BorelSpace Fˣ] (η : SmoothMulChar F) :
    normalizedEulerPoly (supercuspidalGL2xGL1FractionalIdeal F η) = 1 :=
  eq_of_dvd_of_eval_zero_eq_one (eval_zero_normalizedEulerPoly _) Polynomial.eval_one
    ((normalizedEulerPoly_span_dvd_iff _ _ Polynomial.eval_one).mpr fun f hf ↦ by
      rw [map_one, one_mul]; exact Or.elim hf (fun h ↦ h ▸ laurentSubring.one_mem)
        (fun ⟨R, φ, h⟩ ↦ h ▸ Subring.sum_mem laurentSubring
          fun r _ ↦ shellMellinRatFunc_mem_laurentSubring F η φ r)) (one_dvd _)
theorem localLFactor_supercuspidalGL2xGL1FractionalIdeal [MeasurableSpace Fˣ] [BorelSpace Fˣ]
    (η : SmoothMulChar F) (s : ℂ) :
    localLFactor (Nat.card 𝓀[F] : ℝ) (supercuspidalGL2xGL1FractionalIdeal F η) s = 1 := by
  rw [localLFactor_eq, normalizedEulerPoly_supercuspidalGL2xGL1FractionalIdeal]; simp
/-! #### Case 4: $\mathrm{GL}_2 \times \mathrm{GL}_2$ Principal Series vs. Steinberg -/
/-- Canonical unitary degree-$2$ Steinberg $\mathrm{GL}_2 \times \mathrm{GL}_2$ Euler polynomial
$P_{\mathrm{St}_2 \times \mathrm{St}_2}(X) = (1 - X)(1 - q^{-1} X)$
($L(s, \mathrm{St}_2 \times \mathrm{St}_2) = (1 - q^{-s})^{-1}(1 - q^{-(s + 1)})^{-1}$). -/
noncomputable def steinbergGL2EulerPoly (q : ℝ) : Polynomial ℂ :=
  (1 - Polynomial.X) * (1 - Polynomial.C ((q : ℂ)⁻¹) * Polynomial.X)
theorem steinbergGL2EulerPoly_def (q : ℝ) :
    steinbergGL2EulerPoly q =
      (1 - Polynomial.X) * (1 - Polynomial.C ((q : ℂ)⁻¹) * Polynomial.X) := by rfl
@[simp, grind =] theorem eval_zero_steinbergGL2EulerPoly (q : ℝ) :
    (steinbergGL2EulerPoly q).eval 0 = 1 := by simp [steinbergGL2EulerPoly]
@[simp, grind =] theorem eval_one_steinbergGL2EulerPoly (q : ℝ) :
    (steinbergGL2EulerPoly q).eval 1 = 0 := by simp [steinbergGL2EulerPoly]
theorem natDegree_steinbergGL2EulerPoly :
    (steinbergGL2EulerPoly (Nat.card 𝓀[F] : ℝ)).natDegree = 2 := by
  have hq : (Nat.card 𝓀[F] : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Finite.card_pos (α := 𝓀[F])).ne'
  have h1 : (1 - Polynomial.X : Polynomial ℂ) = 1 - Polynomial.C (1 : ℂ) * Polynomial.X := by simp
  rw [steinbergGL2EulerPoly, h1,
    Polynomial.natDegree_mul (linearEulerFactor_ne_zero _) (linearEulerFactor_ne_zero _),
    natDegree_linearEulerFactor one_ne_zero,
    natDegree_linearEulerFactor (inv_ne_zero (by simpa using hq))]
/-- The $|\det|^{1/2}$-normalized Steinberg $\mathrm{GL}_2 \times \mathrm{GL}_2$ Euler polynomial
$P_{\mathrm{St}_2^{\mathrm{tw}}}(X) = (1 - q^{-1} X)(1 - q^{-2} X)$, corresponding to the
shifted local $L$-factor $L(s + 1, \mathrm{St}_2 \times \mathrm{St}_2)$. -/
noncomputable def twistedSteinbergGL2EulerPoly (q : ℝ) : Polynomial ℂ :=
  (1 - Polynomial.C ((q : ℂ)⁻¹) * Polynomial.X) *
    (1 - Polynomial.C (((q : ℂ) ^ 2)⁻¹) * Polynomial.X)
theorem twistedSteinbergGL2EulerPoly_def (q : ℝ) :
    twistedSteinbergGL2EulerPoly q =
      (1 - Polynomial.C ((q : ℂ)⁻¹) * Polynomial.X) *
        (1 - Polynomial.C (((q : ℂ) ^ 2)⁻¹) * Polynomial.X) := by rfl
@[simp, grind =] theorem eval_zero_twistedSteinbergGL2EulerPoly (q : ℝ) :
    (twistedSteinbergGL2EulerPoly q).eval 0 = 1 := by simp [twistedSteinbergGL2EulerPoly]
theorem natDegree_twistedSteinbergGL2EulerPoly :
    (twistedSteinbergGL2EulerPoly (Nat.card 𝓀[F] : ℝ)).natDegree = 2 := by
  have hq : (Nat.card 𝓀[F] : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Finite.card_pos (α := 𝓀[F])).ne'
  rw [twistedSteinbergGL2EulerPoly,
    Polynomial.natDegree_mul (linearEulerFactor_ne_zero _) (linearEulerFactor_ne_zero _),
    natDegree_linearEulerFactor (inv_ne_zero (by simpa using hq)),
    natDegree_linearEulerFactor (inv_ne_zero (pow_ne_zero 2 (by simpa using hq)))]
private noncomputable def qPowInvUnit (k : ℕ) : ℂˣ :=
  Units.mk0 (((Nat.card 𝓀[F] : ℂ) ^ k)⁻¹)
    (inv_ne_zero (pow_ne_zero k (Nat.cast_ne_zero.mpr (Finite.card_pos (α := 𝓀[F])).ne')))
private lemma steinbergGL2EulerPoly_clears {t₀ t₁ : FiniteFuncTerm F}
    (h0_c : t₀.char = SmoothMulChar.unramifiedOfVal F (qPowInvUnit F 0)) (h0_d : t₀.deg = 0)
    (h1_c : t₁.char = SmoothMulChar.unramifiedOfVal F (qPowInvUnit F 1)) (h1_d : t₁.deg = 0) :
    algebraMap (Polynomial ℂ) (RatFunc ℂ) (steinbergGL2EulerPoly (Nat.card 𝓀[F] : ℝ)) *
      (mellinRatFunc t₀ * mellinRatFunc t₁) ∈ laurentSubring := by
  have h0 := finiteTermDenomPoly_clears_mellinRatFunc t₀
  have hu0 : t₀.char.IsUnramified := h0_c.symm ▸ SmoothMulChar.isUnramified_unramifiedOfVal _
  rw [finiteTermDenomPoly_of_isUnramified hu0, h0_c, h0_d, SmoothMulChar.frobParam_unramifiedOfVal]
    at h0
  have h1 := finiteTermDenomPoly_clears_mellinRatFunc t₁
  have hu1 : t₁.char.IsUnramified := h1_c.symm ▸ SmoothMulChar.isUnramified_unramifiedOfVal _
  rw [finiteTermDenomPoly_of_isUnramified hu1, h1_c, h1_d, SmoothMulChar.frobParam_unramifiedOfVal]
    at h1
  simp only [qPowInvUnit, Units.val_mk0, pow_zero, inv_one, map_one, one_mul, pow_one,
    zero_add] at h0 h1
  have hprod := laurentSubring.mul_mem h0 h1
  rw [steinbergGL2EulerPoly, Complex.ofReal_natCast, map_mul]
  convert hprod using 1; ring
private lemma twistedSteinbergGL2EulerPoly_clears {t_z t_a : FiniteFuncTerm F}
    (hz_c : t_z.char = SmoothMulChar.unramifiedOfVal F (qPowInvUnit F 1)) (hz_d : t_z.deg = 0)
    (ha_c : t_a.char = SmoothMulChar.unramifiedOfVal F (qPowInvUnit F 2)) (ha_d : t_a.deg = 0) :
    algebraMap (Polynomial ℂ) (RatFunc ℂ) (twistedSteinbergGL2EulerPoly (Nat.card 𝓀[F] : ℝ)) *
      (mellinRatFunc t_z * mellinRatFunc t_a) ∈ laurentSubring := by
  have h1 := finiteTermDenomPoly_clears_mellinRatFunc t_z
  have hu1 : t_z.char.IsUnramified := hz_c.symm ▸ SmoothMulChar.isUnramified_unramifiedOfVal _
  rw [finiteTermDenomPoly_of_isUnramified hu1, hz_c, hz_d, SmoothMulChar.frobParam_unramifiedOfVal]
    at h1
  have h2 := finiteTermDenomPoly_clears_mellinRatFunc t_a
  have hu2 : t_a.char.IsUnramified := ha_c.symm ▸ SmoothMulChar.isUnramified_unramifiedOfVal _
  rw [finiteTermDenomPoly_of_isUnramified hu2, ha_c, ha_d, SmoothMulChar.frobParam_unramifiedOfVal]
    at h2
  simp only [qPowInvUnit, Units.val_mk0, pow_one, zero_add] at h1 h2
  have hprod := laurentSubring.mul_mem h1 h2
  rw [twistedSteinbergGL2EulerPoly, Complex.ofReal_natCast, map_mul]
  convert hprod using 1; ring
/-- Canonical unitary fractional ideal of $\mathrm{St}_2 \times \mathrm{St}_2$ (JPSS 1983, §8),
generated by $\{1\}$ and the products of the degree-$0$ Mellin terms attached to the two
Steinberg asymptotic exponents $q^0 = 1$ and $q^{-1}$. -/
noncomputable def steinbergGL2FractionalIdeal : LaurentFractionalIdeal :=
  spanFractionalIdeal
    ({1} ∪ {f : RatFunc ℂ | ∃ t₀ t₁ : FiniteFuncTerm F,
      t₀.char = SmoothMulChar.unramifiedOfVal F (qPowInvUnit F 0) ∧ t₀.deg = 0 ∧
      t₁.char = SmoothMulChar.unramifiedOfVal F (qPowInvUnit F 1) ∧ t₁.deg = 0 ∧
      f = mellinRatFunc t₀ * mellinRatFunc t₁}) (Set.mem_union_left _ rfl)
    ⟨steinbergGL2EulerPoly (Nat.card 𝓀[F] : ℝ),
      fun h ↦ by have h0 := eval_zero_steinbergGL2EulerPoly (Nat.card 𝓀[F] : ℝ); simp [h] at h0,
      fun _ hf ↦ Or.elim hf (mul_one_mem_laurent _)
        (fun ⟨_, _, h0_c, h0_d, h1_c, h1_d, h⟩ ↦
          h ▸ steinbergGL2EulerPoly_clears F h0_c h0_d h1_c h1_d)⟩
theorem normalizedEulerPoly_steinbergGL2FractionalIdeal :
    normalizedEulerPoly (steinbergGL2FractionalIdeal F) =
      steinbergGL2EulerPoly (Nat.card 𝓀[F] : ℝ) := by
  set P := steinbergGL2EulerPoly (Nat.card 𝓀[F] : ℝ)
  have hP0 : P.eval 0 = 1 := eval_zero_steinbergGL2EulerPoly _
  have hdvd1 : normalizedEulerPoly (steinbergGL2FractionalIdeal F) ∣ P :=
    (normalizedEulerPoly_span_dvd_iff _ _ hP0).mpr fun _ hf ↦ Or.elim hf (mul_one_mem_laurent P)
      (fun ⟨_, _, h0_c, h0_d, h1_c, h1_d, h⟩ ↦
        h ▸ steinbergGL2EulerPoly_clears F h0_c h0_d h1_c h1_d)
  have hdvd2 : P ∣ normalizedEulerPoly (steinbergGL2FractionalIdeal F) := by
    let t0₀ : FiniteFuncTerm F := ⟨1, SmoothMulChar.unramifiedOfVal F (qPowInvUnit F 0), 0, 0⟩
    let t1₀ : FiniteFuncTerm F := ⟨1, SmoothMulChar.unramifiedOfVal F (qPowInvUnit F 1), 0, 0⟩
    have hmem : mellinRatFunc t0₀ * mellinRatFunc t1₀ ∈ steinbergGL2FractionalIdeal F :=
      mem_spanFractionalIdeal_of_mem _ _ (Set.mem_union_right _ ⟨t0₀, t1₀, rfl, rfl, rfl, rfl, rfl⟩)
    rw [mem_iff_mul_normalizedEulerPoly,
      mellinRatFunc_deg_zero_cutoff_zero 1 _ (SmoothMulChar.isUnramified_unramifiedOfVal _),
      mellinRatFunc_deg_zero_cutoff_zero 1 _ (SmoothMulChar.isUnramified_unramifiedOfVal _),
      SmoothMulChar.frobParam_unramifiedOfVal, SmoothMulChar.frobParam_unramifiedOfVal,
      map_one, one_div_mul_one_div, ← map_mul,
      show (1 - Polynomial.C (qPowInvUnit F 0 : ℂ) * Polynomial.X) *
          (1 - Polynomial.C (qPowInvUnit F 1 : ℂ) * Polynomial.X) = P by
        simp [P, steinbergGL2EulerPoly, qPowInvUnit], mul_one_div] at hmem
    exact dvd_of_div_mem_laurentSubring (by rw [hP0]; exact one_ne_zero) hmem
  exact eq_of_dvd_of_eval_zero_eq_one (eval_zero_normalizedEulerPoly _) hP0 hdvd1 hdvd2
theorem localLFactor_steinbergGL2FractionalIdeal (s : ℂ) :
    localLFactor (Nat.card 𝓀[F] : ℝ) (steinbergGL2FractionalIdeal F) s =
      (1 - (Nat.card 𝓀[F] : ℂ) ^ (-s))⁻¹ * (1 - (Nat.card 𝓀[F] : ℂ) ^ (-(s + 1)))⁻¹ := by
  have hq : (Nat.card 𝓀[F] : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Finite.card_pos (α := 𝓀[F])).ne'
  rw [localLFactor_eq, normalizedEulerPoly_steinbergGL2FractionalIdeal, steinbergGL2EulerPoly,
    Polynomial.eval_mul, mul_inv]
  have h1 : ((Nat.card 𝓀[F] : ℂ)⁻¹) * (Nat.card 𝓀[F] : ℂ) ^ (-s) =
      (Nat.card 𝓀[F] : ℂ) ^ (-(s + 1)) := by
    rw [← Complex.cpow_neg_one, ← Complex.cpow_add _ _ hq]; congr 1; ring
  simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Complex.ofReal_natCast, h1]
/-- The $|\det|^{1/2}$-normalized (shifted) fractional ideal of
$\mathrm{St}_2 \times \mathrm{St}_2$, generated by $\{1\}$ and products of degree-$0$ Mellin
terms with shifted exponents $q^{-1}$ and $q^{-2}$, matching
$L(s + 1, \mathrm{St}_2 \times \mathrm{St}_2)$. -/
noncomputable def twistedSteinbergGL2FractionalIdeal : LaurentFractionalIdeal :=
  spanFractionalIdeal
    ({1} ∪ {f : RatFunc ℂ | ∃ t_z t_a : FiniteFuncTerm F,
      t_z.char = SmoothMulChar.unramifiedOfVal F (qPowInvUnit F 1) ∧ t_z.deg = 0 ∧
      t_a.char = SmoothMulChar.unramifiedOfVal F (qPowInvUnit F 2) ∧ t_a.deg = 0 ∧
      f = mellinRatFunc t_z * mellinRatFunc t_a}) (Set.mem_union_left _ rfl)
    ⟨twistedSteinbergGL2EulerPoly (Nat.card 𝓀[F] : ℝ),
      fun h ↦ by
        have h0 := eval_zero_twistedSteinbergGL2EulerPoly (Nat.card 𝓀[F] : ℝ); simp [h] at h0,
      fun _ hf ↦ Or.elim hf (mul_one_mem_laurent _)
        (fun ⟨_, _, hz_c, hz_d, ha_c, ha_d, h⟩ ↦
          h ▸ twistedSteinbergGL2EulerPoly_clears F hz_c hz_d ha_c ha_d)⟩
theorem normalizedEulerPoly_twistedSteinbergGL2FractionalIdeal :
    normalizedEulerPoly (twistedSteinbergGL2FractionalIdeal F) =
      twistedSteinbergGL2EulerPoly (Nat.card 𝓀[F] : ℝ) := by
  set P := twistedSteinbergGL2EulerPoly (Nat.card 𝓀[F] : ℝ)
  have hP0 : P.eval 0 = 1 := eval_zero_twistedSteinbergGL2EulerPoly _
  have hdvd1 : normalizedEulerPoly (twistedSteinbergGL2FractionalIdeal F) ∣ P :=
    (normalizedEulerPoly_span_dvd_iff _ _ hP0).mpr fun _ hf ↦ Or.elim hf (mul_one_mem_laurent P)
      (fun ⟨_, _, hz_c, hz_d, ha_c, ha_d, h⟩ ↦
        h ▸ twistedSteinbergGL2EulerPoly_clears F hz_c hz_d ha_c ha_d)
  have hdvd2 : P ∣ normalizedEulerPoly (twistedSteinbergGL2FractionalIdeal F) := by
    let tz₀ : FiniteFuncTerm F := ⟨1, SmoothMulChar.unramifiedOfVal F (qPowInvUnit F 1), 0, 0⟩
    let ta₀ : FiniteFuncTerm F := ⟨1, SmoothMulChar.unramifiedOfVal F (qPowInvUnit F 2), 0, 0⟩
    have hmem : mellinRatFunc tz₀ * mellinRatFunc ta₀ ∈ twistedSteinbergGL2FractionalIdeal F :=
      mem_spanFractionalIdeal_of_mem _ _ (Set.mem_union_right _ ⟨tz₀, ta₀, rfl, rfl, rfl, rfl, rfl⟩)
    rw [mem_iff_mul_normalizedEulerPoly,
      mellinRatFunc_deg_zero_cutoff_zero 1 _ (SmoothMulChar.isUnramified_unramifiedOfVal _),
      mellinRatFunc_deg_zero_cutoff_zero 1 _ (SmoothMulChar.isUnramified_unramifiedOfVal _),
      SmoothMulChar.frobParam_unramifiedOfVal, SmoothMulChar.frobParam_unramifiedOfVal,
      map_one, one_div_mul_one_div, ← map_mul,
      show (1 - Polynomial.C (qPowInvUnit F 1 : ℂ) * Polynomial.X) *
          (1 - Polynomial.C (qPowInvUnit F 2 : ℂ) * Polynomial.X) = P by
        simp [P, twistedSteinbergGL2EulerPoly, qPowInvUnit], mul_one_div] at hmem
    exact dvd_of_div_mem_laurentSubring (by rw [hP0]; exact one_ne_zero) hmem
  exact eq_of_dvd_of_eval_zero_eq_one (eval_zero_normalizedEulerPoly _) hP0 hdvd1 hdvd2
theorem localLFactor_twistedSteinbergGL2FractionalIdeal (s : ℂ) :
    localLFactor (Nat.card 𝓀[F] : ℝ) (twistedSteinbergGL2FractionalIdeal F) s =
      (1 - (Nat.card 𝓀[F] : ℂ) ^ (-(s + 1)))⁻¹ * (1 - (Nat.card 𝓀[F] : ℂ) ^ (-(s + 2)))⁻¹ := by
  have hq : (Nat.card 𝓀[F] : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Finite.card_pos (α := 𝓀[F])).ne'
  rw [localLFactor_eq, normalizedEulerPoly_twistedSteinbergGL2FractionalIdeal,
    twistedSteinbergGL2EulerPoly, Polynomial.eval_mul, mul_inv]
  have hpow (k : ℕ) : (((Nat.card 𝓀[F] : ℂ) ^ k)⁻¹) * (Nat.card 𝓀[F] : ℂ) ^ (-s) =
      (Nat.card 𝓀[F] : ℂ) ^ (-(s + (k : ℂ))) := by
    rw [← Complex.cpow_natCast, ← Complex.cpow_neg, ← Complex.cpow_add _ _ hq]; congr 1; ring
  have h1 := by simpa only [pow_one, Nat.cast_one] using hpow 1
  have h2 := by simpa only [Nat.cast_ofNat] using hpow 2
  simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Complex.ofReal_natCast, h1, h2]
/-- Exact shift identity relating the $|\det|^{1/2}$-normalized and unitary Steinberg
$\mathrm{GL}_2 \times \mathrm{GL}_2$ local $L$-factors:
$L(s, I_{\mathrm{St}_2^{\mathrm{tw}}}) = L(s + 1, \mathrm{St}_2 \times \mathrm{St}_2)$. -/
theorem localLFactor_twistedSteinbergGL2FractionalIdeal_eq_shift (s : ℂ) :
    localLFactor (Nat.card 𝓀[F] : ℝ) (twistedSteinbergGL2FractionalIdeal F) s =
      localLFactor (Nat.card 𝓀[F] : ℝ) (steinbergGL2FractionalIdeal F) (s + 1) := by
  rw [localLFactor_twistedSteinbergGL2FractionalIdeal, localLFactor_steinbergGL2FractionalIdeal]
  congr 3; ring
/-- **Sharpness Separation (Principal Series vs. Steinberg on
$\mathrm{GL}_2 \times \mathrm{GL}_2$)**: every unramified $\mathrm{GL}_2 \times \mathrm{GL}_2$
Euler polynomial has degree $4 \neq 2 = \deg P_{\mathrm{St}_2 \times \mathrm{St}_2}$, separating
both the Euler polynomials and the fractional ideals. -/
theorem steinbergGL2EulerPoly_ne_unlinkedPrincipalSeries (α β : Fin 2 → ℂˣ) :
    (unramifiedEulerPoly α β).natDegree = 4 ∧
    (steinbergGL2EulerPoly (Nat.card 𝓀[F] : ℝ)).natDegree = 2 ∧
    unramifiedEulerPoly α β ≠ steinbergGL2EulerPoly (Nat.card 𝓀[F] : ℝ) ∧
    unramifiedFractionalIdeal α β ≠ steinbergGL2FractionalIdeal F := by
  have hd1 := natDegree_unramifiedEulerPoly α β
  have hd2 := natDegree_steinbergGL2EulerPoly F
  have hne : unramifiedEulerPoly α β ≠ steinbergGL2EulerPoly (Nat.card 𝓀[F] : ℝ) :=
    fun h ↦ by have := congrArg Polynomial.natDegree h; omega
  exact ⟨hd1, hd2, hne, fun h ↦ hne (by
    have := congrArg normalizedEulerPoly h
    rwa [unramifiedFractionalIdeal, normalizedEulerPoly_principalFractionalIdeal,
      normalizedEulerPoly_steinbergGL2FractionalIdeal] at this)⟩
end LocalFieldCases
end ExplicitComputations
end PaperLib.LocalRankinSelberg
