module

public import PaperLib.Analysis.Polynomial.ExpPolynomial.Basic
public import PaperLib.Analysis.ODE.CrumDarboux
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Extended Chebyshev Spaces, Pólya's Wronskian Criterion, and Critical Length

Foundational theory of extended Chebyshev spaces of smooth real functions, ordered positive zero
sequences, interval Rolle theorems with multiplicities, Pólya's prefix Wronskian criterion,
canonical bases at `0`, Carnicer–Mainar–Peña's suffix-Wronskian critical length characterization,
and positive/negative benchmark witnesses.

## Main declarations

- `PaperLib.Real.posZero`, `PaperLib.Real.posZero_def`, `PaperLib.Real.posZero_zero`,
  `PaperLib.Real.posZero_succ`, `PaperLib.Real.posZero_nonneg`,
  `PaperLib.Real.posZero_le_of_lt_of_eq_zero`, `PaperLib.Real.posZero_congr`:
  ordered positive zero sequence.
- `PaperLib.Real.IsExtendedChebyshevOn`, `PaperLib.Real.isExtendedChebyshevOn_iff`,
  `PaperLib.Real.IsTranslationInvariant`, `PaperLib.Real.isTranslationInvariant_def`,
  `PaperLib.Real.IsTranslationInvariant.comp_sub`,
  `PaperLib.Real.IsTranslationInvariant.comp_add`,
  `PaperLib.Real.IsTranslationInvariant.translateEquiv`,
  `PaperLib.Real.IsReflectionInvariant`, `PaperLib.Real.isReflectionInvariant_def`,
  `PaperLib.Real.IsReflectionInvariant.comp_neg`,
  `PaperLib.Real.IsTranslationInvariant.comp_const_sub`,
  `PaperLib.Real.criticalLength`, `PaperLib.Real.criticalLength_def`,
  `PaperLib.Real.isExtendedChebyshevOn_Ioo_iff_Ioo_zero`.
- `PaperLib.Real.exists_finset_zeroMultiplicity_deriv_subset_Ioo`,
  `PaperLib.Real.hasZeroMultiplicityAt_div_iff`:
  interval Rolle theorem with multiplicities and zero-multiplicity invariance under division.
- `PaperLib.Real.isExtendedChebyshevOn_Ioo_of_analyticWronskian_ne_zero`:
  Pólya's Wronskian criterion.
- `PaperLib.Real.IsCanonicalBasisAtZero`, `PaperLib.Real.isCanonicalBasisAtZero_def`,
  `PaperLib.Real.repr_eq_zero_of_hasZeroMultiplicityAt_zero`,
  `PaperLib.Real.eq_zero_of_hasZeroMultiplicityAt_zero`,
  `PaperLib.Real.suffixWronskian`, `PaperLib.Real.suffixWronskian_def`,
  `PaperLib.Real.suffixWronskian_zero_ne_zero`,
  `PaperLib.Real.suffixWronskian_eq_zero_iff_sub`,
  `PaperLib.Real.isExtendedChebyshevOn_Ioo_zero_of_suffixWronskian_ne_zero`,
  `PaperLib.Real.le_criticalLength_iff_suffixWronskian_ne_zero`,
  `PaperLib.Real.criticalLength_eq_of_suffixWronskian`: canonical bases at `0` and
  Carnicer–Mainar–Peña's critical length theorem.
- `PaperLib.Real.isExtendedChebyshevOn_span_cos_sin_Ioo_pi`,
  `PaperLib.Real.not_isExtendedChebyshevOn_span_cos_sin_Icc_pi`,
  `PaperLib.Real.criticalLength_span_cos_sin`,
  `PaperLib.Real.isExtendedChebyshevOn_span_one_id_Ioo`,
  `PaperLib.Real.criticalLength_span_one_id`:
  benchmark witnesses.
-/

public section

open scoped ContDiff Topology

namespace PaperLib.Real

open _root_.Real

/-! ### 1. Ordered positive zero sequence -/

section PosZero

/-- Ordered positive zero sequence of $f : \mathbb{R} \to \mathbb{R}$, starting with
$\mathrm{posZero}(f, 0) = 0$ and recursively taking $\inf \{x > \mathrm{posZero}(f, k) \mid
f(x) = 0\}$. -/
@[expose] noncomputable def posZero (f : ℝ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => sInf {x : ℝ | posZero f k < x ∧ f x = 0}

/-- Definitional unfolding of `PaperLib.Real.posZero`. -/
theorem posZero_def (f : ℝ → ℝ) (k : ℕ) :
    posZero f k = match k with
      | 0 => 0
      | n + 1 => sInf {x : ℝ | posZero f n < x ∧ f x = 0} := by
  cases k <;> rfl

@[simp, grind =]
theorem posZero_zero (f : ℝ → ℝ) : posZero f 0 = 0 := rfl

@[simp, grind =]
theorem posZero_succ (f : ℝ → ℝ) (k : ℕ) :
    posZero f (k + 1) = sInf {x : ℝ | posZero f k < x ∧ f x = 0} := rfl

/-- Every term of `PaperLib.Real.posZero f` is nonnegative. -/
theorem posZero_nonneg (f : ℝ → ℝ) (k : ℕ) : 0 ≤ posZero f k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [posZero_succ]
    exact _root_.Real.sInf_nonneg fun x hx ↦ ih.trans hx.1.le

/-- Any zero `x > posZero f k` of `f` bounds `posZero f (k + 1)` from above. -/
theorem posZero_le_of_lt_of_eq_zero {f : ℝ → ℝ} {k : ℕ} {x : ℝ}
    (hlt : posZero f k < x) (hx : f x = 0) : posZero f (k + 1) ≤ x := by
  rw [posZero_succ]
  exact csInf_le ⟨posZero f k, fun _ hy ↦ hy.1.le⟩ ⟨hlt, hx⟩

/-- Congruence of `PaperLib.Real.posZero` when two functions have the exact same positive zero
set. -/
theorem posZero_congr {f g : ℝ → ℝ} (h : ∀ {x : ℝ}, 0 < x → (f x = 0 ↔ g x = 0)) (k : ℕ) :
    posZero f k = posZero g k := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [posZero_succ, ih]
    congr 1; ext x
    refine ⟨fun ⟨hlt, hfx⟩ ↦ ⟨hlt, (h (lt_of_le_of_lt (posZero_nonneg g k) hlt)).mp hfx⟩,
      fun ⟨hlt, hgx⟩ ↦ ⟨hlt, (h (lt_of_le_of_lt (posZero_nonneg g k) hlt)).mpr hgx⟩⟩

end PosZero

/-! ### 2. Extended Chebyshev spaces, invariance properties, and critical length -/

section ExtendedChebyshevSpaces

/-- A real subspace $U \le (\mathbb{R} \to \mathbb{R})$ is an **extended Chebyshev space** on
$I \subseteq \mathbb{R}$ if $0 < \dim_{\mathbb{R}} U$ (in particular $U$ is nontrivial and
finite-dimensional) and every nonzero function $u \in U \setminus \{0\}$ has total zero
multiplicity strictly less than $\dim_{\mathbb{R}} U$ over any finite subset of $I$. -/
@[expose] def IsExtendedChebyshevOn (U : Submodule ℝ (ℝ → ℝ)) (I : Set ℝ) : Prop :=
  0 < Module.finrank ℝ U ∧
    ∀ u ∈ U, u ≠ 0 → ∀ (S : Finset ℝ) (m : ℝ → ℕ),
      (↑S : Set ℝ) ⊆ I → (∀ x ∈ S, HasZeroMultiplicityAt u x (m x)) →
        ∑ x ∈ S, m x < Module.finrank ℝ U

/-- Definitional characterization of `PaperLib.Real.IsExtendedChebyshevOn`. -/
@[grind =]
theorem isExtendedChebyshevOn_iff (U : Submodule ℝ (ℝ → ℝ)) (I : Set ℝ) :
    IsExtendedChebyshevOn U I ↔
      0 < Module.finrank ℝ U ∧
        ∀ u ∈ U, u ≠ 0 → ∀ (S : Finset ℝ) (m : ℝ → ℕ),
          (↑S : Set ℝ) ⊆ I → (∀ x ∈ S, HasZeroMultiplicityAt u x (m x)) →
            ∑ x ∈ S, m x < Module.finrank ℝ U := Iff.rfl

/-- A subspace $U \le (\mathbb{R} \to \mathbb{R})$ is **translation-invariant** if
$x \mapsto u(x - h)$ belongs to $U$ for every $u \in U$ and $h \in \mathbb{R}$. -/
@[expose] def IsTranslationInvariant (U : Submodule ℝ (ℝ → ℝ)) : Prop :=
  ∀ u ∈ U, ∀ h : ℝ, (fun x ↦ u (x - h)) ∈ U

/-- Definitional characterization of `PaperLib.Real.IsTranslationInvariant`. -/
theorem isTranslationInvariant_def (U : Submodule ℝ (ℝ → ℝ)) :
    IsTranslationInvariant U ↔ ∀ u ∈ U, ∀ h : ℝ, (fun x ↦ u (x - h)) ∈ U := Iff.rfl

/-- Closure of a translation-invariant subspace under backward shifts $x \mapsto u(x - h)$. -/
theorem IsTranslationInvariant.comp_sub {U : Submodule ℝ (ℝ → ℝ)}
    (hU : IsTranslationInvariant U) {u : ℝ → ℝ} (hu : u ∈ U) (h : ℝ) :
    (fun x ↦ u (x - h)) ∈ U :=
  hU u hu h

/-- Closure of a translation-invariant subspace under forward shifts $x \mapsto u(x + h)$. -/
theorem IsTranslationInvariant.comp_add {U : Submodule ℝ (ℝ → ℝ)}
    (hU : IsTranslationInvariant U) {u : ℝ → ℝ} (hu : u ∈ U) (h : ℝ) :
    (fun x ↦ u (x + h)) ∈ U := by
  simpa only [sub_neg_eq_add] using hU u hu (-h)

/-- Translation by $h$ as an $\mathbb{R}$-linear automorphism on a translation-invariant
subspace $U \le (\mathbb{R} \to \mathbb{R})$, sending $u$ to $x \mapsto u(x - h)$. -/
@[expose] noncomputable def IsTranslationInvariant.translateEquiv {U : Submodule ℝ (ℝ → ℝ)}
    (hU : IsTranslationInvariant U) (h : ℝ) : U ≃ₗ[ℝ] U where
  toFun u := ⟨fun x ↦ (u : ℝ → ℝ) (x - h), hU.comp_sub u.2 h⟩
  invFun u := ⟨fun x ↦ (u : ℝ → ℝ) (x + h), hU.comp_add u.2 h⟩
  left_inv u := Subtype.ext (funext fun x ↦ by simp)
  right_inv u := Subtype.ext (funext fun x ↦ by simp)
  map_add' _ _ := Subtype.ext (funext fun _ ↦ rfl)
  map_smul' _ _ := Subtype.ext (funext fun _ ↦ rfl)

@[simp, grind =]
theorem IsTranslationInvariant.translateEquiv_apply {U : Submodule ℝ (ℝ → ℝ)}
    (hU : IsTranslationInvariant U) (h : ℝ) (u : U) (x : ℝ) :
    (hU.translateEquiv h u : ℝ → ℝ) x = (u : ℝ → ℝ) (x - h) := rfl

@[simp, grind =]
theorem IsTranslationInvariant.translateEquiv_symm_apply {U : Submodule ℝ (ℝ → ℝ)}
    (hU : IsTranslationInvariant U) (h : ℝ) (u : U) (x : ℝ) :
    ((hU.translateEquiv h).symm u : ℝ → ℝ) x = (u : ℝ → ℝ) (x + h) := rfl

@[simp]
theorem IsTranslationInvariant.translateEquiv_zero {U : Submodule ℝ (ℝ → ℝ)}
    (hU : IsTranslationInvariant U) :
    hU.translateEquiv 0 = LinearEquiv.refl ℝ U := by
  ext u x; simp

@[simp]
theorem IsTranslationInvariant.translateEquiv_trans {U : Submodule ℝ (ℝ → ℝ)}
    (hU : IsTranslationInvariant U) (h₁ h₂ : ℝ) :
    (hU.translateEquiv h₁).trans (hU.translateEquiv h₂) = hU.translateEquiv (h₁ + h₂) := by
  ext u x; simp [sub_sub, add_comm]

/-- A subspace $U \le (\mathbb{R} \to \mathbb{R})$ is **reflection-invariant** if
$x \mapsto u(-x)$ belongs to $U$ for every $u \in U$. -/
@[expose] def IsReflectionInvariant (U : Submodule ℝ (ℝ → ℝ)) : Prop :=
  ∀ u ∈ U, (fun x ↦ u (-x)) ∈ U

/-- Definitional characterization of `PaperLib.Real.IsReflectionInvariant`. -/
theorem isReflectionInvariant_def (U : Submodule ℝ (ℝ → ℝ)) :
    IsReflectionInvariant U ↔ ∀ u ∈ U, (fun x ↦ u (-x)) ∈ U := Iff.rfl

/-- Closure of a reflection-invariant subspace under $x \mapsto u(-x)$. -/
theorem IsReflectionInvariant.comp_neg {U : Submodule ℝ (ℝ → ℝ)}
    (hU : IsReflectionInvariant U) {u : ℝ → ℝ} (hu : u ∈ U) :
    (fun x ↦ u (-x)) ∈ U :=
  hU u hu

/-- Closure of a translation- and reflection-invariant subspace under $x \mapsto u(x_0 - x)$. -/
theorem IsTranslationInvariant.comp_const_sub {U : Submodule ℝ (ℝ → ℝ)}
    (htrans : IsTranslationInvariant U) (hrefl : IsReflectionInvariant U)
    {u : ℝ → ℝ} (hu : u ∈ U) (x₀ : ℝ) :
    (fun t ↦ u (x₀ - t)) ∈ U := by
  have h1 : (fun s ↦ u (-s)) ∈ U := hrefl.comp_neg hu
  simpa only [neg_sub] using htrans.comp_sub h1 x₀

/-- **Critical length** of a subspace $U \le (\mathbb{R} \to \mathbb{R})$: the supremum in
$\mathbb{R}_{\ge 0}^\infty$ of lengths $b - a$ of open intervals $(a, b)$ on which $U$ is an
extended Chebyshev space. -/
@[expose] noncomputable def criticalLength (U : Submodule ℝ (ℝ → ℝ)) : ENNReal :=
  sSup {l : ENNReal | ∃ a b : ℝ,
    a < b ∧ IsExtendedChebyshevOn U (Set.Ioo a b) ∧ l = ENNReal.ofReal (b - a)}

/-- Definitional formula for `PaperLib.Real.criticalLength`. -/
theorem criticalLength_def (U : Submodule ℝ (ℝ → ℝ)) :
    criticalLength U = sSup {l : ENNReal | ∃ a b : ℝ,
      a < b ∧ IsExtendedChebyshevOn U (Set.Ioo a b) ∧ l = ENNReal.ofReal (b - a)} := rfl

private theorem hasZeroMultiplicityAt_comp_add_iff (u : ℝ → ℝ) (c x : ℝ) (k : ℕ) :
    HasZeroMultiplicityAt (fun t ↦ u (t + c)) x k ↔ HasZeroMultiplicityAt u (x + c) k := by
  simp only [hasZeroMultiplicityAt_def, iteratedDeriv_comp_add_const]

private theorem hasZeroMultiplicityAt_comp_sub_iff (u : ℝ → ℝ) (c x : ℝ) (k : ℕ) :
    HasZeroMultiplicityAt (fun t ↦ u (t - c)) x k ↔ HasZeroMultiplicityAt u (x - c) k := by
  simp only [hasZeroMultiplicityAt_def, iteratedDeriv_comp_sub_const]

private theorem hasZeroMultiplicityAt_comp_const_sub_iff (u : ℝ → ℝ) (x₀ x : ℝ) (k : ℕ) :
    HasZeroMultiplicityAt (fun t ↦ u (x₀ - t)) x k ↔ HasZeroMultiplicityAt u (x₀ - x) k := by
  simp only [hasZeroMultiplicityAt_def, iteratedDeriv_comp_const_sub, smul_eq_mul]
  refine ⟨fun h j hj ↦ ?_, fun h j hj ↦ by rw [h j hj, mul_zero]⟩
  exact (mul_eq_zero.mp (h j hj)).resolve_left (pow_ne_zero j (by norm_num))

private theorem isExtendedChebyshevOn_Ioo_shift_of {U : Submodule ℝ (ℝ → ℝ)}
    (hU : IsTranslationInvariant U) {a b c : ℝ}
    (h : IsExtendedChebyshevOn U (Set.Ioo a b)) :
    IsExtendedChebyshevOn U (Set.Ioo (a + c) (b + c)) := by
  classical
  rw [isExtendedChebyshevOn_iff] at h ⊢
  refine ⟨h.1, ?_⟩
  intro u hu hne S m hS hm
  let w : ℝ → ℝ := fun t ↦ u (t + c)
  have hw_mem : w ∈ U := hU.comp_add hu c
  have hw_ne : w ≠ 0 :=
    fun hw0 ↦ hne (funext fun t ↦ by simpa [w] using congrFun hw0 (t - c))
  let S' : Finset ℝ := S.image (fun x ↦ x - c)
  let m' : ℝ → ℕ := fun y ↦ m (y + c)
  have hS'_sub : (↑S' : Set ℝ) ⊆ Set.Ioo a b := by
    intro y hy
    rcases Finset.mem_image.mp (by simpa [S'] using hy) with ⟨x, hx, rfl⟩
    have hxI := hS hx
    exact ⟨by linarith [hxI.1], by linarith [hxI.2]⟩
  have hm' : ∀ y ∈ S', HasZeroMultiplicityAt w y (m' y) := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    simpa [w, m', hasZeroMultiplicityAt_comp_add_iff] using hm x hx
  have hsum_eq : ∑ y ∈ S', m' y = ∑ x ∈ S, m x := by
    dsimp only [S']
    rw [Finset.sum_image (fun x₁ _ x₂ _ h12 ↦ by linarith)]
    exact Finset.sum_congr rfl fun x _ ↦ by simp [m']
  simpa only [hsum_eq] using h.2 w hw_mem hw_ne S' m' hS'_sub hm'

/-- **Translation invariance** of extended Chebyshev spaces on open intervals: if $U$ is
translation-invariant, then $U$ is extended Chebyshev on $(a, b)$ if and only if it is extended
Chebyshev on $(0, b - a)$. -/
theorem isExtendedChebyshevOn_Ioo_iff_Ioo_zero {U : Submodule ℝ (ℝ → ℝ)}
    (hU : IsTranslationInvariant U) (a b : ℝ) :
    IsExtendedChebyshevOn U (Set.Ioo a b) ↔ IsExtendedChebyshevOn U (Set.Ioo 0 (b - a)) := by
  constructor
  · intro h
    have h1 := isExtendedChebyshevOn_Ioo_shift_of hU (c := -a) h
    simpa only [add_neg_cancel, ← sub_eq_add_neg] using h1
  · intro h
    simpa only [zero_add, sub_add_cancel] using isExtendedChebyshevOn_Ioo_shift_of hU (c := a) h

end ExtendedChebyshevSpaces

/-! ### 3. Interval Rolle theorem with multiplicities and division invariance -/

section IntervalRolleAndDivision

private theorem hasZeroMultiplicityAt_of_eventuallyEq {f g : ℝ → ℝ} {x : ℝ} {k : ℕ}
    (h : f =ᶠ[𝓝 x] g) : HasZeroMultiplicityAt f x k ↔ HasZeroMultiplicityAt g x k := by
  simp only [hasZeroMultiplicityAt_def]
  exact ⟨fun hf j hj ↦ (h.iteratedDeriv_eq j).symm.trans (hf j hj),
    fun hg j hj ↦ (h.iteratedDeriv_eq j).trans (hg j hj)⟩

private theorem hasZeroMultiplicityAt_mul_left_of_contDiffAt {g u : ℝ → ℝ} {x : ℝ} {k : ℕ}
    (hg : ContDiffAt ℝ k g x) (hu : ContDiffAt ℝ k u x) (hzero : HasZeroMultiplicityAt u x k) :
    HasZeroMultiplicityAt (fun t ↦ g t * u t) x k := by
  rw [hasZeroMultiplicityAt_def] at hzero ⊢
  intro j hj
  have hg_j : ContDiffAt ℝ j g x := hg.of_le (by exact_mod_cast hj.le)
  have hu_j : ContDiffAt ℝ j u x := hu.of_le (by exact_mod_cast hj.le)
  rw [show (fun t ↦ g t * u t) = g * u from rfl, iteratedDeriv_mul hg_j hu_j]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [hzero (j - i) (lt_of_le_of_lt (Nat.sub_le j i) hj), mul_zero]

/-- **Division invariance of zero multiplicity**: if $g$ and $u$ are $C^k$-smooth at $x$ and
$g(x) \ne 0$, then $u / g$ has zero multiplicity at least $k$ at $x$ if and only if $u$ does. -/
theorem hasZeroMultiplicityAt_div_iff {g u : ℝ → ℝ} {x : ℝ} {k : ℕ}
    (hg : ContDiffAt ℝ k g x) (hu : ContDiffAt ℝ k u x) (hgx : g x ≠ 0) :
    HasZeroMultiplicityAt (fun t ↦ u t / g t) x k ↔ HasZeroMultiplicityAt u x k := by
  constructor
  · intro hdiv
    have hev : u =ᶠ[𝓝 x] fun t ↦ g t * (u t / g t) :=
      (hg.continuousAt.eventually_ne hgx).mono fun t ht ↦ (mul_div_cancel₀ _ ht).symm
    exact (hasZeroMultiplicityAt_of_eventuallyEq hev).mpr
      (hasZeroMultiplicityAt_mul_left_of_contDiffAt hg (hu.div hg hgx) hdiv)
  · intro hu0
    have hinv_at : ContDiffAt ℝ k (fun t ↦ (g t)⁻¹) x := hg.inv hgx
    simpa only [div_eq_inv_mul] using
      hasZeroMultiplicityAt_mul_left_of_contDiffAt hinv_at hu hu0

private theorem exists_finset_zeroMultiplicity_deriv_Ioo_aux {f : ℝ → ℝ} {a b : ℝ}
    (hf : ContDiffOn ℝ ∞ f (Set.Ioo a b)) :
    ∀ n : ℕ, ∀ (S : Finset ℝ) (hS : S.Nonempty), S.card = n →
      (↑S : Set ℝ) ⊆ Set.Ioo a b →
      ∀ m : ℝ → ℕ, (∀ x ∈ S, 1 ≤ m x ∧ HasZeroMultiplicityAt f x (m x)) →
      ∃ (S' : Finset ℝ) (m' : ℝ → ℕ), (↑S' : Set ℝ) ⊆ Set.Ioo a b ∧
        (∀ y ∈ S', y ≤ S.max' hS ∧ 1 ≤ m' y ∧ HasZeroMultiplicityAt (deriv f) y (m' y)) ∧
        ∑ x ∈ S, m x ≤ (∑ y ∈ S', m' y) + 1 := by
  intro n
  induction n with
  | zero => intro S hS hcard; exact (hS.ne_empty (Finset.card_eq_zero.mp hcard)).elim
  | succ n ih =>
    intro S hS hcard hS_sub m hm
    classical
    let b₀ := S.max' hS
    have hb₀_mem : b₀ ∈ S := Finset.max'_mem S hS
    have hb₀_Ioo : b₀ ∈ Set.Ioo a b := hS_sub hb₀_mem
    have hmb1_le : 1 ≤ m b₀ := (hm b₀ hb₀_mem).1
    have hmb_z : HasZeroMultiplicityAt f b₀ (m b₀) := (hm b₀ hb₀_mem).2
    let T := S.erase b₀
    have hT_card : T.card = n := by simpa [T, hcard] using Finset.card_erase_of_mem hb₀_mem
    have hT_sub : (↑T : Set ℝ) ⊆ Set.Ioo a b := fun x hx ↦ hS_sub (Finset.mem_of_mem_erase hx)
    have hsum_split : ∑ x ∈ S, m x = m b₀ + ∑ x ∈ T, m x := (Finset.add_sum_erase S m hb₀_mem).symm
    by_cases hT : T.Nonempty
    · let a₀ := T.max' hT
      have ha₀_T : a₀ ∈ T := Finset.max'_mem T hT
      have ha₀_S : a₀ ∈ S := Finset.mem_of_mem_erase ha₀_T
      have ha₀_Ioo : a₀ ∈ Set.Ioo a b := hS_sub ha₀_S
      have hab : a₀ < b₀ :=
        lt_of_le_of_ne (Finset.le_max' S a₀ ha₀_S) (Finset.ne_of_mem_erase ha₀_T)
      obtain ⟨S₀', m₀', hS₀'_sub, hS₀', hsum₀⟩ :=
        ih T hT hT_card hT_sub m fun x hx ↦ hm x (Finset.mem_of_mem_erase hx)
      have hf_cont : ContinuousOn f (Set.Icc a₀ b₀) := hf.continuousOn.mono
        fun t ht ↦ ⟨lt_of_lt_of_le ha₀_Ioo.1 ht.1, lt_of_le_of_lt ht.2 hb₀_Ioo.2⟩
      obtain ⟨c, hc_Ioo, hdfc⟩ := exists_deriv_eq_zero hab hf_cont
        (((hm a₀ ha₀_S).2.apply_eq_zero (hm a₀ ha₀_S).1).trans (hmb_z.apply_eq_zero hmb1_le).symm)
      have hc_Ioo_ab : c ∈ Set.Ioo a b :=
        ⟨lt_trans ha₀_Ioo.1 hc_Ioo.1, lt_trans hc_Ioo.2 hb₀_Ioo.2⟩
      have hc_not : c ∉ S₀' := fun h ↦ not_le_of_gt hc_Ioo.1 (hS₀' c h).1
      have hb₀_not : b₀ ∉ S₀' := fun h ↦ not_le_of_gt hab (hS₀' b₀ h).1
      have hcb₀ : c ≠ b₀ := ne_of_lt hc_Ioo.2
      by_cases hmb1 : m b₀ = 1
      · let m' : ℝ → ℕ := fun y ↦ if y = c then 1 else m₀' y
        refine ⟨insert c S₀', m', ?_, fun y hy ↦ ?_, ?_⟩
        · intro y hy
          rw [Finset.mem_coe] at hy
          rcases Finset.mem_insert.mp hy with rfl | hy₀
          · exact hc_Ioo_ab
          · exact hS₀'_sub hy₀
        · by_cases hyc : y = c
          · rw [hyc]; exact ⟨hc_Ioo.2.le, by simp [m'],
              by simpa [m', hasZeroMultiplicityAt_one_iff] using hdfc⟩
          · have hy₀ := (Finset.mem_insert.mp hy).resolve_left hyc
            simpa [m', hyc] using ⟨(hS₀' y hy₀).1.trans hab.le, (hS₀' y hy₀).2⟩
        · have hsum' : ∑ y ∈ insert c S₀', m' y = 1 + ∑ y ∈ S₀', m₀' y := by
            rw [Finset.sum_insert hc_not]; simp only [m', ↓reduceIte]; congr 1
            exact Finset.sum_congr rfl fun y hy ↦ by simp [show y ≠ c from fun h ↦ hc_not (h ▸ hy)]
          omega
      · let m' : ℝ → ℕ := fun y ↦ if y = b₀ then m b₀ - 1 else if y = c then 1 else m₀' y
        have hb₀_not_ins : b₀ ∉ insert c S₀' := by simp [hcb₀.symm, hb₀_not]
        refine ⟨insert b₀ (insert c S₀'), m', ?_, fun y hy ↦ ?_, ?_⟩
        · intro y hy
          rw [Finset.mem_coe] at hy
          rcases Finset.mem_insert.mp hy with rfl | hy1
          · exact hb₀_Ioo
          · rcases Finset.mem_insert.mp hy1 with rfl | hy₀
            · exact hc_Ioo_ab
            · exact hS₀'_sub hy₀
        · by_cases hyb : y = b₀
          · rw [hyb]; have hmb_eq : m b₀ - 1 + 1 = m b₀ := by omega
            refine ⟨le_rfl, by simp only [m', ↓reduceIte]; omega, ?_⟩
            simpa [m'] using (hmb_eq ▸ hmb_z : HasZeroMultiplicityAt f b₀ (m b₀ - 1 + 1)).deriv
          · have hy1 := (Finset.mem_insert.mp hy).resolve_left hyb
            by_cases hyc : y = c
            · rw [hyc]; exact ⟨hc_Ioo.2.le, by simp [m', hcb₀],
                by simpa [m', hcb₀, hasZeroMultiplicityAt_one_iff] using hdfc⟩
            · have hy₀ := (Finset.mem_insert.mp hy1).resolve_left hyc
              simpa [m', hyb, hyc] using ⟨(hS₀' y hy₀).1.trans hab.le, (hS₀' y hy₀).2⟩
        · have hsum' : ∑ y ∈ insert b₀ (insert c S₀'), m' y =
              (m b₀ - 1) + 1 + ∑ y ∈ S₀', m₀' y := by
            rw [Finset.sum_insert hb₀_not_ins, Finset.sum_insert hc_not]
            simp only [m', ↓reduceIte, hcb₀]
            have hrest : ∑ y ∈ S₀', (if y = b₀ then m b₀ - 1 else if y = c then 1 else m₀' y) =
                ∑ y ∈ S₀', m₀' y :=
              Finset.sum_congr rfl fun y hy ↦ by
                simp [show y ≠ b₀ from fun h ↦ hb₀_not (h ▸ hy),
                  show y ≠ c from fun h ↦ hc_not (h ▸ hy)]
            rw [hrest]; omega
          omega
    · have hsum_b : ∑ x ∈ S, m x = m b₀ := by
        rw [hsum_split, Finset.not_nonempty_iff_eq_empty.mp hT, Finset.sum_empty, add_zero]
      by_cases hmb1 : m b₀ = 1
      · exact ⟨∅, fun _ ↦ 0, by simp, fun y hy ↦ (Finset.notMem_empty y hy).elim,
          by simp [hsum_b, hmb1]⟩
      · refine ⟨{b₀}, fun _ ↦ m b₀ - 1, ?_, fun y hy ↦ ?_,
          by rw [hsum_b, Finset.sum_singleton]; omega⟩
        · simpa using hb₀_Ioo
        · rw [Finset.mem_singleton.mp hy]
          have hmb_eq : m b₀ - 1 + 1 = m b₀ := by omega
          exact ⟨le_rfl, by dsimp; omega,
            (hmb_eq ▸ hmb_z : HasZeroMultiplicityAt f b₀ (m b₀ - 1 + 1)).deriv⟩

/-- **Interval Rolle theorem with multiplicities**: if $f$ is $C^\infty$ on $(a, b)$ and vanishes
on a nonempty finite set $S \subseteq (a, b)$ with multiplicities $m(x) \ge 1$, then $f'$ vanishes
on a finite set $S' \subseteq (a, b)$ with multiplicities $m'(y) \ge 1$ satisfying
$\sum_{x \in S} m(x) \le \sum_{y \in S'} m'(y) + 1$. -/
theorem exists_finset_zeroMultiplicity_deriv_subset_Ioo {f : ℝ → ℝ} {a b : ℝ}
    (hf : ContDiffOn ℝ ∞ f (Set.Ioo a b)) {S : Finset ℝ} (hS : S.Nonempty)
    (hS_sub : (↑S : Set ℝ) ⊆ Set.Ioo a b) {m : ℝ → ℕ}
    (hm : ∀ x ∈ S, 1 ≤ m x ∧ HasZeroMultiplicityAt f x (m x)) :
    ∃ (S' : Finset ℝ) (m' : ℝ → ℕ), (↑S' : Set ℝ) ⊆ Set.Ioo a b ∧
      (∀ y ∈ S', 1 ≤ m' y ∧ HasZeroMultiplicityAt (deriv f) y (m' y)) ∧
      ∑ x ∈ S, m x ≤ (∑ y ∈ S', m' y) + 1 := by
  obtain ⟨S', m', hsub, hS', hsum⟩ :=
    exists_finset_zeroMultiplicity_deriv_Ioo_aux hf S.card S hS rfl hS_sub m hm
  exact ⟨S', m', hsub, fun y hy ↦ (hS' y hy).2, hsum⟩

end IntervalRolleAndDivision

/-! ### 4. Pólya's Wronskian Extended Chebyshev Criterion -/

section PolyaWronskian

private theorem sum_zeroMultiplicity_le_of_analyticWronskian_ne_zero :
    ∀ {d : ℕ} {a b : ℝ} {v : Fin d → ℝ → ℝ} {c : Fin d → ℝ},
      (∃ i, c i ≠ 0) →
      (∀ i, ContDiffOn ℝ ∞ (v i) (Set.Ioo a b)) →
      (∀ (k : ℕ) (hk : k < d), ∀ x ∈ Set.Ioo a b,
        ODE.analyticWronskian (fun j : Fin (k + 1) ↦ v ⟨j.val, by omega⟩) x ≠ 0) →
      ∀ {S : Finset ℝ} {m : ℝ → ℕ},
        (↑S : Set ℝ) ⊆ Set.Ioo a b →
        (∀ x ∈ S, 1 ≤ m x ∧ HasZeroMultiplicityAt (fun t ↦ ∑ i, c i * v i t) x (m x)) →
        ∑ x ∈ S, m x < d
  | 0, _, _, _, c, hc, _, _, _, _, _, _ => by obtain ⟨i, _⟩ := hc; exact i.elim0
  | 1, a, b, v, c, hc, _, hW, S, m, hS_sub, hm => by
    obtain ⟨i₀, hci₀⟩ := hc
    have hc0 : c 0 ≠ 0 := by rwa [Fin.fin_one_eq_zero i₀] at hci₀
    have hv0 : ∀ x ∈ Set.Ioo a b, v 0 x ≠ 0 := fun x hx ↦ by
      have h0 := hW 0 (by omega) x hx
      rwa [ODE.analyticWronskian_one] at h0
    have hSempty : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
      have hu0 := (hm x hx).2.apply_eq_zero (hm x hx).1
      simp only [Fin.sum_univ_one] at hu0
      exact mul_ne_zero hc0 (hv0 x (hS_sub hx)) hu0
    simp [hSempty]
  | n + 2, a, b, v, c, hc, hsmooth, hW, S, m, hS_sub, hm => by
    let u : ℝ → ℝ := fun t ↦ ∑ i : Fin (n + 2), c i * v i t
    by_cases hS : S.Nonempty
    · have hv0 : ∀ x ∈ Set.Ioo a b, v 0 x ≠ 0 := fun x hx ↦ by
        have h0 := hW 0 (by omega) x hx
        rwa [ODE.analyticWronskian_one] at h0
      by_cases hc_tail : ∃ j : Fin (n + 1), c j.succ ≠ 0
      · let w : ℝ → ℝ := fun t ↦ u t / v 0 t
        let v' : Fin (n + 1) → ℝ → ℝ := fun j ↦ ODE.darbouxTransform (v 0) (v j.succ)
        let u' : ℝ → ℝ := fun t ↦ ∑ j : Fin (n + 1), c j.succ * v' j t
        have hu_cd : ContDiffOn ℝ ∞ u (Set.Ioo a b) :=
          ContDiffOn.sum fun i _ ↦ contDiffOn_const.mul (hsmooth i)
        have hw_cd : ContDiffOn ℝ ∞ w (Set.Ioo a b) := hu_cd.div (hsmooth 0) hv0
        have hv'_eq : ∀ j : Fin (n + 1), v' j = fun t ↦
            (v 0 t * deriv (v j.succ) t - deriv (v 0) t * v j.succ t) / v 0 t :=
          fun j ↦ funext fun t ↦ by
            dsimp only [v']; rw [ODE.darbouxTransform_def, ODE.analyticWronskian_pair]
        have hv'_cd : ∀ j : Fin (n + 1), ContDiffOn ℝ ∞ (v' j) (Set.Ioo a b) := fun j ↦ by
          rw [hv'_eq j]
          exact (((hsmooth 0).mul ((hsmooth j.succ).deriv_of_isOpen isOpen_Ioo (by simp))).sub
            (((hsmooth 0).deriv_of_isOpen isOpen_Ioo (by simp)).mul (hsmooth j.succ))).div
            (hsmooth 0) hv0
        have hu'_cd : ContDiffOn ℝ ∞ u' (Set.Ioo a b) :=
          ContDiffOn.sum fun j _ ↦ contDiffOn_const.mul (hv'_cd j)
        have hm_w : ∀ x ∈ S, 1 ≤ m x ∧ HasZeroMultiplicityAt w x (m x) := fun x hx ↦
          ⟨(hm x hx).1, (hasZeroMultiplicityAt_div_iff
            (((hsmooth 0).contDiffAt (isOpen_Ioo.mem_nhds (hS_sub hx))).of_le (by simp))
            ((hu_cd.contDiffAt (isOpen_Ioo.mem_nhds (hS_sub hx))).of_le (by simp))
            (hv0 x (hS_sub hx))).mpr (hm x hx).2⟩
        obtain ⟨S', m', hS'_sub, hm', hrolle⟩ :=
          exists_finset_zeroMultiplicity_deriv_subset_Ioo hw_cd hS hS_sub hm_w
        have hderiv_w : ∀ t ∈ Set.Ioo a b, deriv w t = u' t / v 0 t := fun t ht ↦ by
          have hv_diff : ∀ i : Fin (n + 2), DifferentiableAt ℝ (v i) t := fun i ↦
            ((hsmooth i).contDiffAt (isOpen_Ioo.mem_nhds ht)).differentiableAt (by simp)
          have hu_hasDeriv : HasDerivAt u (∑ i : Fin (n + 2), c i * deriv (v i) t) t := by
            simpa only [u] using HasDerivAt.fun_sum fun i _ ↦
              (hv_diff i).hasDerivAt.const_mul (c i)
          have hw_hasDeriv : HasDerivAt w
              (((∑ i : Fin (n + 2), c i * deriv (v i) t) * v 0 t -
                u t * deriv (v 0) t) / (v 0 t) ^ 2) t :=
            hu_hasDeriv.div (hv_diff 0).hasDerivAt (hv0 t ht)
          rw [hw_hasDeriv.deriv]
          have hnum : (∑ i : Fin (n + 2), c i * deriv (v i) t) * v 0 t - u t * deriv (v 0) t =
              v 0 t * u' t := by
            dsimp only [u, u']
            rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib, Fin.sum_univ_succ,
              Finset.mul_sum]
            have h0 : c 0 * deriv (v 0) t * v 0 t - c 0 * v 0 t * deriv (v 0) t = 0 := by ring
            rw [h0, zero_add]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hv't : v 0 t * v' j t =
                v 0 t * deriv (v j.succ) t - deriv (v 0) t * v j.succ t := by
              rw [hv'_eq j, mul_div_cancel₀ _ (hv0 t ht)]
            rw [mul_left_comm (v 0 t) (c j.succ) (v' j t), hv't]
            ring
          rw [hnum, sq, mul_div_mul_left _ _ (hv0 t ht)]
        have hm'_u' : ∀ y ∈ S', 1 ≤ m' y ∧ HasZeroMultiplicityAt u' y (m' y) := fun y hy ↦ by
          have hyI := hS'_sub hy
          have hev : deriv w =ᶠ[𝓝 y] fun t ↦ u' t / v 0 t :=
            Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hyI) hderiv_w
          exact ⟨(hm' y hy).1, (hasZeroMultiplicityAt_div_iff
            (((hsmooth 0).contDiffAt (isOpen_Ioo.mem_nhds hyI)).of_le (by simp))
            ((hu'_cd.contDiffAt (isOpen_Ioo.mem_nhds hyI)).of_le (by simp))
            (hv0 y hyI)).mp ((hasZeroMultiplicityAt_of_eventuallyEq hev).mp (hm' y hy).2)⟩
        have hW' : ∀ (k : ℕ) (hk : k < n + 1), ∀ x ∈ Set.Ioo a b,
            ODE.analyticWronskian (fun r : Fin (k + 1) ↦ v' ⟨r.val, by omega⟩) x ≠ 0 := by
          intro k hk x hx
          let ψ : Fin (k + 1) → ℝ → ℝ := fun r ↦ v ⟨r.val + 1, by omega⟩
          have hcons_eq : Fin.cons (v 0) ψ = fun j : Fin (k + 2) ↦ v ⟨j.val, by omega⟩ := by
            ext j t; cases j using Fin.cases with
            | zero => rfl
            | succ r => rfl
          have hcd_v0 : ContDiffAt ℝ (k + 1 + 1 : ℕ) (v 0) x :=
            ((hsmooth 0).contDiffAt (isOpen_Ioo.mem_nhds hx)).of_le (by simp)
          have hcd_ψ : ∀ r : Fin (k + 1), ContDiffAt ℝ (k + 1 + 1 : ℕ) (ψ r) x := fun r ↦
            ((hsmooth ⟨r.val + 1, by omega⟩).contDiffAt
              (isOpen_Ioo.mem_nhds hx)).of_le (by simp)
          have hred := ODE.analyticWronskian_cons_eq_mul_darbouxTransform
            (hv0 x hx) hcd_v0 hcd_ψ
          rw [hcons_eq] at hred
          have hdt_eq : (fun r : Fin (k + 1) ↦ ODE.darbouxTransform (v 0) (ψ r)) =
              fun r : Fin (k + 1) ↦ v' ⟨r.val, by omega⟩ := rfl
          rw [hdt_eq] at hred
          have hne := hW (k + 1) (by omega) x hx
          rw [hred] at hne
          exact (mul_ne_zero_iff.mp hne).2
        have hih := sum_zeroMultiplicity_le_of_analyticWronskian_ne_zero
          hc_tail hv'_cd hW' hS'_sub hm'_u'
        omega
      · push Not at hc_tail
        have hc0 : c 0 ≠ 0 := by
          obtain ⟨i, hi⟩ := hc
          cases i using Fin.cases with
          | zero => exact hi
          | succ j => exact (hi (hc_tail j)).elim
        obtain ⟨x, hx⟩ := hS
        have hu0 : u x = 0 := (hm x hx).2.apply_eq_zero (hm x hx).1
        have hu_eq : u x = c 0 * v 0 x := by
          dsimp only [u]
          rw [Fin.sum_univ_succ, Finset.sum_eq_zero fun j _ ↦ by simp [hc_tail j], add_zero]
        rw [hu_eq] at hu0
        exact (mul_ne_zero hc0 (hv0 x (hS_sub hx)) hu0).elim
    · simp [Finset.not_nonempty_iff_eq_empty.mp hS]

/-- **Pólya's Wronskian criterion**: if a nontrivial finite-dimensional subspace
$U \le (\mathbb{R} \to \mathbb{R})$ has a $C^\infty$ basis $(b_0, \dots, b_{d-1})$ ($d > 0$) on
$(a, b)$ whose prefix Wronskians $W(b_0, \dots, b_k)$ never vanish on $(a, b)$ for $0 \le k < d$,
then $U$ is an extended Chebyshev space on $(a, b)$. -/
theorem isExtendedChebyshevOn_Ioo_of_analyticWronskian_ne_zero {d : ℕ}
    {U : Submodule ℝ (ℝ → ℝ)} (b : Module.Basis (Fin d) ℝ U) (hd : 0 < d) {a b_end : ℝ}
    (hsmooth : ∀ i : Fin d, ContDiffOn ℝ ∞ (b i : ℝ → ℝ) (Set.Ioo a b_end))
    (hW : ∀ (k : ℕ) (hk : k < d), ∀ x ∈ Set.Ioo a b_end,
      ODE.analyticWronskian (fun j : Fin (k + 1) ↦ (b ⟨j.val, by omega⟩ : ℝ → ℝ)) x ≠ 0) :
    IsExtendedChebyshevOn U (Set.Ioo a b_end) := by
  classical
  rw [isExtendedChebyshevOn_iff]
  refine ⟨by rwa [Module.finrank_eq_card_basis b, Fintype.card_fin], ?_⟩
  intro u hu hne S m hS_sub hm
  let c : Fin d → ℝ := fun i ↦ b.repr ⟨u, hu⟩ i
  have hu_eq : u = fun t ↦ ∑ i : Fin d, c i * (b i : ℝ → ℝ) t := by
    have hsum : (⟨u, hu⟩ : U) = ∑ i : Fin d, c i • b i := (b.sum_repr ⟨u, hu⟩).symm
    ext t
    simpa only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] using congrFun (congrArg Subtype.val hsum) t
  have hc : ∃ i : Fin d, c i ≠ 0 := by
    by_contra h0; push Not at h0
    apply hne; ext t
    simp [hu_eq, h0]
  let Spos : Finset ℝ := S.filter (fun x ↦ 1 ≤ m x)
  have hSpos_sub : (↑Spos : Set ℝ) ⊆ Set.Ioo a b_end := fun x hx ↦
    hS_sub (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).1
  have hm_pos : ∀ x ∈ Spos, 1 ≤ m x ∧
      HasZeroMultiplicityAt (fun t ↦ ∑ i : Fin d, c i * (b i : ℝ → ℝ) t) x (m x) := by
    intro x hx
    rw [Finset.mem_filter] at hx
    exact ⟨hx.2, hu_eq ▸ hm x hx.1⟩
  have hsum_eq : ∑ x ∈ S, m x = ∑ x ∈ Spos, m x := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun x _ ↦ by
      split_ifs with h1
      · rfl
      · omega
  rw [hsum_eq, Module.finrank_eq_card_basis b, Fintype.card_fin]
  exact sum_zeroMultiplicity_le_of_analyticWronskian_ne_zero hc hsmooth hW hSpos_sub hm_pos

end PolyaWronskian

/-! ### 5. Canonical basis at 0 and Carnicer–Mainar–Peña's critical length theorem -/

section CanonicalBasisAndCriticalLength

/-- A basis $(b_0, \dots, b_m)$ of $U \le (\mathbb{R} \to \mathbb{R})$ is a **canonical basis at
$0$** if for each $k \in \{0, \dots, m\}$, $b_k$ vanishes at $0$ to order at least $k$ and
$b_k^{(k)}(0) \ne 0$. -/
@[expose] def IsCanonicalBasisAtZero {m : ℕ} (U : Submodule ℝ (ℝ → ℝ))
    (b : Module.Basis (Fin (m + 1)) ℝ U) : Prop :=
  ∀ k : Fin (m + 1),
    HasZeroMultiplicityAt (b k : ℝ → ℝ) 0 k.val ∧ iteratedDeriv k.val (b k : ℝ → ℝ) 0 ≠ 0

/-- Definitional characterization of `PaperLib.Real.IsCanonicalBasisAtZero`. -/
theorem isCanonicalBasisAtZero_def {m : ℕ} (U : Submodule ℝ (ℝ → ℝ))
    (b : Module.Basis (Fin (m + 1)) ℝ U) :
    IsCanonicalBasisAtZero U b ↔ ∀ k : Fin (m + 1),
      HasZeroMultiplicityAt (b k : ℝ → ℝ) 0 k.val ∧ iteratedDeriv k.val (b k : ℝ → ℝ) 0 ≠ 0 :=
  Iff.rfl

/-- If $b$ is a canonical basis at $0$ whose elements are $C^m$ at $0$, then any $u \in U$ with
zero multiplicity at least $k \le m + 1$ at $0$ has vanishing coordinates for indices $i < k$. -/
theorem repr_eq_zero_of_hasZeroMultiplicityAt_zero {m : ℕ} {U : Submodule ℝ (ℝ → ℝ)}
    {b : Module.Basis (Fin (m + 1)) ℝ U}
    (hsmooth : ∀ i : Fin (m + 1), ContDiffAt ℝ m (b i : ℝ → ℝ) 0)
    (hcan : IsCanonicalBasisAtZero U b) {u : ℝ → ℝ} (hu : u ∈ U) {k : ℕ} (hk : k ≤ m + 1)
    (hzero : HasZeroMultiplicityAt u 0 k) :
    ∀ i : Fin (m + 1), i.val < k → b.repr ⟨u, hu⟩ i = 0 := by
  let c : Fin (m + 1) → ℝ := fun i ↦ b.repr ⟨u, hu⟩ i
  have hu_eq : u = fun t ↦ ∑ i : Fin (m + 1), c i * (b i : ℝ → ℝ) t := by
    have hsum : (⟨u, hu⟩ : U) = ∑ i : Fin (m + 1), c i • b i := (b.sum_repr ⟨u, hu⟩).symm
    ext t
    simpa only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] using congrFun (congrArg Subtype.val hsum) t
  have hind : ∀ r : ℕ, r ≤ k → ∀ i : Fin (m + 1), i.val < r → c i = 0 := by
    intro r hr
    induction r with
    | zero => intro i hi; omega
    | succ r ih =>
      have hr_le : r ≤ m := by omega
      have hih := ih (Nat.le_of_succ_le hr)
      have hur : iteratedDeriv r u 0 = 0 := (hasZeroMultiplicityAt_def u 0 k).mp hzero r hr
      have hsum_deriv : iteratedDeriv r u 0 =
          ∑ i : Fin (m + 1), c i * iteratedDeriv r (b i : ℝ → ℝ) 0 := by
        rw [hu_eq, iteratedDeriv_fun_sum fun i _ ↦
          contDiffAt_const.mul ((hsmooth i).of_le (by exact_mod_cast hr_le))]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [iteratedDeriv_const_mul_field]
      rw [hur] at hsum_deriv
      let i₀ : Fin (m + 1) := ⟨r, by omega⟩
      have hsingle : ∑ i : Fin (m + 1), c i * iteratedDeriv r (b i : ℝ → ℝ) 0 =
          c i₀ * iteratedDeriv r (b i₀ : ℝ → ℝ) 0 := by
        refine Finset.sum_eq_single i₀ (fun i _ hi ↦ ?_) (fun h ↦ (h (Finset.mem_univ _)).elim)
        have hne : i.val ≠ r := fun heq ↦ hi (Fin.ext heq)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · rw [hih i hlt, zero_mul]
        · rw [(hasZeroMultiplicityAt_def _ 0 i.val).mp (hcan i).1 r hgt, mul_zero]
      rw [hsingle] at hsum_deriv
      have hci₀ : c i₀ = 0 :=
        (mul_eq_zero.mp hsum_deriv.symm).resolve_right (by simpa [i₀] using (hcan i₀).2)
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
      · exact hih i hlt
      · rwa [show i = i₀ from Fin.ext heq]
  exact hind k le_rfl

/-- Under the hypotheses of `PaperLib.Real.repr_eq_zero_of_hasZeroMultiplicityAt_zero`, a function
$u \in U$ vanishing to order $m + 1$ at $0$ is identically zero. -/
theorem eq_zero_of_hasZeroMultiplicityAt_zero {m : ℕ} {U : Submodule ℝ (ℝ → ℝ)}
    {b : Module.Basis (Fin (m + 1)) ℝ U}
    (hsmooth : ∀ i : Fin (m + 1), ContDiffAt ℝ m (b i : ℝ → ℝ) 0)
    (hcan : IsCanonicalBasisAtZero U b) {u : ℝ → ℝ} (hu : u ∈ U)
    (hzero : HasZeroMultiplicityAt u 0 (m + 1)) : u = 0 := by
  have hc0 : ∀ i : Fin (m + 1), b.repr ⟨u, hu⟩ i = 0 := fun i ↦
    repr_eq_zero_of_hasZeroMultiplicityAt_zero hsmooth hcan hu le_rfl hzero i i.isLt
  have hmem0 : (⟨u, hu⟩ : U) = 0 := by
    rw [← b.sum_repr ⟨u, hu⟩]
    simp [hc0]
  exact congrArg Subtype.val hmem0

/-- The **suffix Wronskian** $W(b_j, b_{j+1}, \dots, b_m)(x)$ of a tuple
$b : \mathrm{Fin}(m + 1) \to \mathbb{R} \to \mathbb{R}$ starting at index $j$. -/
@[expose] noncomputable def suffixWronskian {m : ℕ} (b : Fin (m + 1) → ℝ → ℝ) (j : Fin (m + 1))
    (x : ℝ) : ℝ :=
  ODE.analyticWronskian (fun r : Fin (m + 1 - j.val) ↦ b ⟨j.val + r.val, by omega⟩) x

/-- Definitional formula for `PaperLib.Real.suffixWronskian`. -/
theorem suffixWronskian_def {m : ℕ} (b : Fin (m + 1) → ℝ → ℝ) (j : Fin (m + 1)) (x : ℝ) :
    suffixWronskian b j x =
      ODE.analyticWronskian (fun r : Fin (m + 1 - j.val) ↦ b ⟨j.val + r.val, by omega⟩) x := rfl

private theorem eq_zero_of_hasZeroMultiplicityAt_of_trans {m : ℕ} {U : Submodule ℝ (ℝ → ℝ)}
    (hsmooth : ∀ u ∈ U, ContDiff ℝ ∞ u) (htrans : IsTranslationInvariant U)
    {b : Module.Basis (Fin (m + 1)) ℝ U} (hcan : IsCanonicalBasisAtZero U b)
    {u : ℝ → ℝ} (hu : u ∈ U) {x₀ : ℝ}
    (hzero : HasZeroMultiplicityAt u x₀ (m + 1)) : u = 0 := by
  have hw_mem : (fun t ↦ u (t + x₀)) ∈ U := htrans.comp_add hu x₀
  have hw_zero : HasZeroMultiplicityAt (fun t ↦ u (t + x₀)) 0 (m + 1) :=
    (hasZeroMultiplicityAt_comp_add_iff u x₀ 0 (m + 1)).mpr (by simpa using hzero)
  have hw_eq0 : (fun t ↦ u (t + x₀)) = 0 :=
    eq_zero_of_hasZeroMultiplicityAt_zero
      (fun i ↦ (hsmooth _ (b i).2).contDiffAt.of_le (by simp)) hcan hw_mem hw_zero
  ext t
  simpa using congrFun hw_eq0 (t - x₀)

private theorem hasZeroMultiplicityAt_suffix_span {m : ℕ} {U : Submodule ℝ (ℝ → ℝ)}
    {b : Module.Basis (Fin (m + 1)) ℝ U}
    (hsmooth : ∀ u ∈ U, ContDiff ℝ ∞ u) (hcan : IsCanonicalBasisAtZero U b)
    (k : Fin (m + 1)) (c : Fin (m + 1 - k.val) → ℝ) :
    HasZeroMultiplicityAt
      (fun t ↦ ∑ r : Fin (m + 1 - k.val), c r * (b ⟨k.val + r.val, by omega⟩ : ℝ → ℝ) t)
      0 k.val := by
  rw [hasZeroMultiplicityAt_def]
  intro j hj
  rw [iteratedDeriv_fun_sum fun r _ ↦ contDiffAt_const.mul
    ((hsmooth _ (b _).2).contDiffAt.of_le (by simp))]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  rw [iteratedDeriv_const_mul_field,
    (hasZeroMultiplicityAt_def _ 0 (k.val + r.val)).mp
      (hcan ⟨k.val + r.val, by omega⟩).1 j (by omega),
    mul_zero]

private theorem hasZeroMultiplicityAt_of_mulVec_analyticWronskianMatrix {p : ℕ}
    {f : Fin p → ℝ → ℝ} (hf : ∀ r, ContDiff ℝ ∞ (f r)) {c : Fin p → ℝ} {x₀ : ℝ}
    (hmul : (ODE.analyticWronskianMatrix f x₀).mulVec c = 0) :
    HasZeroMultiplicityAt (fun t ↦ ∑ r : Fin p, c r * f r t) x₀ p := by
  rw [hasZeroMultiplicityAt_def]
  intro j hj
  rw [iteratedDeriv_fun_sum fun r _ ↦
    contDiffAt_const.mul ((hf r).contDiffAt.of_le (by simp))]
  have hrow := congrFun hmul ⟨j, hj⟩
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, ODE.analyticWronskianMatrix_apply,
    ← iteratedDeriv_eq_iterate] at hrow
  rw [← hrow]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [iteratedDeriv_const_mul_field]; ring

private theorem repr_sum_suffix_basis {m : ℕ} {U : Submodule ℝ (ℝ → ℝ)}
    (b : Module.Basis (Fin (m + 1)) ℝ U) (k : Fin (m + 1))
    (c : Fin (m + 1 - k.val) → ℝ) (r : Fin (m + 1 - k.val)) :
    b.repr (∑ s : Fin (m + 1 - k.val), c s • b ⟨k.val + s.val, by omega⟩)
      ⟨k.val + r.val, by omega⟩ = c r := by
  classical
  rw [← Module.Basis.coord_apply, map_sum]
  simp_rw [map_smul, smul_eq_mul, Module.Basis.coord_apply, Module.Basis.repr_self,
    Finsupp.single_apply]
  rw [Finset.sum_eq_single r]
  · simp
  · intro s _ hs
    have hne : (⟨k.val + s.val, by omega⟩ : Fin (m + 1)) ≠ ⟨k.val + r.val, by omega⟩ := by
      intro h; apply hs; exact Fin.ext (by have := congrArg Fin.val h; simpa using this)
    simp [hne]
  · intro hr; exact (hr (Finset.mem_univ _)).elim

/-- **Full Wronskian nonvanishing** (Carnicer–Mainar–Peña): if $U$ is smooth and
translation-invariant and admits a canonical basis $b$ at $0$, then the full Wronskian
$\mathrm{suffixWronskian}\, b\, 0$ vanishes nowhere on $\mathbb{R}$. -/
theorem suffixWronskian_zero_ne_zero {m : ℕ} {U : Submodule ℝ (ℝ → ℝ)}
    (hsmooth : ∀ u ∈ U, ContDiff ℝ ∞ u) (htrans : IsTranslationInvariant U)
    {b : Module.Basis (Fin (m + 1)) ℝ U} (hcan : IsCanonicalBasisAtZero U b)
    (x : ℝ) :
    suffixWronskian (fun i ↦ (b i : ℝ → ℝ)) ⟨0, Nat.zero_lt_succ m⟩ x ≠ 0 := by
  classical
  let v : Fin (m + 1) → ℝ → ℝ := fun i ↦ (b i : ℝ → ℝ)
  intro hdet
  rw [suffixWronskian_def, ODE.analyticWronskian_def] at hdet
  obtain ⟨c, hc_ne, hc_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let u_sub : U := ∑ r : Fin (m + 1 - 0), c r • b ⟨0 + r.val, by omega⟩
  have hu_eq : (u_sub : ℝ → ℝ) =
      fun t ↦ ∑ r : Fin (m + 1 - 0), c r * v ⟨0 + r.val, by omega⟩ t := by
    ext t; simp [u_sub, v]
  have hu_zero : HasZeroMultiplicityAt (u_sub : ℝ → ℝ) x (m + 1) := by
    rw [hu_eq]
    simpa only [Nat.sub_zero] using hasZeroMultiplicityAt_of_mulVec_analyticWronskianMatrix
      (fun r ↦ hsmooth _ (b _).2) hc_mul
  have hu_eq0 : (u_sub : ℝ → ℝ) = 0 :=
    eq_zero_of_hasZeroMultiplicityAt_of_trans hsmooth htrans hcan u_sub.2 hu_zero
  have hb_zero : u_sub = 0 := Subtype.ext hu_eq0
  apply hc_ne; ext r
  have hrepr := repr_sum_suffix_basis b ⟨0, Nat.zero_lt_succ m⟩ c r
  change b.repr u_sub ⟨0 + r.val, by omega⟩ = c r at hrepr
  simpa [hb_zero] using hrepr.symm

private theorem suffixWronskian_eq_zero_iff_exists_zeroMultiplicity {m : ℕ}
    {U : Submodule ℝ (ℝ → ℝ)} (hsmooth : ∀ u ∈ U, ContDiff ℝ ∞ u)
    {b : Module.Basis (Fin (m + 1)) ℝ U} (hcan : IsCanonicalBasisAtZero U b)
    (k : Fin (m + 1)) (x₀ : ℝ) :
    suffixWronskian (fun i ↦ (b i : ℝ → ℝ)) k x₀ = 0 ↔
      ∃ u ∈ U, u ≠ 0 ∧ HasZeroMultiplicityAt u 0 k.val ∧
        HasZeroMultiplicityAt u x₀ (m + 1 - k.val) := by
  classical
  let v : Fin (m + 1) → ℝ → ℝ := fun i ↦ (b i : ℝ → ℝ)
  let p := m + 1 - k.val
  constructor
  · intro hdet
    rw [suffixWronskian_def, ODE.analyticWronskian_def] at hdet
    obtain ⟨c, hc_ne, hc_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    let u_sub : U := ∑ r : Fin p, c r • b ⟨k.val + r.val, by omega⟩
    have hu_eq : (u_sub : ℝ → ℝ) = fun t ↦ ∑ r : Fin p, c r * v ⟨k.val + r.val, by omega⟩ t := by
      ext t; simp [u_sub, v]
    have hu_ne : (u_sub : ℝ → ℝ) ≠ 0 := by
      intro hu0
      have hb_zero : u_sub = 0 := Subtype.ext hu0
      apply hc_ne; ext r
      have hrepr := repr_sum_suffix_basis b k c r
      change b.repr u_sub ⟨k.val + r.val, by omega⟩ = c r at hrepr
      simpa [hb_zero] using hrepr.symm
    refine ⟨u_sub, u_sub.2, hu_ne, ?_, ?_⟩
    · rw [hu_eq]
      exact hasZeroMultiplicityAt_suffix_span hsmooth hcan k c
    · rw [hu_eq]
      exact hasZeroMultiplicityAt_of_mulVec_analyticWronskianMatrix
        (fun r ↦ hsmooth _ (b _).2) hc_mul
  · rintro ⟨u, hu, hu_ne, h0, hx0⟩
    let c : Fin p → ℝ := fun r ↦ b.repr ⟨u, hu⟩ ⟨k.val + r.val, by omega⟩
    have hc_lt0 : ∀ i : Fin (m + 1), i.val < k.val → b.repr ⟨u, hu⟩ i = 0 :=
      repr_eq_zero_of_hasZeroMultiplicityAt_zero
        (fun i ↦ (hsmooth _ (b i).2).contDiffAt.of_le (by simp)) hcan hu (Nat.le_of_lt k.isLt) h0
    have hc_ne : c ≠ 0 := by
      intro hc0; apply hu_ne
      have hrepr0 : ∀ i : Fin (m + 1), b.repr ⟨u, hu⟩ i = 0 := fun i ↦ by
        by_cases hik : i.val < k.val
        · exact hc_lt0 i hik
        · have hcr := congrFun hc0 ⟨i.val - k.val, by omega⟩
          simpa [c, show k.val + (i.val - k.val) = i.val by omega, Fin.eta] using hcr
      have hmem0 : (⟨u, hu⟩ : U) = 0 := by
        rw [← b.sum_repr ⟨u, hu⟩]
        simp [hrepr0]
      exact congrArg Subtype.val hmem0
    have hu_eq : u = fun t ↦ ∑ r : Fin p, c r * v ⟨k.val + r.val, by omega⟩ t := by
      let e : Fin (k.val + p) ≃ Fin (m + 1) := finCongr (by omega)
      have hsum_sub : (⟨u, hu⟩ : U) = ∑ r : Fin p, c r • b ⟨k.val + r.val, by omega⟩ := by
        rw [← b.sum_repr ⟨u, hu⟩, ← Equiv.sum_comp e, Fin.sum_univ_add]
        have hhead : ∑ q : Fin k.val,
            b.repr ⟨u, hu⟩ (e (Fin.castAdd p q)) • b (e (Fin.castAdd p q)) = 0 := by
          refine Finset.sum_eq_zero fun q _ ↦ ?_
          rw [hc_lt0 _ (by simp [e]), zero_smul]
        rw [hhead, zero_add]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have he_eq : e (Fin.natAdd k.val r) = ⟨k.val + r.val, by omega⟩ := by
          ext; simp [e]
        simp [c, he_eq]
      ext t
      simpa only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul] using congrFun (congrArg Subtype.val hsum_sub) t
    have hmul :
        (ODE.analyticWronskianMatrix
          (fun r : Fin p ↦ v ⟨k.val + r.val, by omega⟩) x₀).mulVec c = 0 := by
      ext s
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, ODE.analyticWronskianMatrix_apply,
        ← iteratedDeriv_eq_iterate]
      have hus := (hasZeroMultiplicityAt_def u x₀ p).mp hx0 s.val s.isLt
      rw [hu_eq, iteratedDeriv_fun_sum fun r _ ↦
        contDiffAt_const.mul ((hsmooth _ (b _).2).contDiffAt.of_le (by simp))] at hus
      rw [← hus]
      exact Finset.sum_congr rfl fun r _ ↦ by rw [iteratedDeriv_const_mul_field]; ring
    rw [suffixWronskian_def, ODE.analyticWronskian_def]
    exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨c, hc_ne, hmul⟩

/-- **Reflection duality of suffix Wronskian zeros** (Carnicer–Mainar–Peña): if $U$ is smooth,
translation-invariant, and reflection-invariant with a canonical basis $b$ at $0$, then for
$1 \le k \le m$, $W(b_k, \dots, b_m)(x_0) = 0$ if and only if
$W(b_{m + 1 - k}, \dots, b_m)(x_0) = 0$. -/
theorem suffixWronskian_eq_zero_iff_sub {m : ℕ} {U : Submodule ℝ (ℝ → ℝ)}
    (hsmooth : ∀ u ∈ U, ContDiff ℝ ∞ u) (htrans : IsTranslationInvariant U)
    (hrefl : IsReflectionInvariant U) {b : Module.Basis (Fin (m + 1)) ℝ U}
    (hcan : IsCanonicalBasisAtZero U b) (k : Fin (m + 1)) (hk : 1 ≤ k.val) (x₀ : ℝ) :
    suffixWronskian (fun i ↦ (b i : ℝ → ℝ)) k x₀ = 0 ↔
      suffixWronskian (fun i ↦ (b i : ℝ → ℝ)) ⟨m + 1 - k.val, by omega⟩ x₀ = 0 := by
  have himp : ∀ (j : Fin (m + 1)) (hj_ge : 1 ≤ j.val),
      suffixWronskian (fun i ↦ (b i : ℝ → ℝ)) j x₀ = 0 →
      suffixWronskian (fun i ↦ (b i : ℝ → ℝ)) ⟨m + 1 - j.val, by omega⟩ x₀ = 0 := by
    intro j hj_ge hzero
    obtain ⟨u, hu, hu_ne, h0, hx0⟩ :=
      (suffixWronskian_eq_zero_iff_exists_zeroMultiplicity hsmooth hcan j x₀).mp hzero
    let w : ℝ → ℝ := fun t ↦ u (x₀ - t)
    have hw_mem : w ∈ U := htrans.comp_const_sub hrefl hu x₀
    have hw_ne : w ≠ 0 :=
      fun hw0 ↦ hu_ne (funext fun t ↦ by simpa [w] using congrFun hw0 (x₀ - t))
    have hw_0 : HasZeroMultiplicityAt w 0 (m + 1 - j.val) :=
      (hasZeroMultiplicityAt_comp_const_sub_iff u x₀ 0 (m + 1 - j.val)).mpr (by simpa using hx0)
    have hw_x₀ : HasZeroMultiplicityAt w x₀ (m + 1 - (m + 1 - j.val)) := by
      rw [show m + 1 - (m + 1 - j.val) = j.val by omega]
      exact (hasZeroMultiplicityAt_comp_const_sub_iff u x₀ x₀ j.val).mpr (by simpa using h0)
    exact (suffixWronskian_eq_zero_iff_exists_zeroMultiplicity
      hsmooth hcan ⟨m + 1 - j.val, by omega⟩ x₀).mpr ⟨w, hw_mem, hw_ne, hw_0, hw_x₀⟩
  refine ⟨himp k hk, fun hdual ↦ ?_⟩
  have hk'_ge : 1 ≤ (⟨m + 1 - k.val, by omega⟩ : Fin (m + 1)).val := by dsimp; omega
  have hback := himp ⟨m + 1 - k.val, by omega⟩ hk'_ge hdual
  have heq : (⟨m + 1 - (m + 1 - k.val), by omega⟩ : Fin (m + 1)) = k := Fin.ext (by dsimp; omega)
  rwa [heq] at hback

/-- **Half-range suffix-Wronskian criterion** for being extended Chebyshev on $(0, L)$: if all
suffix Wronskians with $m < 2j$ vanish nowhere on $(0, L)$, then $U$ is an extended Chebyshev
space on $(0, L)$. -/
theorem isExtendedChebyshevOn_Ioo_zero_of_suffixWronskian_ne_zero {m : ℕ}
    {U : Submodule ℝ (ℝ → ℝ)} (hsmooth : ∀ u ∈ U, ContDiff ℝ ∞ u)
    (htrans : IsTranslationInvariant U) (hrefl : IsReflectionInvariant U)
    {b : Module.Basis (Fin (m + 1)) ℝ U} (hcan : IsCanonicalBasisAtZero U b)
    (L : ℝ)
    (h_half : ∀ j : Fin (m + 1), m < 2 * j.val → ∀ x ∈ Set.Ioo 0 L,
      suffixWronskian (fun i ↦ (b i : ℝ → ℝ)) j x ≠ 0) :
    IsExtendedChebyshevOn U (Set.Ioo 0 L) := by
  let v : Fin (m + 1) → ℝ → ℝ := fun i ↦ (b i : ℝ → ℝ)
  have h_all : ∀ j : Fin (m + 1), ∀ x ∈ Set.Ioo 0 L, suffixWronskian v j x ≠ 0 := by
    intro j x hx
    by_cases hj0 : j.val = 0
    · rw [show j = ⟨0, Nat.zero_lt_succ m⟩ from Fin.ext hj0]
      exact suffixWronskian_zero_ne_zero hsmooth htrans hcan x
    · by_cases hbig : m < 2 * j.val
      · exact h_half j hbig x hx
      · have hj1 : 1 ≤ j.val := Nat.pos_of_ne_zero hj0
        let k : Fin (m + 1) := ⟨m + 1 - j.val, by omega⟩
        have hk_big : m < 2 * k.val := by dsimp [k]; omega
        have hk_ne := h_half k hk_big x hx
        dsimp only [v]
        intro hz
        exact hk_ne ((suffixWronskian_eq_zero_iff_sub hsmooth htrans hrefl hcan j hj1 x).mp hz)
  let b_rev : Module.Basis (Fin (m + 1)) ℝ U := b.reindex Fin.revPerm
  refine isExtendedChebyshevOn_Ioo_of_analyticWronskian_ne_zero b_rev (Nat.succ_pos m)
    (fun i ↦ (hsmooth _ (b_rev i).2).contDiffOn) fun k hk x hx ↦ ?_
  let j : Fin (m + 1) := ⟨m - k, by omega⟩
  let e₁ : Fin (k + 1) ≃ Fin (m + 1 - j.val) := finCongr (by dsimp [j]; omega)
  let e₂ : Fin (k + 1) ≃ Fin (m + 1 - j.val) := Fin.revPerm.trans e₁
  have hM : ODE.analyticWronskianMatrix
      (fun r : Fin (k + 1) ↦ (b_rev ⟨r.val, by omega⟩ : ℝ → ℝ)) x =
      (ODE.analyticWronskianMatrix
        (fun s : Fin (m + 1 - j.val) ↦ v ⟨j.val + s.val, by omega⟩) x).submatrix e₁ e₂ := by
    ext i r
    simp only [ODE.analyticWronskianMatrix_apply, Matrix.submatrix_apply, e₁, e₂,
      Equiv.trans_apply, finCongr_apply_coe, b_rev, Module.Basis.reindex_apply, v]
    have hr : r.val ≤ k := Nat.lt_succ_iff.mp r.isLt
    have hrev_val : (Fin.revPerm r).val = k - r.val := by
      simp only [Fin.revPerm_apply, Fin.val_rev]; omega
    have hj_lt : j.val + (Fin.revPerm r).val < m + 1 := by
      dsimp only [j]; rw [hrev_val]; omega
    have hidx : (Fin.revPerm.symm ⟨r.val, by omega⟩ : Fin (m + 1)) =
        ⟨j.val + (Fin.revPerm r).val, hj_lt⟩ := by
      ext
      simp only [Fin.revPerm_symm, Fin.revPerm_apply, Fin.val_rev, j]
      omega
    rw [hidx]
  rw [← abs_ne_zero, ODE.analyticWronskian_def, hM, Matrix.abs_det_submatrix_equiv_equiv,
    ← ODE.analyticWronskian_def, ← suffixWronskian_def, abs_ne_zero]
  exact h_all j x hx

/-- **Carnicer–Mainar–Peña critical length characterization**: for a smooth, translation- and
reflection-invariant space $U$ with canonical basis $b$ at $0$ and $L > 0$, we have
$L \le \mathrm{criticalLength}(U)$ if and only if all suffix Wronskians $W(b_j, \dots, b_m)$ with
$m < 2j$ vanish nowhere on $(0, L)$. -/
theorem le_criticalLength_iff_suffixWronskian_ne_zero {m : ℕ} {U : Submodule ℝ (ℝ → ℝ)}
    (hsmooth : ∀ u ∈ U, ContDiff ℝ ∞ u) (htrans : IsTranslationInvariant U)
    (hrefl : IsReflectionInvariant U) {b : Module.Basis (Fin (m + 1)) ℝ U}
    (hcan : IsCanonicalBasisAtZero U b) {L : ℝ} (hL : 0 < L) :
    ENNReal.ofReal L ≤ criticalLength U ↔
      ∀ j : Fin (m + 1), m < 2 * j.val → ∀ x ∈ Set.Ioo 0 L,
        suffixWronskian (fun i ↦ (b i : ℝ → ℝ)) j x ≠ 0 := by
  classical
  constructor
  · intro hle j _hj x hx hz
    have hx_lt : ENNReal.ofReal x < criticalLength U :=
      lt_of_lt_of_le (ENNReal.ofReal_lt_ofReal_iff hL |>.mpr hx.2) hle
    rw [criticalLength_def] at hx_lt
    obtain ⟨l, ⟨a, b_end, _hab, hEC, rfl⟩, hlt_l⟩ := lt_sSup_iff.mp hx_lt
    have hx_lt_len : x < b_end - a := by
      by_contra hge; push Not at hge
      exact not_le_of_gt hlt_l (ENNReal.ofReal_le_ofReal hge)
    let L' := b_end - a
    have hEC0 : IsExtendedChebyshevOn U (Set.Ioo 0 L') :=
      (isExtendedChebyshevOn_Ioo_iff_Ioo_zero htrans a b_end).mp hEC
    obtain ⟨u, hu, hu_ne, h0, hx0⟩ :=
      (suffixWronskian_eq_zero_iff_exists_zeroMultiplicity hsmooth hcan j x).mp hz
    let ε := (L' - x) / 2
    have hε_pos : 0 < ε := by dsimp only [ε]; linarith
    have hxε_lt : x + ε < L' := by dsimp only [ε]; linarith
    have hε_lt_xε : ε < x + ε := by linarith [hx.1]
    let w : ℝ → ℝ := fun t ↦ u (t - ε)
    have hw_mem : w ∈ U := htrans.comp_sub hu ε
    have hw_ne : w ≠ 0 :=
      fun hw0 ↦ hu_ne (funext fun t ↦ by simpa [w] using congrFun hw0 (t + ε))
    have hw_ε : HasZeroMultiplicityAt w ε j.val :=
      (hasZeroMultiplicityAt_comp_sub_iff u ε ε j.val).mpr (by simpa using h0)
    have hw_xε : HasZeroMultiplicityAt w (x + ε) (m + 1 - j.val) :=
      (hasZeroMultiplicityAt_comp_sub_iff u ε (x + ε) (m + 1 - j.val)).mpr (by simpa using hx0)
    let S : Finset ℝ := {ε, x + ε}
    let mult : ℝ → ℕ := fun z ↦ if z = ε then j.val else m + 1 - j.val
    have hS_sub : (↑S : Set ℝ) ⊆ Set.Ioo 0 L' := by
      intro z hz_mem
      rw [Finset.mem_coe] at hz_mem
      rcases Finset.mem_insert.mp hz_mem with rfl | hz_sing
      · exact ⟨hε_pos, lt_trans hε_lt_xε hxε_lt⟩
      · rw [Finset.mem_singleton.mp hz_sing]
        exact ⟨lt_trans hε_pos hε_lt_xε, hxε_lt⟩
    have hmult : ∀ z ∈ S, HasZeroMultiplicityAt w z (mult z) := by
      intro z hz_mem
      rcases Finset.mem_insert.mp hz_mem with rfl | hz_sing
      · simpa [mult] using hw_ε
      · rw [Finset.mem_singleton.mp hz_sing]
        simpa [mult, hε_lt_xε.ne'] using hw_xε
    have hbound := ((isExtendedChebyshevOn_iff U (Set.Ioo 0 L')).mp hEC0).2 w hw_mem hw_ne
      S mult hS_sub hmult
    have hsum_mult : ∑ z ∈ S, mult z = m + 1 := by
      rw [Finset.sum_pair hε_lt_xε.ne]
      simp [mult, hε_lt_xε.ne']
    rw [hsum_mult, Module.finrank_eq_card_basis b, Fintype.card_fin] at hbound
    exact Nat.lt_irrefl (m + 1) hbound
  · intro h_half
    have hEC := isExtendedChebyshevOn_Ioo_zero_of_suffixWronskian_ne_zero
      hsmooth htrans hrefl hcan L h_half
    rw [criticalLength_def]
    exact le_sSup ⟨0, L, hL, hEC, by simp⟩

/-- **Exact critical length formula** (Carnicer–Mainar–Peña): if all suffix Wronskians
$W(b_j, \dots, b_m)$ with $m < 2j$ vanish nowhere on $(0, L)$ ($L > 0$) and at least one of them
vanishes at $L$, then $\mathrm{criticalLength}(U) = L$. -/
theorem criticalLength_eq_of_suffixWronskian {m : ℕ} {U : Submodule ℝ (ℝ → ℝ)}
    (hsmooth : ∀ u ∈ U, ContDiff ℝ ∞ u) (htrans : IsTranslationInvariant U)
    (hrefl : IsReflectionInvariant U) {b : Module.Basis (Fin (m + 1)) ℝ U}
    (hcan : IsCanonicalBasisAtZero U b) {L : ℝ} (hL : 0 < L)
    (h_ne : ∀ j : Fin (m + 1), m < 2 * j.val → ∀ x ∈ Set.Ioo 0 L,
      suffixWronskian (fun i ↦ (b i : ℝ → ℝ)) j x ≠ 0)
    (h_zero : ∃ j : Fin (m + 1), m < 2 * j.val ∧
      suffixWronskian (fun i ↦ (b i : ℝ → ℝ)) j L = 0) :
    criticalLength U = ENNReal.ofReal L := by
  refine le_antisymm ?_
    ((le_criticalLength_iff_suffixWronskian_ne_zero hsmooth htrans hrefl hcan hL).mpr h_ne)
  rw [criticalLength_def]
  refine sSup_le ?_
  rintro l ⟨a, b_end, hab, hEC, rfl⟩
  refine ENNReal.ofReal_le_ofReal ?_
  by_contra hlt; push Not at hlt
  have hL'_pos : 0 < b_end - a := sub_pos.mpr hab
  have hle : ENNReal.ofReal (b_end - a) ≤ criticalLength U := by
    rw [criticalLength_def]
    exact le_sSup ⟨a, b_end, hab, hEC, rfl⟩
  have hne' := (le_criticalLength_iff_suffixWronskian_ne_zero
    hsmooth htrans hrefl hcan hL'_pos).mp hle
  obtain ⟨j₀, hj₀_big, hj₀_zero⟩ := h_zero
  exact hne' j₀ hj₀_big L ⟨hL, hlt⟩ hj₀_zero

end CanonicalBasisAndCriticalLength

/-! ### 6. Positive and negative benchmark witnesses -/

section Witnesses

private noncomputable def basisOfPair {f g : ℝ → ℝ} (hli : LinearIndependent ℝ ![f, g]) :
    Module.Basis (Fin 2) ℝ (Submodule.span ℝ {f, g}) :=
  Module.Basis.mk
    (v := fun i ↦ ⟨![f, g] i, by
      fin_cases i
      · exact Submodule.subset_span (Set.mem_insert _ _)
      · exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩)
    (by
      rw [Fintype.linearIndependent_iff] at hli ⊢
      intro c hc i
      apply hli c _ i
      ext t
      simpa [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul] using congrFun (congrArg Subtype.val hc) t)
    (by
      rw [top_le_iff, Submodule.eq_top_iff']
      intro u
      rcases Submodule.mem_span_pair.mp u.2 with ⟨c₀, c₁, hc⟩
      have hu_eq : u = c₀ • ⟨f, Submodule.subset_span (Set.mem_insert _ _)⟩ +
          c₁ • ⟨g, Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩ :=
        Subtype.ext hc.symm
      rw [hu_eq]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ c₀ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ c₁ (Submodule.subset_span ⟨1, rfl⟩)))

private theorem linearIndependent_cos_sin :
    LinearIndependent ℝ ![_root_.Real.cos, _root_.Real.sin] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hg0 := congrFun hg 0
  have hg_pi2 := congrFun hg (_root_.Real.pi / 2)
  simp only [Fin.sum_univ_two, Finset.sum_apply, Pi.smul_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul, Pi.zero_apply,
    _root_.Real.cos_zero, _root_.Real.sin_zero, mul_one, mul_zero, add_zero,
    _root_.Real.cos_pi_div_two, _root_.Real.sin_pi_div_two, zero_add] at hg0 hg_pi2
  fin_cases i <;> assumption

private noncomputable def cosSinBasis :
    Module.Basis (Fin 2) ℝ (Submodule.span ℝ {_root_.Real.cos, _root_.Real.sin}) :=
  basisOfPair linearIndependent_cos_sin

private theorem cosSinBasis_props :
    (∀ u ∈ Submodule.span ℝ {_root_.Real.cos, _root_.Real.sin}, ContDiff ℝ ∞ u) ∧
      IsTranslationInvariant (Submodule.span ℝ {_root_.Real.cos, _root_.Real.sin}) ∧
      IsReflectionInvariant (Submodule.span ℝ {_root_.Real.cos, _root_.Real.sin}) ∧
      IsCanonicalBasisAtZero (Submodule.span ℝ {_root_.Real.cos, _root_.Real.sin})
        cosSinBasis := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u hu
    rcases Submodule.mem_span_pair.mp hu with ⟨c₀, c₁, rfl⟩
    exact (contDiff_const.smul _root_.Real.contDiff_cos).add
      (contDiff_const.smul _root_.Real.contDiff_sin)
  · intro u hu h
    rcases Submodule.mem_span_pair.mp hu with ⟨c₀, c₁, rfl⟩
    refine Submodule.mem_span_pair.mpr ⟨c₀ * _root_.Real.cos h - c₁ * _root_.Real.sin h,
      c₀ * _root_.Real.sin h + c₁ * _root_.Real.cos h, ?_⟩
    ext x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, _root_.Real.cos_sub, _root_.Real.sin_sub]
    ring
  · intro u hu
    rcases Submodule.mem_span_pair.mp hu with ⟨c₀, c₁, rfl⟩
    refine Submodule.mem_span_pair.mpr ⟨c₀, -c₁, ?_⟩
    ext x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, _root_.Real.cos_neg, _root_.Real.sin_neg]
    ring
  · intro k
    fin_cases k
    · refine ⟨hasZeroMultiplicityAt_zero _ 0, ?_⟩
      simp [cosSinBasis, basisOfPair, Module.Basis.mk_apply]
    · refine ⟨(hasZeroMultiplicityAt_one_iff _ 0).mpr ?_, ?_⟩
      · simp [cosSinBasis, basisOfPair, Module.Basis.mk_apply]
      · simp [cosSinBasis, basisOfPair, Module.Basis.mk_apply, iteratedDeriv_one]

/-- Positive trigonometric witness: $\mathrm{span}_{\mathbb{R}}\{\cos, \sin\}$ is an extended
Chebyshev space on $(0, \pi)$. -/
theorem isExtendedChebyshevOn_span_cos_sin_Ioo_pi :
    IsExtendedChebyshevOn (Submodule.span ℝ {_root_.Real.cos, _root_.Real.sin})
      (Set.Ioo 0 _root_.Real.pi) := by
  obtain ⟨hsmooth, htrans, hrefl, hcan⟩ := cosSinBasis_props
  refine isExtendedChebyshevOn_Ioo_zero_of_suffixWronskian_ne_zero
    hsmooth htrans hrefl hcan _root_.Real.pi fun j hj x hx ↦ ?_
  fin_cases j
  · simp at hj
  · simp only [suffixWronskian_def, ODE.analyticWronskian_one, cosSinBasis, basisOfPair,
      Module.Basis.mk_apply]
    exact (_root_.Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2).ne'

/-- Negative trigonometric witness: $\mathrm{span}_{\mathbb{R}}\{\cos, \sin\}$ is not an
extended Chebyshev space on $[0, \pi]$ (as $\sin$ vanishes at both endpoints $0$ and $\pi$). -/
theorem not_isExtendedChebyshevOn_span_cos_sin_Icc_pi :
    ¬ IsExtendedChebyshevOn (Submodule.span ℝ {_root_.Real.cos, _root_.Real.sin})
      (Set.Icc 0 _root_.Real.pi) := by
  intro hEC
  have hsin_mem : _root_.Real.sin ∈ Submodule.span ℝ {_root_.Real.cos, _root_.Real.sin} :=
    Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hsin_ne : _root_.Real.sin ≠ 0 := fun h0 ↦ by
    simpa using congrFun h0 (_root_.Real.pi / 2)
  let S : Finset ℝ := {0, _root_.Real.pi}
  have hS_sub : (↑S : Set ℝ) ⊆ Set.Icc 0 _root_.Real.pi := by
    intro x hx
    rw [Finset.mem_coe] at hx
    rcases Finset.mem_insert.mp hx with rfl | hx_pi
    · exact ⟨le_rfl, _root_.Real.pi_pos.le⟩
    · rw [Finset.mem_singleton.mp hx_pi]
      exact ⟨_root_.Real.pi_pos.le, le_rfl⟩
  have hm : ∀ x ∈ S, HasZeroMultiplicityAt _root_.Real.sin x 1 := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx_pi
    · exact (hasZeroMultiplicityAt_one_iff _ 0).mpr _root_.Real.sin_zero
    · rw [Finset.mem_singleton.mp hx_pi]
      exact (hasZeroMultiplicityAt_one_iff _ _root_.Real.pi).mpr _root_.Real.sin_pi
  have hbound := ((isExtendedChebyshevOn_iff _ _).mp hEC).2 _root_.Real.sin hsin_mem hsin_ne
    S (fun _ ↦ 1) hS_sub hm
  have hcard : ∑ _ ∈ S, 1 = 2 := by
    simp only [Finset.sum_const, smul_eq_mul, mul_one, S]
    exact Finset.card_pair _root_.Real.pi_pos.ne
  rw [hcard, Module.finrank_eq_card_basis cosSinBasis, Fintype.card_fin] at hbound
  exact Nat.lt_irrefl 2 hbound

/-- Critical length witness: $\mathrm{criticalLength}(\mathrm{span}_{\mathbb{R}}\{\cos, \sin\})
= \pi$. -/
theorem criticalLength_span_cos_sin :
    criticalLength (Submodule.span ℝ {_root_.Real.cos, _root_.Real.sin}) =
      ENNReal.ofReal _root_.Real.pi := by
  obtain ⟨hsmooth, htrans, hrefl, hcan⟩ := cosSinBasis_props
  refine criticalLength_eq_of_suffixWronskian hsmooth htrans hrefl hcan _root_.Real.pi_pos ?_ ?_
  · intro j hj x hx
    fin_cases j
    · simp at hj
    · simp only [suffixWronskian_def, ODE.analyticWronskian_one, cosSinBasis, basisOfPair,
        Module.Basis.mk_apply]
      exact (_root_.Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2).ne'
  · refine ⟨1, by simp, ?_⟩
    simp [suffixWronskian_def, ODE.analyticWronskian_one, cosSinBasis, basisOfPair,
      Module.Basis.mk_apply]

private theorem linearIndependent_one_id :
    LinearIndependent ℝ ![(1 : ℝ → ℝ), id] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hg0 := congrFun hg 0
  have hg1 := congrFun hg 1
  simp only [Fin.sum_univ_two, Finset.sum_apply, Pi.smul_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul, Pi.zero_apply,
    Pi.one_apply, id_eq, mul_one, mul_zero, add_zero] at hg0 hg1
  fin_cases i
  · exact hg0
  · change g 1 = 0; linarith

private noncomputable def oneIdBasis :
    Module.Basis (Fin 2) ℝ (Submodule.span ℝ {(1 : ℝ → ℝ), id}) :=
  basisOfPair linearIndependent_one_id

/-- Affine-linear polynomial witness: $\mathrm{span}_{\mathbb{R}}\{1, \mathrm{id}\}$ is an
extended Chebyshev space on every open interval $(a, b)$. -/
theorem isExtendedChebyshevOn_span_one_id_Ioo (a b : ℝ) :
    IsExtendedChebyshevOn (Submodule.span ℝ {(1 : ℝ → ℝ), id}) (Set.Ioo a b) := by
  refine isExtendedChebyshevOn_Ioo_of_analyticWronskian_ne_zero oneIdBasis zero_lt_two ?_ ?_
  · intro i
    have hi : (oneIdBasis i : ℝ → ℝ) = if i = 0 then (fun _ ↦ 1) else id := by
      fin_cases i <;> ext t <;> simp [oneIdBasis, basisOfPair, Module.Basis.mk_apply]
    rw [hi]
    split_ifs
    · exact contDiffOn_const
    · exact contDiffOn_id
  · intro k hk x _
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · simp [ODE.analyticWronskian_one, oneIdBasis, basisOfPair, Module.Basis.mk_apply]
    · have hfn : (fun j : Fin 2 ↦ (oneIdBasis ⟨j.val, by omega⟩ : ℝ → ℝ)) =
          ![(1 : ℝ → ℝ), id] := by
        ext j t; fin_cases j <;> simp [oneIdBasis, basisOfPair, Module.Basis.mk_apply]
      rw [hfn, ODE.analyticWronskian_pair]
      simp [show (1 : ℝ → ℝ) = fun _ ↦ 1 from rfl]

/-- Infinite critical length witness:
$\mathrm{criticalLength}(\mathrm{span}_{\mathbb{R}}\{1, \mathrm{id}\}) = \infty$. -/
theorem criticalLength_span_one_id :
    criticalLength (Submodule.span ℝ {(1 : ℝ → ℝ), id}) = ⊤ := by
  rw [eq_top_iff, ← ENNReal.iSup_natCast]
  refine iSup_le fun n ↦ ?_
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hle : (n : ENNReal) ≤ ENNReal.ofReal ((n : ℝ) + 1 - 0) := by
    rw [sub_zero, ← ENNReal.ofReal_natCast n]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  refine hle.trans ?_
  rw [criticalLength_def]
  exact le_sSup ⟨0, (n : ℝ) + 1, hpos, isExtendedChebyshevOn_span_one_id_Ioo 0 ((n : ℝ) + 1), rfl⟩

end Witnesses

end PaperLib.Real
