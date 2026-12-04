module

public import PaperLib.Algebra.OreExtension.DifferentialTwist
public import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# Asymptotic Dominance, Gaussian Valuation Extensions, and Operator Span

For a field $K$ equipped with a valuation subring $\mathcal{O} \subseteq K$ and a derivation
$d : K \to K$, this module develops:

1. **Dominance, equivalence, and strong asymptoticity** (`AsympLE`, `AsympLT`, `AsympEquiv`,
   `AsympSim`): Hardy--Landau dominance relations $f \preceq g$, $f \prec g$, $f \asymp g$, and
   $f \sim g$ defined via $\mathcal{O}.\mathrm{valuation}$, with characterizations of $\mathcal{O}$
   and $\mathfrak{m}_{\mathcal{O}}$ and the equivalence-relation / multiplicative calculus of
   $\sim$.
2. **Gaussian valuation, dominant degree/multiplicity/weight, and operator span** (`gaussValPoly`,
   `domSupport`, `domDegree`, `domMul`, `domWeight`, `domDegree_eq_one_iff`, `gaussValOp`,
   `domOpSupport`, `domWeightedMul`, `domOpWeight`, `opSpan`): Gaussian extension of
   $\mathcal{O}.\mathrm{valuation}$ to differential polynomials $K\{Y\}$ and linear differential
   operators $K[\partial_d]$, the homogeneous degree-$1$ dominance criterion
   `domDegree_eq_one_iff`, and fundamental properties of the operator span $\mathfrak{v}(A)$.

## Main declarations

- `AsymptoticValuedField.AsympLE`, `AsymptoticValuedField.AsympLT`,
  `AsymptoticValuedField.AsympEquiv`, `AsymptoticValuedField.AsympSim`,
  `AsymptoticValuedField.AsympSim.asympEquiv`, `AsymptoticValuedField.AsympSim.symm`,
  `AsymptoticValuedField.AsympSim.trans`, `AsymptoticValuedField.AsympSim.mul`,
  `AsymptoticValuedField.AsympSim.inv`
- `AsymptoticValuedField.gaussValPoly`, `AsymptoticValuedField.domSupport`,
  `AsymptoticValuedField.domDegree`, `AsymptoticValuedField.domMul`,
  `AsymptoticValuedField.domWeight`, `AsymptoticValuedField.domDegree_eq_one_iff`
- `AsymptoticValuedField.gaussValOp`, `AsymptoticValuedField.domOpSupport`,
  `AsymptoticValuedField.domWeightedMul`, `AsymptoticValuedField.domOpWeight`,
  `AsymptoticValuedField.opSpan`, `AsymptoticValuedField.valuation_leadingCoeff_eq_opSpan_mul`,
  `AsymptoticValuedField.opSpan_mem`, `AsymptoticValuedField.opSpan_smul`,
  `AsymptoticValuedField.opSpan_eq_one_iff`
-/

public section

namespace AsymptoticValuedField

/-! ### 1. Dominance, strict dominance, asymptotic equivalence, and strong asymptoticity -/

section Dominance

variable {K : Type*} [Field K]

/-- Asymptotic dominance $f \preceq_{\mathcal{O}} g$, meaning
$\mathcal{O}.\mathrm{valuation}(f) \le \mathcal{O}.\mathrm{valuation}(g)$. -/
def AsympLE (𝒪 : ValuationSubring K) (f g : K) : Prop :=
  𝒪.valuation f ≤ 𝒪.valuation g

/-- Strict asymptotic dominance $f \prec_{\mathcal{O}} g$, meaning
$\mathcal{O}.\mathrm{valuation}(f) < \mathcal{O}.\mathrm{valuation}(g)$. -/
def AsympLT (𝒪 : ValuationSubring K) (f g : K) : Prop :=
  𝒪.valuation f < 𝒪.valuation g

/-- Asymptotic equivalence $f \asymp_{\mathcal{O}} g$, meaning
$\mathcal{O}.\mathrm{valuation}(f) = \mathcal{O}.\mathrm{valuation}(g)$. -/
def AsympEquiv (𝒪 : ValuationSubring K) (f g : K) : Prop :=
  𝒪.valuation f = 𝒪.valuation g

/-- Strong asymptoticity $f \sim_{\mathcal{O}} g$, meaning $f - g \prec_{\mathcal{O}} f$. -/
def AsympSim (𝒪 : ValuationSubring K) (f g : K) : Prop :=
  AsympLT 𝒪 (f - g) f

@[simp] theorem asympLE_iff {𝒪 : ValuationSubring K} {f g : K} :
    AsympLE 𝒪 f g ↔ 𝒪.valuation f ≤ 𝒪.valuation g := by rfl

@[simp] theorem asympLT_iff {𝒪 : ValuationSubring K} {f g : K} :
    AsympLT 𝒪 f g ↔ 𝒪.valuation f < 𝒪.valuation g := by rfl

@[simp] theorem asympEquiv_iff {𝒪 : ValuationSubring K} {f g : K} :
    AsympEquiv 𝒪 f g ↔ 𝒪.valuation f = 𝒪.valuation g := by rfl

@[simp] theorem asympSim_iff {𝒪 : ValuationSubring K} {f g : K} :
    AsympSim 𝒪 f g ↔ AsympLT 𝒪 (f - g) f := by rfl

/-- $f \preceq_{\mathcal{O}} 1$ holds if and only if $f \in \mathcal{O}$. -/
theorem asympLE_one_iff {𝒪 : ValuationSubring K} {f : K} :
    AsympLE 𝒪 f 1 ↔ f ∈ 𝒪 := by
  rw [asympLE_iff, map_one, ValuationSubring.valuation_le_one_iff]

/-- $f \prec_{\mathcal{O}} 1$ holds iff $f$ lies in the maximal ideal of $\mathcal{O}$. -/
theorem asympLT_one_iff {𝒪 : ValuationSubring K} {f : K} :
    AsympLT 𝒪 f 1 ↔ ∃ hf : f ∈ 𝒪, (⟨f, hf⟩ : 𝒪) ∈ IsLocalRing.maximalIdeal 𝒪 := by
  rw [asympLT_iff, map_one]
  refine ⟨fun h ↦ ?_, fun ⟨hf, hm⟩ ↦ (𝒪.valuation_lt_one_iff ⟨f, hf⟩).mp hm⟩
  have hf : f ∈ 𝒪 := (𝒪.valuation_le_one_iff f).mp h.le
  exact ⟨hf, (𝒪.valuation_lt_one_iff ⟨f, hf⟩).mpr h⟩

/-- $f \asymp_{\mathcal{O}} 1$ holds iff $f \ne 0$, $f \in \mathcal{O}$, and $f^{-1} \in
\mathcal{O}$. -/
theorem asympEquiv_one_iff {𝒪 : ValuationSubring K} {f : K} :
    AsympEquiv 𝒪 f 1 ↔ f ≠ 0 ∧ f ∈ 𝒪 ∧ f⁻¹ ∈ 𝒪 := by
  rw [asympEquiv_iff, map_one]
  refine ⟨fun h ↦ ?_, fun ⟨hf0, hf, hfinv⟩ ↦ ?_⟩
  · have hf0 : f ≠ 0 := by rintro rfl; simp at h
    refine ⟨hf0, (𝒪.valuation_le_one_iff f).mp h.le, ?_⟩
    rw [← 𝒪.valuation_le_one_iff, map_inv₀, h, inv_one]
  · refine le_antisymm ((𝒪.valuation_le_one_iff f).mpr hf) ?_
    have hinv : (𝒪.valuation f)⁻¹ ≤ 1 := by
      rw [← map_inv₀]
      exact (𝒪.valuation_le_one_iff f⁻¹).mpr hfinv
    have hpos : 0 < 𝒪.valuation f := (Valuation.pos_iff 𝒪.valuation).mpr hf0
    exact (inv_le_one₀ hpos).mp hinv

theorem asympLE_refl (𝒪 : ValuationSubring K) (f : K) : AsympLE 𝒪 f f :=
  le_rfl

theorem AsympLE.trans {𝒪 : ValuationSubring K} {f g h : K}
    (h₁ : AsympLE 𝒪 f g) (h₂ : AsympLE 𝒪 g h) : AsympLE 𝒪 f h :=
  le_trans h₁ h₂

theorem AsympLT.asympLE {𝒪 : ValuationSubring K} {f g : K} (h : AsympLT 𝒪 f g) :
    AsympLE 𝒪 f g :=
  h.le

theorem AsympLT.trans {𝒪 : ValuationSubring K} {f g h : K}
    (h₁ : AsympLT 𝒪 f g) (h₂ : AsympLT 𝒪 g h) : AsympLT 𝒪 f h :=
  lt_trans h₁ h₂

theorem AsympLT.trans_asympLE {𝒪 : ValuationSubring K} {f g h : K}
    (h₁ : AsympLT 𝒪 f g) (h₂ : AsympLE 𝒪 g h) : AsympLT 𝒪 f h :=
  lt_of_lt_of_le h₁ h₂

theorem AsympLE.trans_asympLT {𝒪 : ValuationSubring K} {f g h : K}
    (h₁ : AsympLE 𝒪 f g) (h₂ : AsympLT 𝒪 g h) : AsympLT 𝒪 f h :=
  lt_of_le_of_lt h₁ h₂

theorem asympLT_irrefl (𝒪 : ValuationSubring K) (f : K) : ¬ AsympLT 𝒪 f f :=
  lt_irrefl _

theorem asympEquiv_refl (𝒪 : ValuationSubring K) (f : K) : AsympEquiv 𝒪 f f := by
  rfl

theorem AsympEquiv.symm {𝒪 : ValuationSubring K} {f g : K} (h : AsympEquiv 𝒪 f g) :
    AsympEquiv 𝒪 g f :=
  Eq.symm h

theorem AsympEquiv.trans {𝒪 : ValuationSubring K} {f g h : K}
    (h₁ : AsympEquiv 𝒪 f g) (h₂ : AsympEquiv 𝒪 g h) : AsympEquiv 𝒪 f h :=
  Eq.trans h₁ h₂

theorem AsympEquiv.asympLE {𝒪 : ValuationSubring K} {f g : K} (h : AsympEquiv 𝒪 f g) :
    AsympLE 𝒪 f g :=
  h.le

theorem zero_asympLE (𝒪 : ValuationSubring K) (g : K) : AsympLE 𝒪 0 g := by
  simp [AsympLE]

theorem not_asympLT_zero (𝒪 : ValuationSubring K) (f : K) : ¬ AsympLT 𝒪 f 0 := by
  simp [AsympLT]

theorem zero_asympLT_iff {𝒪 : ValuationSubring K} {g : K} :
    AsympLT 𝒪 0 g ↔ g ≠ 0 := by
  rw [asympLT_iff, map_zero, Valuation.pos_iff]

theorem asympLE_zero_iff {𝒪 : ValuationSubring K} {f : K} :
    AsympLE 𝒪 f 0 ↔ f = 0 := by
  rw [asympLE_iff, map_zero, le_zero_iff, Valuation.zero_iff]

theorem asympEquiv_zero_iff {𝒪 : ValuationSubring K} {f : K} :
    AsympEquiv 𝒪 f 0 ↔ f = 0 := by
  rw [asympEquiv_iff, map_zero, Valuation.zero_iff]

theorem asympLE_neg_left {𝒪 : ValuationSubring K} {f g : K} :
    AsympLE 𝒪 (-f) g ↔ AsympLE 𝒪 f g := by
  simp [AsympLE]

theorem asympLE_neg_right {𝒪 : ValuationSubring K} {f g : K} :
    AsympLE 𝒪 f (-g) ↔ AsympLE 𝒪 f g := by
  simp [AsympLE]

theorem asympLT_neg_left {𝒪 : ValuationSubring K} {f g : K} :
    AsympLT 𝒪 (-f) g ↔ AsympLT 𝒪 f g := by
  simp [AsympLT]

theorem asympLT_neg_right {𝒪 : ValuationSubring K} {f g : K} :
    AsympLT 𝒪 f (-g) ↔ AsympLT 𝒪 f g := by
  simp [AsympLT]

theorem AsympLE.add {𝒪 : ValuationSubring K} {f₁ f₂ g : K}
    (h₁ : AsympLE 𝒪 f₁ g) (h₂ : AsympLE 𝒪 f₂ g) : AsympLE 𝒪 (f₁ + f₂) g :=
  (𝒪.valuation.map_add f₁ f₂).trans (max_le h₁ h₂)

theorem AsympLT.add {𝒪 : ValuationSubring K} {f₁ f₂ g : K}
    (h₁ : AsympLT 𝒪 f₁ g) (h₂ : AsympLT 𝒪 f₂ g) : AsympLT 𝒪 (f₁ + f₂) g :=
  (𝒪.valuation.map_add f₁ f₂).trans_lt (max_lt h₁ h₂)

theorem AsympLE.sub {𝒪 : ValuationSubring K} {f₁ f₂ g : K}
    (h₁ : AsympLE 𝒪 f₁ g) (h₂ : AsympLE 𝒪 f₂ g) : AsympLE 𝒪 (f₁ - f₂) g := by
  rw [sub_eq_add_neg]
  exact h₁.add (asympLE_neg_left.mpr h₂)

theorem AsympLT.sub {𝒪 : ValuationSubring K} {f₁ f₂ g : K}
    (h₁ : AsympLT 𝒪 f₁ g) (h₂ : AsympLT 𝒪 f₂ g) : AsympLT 𝒪 (f₁ - f₂) g := by
  rw [sub_eq_add_neg]
  exact h₁.add (asympLT_neg_left.mpr h₂)

private lemma valuation_eq_of_sub_lt {𝒪 : ValuationSubring K} {f g : K}
    (h : 𝒪.valuation (f - g) < 𝒪.valuation f) : 𝒪.valuation g = 𝒪.valuation f := by
  refine le_antisymm ?_ ?_
  · calc
      𝒪.valuation g = 𝒪.valuation (f + -(f - g)) := by congr 1; ring
      _ ≤ max (𝒪.valuation f) (𝒪.valuation (-(f - g))) := 𝒪.valuation.map_add f _
      _ = 𝒪.valuation f := by
        rw [Valuation.map_neg]
        exact max_eq_left h.le
  · have hmax : 𝒪.valuation f ≤ max (𝒪.valuation g) (𝒪.valuation (f - g)) := by
      calc
        𝒪.valuation f = 𝒪.valuation (g + (f - g)) := by congr 1; ring
        _ ≤ max (𝒪.valuation g) (𝒪.valuation (f - g)) := 𝒪.valuation.map_add g (f - g)
    rcases le_max_iff.mp hmax with hfg | hff
    · exact hfg
    · exact (h.not_ge hff).elim

/-- If $f \sim_{\mathcal{O}} g$, then $f \ne 0$. -/
theorem AsympSim.ne_zero_left {𝒪 : ValuationSubring K} {f g : K} (h : AsympSim 𝒪 f g) :
    f ≠ 0 := by
  rintro rfl
  exact not_asympLT_zero 𝒪 (0 - g) h

/-- If $f \sim_{\mathcal{O}} g$, then $f \asymp_{\mathcal{O}} g$. -/
theorem AsympSim.asympEquiv {𝒪 : ValuationSubring K} {f g : K} (h : AsympSim 𝒪 f g) :
    AsympEquiv 𝒪 f g :=
  (valuation_eq_of_sub_lt h).symm

/-- If $f \sim_{\mathcal{O}} g$, then $g \ne 0$. -/
theorem AsympSim.ne_zero_right {𝒪 : ValuationSubring K} {f g : K} (h : AsympSim 𝒪 f g) :
    g ≠ 0 := by
  rintro rfl
  exact h.ne_zero_left (asympEquiv_zero_iff.mp h.asympEquiv)

/-- Symmetry of strong asymptoticity: $f \sim_{\mathcal{O}} g \implies g \sim_{\mathcal{O}} f$. -/
theorem AsympSim.symm {𝒪 : ValuationSubring K} {f g : K} (h : AsympSim 𝒪 f g) :
    AsympSim 𝒪 g f := by
  rw [AsympSim, AsympLT, show g - f = -(f - g) by ring, Valuation.map_neg, ← h.asympEquiv]
  exact h

/-- Transitivity of strong asymptoticity. -/
theorem AsympSim.trans {𝒪 : ValuationSubring K} {f g h : K}
    (h₁ : AsympSim 𝒪 f g) (h₂ : AsympSim 𝒪 g h) : AsympSim 𝒪 f h := by
  rw [AsympSim, show f - h = (f - g) + (g - h) by ring]
  refine AsympLT.add h₁ ?_
  rw [AsympLT, h₁.asympEquiv]
  exact h₂

/-- Multiplicativity of strong asymptoticity. -/
theorem AsympSim.mul {𝒪 : ValuationSubring K} {f₁ g₁ f₂ g₂ : K}
    (h₁ : AsympSim 𝒪 f₁ g₁) (h₂ : AsympSim 𝒪 f₂ g₂) :
    AsympSim 𝒪 (f₁ * f₂) (g₁ * g₂) := by
  rw [AsympSim, show f₁ * f₂ - g₁ * g₂ = (f₁ - g₁) * f₂ + g₁ * (f₂ - g₂) by ring]
  have hf1 : 0 < 𝒪.valuation f₁ := (Valuation.pos_iff 𝒪.valuation).mpr h₁.ne_zero_left
  have hf2 : 0 < 𝒪.valuation f₂ := (Valuation.pos_iff 𝒪.valuation).mpr h₂.ne_zero_left
  refine AsympLT.add ?_ ?_
  · rw [AsympLT, map_mul, map_mul]
    exact mul_lt_mul_of_pos_right h₁ hf2
  · rw [AsympLT, map_mul, map_mul, ← h₁.asympEquiv]
    exact mul_lt_mul_of_pos_left h₂ hf1

/-- Inversion invariance of strong asymptoticity. -/
theorem AsympSim.inv {𝒪 : ValuationSubring K} {f g : K} (h : AsympSim 𝒪 f g) :
    AsympSim 𝒪 f⁻¹ g⁻¹ := by
  have hf0 := h.ne_zero_left
  have hg0 := h.ne_zero_right
  have hvg_ne : 𝒪.valuation g ≠ 0 := (Valuation.ne_zero_iff 𝒪.valuation).mpr hg0
  have hsub : f⁻¹ - g⁻¹ = (g - f) * f⁻¹ * g⁻¹ := by field_simp [hf0, hg0]
  rw [AsympSim, AsympLT, hsub, map_mul, map_mul, map_inv₀, map_inv₀]
  have hgf : 𝒪.valuation (g - f) < 𝒪.valuation g := h.symm
  have hfinv : 0 < (𝒪.valuation f)⁻¹ :=
    inv_pos.mpr ((Valuation.pos_iff 𝒪.valuation).mpr hf0)
  have hginv : 0 < (𝒪.valuation g)⁻¹ :=
    inv_pos.mpr ((Valuation.pos_iff 𝒪.valuation).mpr hg0)
  calc
    𝒪.valuation (g - f) * (𝒪.valuation f)⁻¹ * (𝒪.valuation g)⁻¹ <
        𝒪.valuation g * (𝒪.valuation f)⁻¹ * (𝒪.valuation g)⁻¹ :=
      mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hgf hfinv) hginv
    _ = (𝒪.valuation f)⁻¹ * (𝒪.valuation g * (𝒪.valuation g)⁻¹) := by
      rw [mul_comm (𝒪.valuation g), mul_assoc]
    _ = (𝒪.valuation f)⁻¹ := by rw [mul_inv_cancel₀ hvg_ne, mul_one]

end Dominance

/-! ### 2. Gaussian valuation, dominant quantities, and operator span -/

section GaussianAndSpan

variable {k K : Type*} [CommRing k] [Field K] [Algebra k K]

/-- Gaussian valuation $v_{\mathcal{O}}(P)$ on univariate differential polynomials
$P \in K\{Y\}$. -/
noncomputable def gaussValPoly (𝒪 : ValuationSubring K)
    (P : DifferentialJet.UnivariateDiffPoly K) : 𝒪.ValueGroup := by
  classical
  exact if hP : P = 0 then 0 else
    P.support.sup' (MvPolynomial.support_nonempty.mpr hP) (fun s ↦ 𝒪.valuation (P.coeff s))

@[simp] theorem gaussValPoly_zero (𝒪 : ValuationSubring K) :
    gaussValPoly 𝒪 0 = 0 := by
  classical simp [gaussValPoly]

theorem coeff_valuation_le_gaussValPoly (𝒪 : ValuationSubring K)
    (P : DifferentialJet.UnivariateDiffPoly K) (s : (Unit × ℕ) →₀ ℕ) :
    𝒪.valuation (P.coeff s) ≤ gaussValPoly 𝒪 P := by
  classical
  by_cases hP : P = 0
  · subst hP
    have hc0 : (0 : DifferentialJet.UnivariateDiffPoly K).coeff s = 0 := rfl
    rw [gaussValPoly_zero, hc0, map_zero]
  · simp only [gaussValPoly, hP, ↓reduceDIte]
    by_cases hs : s ∈ P.support
    · exact Finset.le_sup' (fun t ↦ 𝒪.valuation (P.coeff t)) hs
    · rw [MvPolynomial.notMem_support_iff.mp hs, map_zero]
      exact zero_le

theorem gaussValPoly_le_iff {𝒪 : ValuationSubring K} {P : DifferentialJet.UnivariateDiffPoly K}
    {γ : 𝒪.ValueGroup} :
    gaussValPoly 𝒪 P ≤ γ ↔ ∀ s, 𝒪.valuation (P.coeff s) ≤ γ := by
  classical
  refine ⟨fun h s ↦ (coeff_valuation_le_gaussValPoly 𝒪 P s).trans h, fun h ↦ ?_⟩
  by_cases hP : P = 0
  · subst hP; rw [gaussValPoly_zero]; exact zero_le
  · simp only [gaussValPoly, hP, ↓reduceDIte]
    exact Finset.sup'_le _ _ fun s _ ↦ h s

theorem exists_coeff_valuation_eq_gaussValPoly (𝒪 : ValuationSubring K)
    {P : DifferentialJet.UnivariateDiffPoly K} (hP : P ≠ 0) :
    ∃ s ∈ P.support, 𝒪.valuation (P.coeff s) = gaussValPoly 𝒪 P := by
  classical
  simp only [gaussValPoly, hP, ↓reduceDIte]
  obtain ⟨s, hs, hmax⟩ :=
    Finset.exists_mem_eq_sup' (MvPolynomial.support_nonempty.mpr hP)
      (fun t ↦ 𝒪.valuation (P.coeff t))
  exact ⟨s, hs, hmax.symm⟩

@[simp] theorem gaussValPoly_eq_zero_iff {𝒪 : ValuationSubring K}
    {P : DifferentialJet.UnivariateDiffPoly K} :
    gaussValPoly 𝒪 P = 0 ↔ P = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ gaussValPoly_zero 𝒪⟩
  ext s
  have hle : 𝒪.valuation (P.coeff s) ≤ 0 := h ▸ coeff_valuation_le_gaussValPoly 𝒪 P s
  change P.coeff s = 0
  exact (Valuation.zero_iff 𝒪.valuation).mp (le_zero_iff.mp hle)

@[simp] theorem gaussValPoly_C (𝒪 : ValuationSubring K) (a : K) :
    gaussValPoly 𝒪 (MvPolynomial.C a) = 𝒪.valuation a := by
  refine le_antisymm (gaussValPoly_le_iff.mpr fun s ↦ ?_) ?_
  · rw [MvPolynomial.coeff_C]
    split_ifs
    · exact le_rfl
    · rw [map_zero]; exact zero_le
  · simpa using coeff_valuation_le_gaussValPoly 𝒪 (MvPolynomial.C a) 0

@[simp] theorem gaussValPoly_smul (𝒪 : ValuationSubring K) (a : K)
    (P : DifferentialJet.UnivariateDiffPoly K) :
    gaussValPoly 𝒪 (a • P) = 𝒪.valuation a * gaussValPoly 𝒪 P := by
  by_cases ha : a = 0
  · subst ha; simp
  by_cases hP : P = 0
  · subst hP; simp
  refine le_antisymm (gaussValPoly_le_iff.mpr fun s ↦ ?_) ?_
  · rw [MvPolynomial.coeff_smul, smul_eq_mul, map_mul]
    exact mul_le_mul_of_nonneg_left (coeff_valuation_le_gaussValPoly 𝒪 P s) zero_le
  · obtain ⟨s, _, hs⟩ := exists_coeff_valuation_eq_gaussValPoly 𝒪 hP
    rw [← hs, ← map_mul, ← smul_eq_mul, ← MvPolynomial.coeff_smul]
    exact coeff_valuation_le_gaussValPoly 𝒪 (a • P) s

@[simp] theorem gaussValPoly_neg (𝒪 : ValuationSubring K)
    (P : DifferentialJet.UnivariateDiffPoly K) :
    gaussValPoly 𝒪 (-P) = gaussValPoly 𝒪 P := by
  rw [show -P = (-1 : K) • P by simp, gaussValPoly_smul, Valuation.map_neg, map_one, one_mul]

private lemma diffPoly_coeff_add (P Q : DifferentialJet.UnivariateDiffPoly K)
    (s : (Unit × ℕ) →₀ ℕ) : (P + Q).coeff s = P.coeff s + Q.coeff s := by
  rw [AddMonoidAlgebra.coeff_add]
  rfl

theorem gaussValPoly_add_le (𝒪 : ValuationSubring K)
    (P Q : DifferentialJet.UnivariateDiffPoly K) :
    gaussValPoly 𝒪 (P + Q) ≤ max (gaussValPoly 𝒪 P) (gaussValPoly 𝒪 Q) := by
  refine gaussValPoly_le_iff.mpr fun s ↦ ?_
  rw [diffPoly_coeff_add]
  exact (𝒪.valuation.map_add _ _).trans
    (max_le_max (coeff_valuation_le_gaussValPoly 𝒪 P s) (coeff_valuation_le_gaussValPoly 𝒪 Q s))

theorem gaussValPoly_homogPart_le (𝒪 : ValuationSubring K)
    (P : DifferentialJet.UnivariateDiffPoly K) (n : ℕ) :
    gaussValPoly 𝒪 (DifferentialJet.homogPart n P) ≤ gaussValPoly 𝒪 P := by
  refine gaussValPoly_le_iff.mpr fun s ↦ ?_
  rw [DifferentialJet.homogPart_def, MvPolynomial.coeff_homogeneousComponent]
  split_ifs
  · exact coeff_valuation_le_gaussValPoly 𝒪 P s
  · rw [map_zero]; exact zero_le

private lemma coeff_superlinearPart_eq (P : DifferentialJet.UnivariateDiffPoly K)
    (s : (Unit × ℕ) →₀ ℕ) :
    (DifferentialJet.superlinearPart P).coeff s =
      if 2 ≤ s.degree then P.coeff s else 0 := by
  have hsum := congrArg (fun Q : DifferentialJet.UnivariateDiffPoly K ↦ Q.coeff s)
    (DifferentialJet.eq_homogPart_zero_add_one_add_superlinearPart P)
  rw [diffPoly_coeff_add, diffPoly_coeff_add, DifferentialJet.homogPart_def,
    DifferentialJet.homogPart_def, MvPolynomial.coeff_homogeneousComponent,
    MvPolynomial.coeff_homogeneousComponent] at hsum
  by_cases hd0 : s.degree = 0
  · suffices (DifferentialJet.superlinearPart P).coeff s = 0 by simpa [hd0] using this
    have h1 : P.coeff s + 0 + (DifferentialJet.superlinearPart P).coeff s = P.coeff s := by
      simpa [hd0] using hsum
    linear_combination h1
  · by_cases hd1 : s.degree = 1
    · suffices (DifferentialJet.superlinearPart P).coeff s = 0 by simpa [hd1] using this
      have h1 : 0 + P.coeff s + (DifferentialJet.superlinearPart P).coeff s = P.coeff s := by
        simpa [hd1] using hsum
      linear_combination h1
    · have hd2 : 2 ≤ s.degree := by omega
      simpa [hd0, hd1, hd2] using hsum

theorem gaussValPoly_superlinearPart_le (𝒪 : ValuationSubring K)
    (P : DifferentialJet.UnivariateDiffPoly K) :
    gaussValPoly 𝒪 (DifferentialJet.superlinearPart P) ≤ gaussValPoly 𝒪 P := by
  refine gaussValPoly_le_iff.mpr fun s ↦ ?_
  rw [coeff_superlinearPart_eq]
  split_ifs
  · exact coeff_valuation_le_gaussValPoly 𝒪 P s
  · rw [map_zero]; exact zero_le

/-- Dominant monomial support $D_{\mathcal{O}}(P) = \{s \in \mathrm{supp}(P) \mid
v_{\mathcal{O}}(P_s) = v_{\mathcal{O}}(P)\}$. -/
noncomputable def domSupport (𝒪 : ValuationSubring K)
    (P : DifferentialJet.UnivariateDiffPoly K) : Finset ((Unit × ℕ) →₀ ℕ) := by
  classical
  exact P.support.filter fun s ↦ 𝒪.valuation (P.coeff s) = gaussValPoly 𝒪 P

theorem mem_domSupport_iff {𝒪 : ValuationSubring K}
    {P : DifferentialJet.UnivariateDiffPoly K} {s : (Unit × ℕ) →₀ ℕ} :
    s ∈ domSupport 𝒪 P ↔ s ∈ P.support ∧ 𝒪.valuation (P.coeff s) = gaussValPoly 𝒪 P := by
  classical simp [domSupport]

@[simp] theorem domSupport_zero (𝒪 : ValuationSubring K) :
    domSupport 𝒪 0 = ∅ := by
  classical simp [domSupport]

theorem domSupport_nonempty_iff (𝒪 : ValuationSubring K)
    {P : DifferentialJet.UnivariateDiffPoly K} :
    (domSupport 𝒪 P).Nonempty ↔ P ≠ 0 := by
  refine ⟨fun ⟨s, hs⟩ h0 ↦ ?_, fun hP ↦ ?_⟩
  · subst h0; simp at hs
  · obtain ⟨s, hs, hval⟩ := exists_coeff_valuation_eq_gaussValPoly 𝒪 hP
    exact ⟨s, mem_domSupport_iff.mpr ⟨hs, hval⟩⟩

/-- Dominant degree $\mathrm{ddeg}_{\mathcal{O}}(P)$ on $K\{Y\}$ (`0` at `P = 0`). -/
noncomputable def domDegree (𝒪 : ValuationSubring K)
    (P : DifferentialJet.UnivariateDiffPoly K) : ℕ :=
  (domSupport 𝒪 P).sup Finsupp.degree

theorem domDegree_def (𝒪 : ValuationSubring K) (P : DifferentialJet.UnivariateDiffPoly K) :
    domDegree 𝒪 P = (domSupport 𝒪 P).sup Finsupp.degree := by rfl

/-- Dominant multiplicity $\mathrm{dmul}_{\mathcal{O}}(P) \in \mathbb{N} \cup \{\infty\}$. -/
noncomputable def domMul (𝒪 : ValuationSubring K)
    (P : DifferentialJet.UnivariateDiffPoly K) : WithTop ℕ :=
  (domSupport 𝒪 P).inf fun s ↦ (s.degree : WithTop ℕ)

theorem domMul_def (𝒪 : ValuationSubring K) (P : DifferentialJet.UnivariateDiffPoly K) :
    domMul 𝒪 P = (domSupport 𝒪 P).inf fun s ↦ (s.degree : WithTop ℕ) := by rfl

/-- Dominant weight $\mathrm{dwt}_{\mathcal{O}}(P)$ on $K\{Y\}$ (`0` at `P = 0`). -/
noncomputable def domWeight (𝒪 : ValuationSubring K)
    (P : DifferentialJet.UnivariateDiffPoly K) : ℕ :=
  (domSupport 𝒪 P).sup (Finsupp.weight Prod.snd)

theorem domWeight_def (𝒪 : ValuationSubring K) (P : DifferentialJet.UnivariateDiffPoly K) :
    domWeight 𝒪 P = (domSupport 𝒪 P).sup (Finsupp.weight Prod.snd) := by rfl

@[simp] theorem domDegree_zero (𝒪 : ValuationSubring K) : domDegree 𝒪 0 = 0 := by
  simp [domDegree]

@[simp] theorem domMul_zero (𝒪 : ValuationSubring K) : domMul 𝒪 0 = ⊤ := by
  simp [domMul]

@[simp] theorem domWeight_zero (𝒪 : ValuationSubring K) : domWeight 𝒪 0 = 0 := by
  simp [domWeight]

/-- Scaling $P$ by a nonzero element $a \in K^\times$ preserves `domSupport` and `domDegree`. -/
theorem domSupport_smul_of_ne_zero (𝒪 : ValuationSubring K) {a : K} (ha : a ≠ 0)
    (P : DifferentialJet.UnivariateDiffPoly K) :
    domSupport 𝒪 (a • P) = domSupport 𝒪 P := by
  ext s
  rw [mem_domSupport_iff, mem_domSupport_iff, MvPolynomial.mem_support_iff,
    MvPolynomial.mem_support_iff, MvPolynomial.coeff_smul, smul_eq_mul, map_mul,
    gaussValPoly_smul]
  have hva : 𝒪.valuation a ≠ 0 := (Valuation.ne_zero_iff 𝒪.valuation).mpr ha
  exact ⟨fun ⟨hne, hval⟩ ↦ ⟨right_ne_zero_of_mul hne, mul_left_cancel₀ hva hval⟩,
    fun ⟨hne, hval⟩ ↦ ⟨mul_ne_zero ha hne, congrArg (𝒪.valuation a * ·) hval⟩⟩

@[simp] theorem domDegree_smul_of_ne_zero (𝒪 : ValuationSubring K) {a : K} (ha : a ≠ 0)
    (P : DifferentialJet.UnivariateDiffPoly K) :
    domDegree 𝒪 (a • P) = domDegree 𝒪 P := by
  simp [domDegree, domSupport_smul_of_ne_zero 𝒪 ha]

/-- Exact characterization of $\mathrm{ddeg}_{\mathcal{O}}(P) = 1$ via the homogeneous parts
$P_0$, $P_1$, and $P_{>1}$. -/
theorem domDegree_eq_one_iff {𝒪 : ValuationSubring K}
    {P : DifferentialJet.UnivariateDiffPoly K} :
    domDegree 𝒪 P = 1 ↔
      DifferentialJet.homogPart 1 P ≠ 0 ∧
        gaussValPoly 𝒪 (DifferentialJet.homogPart 0 P) ≤
          gaussValPoly 𝒪 (DifferentialJet.homogPart 1 P) ∧
        gaussValPoly 𝒪 (DifferentialJet.superlinearPart P) <
          gaussValPoly 𝒪 (DifferentialJet.homogPart 1 P) := by
  classical
  constructor
  · intro hdeg
    have hP : P ≠ 0 := by rintro rfl; simp at hdeg
    have hne := (domSupport_nonempty_iff 𝒪).mpr hP
    obtain ⟨s₁, hs₁, hs₁_deg⟩ := Finset.exists_mem_eq_sup (domSupport 𝒪 P) hne Finsupp.degree
    rw [show (domSupport 𝒪 P).sup Finsupp.degree = 1 from hdeg] at hs₁_deg
    have hs₁_deg' : s₁.degree = 1 := hs₁_deg.symm
    obtain ⟨_, hs₁_val⟩ := mem_domSupport_iff.mp hs₁
    have hc₁ : (DifferentialJet.homogPart 1 P).coeff s₁ = P.coeff s₁ := by
      rw [DifferentialJet.homogPart_def, MvPolynomial.coeff_homogeneousComponent]
      simp [hs₁_deg']
    have hvP_le : gaussValPoly 𝒪 P ≤ gaussValPoly 𝒪 (DifferentialJet.homogPart 1 P) := by
      rw [← hs₁_val, ← hc₁]
      exact coeff_valuation_le_gaussValPoly 𝒪 (DifferentialJet.homogPart 1 P) s₁
    have hv1 : gaussValPoly 𝒪 (DifferentialJet.homogPart 1 P) = gaussValPoly 𝒪 P :=
      le_antisymm (gaussValPoly_homogPart_le 𝒪 P 1) hvP_le
    have hvP_pos : 0 < gaussValPoly 𝒪 P :=
      lt_of_le_of_ne zero_le (Ne.symm (gaussValPoly_eq_zero_iff.not.mpr hP))
    have h1_ne : DifferentialJet.homogPart 1 P ≠ 0 := by
      rw [ne_eq, ← gaussValPoly_eq_zero_iff (𝒪 := 𝒪), hv1]
      exact hvP_pos.ne'
    refine ⟨h1_ne, hv1 ▸ gaussValPoly_homogPart_le 𝒪 P 0, ?_⟩
    rw [hv1]
    by_cases hsup0 : DifferentialJet.superlinearPart P = 0
    · rw [hsup0, gaussValPoly_zero]
      exact hvP_pos
    · obtain ⟨s₂, hs₂_supp, hs₂_val⟩ :=
        exists_coeff_valuation_eq_gaussValPoly 𝒪 hsup0
      rw [← hs₂_val]
      have hs₂_ge : 2 ≤ s₂.degree := by
        by_contra hlt
        have hc0 : (DifferentialJet.superlinearPart P).coeff s₂ = 0 := by
          rw [coeff_superlinearPart_eq]; simp [hlt]
        exact (MvPolynomial.mem_support_iff.mp hs₂_supp) hc0
      have hc₂ : (DifferentialJet.superlinearPart P).coeff s₂ = P.coeff s₂ := by
        rw [coeff_superlinearPart_eq]; simp [hs₂_ge]
      rw [hc₂]
      have hle := coeff_valuation_le_gaussValPoly 𝒪 P s₂
      refine lt_of_le_of_ne hle fun heq ↦ ?_
      have hs₂_P : s₂ ∈ P.support := by
        rw [MvPolynomial.mem_support_iff, ← hc₂]
        exact MvPolynomial.mem_support_iff.mp hs₂_supp
      have hs₂_dom : s₂ ∈ domSupport 𝒪 P := mem_domSupport_iff.mpr ⟨hs₂_P, heq⟩
      have hle1 : s₂.degree ≤ 1 := hdeg ▸ Finset.le_sup (f := Finsupp.degree) hs₂_dom
      omega
  · rintro ⟨h1_ne, h0_le, hsup_lt⟩
    have hvP : gaussValPoly 𝒪 P = gaussValPoly 𝒪 (DifferentialJet.homogPart 1 P) := by
      refine le_antisymm (gaussValPoly_le_iff.mpr fun s ↦ ?_) (gaussValPoly_homogPart_le 𝒪 P 1)
      by_cases hd0 : s.degree = 0
      · have hc : P.coeff s = (DifferentialJet.homogPart 0 P).coeff s := by
          rw [DifferentialJet.homogPart_def, MvPolynomial.coeff_homogeneousComponent]
          simp [hd0]
        rw [hc]
        exact (coeff_valuation_le_gaussValPoly 𝒪 _ s).trans h0_le
      · by_cases hd1 : s.degree = 1
        · have hc : P.coeff s = (DifferentialJet.homogPart 1 P).coeff s := by
            rw [DifferentialJet.homogPart_def, MvPolynomial.coeff_homogeneousComponent]
            simp [hd1]
          rw [hc]
          exact coeff_valuation_le_gaussValPoly 𝒪 _ s
        · have hd2 : 2 ≤ s.degree := by omega
          have hc : P.coeff s = (DifferentialJet.superlinearPart P).coeff s := by
            rw [coeff_superlinearPart_eq]; simp [hd2]
          rw [hc]
          exact (coeff_valuation_le_gaussValPoly 𝒪 _ s).trans hsup_lt.le
    refine le_antisymm (Finset.sup_le fun s hs ↦ ?_) ?_
    · obtain ⟨_, hs_val⟩ := mem_domSupport_iff.mp hs
      by_contra hgt
      have hd2 : 2 ≤ s.degree := by omega
      have hc : (DifferentialJet.superlinearPart P).coeff s = P.coeff s := by
        rw [coeff_superlinearPart_eq]; simp [hd2]
      have hle : gaussValPoly 𝒪 (DifferentialJet.homogPart 1 P) ≤
          gaussValPoly 𝒪 (DifferentialJet.superlinearPart P) := by
        rw [← hvP, ← hs_val, ← hc]
        exact coeff_valuation_le_gaussValPoly 𝒪 _ s
      exact hsup_lt.not_ge hle
    · obtain ⟨s₁, hs₁_supp, hs₁_val⟩ :=
        exists_coeff_valuation_eq_gaussValPoly 𝒪 h1_ne
      have hs₁_deg : s₁.degree = 1 := by
        by_contra hne1
        have hc0 : (DifferentialJet.homogPart 1 P).coeff s₁ = 0 := by
          rw [DifferentialJet.homogPart_def, MvPolynomial.coeff_homogeneousComponent]
          simp [hne1]
        exact (MvPolynomial.mem_support_iff.mp hs₁_supp) hc0
      have hc₁ : (DifferentialJet.homogPart 1 P).coeff s₁ = P.coeff s₁ := by
        rw [DifferentialJet.homogPart_def, MvPolynomial.coeff_homogeneousComponent]
        simp [hs₁_deg]
      have hs₁_P : s₁ ∈ P.support := by
        rw [MvPolynomial.mem_support_iff, ← hc₁]
        exact MvPolynomial.mem_support_iff.mp hs₁_supp
      have hs₁_dom : s₁ ∈ domSupport 𝒪 P :=
        mem_domSupport_iff.mpr ⟨hs₁_P, by rw [← hc₁, hs₁_val, hvP]⟩
      exact hs₁_deg ▸ Finset.le_sup (f := Finsupp.degree) hs₁_dom

/-- Gaussian valuation $v_{\mathcal{O}}(A) = \max_n v_{\mathcal{O}}(a_n)$ on linear differential
operators $A \in K[\partial_d]$. -/
noncomputable def gaussValOp (𝒪 : ValuationSubring K) {d : Derivation k K K}
    (A : DifferentialOperator.LinearDiffOp d) : 𝒪.ValueGroup := by
  classical
  exact if hA : A = 0 then 0 else
    A.toFinsupp.support.sup'
      (Finsupp.support_nonempty_iff.mpr (TauCeti.OreExtension.toFinsupp_injective.ne hA))
      (fun n ↦ 𝒪.valuation (TauCeti.OreExtension.coeff A n))

@[simp] theorem gaussValOp_zero (𝒪 : ValuationSubring K) (d : Derivation k K K) :
    gaussValOp 𝒪 (0 : DifferentialOperator.LinearDiffOp d) = 0 := by
  classical simp [gaussValOp]

theorem coeff_valuation_le_gaussValOp (𝒪 : ValuationSubring K) {d : Derivation k K K}
    (A : DifferentialOperator.LinearDiffOp d) (n : ℕ) :
    𝒪.valuation (TauCeti.OreExtension.coeff A n) ≤ gaussValOp 𝒪 A := by
  classical
  by_cases hA : A = 0
  · subst hA; simp
  · simp only [gaussValOp, hA, ↓reduceDIte]
    by_cases hn : n ∈ A.toFinsupp.support
    · exact Finset.le_sup' (fun m ↦ 𝒪.valuation (TauCeti.OreExtension.coeff A m)) hn
    · have hc0 : TauCeti.OreExtension.coeff A n = 0 := by
        rw [TauCeti.OreExtension.coeff_def, Finsupp.notMem_support_iff.mp hn]
      rw [hc0, map_zero]
      exact zero_le

theorem gaussValOp_le_iff {𝒪 : ValuationSubring K} {d : Derivation k K K}
    {A : DifferentialOperator.LinearDiffOp d} {γ : 𝒪.ValueGroup} :
    gaussValOp 𝒪 A ≤ γ ↔ ∀ n, 𝒪.valuation (TauCeti.OreExtension.coeff A n) ≤ γ := by
  classical
  refine ⟨fun h n ↦ (coeff_valuation_le_gaussValOp 𝒪 A n).trans h, fun h ↦ ?_⟩
  by_cases hA : A = 0
  · subst hA; rw [gaussValOp_zero]; exact zero_le
  · simp only [gaussValOp, hA, ↓reduceDIte]
    exact Finset.sup'_le _ _ fun n _ ↦ h n

theorem exists_coeff_valuation_eq_gaussValOp (𝒪 : ValuationSubring K) {d : Derivation k K K}
    {A : DifferentialOperator.LinearDiffOp d} (hA : A ≠ 0) :
    ∃ n ∈ A.toFinsupp.support,
      𝒪.valuation (TauCeti.OreExtension.coeff A n) = gaussValOp 𝒪 A := by
  classical
  simp only [gaussValOp, hA, ↓reduceDIte]
  obtain ⟨n, hn, hmax⟩ :=
    Finset.exists_mem_eq_sup'
      (Finsupp.support_nonempty_iff.mpr (TauCeti.OreExtension.toFinsupp_injective.ne hA))
      (fun m ↦ 𝒪.valuation (TauCeti.OreExtension.coeff A m))
  exact ⟨n, hn, hmax.symm⟩

@[simp] theorem gaussValOp_eq_zero_iff {𝒪 : ValuationSubring K} {d : Derivation k K K}
    {A : DifferentialOperator.LinearDiffOp d} :
    gaussValOp 𝒪 A = 0 ↔ A = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ gaussValOp_zero 𝒪 d⟩
  ext n
  have hle : 𝒪.valuation (TauCeti.OreExtension.coeff A n) ≤ 0 :=
    h ▸ coeff_valuation_le_gaussValOp 𝒪 A n
  simpa using (Valuation.zero_iff 𝒪.valuation).mp (le_zero_iff.mp hle)

@[simp] theorem gaussValOp_smul (𝒪 : ValuationSubring K) {d : Derivation k K K}
    (a : K) (A : DifferentialOperator.LinearDiffOp d) :
    gaussValOp 𝒪 (DifferentialOperator.constOp d a * A) =
      𝒪.valuation a * gaussValOp 𝒪 A := by
  by_cases ha : a = 0
  · subst ha; simp
  by_cases hA : A = 0
  · subst hA; simp
  refine le_antisymm (gaussValOp_le_iff.mpr fun n ↦ ?_) ?_
  · rw [DifferentialOperator.constOp_apply, TauCeti.OreExtension.coeff_C_mul, map_mul]
    exact mul_le_mul_of_nonneg_left (coeff_valuation_le_gaussValOp 𝒪 A n) zero_le
  · obtain ⟨n, _, hn⟩ := exists_coeff_valuation_eq_gaussValOp 𝒪 hA
    rw [← hn, ← map_mul, ← TauCeti.OreExtension.coeff_C_mul,
      ← DifferentialOperator.constOp_apply]
    exact coeff_valuation_le_gaussValOp 𝒪 (DifferentialOperator.constOp d a * A) n

/-- The Gaussian valuation of $P_A(Y) \in K\{Y\}$ coincides with `gaussValOp 𝒪 A`. -/
@[simp] theorem gaussValPoly_toDiffPoly (𝒪 : ValuationSubring K) (d : Derivation k K K)
    (A : DifferentialOperator.LinearDiffOp d) :
    gaussValPoly 𝒪 (DifferentialOperator.toDiffPoly d A) = gaussValOp 𝒪 A := by
  have hdeg_other : ∀ (B : DifferentialOperator.LinearDiffOp d) (s : (Unit × ℕ) →₀ ℕ),
      s.degree ≠ 1 → (DifferentialOperator.toDiffPoly d B).coeff s = 0 := by
    intro B s hs_deg
    induction B using TauCeti.OreExtension.induction_on with
    | zero => simp
    | add m r p _ _ ih =>
      rw [map_add, diffPoly_coeff_add, ih, add_zero,
        DifferentialOperator.toDiffPoly_monomial, DifferentialJet.jetVar_def,
        MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
      have hne : Finsupp.single ((), m) 1 ≠ s := by
        rintro rfl
        exact hs_deg (Finsupp.degree_single ((), m) 1)
      simp [hne]
  have hcoeff : ∀ n : ℕ, (DifferentialOperator.toDiffPoly d A).coeff (Finsupp.single ((), n) 1) =
      TauCeti.OreExtension.coeff A n := by
    intro n
    induction A using TauCeti.OreExtension.induction_on with
    | zero => simp
    | add m r p _ _ ih =>
      rw [map_add, diffPoly_coeff_add, ih,
        DifferentialOperator.toDiffPoly_monomial, DifferentialJet.jetVar_def,
        MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
        TauCeti.OreExtension.coeff_add, TauCeti.OreExtension.coeff_monomial]
      by_cases hmn : m = n
      · subst hmn; simp
      · have hne : Finsupp.single ((), m) 1 ≠ Finsupp.single ((), n) 1 := by
          intro heq
          have := congrArg (fun f : (Unit × ℕ) →₀ ℕ ↦ f ((), m)) heq
          simp [hmn] at this
        simp [hmn, hne]
  refine le_antisymm (gaussValPoly_le_iff.mpr fun s ↦ ?_) (gaussValOp_le_iff.mpr fun n ↦ ?_)
  · by_cases hdeg1 : s.degree = 1
    · have hs_eq : s = Finsupp.single ((), s.support.sup Prod.snd) 1 := by
        have hne : s ≠ 0 := by rintro rfl; simp at hdeg1
        obtain ⟨p, hp⟩ := Finsupp.support_nonempty_iff.mpr hne
        have hsub : s.support = {p} := by
          ext q; simp only [Finset.mem_singleton]
          refine ⟨fun hq ↦ ?_, fun hqp ↦ hqp ▸ hp⟩
          by_contra hqp
          have hpair : ({p, q} : Finset (Unit × ℕ)) ⊆ s.support := by
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact hp
            · exact Finset.mem_singleton.mp hx' ▸ hq
          have hge : s p + s q ≤ ∑ x ∈ s.support, s x := by
            rw [← Finset.sum_pair (Ne.symm hqp)]
            exact Finset.sum_le_sum_of_subset hpair
          have h1 : 1 ≤ s p := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hp)
          have h2 : 1 ≤ s q := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hq)
          have hsum : ∑ x ∈ s.support, s x = 1 := hdeg1
          omega
        have hsp1 : s p = 1 := by
          have hsum : ∑ x ∈ s.support, s x = 1 := hdeg1
          rwa [hsub, Finset.sum_singleton] at hsum
        have hsup : s.support.sup Prod.snd = p.2 := by rw [hsub, Finset.sup_singleton]
        ext ⟨⟨⟩, m⟩
        rw [hsup]
        by_cases hm : m = p.2
        · subst hm
          have hp' : p = ((), p.2) := rfl
          rw [← hp', hsp1, Finsupp.single_eq_same]
        · have hnot : ((), m) ∉ s.support := by
            rw [hsub, Finset.mem_singleton]; exact fun h ↦ hm (congrArg Prod.snd h)
          rw [Finsupp.notMem_support_iff.mp hnot, Finsupp.single_apply]
          simp [Ne.symm hm]
      rw [hs_eq, hcoeff]
      exact coeff_valuation_le_gaussValOp 𝒪 A _
    · rw [hdeg_other A s hdeg1, map_zero]
      exact zero_le
  · rw [← hcoeff n]
    exact coeff_valuation_le_gaussValPoly 𝒪 _ _

/-- Dominant index set $D_{\mathcal{O}}(A) = \{n \in \mathrm{supp}(A) \mid
v_{\mathcal{O}}(a_n) = v_{\mathcal{O}}(A)\}$. -/
noncomputable def domOpSupport (𝒪 : ValuationSubring K) {d : Derivation k K K}
    (A : DifferentialOperator.LinearDiffOp d) : Finset ℕ := by
  classical
  exact A.toFinsupp.support.filter fun n ↦
    𝒪.valuation (TauCeti.OreExtension.coeff A n) = gaussValOp 𝒪 A

theorem mem_domOpSupport_iff {𝒪 : ValuationSubring K} {d : Derivation k K K}
    {A : DifferentialOperator.LinearDiffOp d} {n : ℕ} :
    n ∈ domOpSupport 𝒪 A ↔
      n ∈ A.toFinsupp.support ∧
        𝒪.valuation (TauCeti.OreExtension.coeff A n) = gaussValOp 𝒪 A := by
  classical simp [domOpSupport]

theorem domOpSupport_nonempty_iff (𝒪 : ValuationSubring K) {d : Derivation k K K}
    {A : DifferentialOperator.LinearDiffOp d} :
    (domOpSupport 𝒪 A).Nonempty ↔ A ≠ 0 := by
  refine ⟨fun ⟨n, hn⟩ h0 ↦ ?_, fun hA ↦ ?_⟩
  · subst h0; simp [mem_domOpSupport_iff] at hn
  · obtain ⟨n, hn, hval⟩ := exists_coeff_valuation_eq_gaussValOp 𝒪 hA
    exact ⟨n, mem_domOpSupport_iff.mpr ⟨hn, hval⟩⟩

/-- Dominant weighted multiplicity $\mathrm{dwm}_{\mathcal{O}}(A)$ in $\mathbb{N} \cup \{\infty\}$.
-/
noncomputable def domWeightedMul (𝒪 : ValuationSubring K) {d : Derivation k K K}
    (A : DifferentialOperator.LinearDiffOp d) : WithTop ℕ :=
  (domOpSupport 𝒪 A).inf fun n ↦ (n : WithTop ℕ)

theorem domWeightedMul_def (𝒪 : ValuationSubring K) {d : Derivation k K K}
    (A : DifferentialOperator.LinearDiffOp d) :
    domWeightedMul 𝒪 A = (domOpSupport 𝒪 A).inf fun n ↦ (n : WithTop ℕ) := by rfl

/-- Dominant operator weight $\mathrm{dwt}_{\mathcal{O}}(A) \in \mathbb{N}$ (`0` at `A = 0`). -/
noncomputable def domOpWeight (𝒪 : ValuationSubring K) {d : Derivation k K K}
    (A : DifferentialOperator.LinearDiffOp d) : ℕ :=
  (domOpSupport 𝒪 A).sup id

theorem domOpWeight_def (𝒪 : ValuationSubring K) {d : Derivation k K K}
    (A : DifferentialOperator.LinearDiffOp d) :
    domOpWeight 𝒪 A = (domOpSupport 𝒪 A).sup id := by rfl

/-- Operator span $\mathfrak{v}_{\mathcal{O}}(A) := a_r / a_{\mathrm{dwt}_{\mathcal{O}}(A)} \in K$
measuring the lopsidedness of $A \in K[\partial_d]$. -/
noncomputable def opSpan (𝒪 : ValuationSubring K) {d : Derivation k K K}
    (A : DifferentialOperator.LinearDiffOp d) : K :=
  TauCeti.OreExtension.coeff A (TauCeti.OreExtension.natDegree A) /
    TauCeti.OreExtension.coeff A (domOpWeight 𝒪 A)

theorem opSpan_def (𝒪 : ValuationSubring K) {d : Derivation k K K}
    (A : DifferentialOperator.LinearDiffOp d) :
    opSpan 𝒪 A =
      TauCeti.OreExtension.coeff A (TauCeti.OreExtension.natDegree A) /
        TauCeti.OreExtension.coeff A (domOpWeight 𝒪 A) := by rfl

theorem domOpWeight_mem_domOpSupport (𝒪 : ValuationSubring K) {d : Derivation k K K}
    {A : DifferentialOperator.LinearDiffOp d} (hA : A ≠ 0) :
    domOpWeight 𝒪 A ∈ domOpSupport 𝒪 A := by
  obtain ⟨n, hn, hsup⟩ :=
    Finset.exists_mem_eq_sup (domOpSupport 𝒪 A) ((domOpSupport_nonempty_iff 𝒪).mpr hA) (id : ℕ → ℕ)
  simpa [domOpWeight, hsup] using hn

theorem valuation_coeff_domOpWeight (𝒪 : ValuationSubring K) {d : Derivation k K K}
    {A : DifferentialOperator.LinearDiffOp d} (hA : A ≠ 0) :
    𝒪.valuation (TauCeti.OreExtension.coeff A (domOpWeight 𝒪 A)) = gaussValOp 𝒪 A :=
  (mem_domOpSupport_iff.mp (domOpWeight_mem_domOpSupport 𝒪 hA)).2

theorem domOpWeight_le_natDegree (𝒪 : ValuationSubring K) {d : Derivation k K K}
    (A : DifferentialOperator.LinearDiffOp d) :
    domOpWeight 𝒪 A ≤ TauCeti.OreExtension.natDegree A := by
  refine Finset.sup_le fun n hn ↦ ?_
  have hn_supp := (mem_domOpSupport_iff.mp hn).1
  exact TauCeti.OreExtension.le_natDegree_of_ne_zero
    (by rwa [TauCeti.OreExtension.coeff_def, ← Finsupp.mem_support_iff])

/-- For $A \ne 0$, $v_{\mathcal{O}}(\mathrm{leadingCoeff}(A)) =
v_{\mathcal{O}}(\mathfrak{v}_{\mathcal{O}}(A)) \cdot v_{\mathcal{O}}(A)$. -/
theorem valuation_leadingCoeff_eq_opSpan_mul (𝒪 : ValuationSubring K) {d : Derivation k K K}
    {A : DifferentialOperator.LinearDiffOp d} (hA : A ≠ 0) :
    𝒪.valuation (TauCeti.OreExtension.coeff A (TauCeti.OreExtension.natDegree A)) =
      𝒪.valuation (opSpan 𝒪 A) * gaussValOp 𝒪 A := by
  have hv : gaussValOp 𝒪 A ≠ 0 := gaussValOp_eq_zero_iff.not.mpr hA
  rw [opSpan, map_div₀, valuation_coeff_domOpWeight 𝒪 hA, div_mul_cancel₀ _ hv]

/-- The span $\mathfrak{v}_{\mathcal{O}}(A)$ always belongs to the valuation ring $\mathcal{O}$
($\mathfrak{v}_{\mathcal{O}}(A) \preceq_{\mathcal{O}} 1$). -/
theorem opSpan_mem (𝒪 : ValuationSubring K) {d : Derivation k K K}
    (A : DifferentialOperator.LinearDiffOp d) :
    opSpan 𝒪 A ∈ 𝒪 := by
  by_cases hA : A = 0
  · subst hA; simp [opSpan]
  · rw [← ValuationSubring.valuation_le_one_iff, opSpan, map_div₀,
      valuation_coeff_domOpWeight 𝒪 hA]
    have hv_pos : 0 < gaussValOp 𝒪 A :=
      lt_of_le_of_ne zero_le (Ne.symm (gaussValOp_eq_zero_iff.not.mpr hA))
    exact (div_le_one₀ hv_pos).mpr (coeff_valuation_le_gaussValOp 𝒪 A _)

/-- Scaling $A$ on the left by $a \in K^\times$ leaves $\mathfrak{v}_{\mathcal{O}}(A)$ unchanged. -/
theorem opSpan_smul (𝒪 : ValuationSubring K) {d : Derivation k K K}
    {a : K} (ha : a ≠ 0) (A : DifferentialOperator.LinearDiffOp d) :
    opSpan 𝒪 (DifferentialOperator.constOp d a * A) = opSpan 𝒪 A := by
  by_cases hA : A = 0
  · subst hA; simp [opSpan]
  have hdom : domOpSupport 𝒪 (DifferentialOperator.constOp d a * A) = domOpSupport 𝒪 A := by
    ext n
    rw [mem_domOpSupport_iff, mem_domOpSupport_iff, Finsupp.mem_support_iff,
      Finsupp.mem_support_iff, ← TauCeti.OreExtension.coeff_def,
      ← TauCeti.OreExtension.coeff_def, DifferentialOperator.constOp_apply,
      TauCeti.OreExtension.coeff_C_mul, map_mul, ← DifferentialOperator.constOp_apply,
      gaussValOp_smul]
    have hva : 𝒪.valuation a ≠ 0 := (Valuation.ne_zero_iff 𝒪.valuation).mpr ha
    exact ⟨fun ⟨hne, hval⟩ ↦ ⟨right_ne_zero_of_mul hne, mul_left_cancel₀ hva hval⟩,
      fun ⟨hne, hval⟩ ↦ ⟨mul_ne_zero ha hne, congrArg (𝒪.valuation a * ·) hval⟩⟩
  have hdwt : domOpWeight 𝒪 (DifferentialOperator.constOp d a * A) = domOpWeight 𝒪 A := by
    simp [domOpWeight, hdom]
  have hlc_ne : TauCeti.OreExtension.coeff A (TauCeti.OreExtension.natDegree A) ≠ 0 := by
    rw [← TauCeti.OreExtension.leadingCoeff_def]
    exact TauCeti.OreExtension.leadingCoeff_eq_zero.not.mpr hA
  have hdeg : TauCeti.OreExtension.natDegree (DifferentialOperator.constOp d a * A) =
      TauCeti.OreExtension.natDegree A := by
    refine le_antisymm ?_ ?_
    · refine TauCeti.OreExtension.natDegree_le_iff.mpr fun m hm ↦ ?_
      rw [DifferentialOperator.constOp_apply, TauCeti.OreExtension.coeff_C_mul,
        TauCeti.OreExtension.coeff_eq_zero_of_natDegree_lt hm, mul_zero]
    · refine TauCeti.OreExtension.le_natDegree_of_ne_zero ?_
      rw [DifferentialOperator.constOp_apply, TauCeti.OreExtension.coeff_C_mul]
      exact mul_ne_zero ha hlc_ne
  rw [opSpan, hdwt, hdeg, DifferentialOperator.constOp_apply, TauCeti.OreExtension.coeff_C_mul,
    TauCeti.OreExtension.coeff_C_mul, mul_div_mul_left _ _ ha, ← opSpan]

/-- For $A \ne 0$, $\mathfrak{v}_{\mathcal{O}}(A) = 1$ holds iff
$\mathrm{dwt}_{\mathcal{O}}(A) = \mathrm{natDegree}(A)$. -/
theorem opSpan_eq_one_iff (𝒪 : ValuationSubring K) {d : Derivation k K K}
    {A : DifferentialOperator.LinearDiffOp d} (hA : A ≠ 0) :
    opSpan 𝒪 A = 1 ↔ domOpWeight 𝒪 A = TauCeti.OreExtension.natDegree A := by
  have hr_ne : TauCeti.OreExtension.coeff A (TauCeti.OreExtension.natDegree A) ≠ 0 := by
    rw [← TauCeti.OreExtension.leadingCoeff_def]
    exact TauCeti.OreExtension.leadingCoeff_eq_zero.not.mpr hA
  refine ⟨fun h1 ↦ ?_, fun heq ↦ ?_⟩
  · have hcm_ne : TauCeti.OreExtension.coeff A (domOpWeight 𝒪 A) ≠ 0 := by
      have hm := (mem_domOpSupport_iff.mp (domOpWeight_mem_domOpSupport 𝒪 hA)).1
      rwa [TauCeti.OreExtension.coeff_def, ← Finsupp.mem_support_iff]
    have hce : TauCeti.OreExtension.coeff A (TauCeti.OreExtension.natDegree A) =
        TauCeti.OreExtension.coeff A (domOpWeight 𝒪 A) :=
      (div_eq_one_iff_eq hcm_ne).mp h1
    have hr_dom : TauCeti.OreExtension.natDegree A ∈ domOpSupport 𝒪 A := by
      refine mem_domOpSupport_iff.mpr ⟨?_, ?_⟩
      · rwa [Finsupp.mem_support_iff, ← TauCeti.OreExtension.coeff_def]
      · rw [hce, valuation_coeff_domOpWeight 𝒪 hA]
    exact le_antisymm (domOpWeight_le_natDegree 𝒪 A)
      (Finset.le_sup (f := id) hr_dom)
  · rw [opSpan, heq, div_self hr_ne]

end GaussianAndSpan

end AsymptoticValuedField
