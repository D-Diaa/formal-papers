module

public import PaperLib.FieldTheory.RealClosure.OrderConvexValuation.Basic
public import PaperLib.RingTheory.HahnSeries.ValuationSubring
public import PaperLib.RingTheory.Valuation.GaussianDominance
public import Mathlib.FieldTheory.IsRealClosed.Basic
public import Mathlib.RingTheory.HahnSeries.Lex

/-!
# Small Derivations, Asymptotic Couples, and $H$-Fields

For a field $K$ equipped with a valuation subring $\mathcal{O} \subseteq K$ and a derivation
$d : K \to K$, this module develops:

1. **Small derivations and residue derivations** (`constantSubfield`, `HasSmallDerivation`,
   `HasSmallDerivation.deriv_mem`, `residueDeriv`): integral invariance $d(\mathcal{O}) \subseteq
   \mathcal{O}$ for small derivations and the induced derivation on $\mathrm{res}(\mathcal{O})$.
2. **Asymptotic couples, Rosenlicht's inequality, and active elements** (`IsAsymptoticField`,
   `IsHAsymptoticField`, `IsPreDValued`, `IsDValued`, `IsGrounded`, `HasAsymptoticIntegration`,
   `IsActiveElement`): well-definedness of the $\psi$-invariant, Rosenlicht's inequality
   $d(\varepsilon) \prec d(g)/g$, `IsDValued.isPreDValued`, and smallness of $\phi^{-1} d$ for
   active units $\phi$ in $H$-asymptotic fields.
3. **Ordered $H$-fields and pre-$H$-fields** (`IsPreHField`, `IsHField`,
   `IsLiouvilleClosedHField`): derivation of the $H$-asymptotic, differential-valued, and
   pre-$H$-field properties from the ordered $H$-field axioms, plus invariance under positive
   compositional conjugation.
4. **Concrete Laurent-series $H$-field witness** (`laurentValuationSubring`, `laurentLexDeriv`,
   `isHField_laurent`): non-trivial grounded differential-valued $H$-field structure with small
   derivation on $\mathrm{Lex}\,\mathbb{Q}\llbracket\mathbb{Z}\rrbracket$.

## Main declarations

- `AsymptoticValuedField.constantSubfield`, `AsymptoticValuedField.HasSmallDerivation`,
  `AsymptoticValuedField.HasSmallDerivation.deriv_mem`, `AsymptoticValuedField.residueDeriv`
- `AsymptoticValuedField.IsAsymptoticField`, `AsymptoticValuedField.IsHAsymptoticField`,
  `AsymptoticValuedField.IsPreDValued`, `AsymptoticValuedField.IsDValued`,
  `AsymptoticValuedField.IsGrounded`, `AsymptoticValuedField.HasAsymptoticIntegration`,
  `AsymptoticValuedField.IsActiveElement`,
  `AsymptoticValuedField.IsAsymptoticField.asympEquiv_logDeriv`,
  `AsymptoticValuedField.IsAsymptoticField.deriv_asympLT_logDeriv`,
  `AsymptoticValuedField.IsDValued.isPreDValued`,
  `AsymptoticValuedField.IsHAsymptoticField.hasSmallDerivation_compConj`
- `AsymptoticValuedField.IsPreHField`, `AsymptoticValuedField.IsHField`,
  `AsymptoticValuedField.IsLiouvilleClosedHField`,
  `AsymptoticValuedField.IsHField.isHAsymptoticField`, `AsymptoticValuedField.IsHField.isDValued`,
  `AsymptoticValuedField.IsHField.isPreHField`, `AsymptoticValuedField.IsHField.compConj`
- `AsymptoticValuedField.laurentValuationSubring`, `AsymptoticValuedField.laurentLexDeriv`,
  `AsymptoticValuedField.hasSmallDerivation_laurent`, `AsymptoticValuedField.isHField_laurent`
-/

public section

open scoped HahnSeries

namespace AsymptoticValuedField

/-! ### 1. Small derivations, asymptotic couples, and the $H$-field hierarchy -/

section AsymptoticAndHFields

variable {k K : Type*} [CommRing k] [Field K] [Algebra k K]

/-- Subfield of constants $C_d := \{c \in K \mid d(c) = 0\}$ of a derivation $d : K \to K$. -/
def constantSubfield (d : Derivation k K K) : Subfield K where
  carrier := {c : K | d c = 0}
  zero_mem' := map_zero d
  one_mem' := d.map_one_eq_zero
  add_mem' {a b} ha hb := by change d (a + b) = 0; rw [map_add, ha, hb, add_zero]
  neg_mem' {a} ha := by change d (-a) = 0; rw [map_neg, ha, neg_zero]
  mul_mem' {a b} ha hb := by
    change d (a * b) = 0
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, ha, hb]
    simp
  inv_mem' {a} ha := by
    change d a⁻¹ = 0
    by_cases ha0 : a = 0
    · subst ha0; simp
    · have h1 := congrArg d (mul_inv_cancel₀ ha0)
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, ha, mul_zero, add_zero,
        d.map_one_eq_zero] at h1
      exact (mul_eq_zero.mp h1).resolve_left ha0

@[simp] theorem mem_constantSubfield_iff {d : Derivation k K K} {c : K} :
    c ∈ constantSubfield d ↔ d c = 0 := by rfl

theorem constantSubfield_compConj (d : Derivation k K K) (φ : Kˣ) :
    constantSubfield ((↑φ⁻¹ : K) • d) = constantSubfield d := by
  ext c
  change (↑φ⁻¹ : K) * d c = 0 ↔ d c = 0
  exact mul_eq_zero_iff_left (Units.ne_zero φ⁻¹)

/-- A derivation $d$ on $(K, \mathcal{O})$ is *small* if $d(\mathfrak{m}_{\mathcal{O}}) \subseteq
\mathfrak{m}_{\mathcal{O}}$, i.e., $x \prec_{\mathcal{O}} 1 \implies d(x) \prec_{\mathcal{O}} 1$. -/
def HasSmallDerivation (𝒪 : ValuationSubring K) (d : Derivation k K K) : Prop :=
  ∀ x : K, AsympLT 𝒪 x 1 → AsympLT 𝒪 (d x) 1

theorem hasSmallDerivation_iff {𝒪 : ValuationSubring K} {d : Derivation k K K} :
    HasSmallDerivation 𝒪 d ↔ ∀ x : K, AsympLT 𝒪 x 1 → AsympLT 𝒪 (d x) 1 := by rfl

/-- Continuity / integral invariance: if $d$ is small with respect to $\mathcal{O}$, then
$d(\mathcal{O}) \subseteq \mathcal{O}$. -/
theorem HasSmallDerivation.deriv_mem {𝒪 : ValuationSubring K} {d : Derivation k K K}
    (hd : HasSmallDerivation 𝒪 d) {a : K} (ha : a ∈ 𝒪) : d a ∈ 𝒪 := by
  by_contra hnot
  have hgt : 1 < 𝒪.valuation (d a) :=
    lt_of_not_ge fun hle ↦ hnot ((𝒪.valuation_le_one_iff (d a)).mp hle)
  have hda0 : d a ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hgt
    exact not_lt_of_ge zero_le hgt
  let t : K := (d a)⁻¹
  have ht_lt : AsympLT 𝒪 t 1 := by
    rw [asympLT_iff, map_one, map_inv₀]
    exact inv_lt_one_of_one_lt₀ hgt
  have hat_lt : AsympLT 𝒪 (a * t) 1 := by
    rw [asympLT_iff, map_one, map_mul]
    have hle := mul_le_mul_of_nonneg_right ((𝒪.valuation_le_one_iff a).mpr ha)
      (zero_le : 0 ≤ 𝒪.valuation t)
    rw [one_mul] at hle
    exact hle.trans_lt (by simpa [asympLT_iff] using ht_lt)
  have h1 : d (a * t) - a * d t = 1 := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    have hmul : t * d a = 1 := inv_mul_cancel₀ hda0
    linear_combination hmul
  have hadt : AsympLT 𝒪 (a * d t) 1 := by
    rw [asympLT_iff, map_one, map_mul]
    have hle := mul_le_mul_of_nonneg_right ((𝒪.valuation_le_one_iff a).mpr ha)
      (zero_le : 0 ≤ 𝒪.valuation (d t))
    rw [one_mul] at hle
    exact hle.trans_lt (by simpa [asympLT_iff] using hd t ht_lt)
  have h1_lt : AsympLT 𝒪 1 1 := h1 ▸ (hd (a * t) hat_lt).sub hadt
  exact asympLT_irrefl 𝒪 1 h1_lt

private noncomputable def residueDerivFun {𝒪 : ValuationSubring K} {d : Derivation k K K}
    (hd : HasSmallDerivation 𝒪 d) (z : IsLocalRing.ResidueField 𝒪) :
    IsLocalRing.ResidueField 𝒪 :=
  let x : 𝒪 := Classical.choose (IsLocalRing.residue_surjective z)
  IsLocalRing.residue 𝒪 ⟨d (x : K), hd.deriv_mem x.2⟩

private lemma residueDerivFun_residue {𝒪 : ValuationSubring K} {d : Derivation k K K}
    (hd : HasSmallDerivation 𝒪 d) (x : 𝒪) :
    residueDerivFun hd (IsLocalRing.residue 𝒪 x) =
      IsLocalRing.residue 𝒪 ⟨d (x : K), hd.deriv_mem x.2⟩ := by
  let y : 𝒪 := Classical.choose (IsLocalRing.residue_surjective (IsLocalRing.residue 𝒪 x))
  have hy : IsLocalRing.residue 𝒪 y = IsLocalRing.residue 𝒪 x :=
    Classical.choose_spec (IsLocalRing.residue_surjective (IsLocalRing.residue 𝒪 x))
  change IsLocalRing.residue 𝒪 ⟨d (y : K), hd.deriv_mem y.2⟩ =
    IsLocalRing.residue 𝒪 ⟨d (x : K), hd.deriv_mem x.2⟩
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff] at hy ⊢
  have hlt : AsympLT 𝒪 ((y : K) - (x : K)) 1 := asympLT_one_iff.mpr ⟨(y - x).2, hy⟩
  have hdlt : AsympLT 𝒪 (d (y : K) - d (x : K)) 1 := by
    rw [← map_sub]; exact hd _ hlt
  rcases asympLT_one_iff.mp hdlt with ⟨_, hm⟩
  exact hm

private lemma residueDerivFun_add {𝒪 : ValuationSubring K} {d : Derivation k K K}
    (hd : HasSmallDerivation 𝒪 d) (z₁ z₂ : IsLocalRing.ResidueField 𝒪) :
    residueDerivFun hd (z₁ + z₂) = residueDerivFun hd z₁ + residueDerivFun hd z₂ := by
  obtain ⟨x₁, rfl⟩ := IsLocalRing.residue_surjective z₁
  obtain ⟨x₂, rfl⟩ := IsLocalRing.residue_surjective z₂
  rw [← map_add, residueDerivFun_residue, residueDerivFun_residue, residueDerivFun_residue,
    ← map_add]
  congr 1; ext; simp

private lemma residueDerivFun_zsmul {𝒪 : ValuationSubring K} {d : Derivation k K K}
    (hd : HasSmallDerivation 𝒪 d) (n : ℤ) (z : IsLocalRing.ResidueField 𝒪) :
    residueDerivFun hd (n • z) = n • residueDerivFun hd z := by
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective z
  rw [← map_zsmul, residueDerivFun_residue, residueDerivFun_residue, ← map_zsmul]
  congr 1; ext; simp

private lemma residueDerivFun_one {𝒪 : ValuationSubring K} {d : Derivation k K K}
    (hd : HasSmallDerivation 𝒪 d) :
    residueDerivFun hd 1 = 0 := by
  have h0 : (⟨d ((1 : 𝒪) : K), hd.deriv_mem (1 : 𝒪).2⟩ : 𝒪) = 0 := by
    ext; exact d.map_one_eq_zero
  rw [← map_one (IsLocalRing.residue 𝒪), residueDerivFun_residue, h0, map_zero]

private lemma residueDerivFun_leibniz {𝒪 : ValuationSubring K} {d : Derivation k K K}
    (hd : HasSmallDerivation 𝒪 d) (z₁ z₂ : IsLocalRing.ResidueField 𝒪) :
    residueDerivFun hd (z₁ * z₂) =
      z₁ • residueDerivFun hd z₂ + z₂ • residueDerivFun hd z₁ := by
  obtain ⟨x₁, rfl⟩ := IsLocalRing.residue_surjective z₁
  obtain ⟨x₂, rfl⟩ := IsLocalRing.residue_surjective z₂
  rw [← map_mul, residueDerivFun_residue, residueDerivFun_residue, residueDerivFun_residue]
  change _ = IsLocalRing.residue 𝒪 x₁ * _ + IsLocalRing.residue 𝒪 x₂ * _
  rw [← map_mul, ← map_mul, ← map_add]
  congr 1; ext; simp [Derivation.leibniz, smul_eq_mul]

/-- Induced derivation on the residue field $\mathrm{res}(\mathcal{O})$ when $d$ is small. -/
noncomputable def residueDeriv {𝒪 : ValuationSubring K} {d : Derivation k K K}
    (hd : HasSmallDerivation 𝒪 d) :
    Derivation ℤ (IsLocalRing.ResidueField 𝒪) (IsLocalRing.ResidueField 𝒪) where
  toFun := residueDerivFun hd
  map_add' := residueDerivFun_add hd
  map_smul' := residueDerivFun_zsmul hd
  map_one_eq_zero' := residueDerivFun_one hd
  leibniz' := residueDerivFun_leibniz hd

@[simp] theorem residueDeriv_residue {𝒪 : ValuationSubring K} {d : Derivation k K K}
    (hd : HasSmallDerivation 𝒪 d) (x : 𝒪) :
    residueDeriv hd (IsLocalRing.residue 𝒪 x) =
      IsLocalRing.residue 𝒪 ⟨d (x : K), hd.deriv_mem x.2⟩ :=
  residueDerivFun_residue hd x

/-- $(K, \mathcal{O}, d)$ is an *asymptotic field* if for all nonzero $f, g \prec_{\mathcal{O}} 1$,
$f \prec_{\mathcal{O}} g \iff d(f) \prec_{\mathcal{O}} d(g)$. -/
def IsAsymptoticField (𝒪 : ValuationSubring K) (d : Derivation k K K) : Prop :=
  ∀ f g : K, f ≠ 0 → g ≠ 0 → AsympLT 𝒪 f 1 → AsympLT 𝒪 g 1 →
    (AsympLT 𝒪 f g ↔ AsympLT 𝒪 (d f) (d g))

theorem isAsymptoticField_iff {𝒪 : ValuationSubring K} {d : Derivation k K K} :
    IsAsymptoticField 𝒪 d ↔
      ∀ f g : K, f ≠ 0 → g ≠ 0 → AsympLT 𝒪 f 1 → AsympLT 𝒪 g 1 →
        (AsympLT 𝒪 f g ↔ AsympLT 𝒪 (d f) (d g)) := by rfl

/-- $(K, \mathcal{O}, d)$ is *$H$-asymptotic* (of $H$-type) if it is asymptotic and
$0 \ne f \prec_{\mathcal{O}} g \prec_{\mathcal{O}} 1 \implies d(g)/g \preceq_{\mathcal{O}} d(f)/f$.
-/
def IsHAsymptoticField (𝒪 : ValuationSubring K) (d : Derivation k K K) : Prop :=
  IsAsymptoticField 𝒪 d ∧
    ∀ f g : K, f ≠ 0 → AsympLT 𝒪 f g → AsympLT 𝒪 g 1 →
      AsympLE 𝒪 (d g / g) (d f / f)

theorem isHAsymptoticField_iff {𝒪 : ValuationSubring K} {d : Derivation k K K} :
    IsHAsymptoticField 𝒪 d ↔
      IsAsymptoticField 𝒪 d ∧
        ∀ f g : K, f ≠ 0 → AsympLT 𝒪 f g → AsympLT 𝒪 g 1 →
          AsympLE 𝒪 (d g / g) (d f / f) := by rfl

/-- $(K, \mathcal{O}, d)$ is *pre-differential-valued* if it is asymptotic and
$f \preceq_{\mathcal{O}} 1$, $0 \ne g \prec_{\mathcal{O}} 1 \implies d(f) \prec_{\mathcal{O}}
d(g)/g$. -/
def IsPreDValued (𝒪 : ValuationSubring K) (d : Derivation k K K) : Prop :=
  IsAsymptoticField 𝒪 d ∧
    ∀ f g : K, AsympLE 𝒪 f 1 → g ≠ 0 → AsympLT 𝒪 g 1 →
      AsympLT 𝒪 (d f) (d g / g)

theorem isPreDValued_iff {𝒪 : ValuationSubring K} {d : Derivation k K K} :
    IsPreDValued 𝒪 d ↔
      IsAsymptoticField 𝒪 d ∧
        ∀ f g : K, AsympLE 𝒪 f 1 → g ≠ 0 → AsympLT 𝒪 g 1 →
          AsympLT 𝒪 (d f) (d g / g) := by rfl

/-- $(K, \mathcal{O}, d)$ is *differential-valued* ($\mathrm{d}$-valued) if it is asymptotic and
every $f \asymp_{\mathcal{O}} 1$ satisfies $f \sim_{\mathcal{O}} c$ for some $c \in C_d$. -/
def IsDValued (𝒪 : ValuationSubring K) (d : Derivation k K K) : Prop :=
  IsAsymptoticField 𝒪 d ∧
    ∀ f : K, AsympEquiv 𝒪 f 1 → ∃ c ∈ constantSubfield d, AsympSim 𝒪 f c

theorem isDValued_iff {𝒪 : ValuationSubring K} {d : Derivation k K K} :
    IsDValued 𝒪 d ↔
      IsAsymptoticField 𝒪 d ∧
        ∀ f : K, AsympEquiv 𝒪 f 1 → ∃ c ∈ constantSubfield d, AsympSim 𝒪 f c := by rfl

/-- $(K, \mathcal{O}, d)$ is *grounded* if it is asymptotic and has a nonzero element
$f \not\asymp_{\mathcal{O}} 1$ whose logarithmic derivative is $\preceq_{\mathcal{O}}$-minimal among
all nonzero $g \not\asymp_{\mathcal{O}} 1$. -/
def IsGrounded (𝒪 : ValuationSubring K) (d : Derivation k K K) : Prop :=
  IsAsymptoticField 𝒪 d ∧
    ∃ f : K, f ≠ 0 ∧ ¬ AsympEquiv 𝒪 f 1 ∧
      ∀ g : K, g ≠ 0 → ¬ AsympEquiv 𝒪 g 1 → AsympLE 𝒪 (d f / f) (d g / g)

theorem isGrounded_iff {𝒪 : ValuationSubring K} {d : Derivation k K K} :
    IsGrounded 𝒪 d ↔
      IsAsymptoticField 𝒪 d ∧
        ∃ f : K, f ≠ 0 ∧ ¬ AsympEquiv 𝒪 f 1 ∧
          ∀ g : K, g ≠ 0 → ¬ AsympEquiv 𝒪 g 1 → AsympLE 𝒪 (d f / f) (d g / g) := by rfl

/-- $(K, \mathcal{O}, d)$ has *asymptotic integration* if it is asymptotic and every $f \ne 0$ is
asymptotically equivalent to $d(g)$ for some $g \not\asymp_{\mathcal{O}} 1$. -/
def HasAsymptoticIntegration (𝒪 : ValuationSubring K) (d : Derivation k K K) : Prop :=
  IsAsymptoticField 𝒪 d ∧
    ∀ f : K, f ≠ 0 → ∃ g : K, ¬ AsympEquiv 𝒪 g 1 ∧ AsympEquiv 𝒪 (d g) f

theorem hasAsymptoticIntegration_iff {𝒪 : ValuationSubring K} {d : Derivation k K K} :
    HasAsymptoticIntegration 𝒪 d ↔
      IsAsymptoticField 𝒪 d ∧
        ∀ f : K, f ≠ 0 → ∃ g : K, ¬ AsympEquiv 𝒪 g 1 ∧ AsympEquiv 𝒪 (d g) f := by rfl

/-- An element $\phi \in K$ is *active* in $(K, \mathcal{O}, d)$ if $\phi \ne 0$ and
$d(f)/f \preceq_{\mathcal{O}} \phi$ for some nonzero $f \not\asymp_{\mathcal{O}} 1$. -/
def IsActiveElement (𝒪 : ValuationSubring K) (d : Derivation k K K) (φ : K) : Prop :=
  φ ≠ 0 ∧ ∃ f : K, f ≠ 0 ∧ ¬ AsympEquiv 𝒪 f 1 ∧ AsympLE 𝒪 (d f / f) φ

theorem isActiveElement_iff {𝒪 : ValuationSubring K} {d : Derivation k K K} {φ : K} :
    IsActiveElement 𝒪 d φ ↔
      φ ≠ 0 ∧ ∃ f : K, f ≠ 0 ∧ ¬ AsympEquiv 𝒪 f 1 ∧ AsympLE 𝒪 (d f / f) φ := by rfl

theorem IsAsymptoticField.compConj {𝒪 : ValuationSubring K} {d : Derivation k K K}
    (h : IsAsymptoticField 𝒪 d) (φ : Kˣ) :
    IsAsymptoticField 𝒪 ((↑φ⁻¹ : K) • d) := by
  intro f g hf0 hg0 hf1 hg1
  rw [h f g hf0 hg0 hf1 hg1, asympLT_iff, asympLT_iff]
  have hφ : 0 < 𝒪.valuation (↑φ⁻¹ : K) :=
    (Valuation.pos_iff 𝒪.valuation).mpr (Units.ne_zero φ⁻¹)
  change 𝒪.valuation (d f) < 𝒪.valuation (d g) ↔
    𝒪.valuation ((↑φ⁻¹ : K) * d f) < 𝒪.valuation ((↑φ⁻¹ : K) * d g)
  rw [map_mul, map_mul]
  exact ⟨fun hlt ↦ mul_lt_mul_of_pos_left hlt hφ,
    fun hlt ↦ lt_of_mul_lt_mul_left hlt hφ.le⟩

theorem IsAsymptoticField.deriv_ne_zero_of_not_asympEquiv_one {𝒪 : ValuationSubring K}
    {d : Derivation k K K} (h : IsAsymptoticField 𝒪 d) {f : K}
    (hf0 : f ≠ 0) (hf1 : ¬ AsympEquiv 𝒪 f 1) : d f ≠ 0 := by
  rcases lt_trichotomy (𝒪.valuation f) 1 with hlt | heq | hgt
  · have hf_lt : AsympLT 𝒪 f 1 := by rwa [asympLT_iff, map_one]
    have hf2_ne : f * f ≠ 0 := mul_ne_zero hf0 hf0
    have hf_pos : 0 < 𝒪.valuation f := (Valuation.pos_iff 𝒪.valuation).mpr hf0
    have hf2_lt_f : AsympLT 𝒪 (f * f) f := by
      rw [asympLT_iff, map_mul]
      have hm := mul_lt_mul_of_pos_right hlt hf_pos
      rwa [one_mul] at hm
    have hd_lt := (h (f * f) f hf2_ne hf0 (hf2_lt_f.trans hf_lt) hf_lt).mp hf2_lt_f
    intro hd0
    rw [hd0] at hd_lt
    exact not_asympLT_zero 𝒪 _ hd_lt
  · exact (hf1 (by rwa [asympEquiv_iff, map_one])).elim
  · have hlt_inv : 𝒪.valuation f⁻¹ < 1 := by
      rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hgt
    have hinv_lt : AsympLT 𝒪 f⁻¹ 1 := by rwa [asympLT_iff, map_one]
    have hinv_ne : f⁻¹ ≠ 0 := inv_ne_zero hf0
    have hf2_ne : f⁻¹ * f⁻¹ ≠ 0 := mul_ne_zero hinv_ne hinv_ne
    have hf_pos : 0 < 𝒪.valuation f⁻¹ := (Valuation.pos_iff 𝒪.valuation).mpr hinv_ne
    have hf2_lt : AsympLT 𝒪 (f⁻¹ * f⁻¹) f⁻¹ := by
      rw [asympLT_iff, map_mul]
      have hm := mul_lt_mul_of_pos_right hlt_inv hf_pos
      rwa [one_mul] at hm
    have hd_lt := (h (f⁻¹ * f⁻¹) f⁻¹ hf2_ne hinv_ne (hf2_lt.trans hinv_lt) hinv_lt).mp hf2_lt
    intro hdf0
    have hdinv0 : d f⁻¹ = 0 := by
      have hmul := congrArg d (mul_inv_cancel₀ hf0)
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hdf0, mul_zero, add_zero,
        d.map_one_eq_zero] at hmul
      exact (mul_eq_zero.mp hmul).resolve_left hf0
    rw [hdinv0] at hd_lt
    exact not_asympLT_zero 𝒪 _ hd_lt

theorem IsAsymptoticField.asympLE_deriv {𝒪 : ValuationSubring K} {d : Derivation k K K}
    (h : IsAsymptoticField 𝒪 d) {f g : K}
    (hf0 : f ≠ 0) (hg0 : g ≠ 0) (hfg : AsympLE 𝒪 f g) (hg1 : AsympLT 𝒪 g 1) :
    AsympLE 𝒪 (d f) (d g) := by
  by_contra hnot
  rw [asympLE_iff] at hnot
  have hlt : AsympLT 𝒪 (d g) (d f) := asympLT_iff.mpr (lt_of_not_ge hnot)
  have hf1 : AsympLT 𝒪 f 1 := hfg.trans_asympLT hg1
  have hgf : AsympLT 𝒪 g f := (h g f hg0 hf0 hg1 hf1).mpr hlt
  exact (asympLT_iff.mp hgf).not_ge (asympLE_iff.mp hfg)

private lemma logDeriv_inv_eq (d : Derivation k K K) {x : K} (hx : x ≠ 0) :
    d x⁻¹ / x⁻¹ = -(d x / x) := by
  have hmul := congrArg d (mul_inv_cancel₀ hx)
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, d.map_one_eq_zero] at hmul
  have hdx : x * d x⁻¹ = -(x⁻¹ * d x) := eq_neg_of_add_eq_zero_left hmul
  calc
    d x⁻¹ / x⁻¹ = (x * d x⁻¹) / (x * x⁻¹) := (mul_div_mul_left _ _ hx).symm
    _ = -(d x / x) := by rw [hdx, mul_inv_cancel₀ hx, div_one]; field_simp [hx]

/-- Well-definedness of the asymptotic couple $\psi$-invariant: if
$0 \ne f \asymp_{\mathcal{O}} g \not\asymp_{\mathcal{O}} 1$, then
$d(f)/f \asymp_{\mathcal{O}} d(g)/g$. -/
theorem IsAsymptoticField.asympEquiv_logDeriv {𝒪 : ValuationSubring K} {d : Derivation k K K}
    (h : IsAsymptoticField 𝒪 d) {f g : K}
    (hf0 : f ≠ 0) (hfg : AsympEquiv 𝒪 f g) (hf1 : ¬ AsympEquiv 𝒪 f 1) :
    AsympEquiv 𝒪 (d f / f) (d g / g) := by
  have hg0 : g ≠ 0 := by rintro rfl; exact hf0 (asympEquiv_zero_iff.mp hfg)
  have hvfg : 𝒪.valuation f = 𝒪.valuation g := asympEquiv_iff.mp hfg
  rcases lt_trichotomy (𝒪.valuation f) 1 with hlt | heq | hgt
  · have hf_lt : AsympLT 𝒪 f 1 := by rwa [asympLT_iff, map_one]
    have hg_lt : AsympLT 𝒪 g 1 := by rw [asympLT_iff, ← hvfg, map_one]; exact hlt
    have hd_eq : 𝒪.valuation (d f) = 𝒪.valuation (d g) :=
      le_antisymm (asympLE_iff.mp (h.asympLE_deriv hf0 hg0 hfg.asympLE hg_lt))
        (asympLE_iff.mp (h.asympLE_deriv hg0 hf0 hfg.symm.asympLE hf_lt))
    rw [asympEquiv_iff, map_div₀, map_div₀, hd_eq, hvfg]
  · exact (hf1 (by rwa [asympEquiv_iff, map_one])).elim
  · have hfinv_lt : AsympLT 𝒪 f⁻¹ 1 := by
      rw [asympLT_iff, map_one, map_inv₀]; exact inv_lt_one_of_one_lt₀ hgt
    have hginv_lt : AsympLT 𝒪 g⁻¹ 1 := by
      rw [asympLT_iff, map_one, map_inv₀, ← hvfg]; exact inv_lt_one_of_one_lt₀ hgt
    have hfg_inv : AsympEquiv 𝒪 f⁻¹ g⁻¹ := by
      rw [asympEquiv_iff, map_inv₀, map_inv₀, hvfg]
    have hd_eq : 𝒪.valuation (d f⁻¹) = 𝒪.valuation (d g⁻¹) :=
      le_antisymm
        (asympLE_iff.mp
          (h.asympLE_deriv (inv_ne_zero hf0) (inv_ne_zero hg0) hfg_inv.asympLE hginv_lt))
        (asympLE_iff.mp
          (h.asympLE_deriv (inv_ne_zero hg0) (inv_ne_zero hf0) hfg_inv.symm.asympLE hfinv_lt))
    have hinv_eq : 𝒪.valuation (d f⁻¹ / f⁻¹) = 𝒪.valuation (d g⁻¹ / g⁻¹) := by
      rw [map_div₀, map_div₀, hd_eq, asympEquiv_iff.mp hfg_inv]
    rw [logDeriv_inv_eq d hf0, logDeriv_inv_eq d hg0,
      Valuation.map_neg, Valuation.map_neg] at hinv_eq
    exact asympEquiv_iff.mpr hinv_eq

/-- Rosenlicht's inequality: in any asymptotic field, $0 \ne \varepsilon \prec_{\mathcal{O}} 1$ and
$0 \ne g \prec_{\mathcal{O}} 1$ imply $d(\varepsilon) \prec_{\mathcal{O}} d(g)/g$. -/
theorem IsAsymptoticField.deriv_asympLT_logDeriv {𝒪 : ValuationSubring K} {d : Derivation k K K}
    (h : IsAsymptoticField 𝒪 d) {ε g : K}
    (hε0 : ε ≠ 0) (hg0 : g ≠ 0) (hε1 : AsympLT 𝒪 ε 1) (hg1 : AsympLT 𝒪 g 1) :
    AsympLT 𝒪 (d ε) (d g / g) := by
  have hvε : 𝒪.valuation ε < 1 := by rwa [asympLT_iff, map_one] at hε1
  have hvg : 0 < 𝒪.valuation g := (Valuation.pos_iff 𝒪.valuation).mpr hg0
  have hεg_lt_g : AsympLT 𝒪 (ε * g) g := by
    rw [asympLT_iff, map_mul]
    have hm := mul_lt_mul_of_pos_right hvε hvg
    rwa [one_mul] at hm
  have hd_prod : AsympLT 𝒪 (d (ε * g)) (d g) :=
    (h (ε * g) g (mul_ne_zero hε0 hg0) hg0 (hεg_lt_g.trans hg1) hg1).mp hεg_lt_g
  have hdg_ne : d g ≠ 0 :=
    h.deriv_ne_zero_of_not_asympEquiv_one hg0
      (by rw [asympEquiv_iff]; exact (asympLT_iff.mp hg1).ne)
  have hvdg : 0 < 𝒪.valuation (d g) := (Valuation.pos_iff 𝒪.valuation).mpr hdg_ne
  have hεdg : AsympLT 𝒪 (ε * d g) (d g) := by
    rw [asympLT_iff, map_mul]
    have hm := mul_lt_mul_of_pos_right hvε hvdg
    rwa [one_mul] at hm
  have hg_dε : g * d ε = d (ε * g) - ε * d g := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
  have hlt : 𝒪.valuation (g * d ε) < 𝒪.valuation (d g) :=
    asympLT_iff.mp (hg_dε ▸ hd_prod.sub hεdg)
  rw [map_mul, mul_comm] at hlt
  rw [asympLT_iff, map_div₀]
  exact (lt_div_iff₀ hvg).mpr hlt

/-- Every differential-valued asymptotic field is pre-differential-valued. -/
theorem IsDValued.isPreDValued {𝒪 : ValuationSubring K} {d : Derivation k K K}
    (hdv : IsDValued 𝒪 d) : IsPreDValued 𝒪 d := by
  refine ⟨hdv.1, fun f g hf1 hg0 hg1 ↦ ?_⟩
  have hdg_ne : d g ≠ 0 :=
    hdv.1.deriv_ne_zero_of_not_asympEquiv_one hg0
      (by rw [asympEquiv_iff]; exact (asympLT_iff.mp hg1).ne)
  have hq_ne : d g / g ≠ 0 := div_ne_zero hdg_ne hg0
  rcases lt_or_eq_of_le (asympLE_iff.mp hf1) with hflt | hfeq
  · by_cases hf0 : f = 0
    · subst hf0; rw [map_zero]; exact zero_asympLT_iff.mpr hq_ne
    · exact hdv.1.deriv_asympLT_logDeriv hf0 hg0 (asympLT_iff.mpr hflt) hg1
  · obtain ⟨c, hc, hfc⟩ := hdv.2 f (asympEquiv_iff.mpr hfeq)
    have hsub_lt : AsympLT 𝒪 (f - c) 1 := by
      rw [asympLT_iff, ← hfeq]; exact asympLT_iff.mp (asympSim_iff.mp hfc)
    have hdf : d f = d (f - c) := by rw [map_sub, mem_constantSubfield_iff.mp hc, sub_zero]
    rw [hdf]
    by_cases hfc0 : f - c = 0
    · rw [hfc0, map_zero]; exact zero_asympLT_iff.mpr hq_ne
    · exact hdv.1.deriv_asympLT_logDeriv hfc0 hg0 hsub_lt hg1

/-- In an $H$-asymptotic field, compositional conjugation by any active unit $\phi \in K^\times$
produces a small derivation $\phi^{-1} d$. -/
theorem IsHAsymptoticField.hasSmallDerivation_compConj {𝒪 : ValuationSubring K}
    {d : Derivation k K K} (hH : IsHAsymptoticField 𝒪 d) (φ : Kˣ)
    (hact : IsActiveElement 𝒪 d (φ : K)) :
    HasSmallDerivation 𝒪 ((↑φ⁻¹ : K) • d) := by
  rcases hact with ⟨_, f₀, hf₀, hf₀1, hle_φ⟩
  obtain ⟨f₁, hf₁0, hf₁_lt, hle_φ₁⟩ :
      ∃ f₁ : K, f₁ ≠ 0 ∧ AsympLT 𝒪 f₁ 1 ∧ AsympLE 𝒪 (d f₁ / f₁) (φ : K) := by
    rcases lt_trichotomy (𝒪.valuation f₀) 1 with hlt | heq | hgt
    · exact ⟨f₀, hf₀, by rwa [asympLT_iff, map_one], hle_φ⟩
    · exact (hf₀1 (by rwa [asympEquiv_iff, map_one])).elim
    · refine ⟨f₀⁻¹, inv_ne_zero hf₀, ?_, ?_⟩
      · rw [asympLT_iff, map_one, map_inv₀]; exact inv_lt_one_of_one_lt₀ hgt
      · rw [logDeriv_inv_eq d hf₀, asympLE_neg_left]; exact hle_φ
  intro g hg1
  change AsympLT 𝒪 ((↑φ⁻¹ : K) * d g) 1
  by_cases hg0 : g = 0
  · subst hg0; rw [map_zero, mul_zero]; exact zero_asympLT_iff.mpr one_ne_zero
  suffices hd_lt_φ : AsympLT 𝒪 (d g) (φ : K) by
    have hvφ : 0 < 𝒪.valuation (φ : K) := (Valuation.pos_iff 𝒪.valuation).mpr φ.ne_zero
    have hinv_val : (↑φ⁻¹ : K) = (φ : K)⁻¹ := Units.val_inv_eq_inv_val φ
    rw [asympLT_iff, map_one, map_mul, hinv_val, map_inv₀, inv_mul_lt_iff₀ hvφ, mul_one]
    exact asympLT_iff.mp hd_lt_φ
  have hdf₁_ne : d f₁ ≠ 0 :=
    hH.1.deriv_ne_zero_of_not_asympEquiv_one hf₁0
      (by rw [asympEquiv_iff]; exact (asympLT_iff.mp hf₁_lt).ne)
  have hvf₁ : 𝒪.valuation f₁ < 1 := by rwa [asympLT_iff, map_one] at hf₁_lt
  have hvg1 : 𝒪.valuation g < 1 := by rwa [asympLT_iff, map_one] at hg1
  rcases le_or_gt (𝒪.valuation g) (𝒪.valuation f₁) with hle | hgt
  · have hdg_le : AsympLE 𝒪 (d g) (d f₁) :=
      hH.1.asympLE_deriv hg0 hf₁0 (asympLE_iff.mpr hle) hf₁_lt
    have hdf₁_lt : AsympLT 𝒪 (d f₁) (d f₁ / f₁) := by
      rw [asympLT_iff, map_div₀]
      have hpos : 0 < 𝒪.valuation (d f₁) := (Valuation.pos_iff 𝒪.valuation).mpr hdf₁_ne
      have hpos1 : 0 < 𝒪.valuation f₁ := (Valuation.pos_iff 𝒪.valuation).mpr hf₁0
      have hm := mul_lt_mul_of_pos_left hvf₁ hpos
      rw [mul_one] at hm
      exact (lt_div_iff₀ hpos1).mpr hm
    exact (hdg_le.trans_asympLT hdf₁_lt).trans_asympLE hle_φ₁
  · have hdg_ne : d g ≠ 0 :=
      hH.1.deriv_ne_zero_of_not_asympEquiv_one hg0
        (by rw [asympEquiv_iff]; exact (asympLT_iff.mp hg1).ne)
    have hlog_le : AsympLE 𝒪 (d g / g) (d f₁ / f₁) :=
      hH.2 f₁ g hf₁0 (asympLT_iff.mpr hgt) hg1
    have hdg_lt : AsympLT 𝒪 (d g) (d g / g) := by
      rw [asympLT_iff, map_div₀]
      have hpos : 0 < 𝒪.valuation (d g) := (Valuation.pos_iff 𝒪.valuation).mpr hdg_ne
      have hposg : 0 < 𝒪.valuation g := (Valuation.pos_iff 𝒪.valuation).mpr hg0
      have hm := mul_lt_mul_of_pos_left hvg1 hpos
      rw [mul_one] at hm
      exact (lt_div_iff₀ hposg).mpr hm
    exact (hdg_lt.trans_asympLE hlog_le).trans_asympLE hle_φ₁

section OrderedHFields

variable [LinearOrder K] [IsStrictOrderedRing K]

/-- An ordered valued differential field $(K, \mathcal{O}, d)$ is a *pre-$H$-field* if
$\mathcal{O}$ is order-convex, contains $C_d$, is $H$-asymptotic and pre-differential-valued, and
satisfies $0 < f,\, 1 \prec_{\mathcal{O}} f \implies 0 < d(f)$. -/
def IsPreHField (𝒪 : ValuationSubring K) (d : Derivation k K K) : Prop :=
  𝒪.IsOrderConvex ∧
    (∀ c ∈ constantSubfield d, c ∈ 𝒪) ∧
    IsHAsymptoticField 𝒪 d ∧
    IsPreDValued 𝒪 d ∧
    (∀ f : K, 0 < f → 1 < 𝒪.valuation f → 0 < d f)

omit [IsStrictOrderedRing K] in
theorem isPreHField_iff {𝒪 : ValuationSubring K} {d : Derivation k K K} :
    IsPreHField 𝒪 d ↔
      𝒪.IsOrderConvex ∧
        (∀ c ∈ constantSubfield d, c ∈ 𝒪) ∧
        IsHAsymptoticField 𝒪 d ∧
        IsPreDValued 𝒪 d ∧
        (∀ f : K, 0 < f → 1 < 𝒪.valuation f → 0 < d f) := by rfl

/-- An ordered differential field $(K, \mathcal{O}, d)$ is an *$H$-field* if $\mathcal{O}$ is
order-convex, contains $C_d$ with $\mathcal{O} = C_d + \mathfrak{m}_{\mathcal{O}}$, and every
$f > 0$ with $1 \prec_{\mathcal{O}} f$ satisfies $0 < d(f)$. -/
def IsHField (𝒪 : ValuationSubring K) (d : Derivation k K K) : Prop :=
  𝒪.IsOrderConvex ∧
    (∀ c ∈ constantSubfield d, c ∈ 𝒪) ∧
    (∀ x ∈ 𝒪, ∃ c ∈ constantSubfield d, AsympLT 𝒪 (x - c) 1) ∧
    (∀ f : K, 0 < f → 1 < 𝒪.valuation f → 0 < d f)

omit [IsStrictOrderedRing K] in
theorem isHField_iff {𝒪 : ValuationSubring K} {d : Derivation k K K} :
    IsHField 𝒪 d ↔
      𝒪.IsOrderConvex ∧
        (∀ c ∈ constantSubfield d, c ∈ 𝒪) ∧
        (∀ x ∈ 𝒪, ∃ c ∈ constantSubfield d, AsympLT 𝒪 (x - c) 1) ∧
        (∀ f : K, 0 < f → 1 < 𝒪.valuation f → 0 < d f) := by rfl

/-- An $H$-field $(K, \mathcal{O}, d)$ is *Liouville closed* if $K$ is real closed and every
first-order linear differential equation $d(y) + f y = g$ ($f, g \in K$) admits a nonzero solution
$y \in K^\times$. -/
def IsLiouvilleClosedHField (𝒪 : ValuationSubring K) (d : Derivation k K K) : Prop :=
  IsRealClosed K ∧ IsHField 𝒪 d ∧ ∀ f g : K, ∃ y : Kˣ, d (y : K) + f * (y : K) = g

omit [IsStrictOrderedRing K] in
theorem isLiouvilleClosedHField_iff {𝒪 : ValuationSubring K} {d : Derivation k K K} :
    IsLiouvilleClosedHField 𝒪 d ↔
      IsRealClosed K ∧ IsHField 𝒪 d ∧ ∀ f g : K, ∃ y : Kˣ, d (y : K) + f * (y : K) = g := by rfl

omit [IsStrictOrderedRing K] in
theorem IsHField.valuation_constant_eq_one {𝒪 : ValuationSubring K} {d : Derivation k K K}
    (hH : IsHField 𝒪 d) {c : K} (hc : c ∈ constantSubfield d) (hc0 : c ≠ 0) :
    𝒪.valuation c = 1 := by
  have hc_mem : c ∈ 𝒪 := hH.2.1 c hc
  have hcinv_mem : c⁻¹ ∈ 𝒪 := hH.2.1 c⁻¹ ((constantSubfield d).inv_mem hc)
  have heq := asympEquiv_one_iff.mpr ⟨hc0, hc_mem, hcinv_mem⟩
  rwa [asympEquiv_iff, map_one] at heq

theorem IsHField.deriv_neg_of_pos_asympLT_one {𝒪 : ValuationSubring K} {d : Derivation k K K}
    (hH : IsHField 𝒪 d) {ε : K} (hε_pos : 0 < ε) (hε_lt : AsympLT 𝒪 ε 1) :
    d ε < 0 := by
  have hvε : 𝒪.valuation ε < 1 := by rwa [asympLT_iff, map_one] at hε_lt
  have hgt : 1 < 𝒪.valuation ε⁻¹ := by
    rw [map_inv₀]
    exact one_lt_inv_iff₀.mpr ⟨(Valuation.pos_iff 𝒪.valuation).mpr hε_pos.ne', hvε⟩
  have hd_inv_pos : 0 < d ε⁻¹ := hH.2.2.2 ε⁻¹ (inv_pos.mpr hε_pos) hgt
  have hmul := congrArg d (mul_inv_cancel₀ hε_pos.ne')
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, d.map_one_eq_zero] at hmul
  have hprod_neg : ε⁻¹ * d ε < 0 := by
    have : ε⁻¹ * d ε = -(ε * d ε⁻¹) := eq_neg_of_add_eq_zero_right hmul
    rw [this]
    exact neg_lt_zero.mpr (mul_pos hε_pos hd_inv_pos)
  have hm := mul_lt_mul_of_pos_left hprod_neg hε_pos
  rwa [mul_zero, ← mul_assoc, mul_inv_cancel₀ hε_pos.ne', one_mul] at hm

/-- Every $H$-field is an asymptotic field. -/
theorem IsHField.isAsymptoticField {𝒪 : ValuationSubring K} {d : Derivation k K K}
    (hH : IsHField 𝒪 d) : IsAsymptoticField 𝒪 d := by
  have hpos_imp : ∀ f g : K, 0 < f → 0 < g → AsympLT 𝒪 f g → AsympLT 𝒪 g 1 →
      AsympLT 𝒪 (d f) (d g) := by
    intro f g hf_pos hg_pos hfg hg1
    have hf1 : AsympLT 𝒪 f 1 := hfg.trans hg1
    have hdf_neg : d f < 0 := hH.deriv_neg_of_pos_asympLT_one hf_pos hf1
    have hdg_neg : d g < 0 := hH.deriv_neg_of_pos_asympLT_one hg_pos hg1
    have hdiv_lt : AsympLT 𝒪 (f / g) 1 := by
      rw [asympLT_iff, map_one, map_div₀]
      exact (div_lt_one₀ ((Valuation.pos_iff 𝒪.valuation).mpr hg_pos.ne')).mpr
        (asympLT_iff.mp hfg)
    rcases asympLT_one_iff.mp hdiv_lt with ⟨_, hdiv_max⟩
    have hfg_lt : f < g := by
      have habs := hH.1.abs_lt_one_of_mem_maximalIdeal hdiv_max
      rw [abs_of_pos (div_pos hf_pos hg_pos)] at habs
      exact (div_lt_one hg_pos).mp habs
    have hdgf_neg : d (g - f) < 0 :=
      hH.deriv_neg_of_pos_asympLT_one (sub_pos.mpr hfg_lt) (hg1.sub hf1)
    rw [map_sub] at hdgf_neg
    have habs_le : |d f| ≤ |d g| := by
      rw [abs_of_neg hdf_neg, abs_of_neg hdg_neg]; linarith
    have hq_mem : d f / d g ∈ 𝒪 := by
      rw [← ValuationSubring.valuation_le_one_iff, map_div₀]
      exact (div_le_one₀ ((Valuation.pos_iff 𝒪.valuation).mpr hdg_neg.ne)).mpr
        (hH.1.valuation_le_of_abs_le habs_le)
    obtain ⟨c, hc, hqc⟩ := hH.2.2.1 (d f / d g) hq_mem
    have hqc_lt1 : 𝒪.valuation (d f / d g - c) < 1 := by rwa [asympLT_iff, map_one] at hqc
    have hq_pos : 0 < d f / d g := div_pos_of_neg_of_neg hdf_neg hdg_neg
    by_cases hc_le : c ≤ 0
    · have habs_q : |d f / d g| ≤ |d f / d g - c| := by
        rw [abs_of_pos hq_pos, abs_of_pos (by linarith)]
        linarith
      have hq_lt1 : 𝒪.valuation (d f / d g) < 1 :=
        (hH.1.valuation_le_of_abs_le habs_q).trans_lt hqc_lt1
      rw [map_div₀] at hq_lt1
      exact asympLT_iff.mpr
        ((div_lt_one₀ ((Valuation.pos_iff 𝒪.valuation).mpr hdg_neg.ne)).mp hq_lt1)
    · push Not at hc_le
      let c₂ : K := c / 2
      have h2_mem : (2 : K) ∈ constantSubfield d := by
        rw [show (2 : K) = 1 + 1 by ring]
        exact (constantSubfield d).add_mem (constantSubfield d).one_mem
          (constantSubfield d).one_mem
      have hc₂_mem : c₂ ∈ constantSubfield d := (constantSubfield d).div_mem hc h2_mem
      have hc₂_pos : 0 < c₂ := half_pos hc_le
      have hc₂_val : 𝒪.valuation c₂ = 1 := hH.valuation_constant_eq_one hc₂_mem hc₂_pos.ne'
      have hf_c₂g : AsympLT 𝒪 (f / (c₂ * g)) 1 := by
        rw [asympLT_iff, map_one, map_div₀, map_mul, hc₂_val, one_mul]
        exact (div_lt_one₀ ((Valuation.pos_iff 𝒪.valuation).mpr hg_pos.ne')).mpr
          (asympLT_iff.mp hfg)
      rcases asympLT_one_iff.mp hf_c₂g with ⟨_, hm₂⟩
      have hf_lt_c₂g : f < c₂ * g := by
        have habs := hH.1.abs_lt_one_of_mem_maximalIdeal hm₂
        rw [abs_of_pos (div_pos hf_pos (mul_pos hc₂_pos hg_pos))] at habs
        exact (div_lt_one (mul_pos hc₂_pos hg_pos)).mp habs
      have hc₂g_lt1 : AsympLT 𝒪 (c₂ * g) 1 := by
        rw [asympLT_iff, map_mul, hc₂_val, one_mul]; exact asympLT_iff.mp hg1
      have hdc₂ : d (c₂ * g - f) < 0 :=
        hH.deriv_neg_of_pos_asympLT_one (sub_pos.mpr hf_lt_c₂g) (hc₂g_lt1.sub hf1)
      have hdc₂_eq : d (c₂ * g - f) = c₂ * d g - d f := by
        rw [map_sub, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
          mem_constantSubfield_iff.mp hc₂_mem, mul_zero, add_zero]
      rw [hdc₂_eq] at hdc₂
      have hq_lt_c₂ : d f / d g < c₂ := by
        have hneg_dg : 0 < -d g := neg_pos.mpr hdg_neg
        have hlt_mul : -d f < c₂ * (-d g) := by linarith
        have hdiv := (div_lt_iff₀ hneg_dg).mpr hlt_mul
        simpa [div_neg, neg_div] using hdiv
      have habs_c₂ : |c₂| ≤ |d f / d g - c| := by
        rw [abs_of_pos hc₂_pos, abs_of_neg (by dsimp [c₂] at hq_lt_c₂; linarith)]
        dsimp [c₂] at hq_lt_c₂ ⊢
        linarith
      have hval_le : 𝒪.valuation c₂ ≤ 𝒪.valuation (d f / d g - c) :=
        hH.1.valuation_le_of_abs_le habs_c₂
      rw [hc₂_val] at hval_le
      exact (not_lt_of_ge hval_le hqc_lt1).elim
  have hall_imp : ∀ f g : K, f ≠ 0 → g ≠ 0 → AsympLT 𝒪 f g → AsympLT 𝒪 g 1 →
      AsympLT 𝒪 (d f) (d g) := by
    intro f g hf0 hg0 hfg hg1
    have hdf_eq : 𝒪.valuation (d |f|) = 𝒪.valuation (d f) := by
      rcases abs_cases f with ⟨heq, -⟩ | ⟨heq, -⟩ <;> simp [heq]
    have hdg_eq : 𝒪.valuation (d |g|) = 𝒪.valuation (d g) := by
      rcases abs_cases g with ⟨heq, -⟩ | ⟨heq, -⟩ <;> simp [heq]
    have hvf : 𝒪.valuation |f| = 𝒪.valuation f := by
      rcases abs_cases f with ⟨heq, -⟩ | ⟨heq, -⟩ <;> simp [heq]
    have hvg : 𝒪.valuation |g| = 𝒪.valuation g := by
      rcases abs_cases g with ⟨heq, -⟩ | ⟨heq, -⟩ <;> simp [heq]
    rw [asympLT_iff, ← hdf_eq, ← hdg_eq, ← asympLT_iff]
    exact hpos_imp |f| |g| (abs_pos.mpr hf0) (abs_pos.mpr hg0)
      (by rw [asympLT_iff, hvf, hvg]; exact asympLT_iff.mp hfg)
      (by rw [asympLT_iff, hvg]; exact asympLT_iff.mp hg1)
  intro f g hf0 hg0 hf1 hg1
  refine ⟨fun hfg ↦ hall_imp f g hf0 hg0 hfg hg1, fun hd_lt ↦ ?_⟩
  rcases lt_trichotomy (𝒪.valuation f) (𝒪.valuation g) with hlt | heq | hgt
  · exact asympLT_iff.mpr hlt
  · have hq_mem : f / g ∈ 𝒪 := by
      rw [← ValuationSubring.valuation_le_one_iff, map_div₀, heq,
        div_self ((Valuation.ne_zero_iff 𝒪.valuation).mpr hg0)]
    obtain ⟨c, hc, hqc⟩ := hH.2.2.1 (f / g) hq_mem
    have hqc_lt1 : 𝒪.valuation (f / g - c) < 1 := by rwa [asympLT_iff, map_one] at hqc
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [sub_zero, map_div₀, heq,
        div_self ((Valuation.ne_zero_iff 𝒪.valuation).mpr hg0)] at hqc_lt1
      exact lt_irrefl _ hqc_lt1
    have hc_val : 𝒪.valuation c = 1 := hH.valuation_constant_eq_one hc hc0
    have hfcg_lt_g : AsympLT 𝒪 (f - c * g) g := by
      have hsub : f - c * g = (f / g - c) * g := by field_simp [hg0]
      rw [asympLT_iff, hsub, map_mul]
      have hm := mul_lt_mul_of_pos_right hqc_lt1 ((Valuation.pos_iff 𝒪.valuation).mpr hg0)
      rwa [one_mul] at hm
    have hdcg : d (c * g) = c * d g := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mem_constantSubfield_iff.mp hc,
        mul_zero, add_zero]
    by_cases hfcg0 : f - c * g = 0
    · have hf_eq : f = c * g := sub_eq_zero.mp hfcg0
      have hd_lt' := asympLT_iff.mp hd_lt
      rw [hf_eq, hdcg, map_mul, hc_val, one_mul] at hd_lt'
      exact (lt_irrefl _ hd_lt').elim
    · have hd_sub : AsympLT 𝒪 (d (f - c * g)) (d g) :=
        hall_imp (f - c * g) g hfcg0 hg0 hfcg_lt_g hg1
      have hcdg_eq : c * d g = d f - d (f - c * g) := by
        rw [map_sub, hdcg]; ring
      have hcdg_lt : AsympLT 𝒪 (c * d g) (d g) := hcdg_eq ▸ hd_lt.sub hd_sub
      have hcdg_lt' := asympLT_iff.mp hcdg_lt
      rw [map_mul, hc_val, one_mul] at hcdg_lt'
      exact (lt_irrefl _ hcdg_lt').elim
  · exact ((asympLT_iff.mp hd_lt).not_gt
      (asympLT_iff.mp (hall_imp g f hg0 hf0 (asympLT_iff.mpr hgt) hf1))).elim

/-- Every $H$-field is $H$-asymptotic. -/
theorem IsHField.isHAsymptoticField {𝒪 : ValuationSubring K} {d : Derivation k K K}
    (hH : IsHField 𝒪 d) : IsHAsymptoticField 𝒪 d := by
  refine ⟨hH.isAsymptoticField, fun f g hf0 hfg hg1 ↦ ?_⟩
  have hg0 : g ≠ 0 := by rintro rfl; exact not_asympLT_zero 𝒪 f hfg
  have hlog_abs : ∀ x : K, d |x| / |x| = d x / x := fun x ↦ by
    rcases abs_cases x with ⟨heq, -⟩ | ⟨heq, -⟩
    · rw [heq]
    · rw [heq, map_neg, neg_div_neg_eq]
  have hvf : 𝒪.valuation |f| = 𝒪.valuation f := by
    rcases abs_cases f with ⟨heq, -⟩ | ⟨heq, -⟩ <;> simp [heq]
  have hvg : 𝒪.valuation |g| = 𝒪.valuation g := by
    rcases abs_cases g with ⟨heq, -⟩ | ⟨heq, -⟩ <;> simp [heq]
  rw [← hlog_abs f, ← hlog_abs g]
  have hf_pos : 0 < |f| := abs_pos.mpr hf0
  have hg_pos : 0 < |g| := abs_pos.mpr hg0
  have hfg' : AsympLT 𝒪 |f| |g| := by rw [asympLT_iff, hvf, hvg]; exact asympLT_iff.mp hfg
  have hg1' : AsympLT 𝒪 |g| 1 := by rw [asympLT_iff, hvg]; exact asympLT_iff.mp hg1
  have hquot_lt : AsympLT 𝒪 (|f| / |g|) 1 := by
    rw [asympLT_iff, map_one, map_div₀]
    exact (div_lt_one₀ ((Valuation.pos_iff 𝒪.valuation).mpr hg_pos.ne')).mpr
      (asympLT_iff.mp hfg')
  have hd_quot_neg : d (|f| / |g|) < 0 :=
    hH.deriv_neg_of_pos_asympLT_one (div_pos hf_pos hg_pos) hquot_lt
  have hquot_id : |g| * d (|f| / |g|) + |f| / |g| * d |g| = d |f| := by
    have hmul := congrArg d (div_mul_cancel₀ |f| hg_pos.ne')
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at hmul
    linear_combination hmul
  have hd_diff_neg : d |f| / |f| - d |g| / |g| < 0 := by
    have h1 : (|f| / |g|) * (d |f| / |f| - d |g| / |g|) = d (|f| / |g|) := by
      have hf_ne := hf_pos.ne'
      have hg_ne := hg_pos.ne'
      field_simp [hf_ne, hg_ne] at hquot_id ⊢
      linear_combination -hquot_id
    have hge_pos : 0 < |g| / |f| := div_pos hg_pos hf_pos
    have hm := mul_lt_mul_of_pos_left (h1 ▸ hd_quot_neg) hge_pos
    have hcancel : (|g| / |f|) * (|f| / |g|) = 1 := by
      field_simp [hf_pos.ne', hg_pos.ne']
    rwa [mul_zero, ← mul_assoc, hcancel, one_mul] at hm
  have hdg_neg : d |g| / |g| < 0 :=
    div_neg_of_neg_of_pos (hH.deriv_neg_of_pos_asympLT_one hg_pos hg1') hg_pos
  have hdf_neg : d |f| / |f| < 0 := by linarith
  have habs_le : |(d |g| / |g|)| ≤ |(d |f| / |f|)| := by
    rw [abs_of_neg hdg_neg, abs_of_neg hdf_neg]; linarith
  exact asympLE_iff.mpr (hH.1.valuation_le_of_abs_le habs_le)

/-- Every $H$-field is differential-valued. -/
theorem IsHField.isDValued {𝒪 : ValuationSubring K} {d : Derivation k K K}
    (hH : IsHField 𝒪 d) : IsDValued 𝒪 d := by
  refine ⟨hH.isAsymptoticField, fun f hf1 ↦ ?_⟩
  have hf_mem : f ∈ 𝒪 := (asympEquiv_one_iff.mp hf1).2.1
  obtain ⟨c, hc, hfc⟩ := hH.2.2.1 f hf_mem
  refine ⟨c, hc, ?_⟩
  rw [asympSim_iff, asympLT_iff, asympEquiv_iff.mp hf1]
  exact asympLT_iff.mp hfc

/-- Every $H$-field is a pre-$H$-field. -/
theorem IsHField.isPreHField {𝒪 : ValuationSubring K} {d : Derivation k K K}
    (hH : IsHField 𝒪 d) : IsPreHField 𝒪 d :=
  ⟨hH.1, hH.2.1, hH.isHAsymptoticField, hH.isDValued.isPreDValued, hH.2.2.2⟩

/-- Compositional conjugation of an $H$-field by any positive unit $\phi > 0$ yields an $H$-field.
-/
theorem IsHField.compConj {𝒪 : ValuationSubring K} {d : Derivation k K K}
    (hH : IsHField 𝒪 d) {φ : Kˣ} (hφ : 0 < (φ : K)) :
    IsHField 𝒪 ((↑φ⁻¹ : K) • d) := by
  refine ⟨hH.1, ?_, ?_, ?_⟩
  · rw [constantSubfield_compConj]; exact hH.2.1
  · rw [constantSubfield_compConj]; exact hH.2.2.1
  · intro f hf_pos hf_gt
    change 0 < (↑φ⁻¹ : K) * d f
    have hinv_pos : 0 < (↑φ⁻¹ : K) := by
      have : (↑φ⁻¹ : K) = (φ : K)⁻¹ := Units.val_inv_eq_inv_val φ
      rw [this]
      exact inv_pos.mpr hφ
    exact mul_pos hinv_pos (hH.2.2.2 f hf_pos hf_gt)

end OrderedHFields

end AsymptoticAndHFields

/-! ### 2. Concrete grounded $H$-field witness on `Lex ℚ⟦ℤ⟧` -/

section LaurentHFieldWitness

/-- Archimedean valuation subring on the lexicographically ordered Laurent Hahn series field
$\mathrm{Lex}\,\mathbb{Q}\llbracket\mathbb{Z}\rrbracket$. -/
noncomputable def laurentValuationSubring : ValuationSubring (Lex ℚ⟦ℤ⟧) :=
  ValuationSubring.archimedean (Lex ℚ⟦ℤ⟧)

theorem mem_laurentValuationSubring_iff {x : Lex ℚ⟦ℤ⟧} :
    x ∈ laurentValuationSubring ↔ 0 ≤ (ofLex x).orderTop := by
  rw [laurentValuationSubring, ValuationSubring.mem_archimedean_iff]
  have h1_abs : |(1 : Lex ℚ⟦ℤ⟧)| = 1 := abs_of_pos zero_lt_one
  have hmk : (∃ n : ℕ, |x| ≤ (n : Lex ℚ⟦ℤ⟧)) ↔
      ArchimedeanClass.mk (1 : Lex ℚ⟦ℤ⟧) ≤ ArchimedeanClass.mk x := by
    rw [ArchimedeanClass.mk_le_mk, h1_abs]
    simp
  rw [hmk, ← (HahnSeries.archimedeanClassOrderIsoWithTop ℤ ℚ).le_iff_le,
    HahnSeries.archimedeanClassOrderIsoWithTop_apply,
    HahnSeries.archimedeanClassOrderIsoWithTop_apply]
  change (1 : ℚ⟦ℤ⟧).orderTop ≤ (ofLex x).orderTop ↔ 0 ≤ (ofLex x).orderTop
  rw [HahnSeries.orderTop_one]

theorem laurentValuation_le_iff {x y : Lex ℚ⟦ℤ⟧} :
    laurentValuationSubring.valuation x ≤ laurentValuationSubring.valuation y ↔
      (ofLex y).orderTop ≤ (ofLex x).orderTop := by
  by_cases hy0 : y = 0
  · subst hy0
    have hy_ord : (ofLex (0 : Lex ℚ⟦ℤ⟧)).orderTop = ⊤ := HahnSeries.orderTop_zero
    rw [map_zero, le_zero_iff, Valuation.zero_iff, hy_ord, top_le_iff,
      HahnSeries.orderTop_eq_top]
    exact ofLex.injective.eq_iff.symm
  · have hy_pos : 0 < laurentValuationSubring.valuation y :=
      (Valuation.pos_iff laurentValuationSubring.valuation).mpr hy0
    rw [← div_le_one₀ hy_pos, ← map_div₀, ValuationSubring.valuation_le_one_iff,
      mem_laurentValuationSubring_iff]
    by_cases hx0 : x = 0
    · subst hx0; simp
    · have hx_ne : ofLex x ≠ 0 := hx0
      have hy_ne : ofLex y ≠ 0 := hy0
      have hyinv_ne : (ofLex y)⁻¹ ≠ 0 := inv_ne_zero hy_ne
      have hdiv : ofLex (x / y) = ofLex x * (ofLex y)⁻¹ := div_eq_mul_inv (ofLex x) (ofLex y)
      have hsum : (ofLex y).order + (ofLex y)⁻¹.order = 0 := by
        have hm := HahnSeries.order_mul hy_ne hyinv_ne
        rw [mul_inv_cancel₀ hy_ne, HahnSeries.order_one] at hm
        exact hm.symm
      have hinv_ord : (ofLex y)⁻¹.order = -(ofLex y).order := eq_neg_of_add_eq_zero_right hsum
      rw [hdiv, ← HahnSeries.order_eq_orderTop_of_ne_zero (mul_ne_zero hx_ne hyinv_ne),
        HahnSeries.order_mul hx_ne hyinv_ne, hinv_ord,
        ← HahnSeries.order_eq_orderTop_of_ne_zero hx_ne,
        ← HahnSeries.order_eq_orderTop_of_ne_zero hy_ne, ← WithTop.coe_zero,
        WithTop.coe_le_coe, WithTop.coe_le_coe]
      omega

theorem laurentValuation_lt_iff {x y : Lex ℚ⟦ℤ⟧} :
    laurentValuationSubring.valuation x < laurentValuationSubring.valuation y ↔
      (ofLex y).orderTop < (ofLex x).orderTop := by
  rw [lt_iff_le_not_ge, lt_iff_le_not_ge, laurentValuation_le_iff, laurentValuation_le_iff]

/-- Euler derivation $D(\sum_k f_k t^k) = \sum_k (-k f_k) t^k$ on
$\mathbb{Q}\llbracket\mathbb{Z}\rrbracket$. -/
private noncomputable def laurentEulerDeriv : Derivation ℤ ℚ⟦ℤ⟧ ℚ⟦ℤ⟧ where
  toFun f :=
    { coeff := fun k ↦ -(k : ℚ) * f.coeff k
      isPWO_support' := f.isPWO_support'.mono fun k hk ↦ right_ne_zero_of_mul hk }
  map_add' f g := by
    ext k
    rw [HahnSeries.coeff_add]
    dsimp only
    rw [HahnSeries.coeff_add]
    ring
  map_smul' n f := by
    ext k
    change -(k : ℚ) * (n • f.coeff k) = n • (-(k : ℚ) * f.coeff k)
    rw [zsmul_eq_mul, zsmul_eq_mul]
    ring
  map_one_eq_zero' := by
    ext k
    change -(k : ℚ) * (1 : ℚ⟦ℤ⟧).coeff k = 0
    rw [HahnSeries.coeff_one]
    split_ifs with hk
    · subst hk; simp
    · simp
  leibniz' f g := by
    ext a
    let dF : ℚ⟦ℤ⟧ :=
      { coeff := fun k ↦ -(k : ℚ) * f.coeff k
        isPWO_support' := f.isPWO_support'.mono fun k hk ↦ right_ne_zero_of_mul hk }
    let dG : ℚ⟦ℤ⟧ :=
      { coeff := fun k ↦ -(k : ℚ) * g.coeff k
        isPWO_support' := g.isPWO_support'.mono fun k hk ↦ right_ne_zero_of_mul hk }
    change -(a : ℚ) * (f * g).coeff a = (f * dG + g * dF).coeff a
    have hsubF : dF.support ⊆ f.support := fun k hk ↦
      (HahnSeries.mem_support f k).mpr
        (right_ne_zero_of_mul ((HahnSeries.mem_support dF k).mp hk))
    have hsubG : dG.support ⊆ g.support := fun k hk ↦
      (HahnSeries.mem_support g k).mpr
        (right_ne_zero_of_mul ((HahnSeries.mem_support dG k).mp hk))
    rw [HahnSeries.coeff_add, mul_comm g dF, HahnSeries.coeff_mul,
      HahnSeries.coeff_mul_right' g.isPWO_support hsubG,
      HahnSeries.coeff_mul_left' f.isPWO_support hsubF, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ij hij ↦ ?_
    have hij_add : ij.1 + ij.2 = a := (Finset.mem_antidiagonal.mp hij).2.2
    change -(a : ℚ) * (f.coeff ij.1 * g.coeff ij.2) =
      f.coeff ij.1 * (-(ij.2 : ℚ) * g.coeff ij.2) + (-(ij.1 : ℚ) * f.coeff ij.1) * g.coeff ij.2
    rw [← hij_add]
    push_cast
    ring

/-- Formal Laurent $H$-field derivation $\partial = t \cdot (-t\,\mathrm{d}/\mathrm{d}t)$ on
$\mathrm{Lex}\,\mathbb{Q}\llbracket\mathbb{Z}\rrbracket$, sending $x := t^{-1}$ to $1$. -/
noncomputable def laurentLexDeriv : Derivation ℤ (Lex ℚ⟦ℤ⟧) (Lex ℚ⟦ℤ⟧) where
  toFun x := toLex (HahnSeries.single (1 : ℤ) (1 : ℚ) * laurentEulerDeriv (ofLex x))
  map_add' x y := by
    apply ofLex.injective
    change HahnSeries.single 1 1 * laurentEulerDeriv (ofLex x + ofLex y) =
      HahnSeries.single 1 1 * laurentEulerDeriv (ofLex x) +
        HahnSeries.single 1 1 * laurentEulerDeriv (ofLex y)
    rw [map_add, mul_add]
  map_smul' n x := by
    apply ofLex.injective
    change HahnSeries.single 1 1 * laurentEulerDeriv (n • ofLex x) =
      n • (HahnSeries.single 1 1 * laurentEulerDeriv (ofLex x))
    rw [map_zsmul, mul_smul_comm]
  map_one_eq_zero' := by
    apply ofLex.injective
    change HahnSeries.single 1 1 * laurentEulerDeriv 1 = 0
    rw [laurentEulerDeriv.map_one_eq_zero, mul_zero]
  leibniz' x y := by
    apply ofLex.injective
    change HahnSeries.single 1 1 * laurentEulerDeriv (ofLex x * ofLex y) =
      ofLex x * (HahnSeries.single 1 1 * laurentEulerDeriv (ofLex y)) +
        ofLex y * (HahnSeries.single 1 1 * laurentEulerDeriv (ofLex x))
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring

@[simp] theorem coeff_ofLex_laurentLexDeriv (x : Lex ℚ⟦ℤ⟧) (m : ℤ) :
    (ofLex (laurentLexDeriv x)).coeff m = -((m - 1 : ℤ) : ℚ) * (ofLex x).coeff (m - 1) := by
  change (HahnSeries.single (1 : ℤ) (1 : ℚ) * laurentEulerDeriv (ofLex x)).coeff m = _
  rw [HahnSeries.coeff_single_mul, one_mul]
  rfl

@[simp] theorem laurentLexDeriv_single (k : ℤ) (q : ℚ) :
    laurentLexDeriv (toLex (HahnSeries.single k q)) =
      toLex (HahnSeries.single (k + 1) (-(k : ℚ) * q)) := by
  apply ofLex.injective
  ext m
  rw [ofLex_toLex, coeff_ofLex_laurentLexDeriv, ofLex_toLex]
  by_cases hm : m = k + 1
  · subst hm
    have hsub : k + 1 - 1 = k := by omega
    rw [hsub, HahnSeries.coeff_single_same, HahnSeries.coeff_single_same]
  · have hsub : m - 1 ≠ k := by omega
    rw [HahnSeries.coeff_single_of_ne hsub, mul_zero, HahnSeries.coeff_single_of_ne hm]

theorem mem_constantSubfield_laurentLexDeriv_iff {x : Lex ℚ⟦ℤ⟧} :
    x ∈ constantSubfield laurentLexDeriv ↔ ∃ q : ℚ, x = toLex (HahnSeries.C q) := by
  rw [mem_constantSubfield_iff]
  constructor
  · intro h0
    refine ⟨(ofLex x).coeff 0, ofLex.injective (HahnSeries.ext (funext fun k ↦ ?_))⟩
    rw [ofLex_toLex, HahnSeries.C_apply]
    by_cases hk : k = 0
    · subst hk; rw [HahnSeries.coeff_single_same]
    · rw [HahnSeries.coeff_single_of_ne hk]
      have hc := congrArg (fun z : Lex ℚ⟦ℤ⟧ ↦ (ofLex z).coeff (k + 1)) h0
      simp only [coeff_ofLex_laurentLexDeriv, show k + 1 - 1 = k by omega, ofLex_zero,
        HahnSeries.coeff_zero] at hc
      have hkne : -((k : ℤ) : ℚ) ≠ 0 := neg_ne_zero.mpr (Int.cast_ne_zero.mpr hk)
      exact (mul_eq_zero.mp hc).resolve_left hkne
  · rintro ⟨q, rfl⟩
    rw [HahnSeries.C_apply, laurentLexDeriv_single]
    simp

private lemma order_and_leadingCoeff_laurentLexDeriv {x : Lex ℚ⟦ℤ⟧} (hx0 : x ≠ 0)
    (hord : (ofLex x).order ≠ 0) :
    laurentLexDeriv x ≠ 0 ∧
      (ofLex (laurentLexDeriv x)).order = (ofLex x).order + 1 ∧
      (ofLex (laurentLexDeriv x)).leadingCoeff =
        -((ofLex x).order : ℚ) * (ofLex x).leadingCoeff := by
  let k₀ := (ofLex x).order
  have hx_ne : ofLex x ≠ 0 := hx0
  have hlc_ne : (ofLex x).leadingCoeff ≠ 0 := HahnSeries.leadingCoeff_ne_zero.mpr hx_ne
  have hk0_q : -((k₀ : ℤ) : ℚ) ≠ 0 := neg_ne_zero.mpr (Int.cast_ne_zero.mpr hord)
  have hc_ne : (ofLex (laurentLexDeriv x)).coeff (k₀ + 1) ≠ 0 := by
    rw [coeff_ofLex_laurentLexDeriv, show k₀ + 1 - 1 = k₀ by omega, ← HahnSeries.leadingCoeff_eq]
    exact mul_ne_zero hk0_q hlc_ne
  have hd_ne : laurentLexDeriv x ≠ 0 := fun h0 ↦ hc_ne (by simp [h0])
  have hd_ne' : ofLex (laurentLexDeriv x) ≠ 0 := hd_ne
  have hord_eq : (ofLex (laurentLexDeriv x)).order = k₀ + 1 := by
    refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hc_ne) ?_
    by_contra hlt
    push Not at hlt
    have hm_lt : (ofLex (laurentLexDeriv x)).order - 1 < k₀ := by omega
    have hm_lt_top :
        (((ofLex (laurentLexDeriv x)).order - 1 : ℤ) : WithTop ℤ) < (ofLex x).orderTop := by
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero hx_ne, WithTop.coe_lt_coe]
      exact hm_lt
    have hc0 : (ofLex (laurentLexDeriv x)).coeff (ofLex (laurentLexDeriv x)).order = 0 := by
      rw [coeff_ofLex_laurentLexDeriv, HahnSeries.coeff_eq_zero_of_lt_orderTop hm_lt_top, mul_zero]
    exact (HahnSeries.coeff_order_eq_zero.not.mpr hd_ne') hc0
  refine ⟨hd_ne, hord_eq, ?_⟩
  rw [HahnSeries.leadingCoeff_eq, hord_eq, coeff_ofLex_laurentLexDeriv,
    show k₀ + 1 - 1 = k₀ by omega, ← HahnSeries.leadingCoeff_eq]

/-- $\mathrm{Lex}\,\mathbb{Q}\llbracket\mathbb{Z}\rrbracket$ with `laurentValuationSubring` and
`laurentLexDeriv` has a small derivation. -/
theorem hasSmallDerivation_laurent :
    HasSmallDerivation laurentValuationSubring laurentLexDeriv := by
  intro x hx
  rw [asympLT_iff, map_one, ← map_one laurentValuationSubring.valuation,
    laurentValuation_lt_iff] at hx ⊢
  have h1 : (ofLex (1 : Lex ℚ⟦ℤ⟧)).orderTop = 0 := HahnSeries.orderTop_one
  rw [h1, HahnSeries.zero_lt_orderTop_iff_coeff_eq_zero] at hx ⊢
  intro m hm
  rw [coeff_ofLex_laurentLexDeriv, hx (m - 1) (by omega), mul_zero]

/-- Concrete benchmark: $(\mathrm{Lex}\,\mathbb{Q}\llbracket\mathbb{Z}\rrbracket,
\mathcal{O}_{\mathrm{arch}}, \partial)$ is a non-trivial grounded differential-valued $H$-field
with small derivation. -/
theorem isHField_laurent :
    laurentValuationSubring ≠ ⊤ ∧
      laurentLexDeriv ≠ 0 ∧
      HasSmallDerivation laurentValuationSubring laurentLexDeriv ∧
      IsHField laurentValuationSubring laurentLexDeriv ∧
      IsGrounded laurentValuationSubring laurentLexDeriv := by
  have h1_ord : (ofLex (1 : Lex ℚ⟦ℤ⟧)).orderTop = 0 := HahnSeries.orderTop_one
  have hH : IsHField laurentValuationSubring laurentLexDeriv := by
    refine ⟨ValuationSubring.isOrderConvex_archimedean (Lex ℚ⟦ℤ⟧), ?_, ?_, ?_⟩
    · intro c hc
      rcases mem_constantSubfield_laurentLexDeriv_iff.mp hc with ⟨q, rfl⟩
      rw [mem_laurentValuationSubring_iff, ofLex_toLex]
      exact HahnSeries.C_mem_nonnegSubring q
    · intro x hx
      let q := (ofLex x).coeff 0
      refine ⟨toLex (HahnSeries.C q), mem_constantSubfield_laurentLexDeriv_iff.mpr ⟨q, rfl⟩, ?_⟩
      rw [asympLT_iff, map_one, ← map_one laurentValuationSubring.valuation,
        laurentValuation_lt_iff, h1_ord, HahnSeries.zero_lt_orderTop_iff_coeff_eq_zero]
      intro g hg
      change (ofLex x).coeff g - (HahnSeries.C q).coeff g = 0
      rcases lt_or_eq_of_le hg with hlt | rfl
      · have hx0 := HahnSeries.zero_le_orderTop_iff_coeff_eq_zero.mp
          (mem_laurentValuationSubring_iff.mp hx) g hlt
        rw [hx0, HahnSeries.C_apply, HahnSeries.coeff_single_of_ne hlt.ne, sub_zero]
      · rw [HahnSeries.C_apply, HahnSeries.coeff_single_same, sub_self]
    · intro f hf_pos hf_gt
      have hf_ne : ofLex f ≠ 0 := hf_pos.ne'
      rw [← map_one laurentValuationSubring.valuation, laurentValuation_lt_iff, h1_ord,
        ← HahnSeries.order_eq_orderTop_of_ne_zero hf_ne,
        ← WithTop.coe_zero, WithTop.coe_lt_coe] at hf_gt
      obtain ⟨_, _, hlc⟩ := order_and_leadingCoeff_laurentLexDeriv hf_pos.ne' hf_gt.ne
      have hk_pos : (0 : ℚ) < -((ofLex f).order : ℚ) :=
        neg_pos.mpr (Int.cast_lt_zero.mpr hf_gt)
      have hlc_f : 0 < (ofLex f).leadingCoeff := HahnSeries.leadingCoeff_pos_iff.mpr hf_pos
      exact HahnSeries.leadingCoeff_pos_iff.mp (hlc ▸ mul_pos hk_pos hlc_f)
  refine ⟨?_, ?_, hasSmallDerivation_laurent, hH, ?_⟩
  · intro htop
    let x : Lex ℚ⟦ℤ⟧ := toLex (HahnSeries.single (-1 : ℤ) (1 : ℚ))
    have hx : x ∈ laurentValuationSubring := htop.symm ▸ ValuationSubring.mem_top x
    rw [mem_laurentValuationSubring_iff, ofLex_toLex,
      HahnSeries.orderTop_single one_ne_zero, ← WithTop.coe_zero, WithTop.coe_le_coe] at hx
    omega
  · intro h0
    have hx := congrArg (fun D : Derivation ℤ (Lex ℚ⟦ℤ⟧) (Lex ℚ⟦ℤ⟧) ↦
      D (toLex (HahnSeries.single (-1 : ℤ) (1 : ℚ)))) h0
    simp only [laurentLexDeriv_single, zero_apply] at hx
    have h1 : toLex (HahnSeries.single ((-1 : ℤ) + 1) (-((-1 : ℤ) : ℚ) * 1)) = (1 : Lex ℚ⟦ℤ⟧) := by
      apply ofLex.injective
      change HahnSeries.single ((-1 : ℤ) + 1) (-((-1 : ℤ) : ℚ) * 1) = HahnSeries.single 0 1
      congr 1
      norm_num
    rw [h1] at hx
    exact one_ne_zero hx
  · refine ⟨hH.isAsymptoticField, toLex (HahnSeries.single (1 : ℤ) (1 : ℚ)), ?_, ?_, ?_⟩
    · exact toLex.injective.ne (HahnSeries.single_ne_zero one_ne_zero)
    · intro heq
      have hle : laurentValuationSubring.valuation 1 ≤
          laurentValuationSubring.valuation (toLex (HahnSeries.single (1 : ℤ) (1 : ℚ))) := by
        rw [asympEquiv_iff] at heq
        rw [heq]
      rw [laurentValuation_le_iff, ofLex_toLex, HahnSeries.orderTop_single one_ne_zero,
        h1_ord, ← WithTop.coe_zero, WithTop.coe_le_coe] at hle
      omega
    · intro g hg0 hg1
      let t : Lex ℚ⟦ℤ⟧ := toLex (HahnSeries.single (1 : ℤ) (1 : ℚ))
      have ht_ne : t ≠ 0 := toLex.injective.ne (HahnSeries.single_ne_zero one_ne_zero)
      have hdt : laurentLexDeriv t / t = -t := by
        have hsq : laurentLexDeriv t = -t * t := by
          apply ofLex.injective
          change ofLex (laurentLexDeriv (toLex (HahnSeries.single 1 1))) =
            -(HahnSeries.single 1 1) * HahnSeries.single 1 1
          rw [laurentLexDeriv_single, ofLex_toLex, ← HahnSeries.single_neg,
            HahnSeries.single_mul_single]
          congr 1
        rw [hsq, mul_div_cancel_right₀ (-t) ht_ne]
      have hg_ne' : ofLex g ≠ 0 := hg0
      have hg_ord_ne : (ofLex g).order ≠ 0 := by
        intro hord0
        apply hg1
        rw [asympEquiv_iff]
        refine le_antisymm ?_ ?_
        · rw [laurentValuation_le_iff, h1_ord,
            ← HahnSeries.order_eq_orderTop_of_ne_zero hg_ne', hord0, WithTop.coe_zero]
        · rw [laurentValuation_le_iff, h1_ord,
            ← HahnSeries.order_eq_orderTop_of_ne_zero hg_ne', hord0, WithTop.coe_zero]
      obtain ⟨hdg_ne, hdg_ord, _⟩ := order_and_leadingCoeff_laurentLexDeriv hg0 hg_ord_ne
      have hdg_ne' : ofLex (laurentLexDeriv g) ≠ 0 := hdg_ne
      have hginv_ne : (ofLex g)⁻¹ ≠ 0 := inv_ne_zero hg_ne'
      have hinv_ord : (ofLex g)⁻¹.order = -(ofLex g).order := by
        apply eq_neg_of_add_eq_zero_right
        have hm := HahnSeries.order_mul hg_ne' hginv_ne
        rw [mul_inv_cancel₀ hg_ne', HahnSeries.order_one] at hm
        exact hm.symm
      have hq_ord : (ofLex (laurentLexDeriv g / g)).orderTop = (1 : ℤ) := by
        have hdiv : ofLex (laurentLexDeriv g / g) = ofLex (laurentLexDeriv g) * (ofLex g)⁻¹ :=
          div_eq_mul_inv _ _
        have hmul_ne : ofLex (laurentLexDeriv g) * (ofLex g)⁻¹ ≠ 0 :=
          mul_ne_zero hdg_ne' hginv_ne
        rw [hdiv, ← HahnSeries.order_eq_orderTop_of_ne_zero hmul_ne,
          HahnSeries.order_mul hdg_ne' hginv_ne, hdg_ord, hinv_ord]
        congr 1
        omega
      change AsympLE laurentValuationSubring (laurentLexDeriv t / t) (laurentLexDeriv g / g)
      rw [hdt, asympLE_iff, laurentValuation_le_iff, hq_ord, ofLex_neg, HahnSeries.orderTop_neg,
        ofLex_toLex, HahnSeries.orderTop_single one_ne_zero]

end LaurentHFieldWitness

end AsymptoticValuedField
