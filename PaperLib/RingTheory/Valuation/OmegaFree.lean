module

public import PaperLib.Algebra.OreExtension.AppellCompanion
public import PaperLib.RingTheory.Valuation.AsymptoticCouple

import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Newtonianity, $\lambda$- and $\omega$-Freeness, and Schwarz-Closed $H$-Fields

Building on `PaperLib.RingTheory.Valuation.AsymptoticCouple` and
`PaperLib.Algebra.OreExtension.AppellCompanion`, this module develops the asymptotic
differential-algebraic hierarchy of Aschenbrenner–van den Dries–van der Hoeven:

1. **Differential subfields and Liouville extensions** (`IsDiffSubfield`, `subfieldAdjoinList`,
   `IsLiouvilleStep`, `IsLiouvilleChain`, `IsLiouvilleSubfieldExt`,
   `IsLiouvilleSubfieldExt.tower_top`): differential subfields of an ambient differential field,
   Liouville step chains, monotonicity, concatenation, and upper-tower inheritance.
2. **Monotonicity, ungroundedness, gaps, contractive logarithmic derivatives, and $v_A$
   surjectivity** (`logDeriv`, `IsMonotoneValued`, `IsUngrounded`, `IsGapElement`, `HasGap`,
   `IsAsymptoticField.logDeriv_div_asympLT`,
   `HasSmallDerivation.exists_gaussValOp_mul_constOp_eq`): incompatibility of gaps with asymptotic
   integration, the contractive inequality $(u_2/u_1)^\dagger \prec_{\mathcal{O}} u_2$, and
   surjectivity of $y \mapsto v_{\mathcal{O}}(A \cdot C(y))$ for order-$1$ operators under small
   derivation.
3. **Eventual active predicates, Newton degree, newtonianity, $\lambda$- and $\omega$-freeness,
   $\mathrm{I}(K)$, $\Gamma(K), \Lambda(K), \Delta(K)$, and Schwarz-closed $H$-fields**
   (`EventuallyActive`, `HasNewtonDegree`, `IsNewtonianUpTo`, `IsNewtonian`,
   `IsLinearlyNewtonianUpTo`, `IsLinearlyNewtonian`, `IsLambdaFree`, `IsOmegaFree`,
   `derivBoundSubmodule`, `gammaSet`, `lambdaSet`, `deltaSet`, `IsSchwarzClosedHField`,
   `IsPreDValued.ungrounded_and_not_hasGap_of_forall_exists_logDeriv_le`,
   `IsHField.lambdaSet_lt_deltaSet`).

## Main declarations

- `AsymptoticValuedField.IsDiffSubfield`, `AsymptoticValuedField.subfieldAdjoinList`,
  `AsymptoticValuedField.IsLiouvilleStep`, `AsymptoticValuedField.IsLiouvilleChain`,
  `AsymptoticValuedField.IsLiouvilleSubfieldExt`,
  `AsymptoticValuedField.IsLiouvilleSubfieldExt.tower_top`.
- `AsymptoticValuedField.logDeriv`, `AsymptoticValuedField.IsMonotoneValued`,
  `AsymptoticValuedField.IsUngrounded`, `AsymptoticValuedField.IsGapElement`,
  `AsymptoticValuedField.HasGap`, `AsymptoticValuedField.not_hasGap_and_hasAsymptoticIntegration`,
  `AsymptoticValuedField.IsAsymptoticField.logDeriv_div_asympLT`,
  `AsymptoticValuedField.HasSmallDerivation.exists_gaussValOp_mul_constOp_eq`.
- `AsymptoticValuedField.EventuallyActive`, `AsymptoticValuedField.HasNewtonDegree`,
  `AsymptoticValuedField.IsNewtonianUpTo`, `AsymptoticValuedField.IsNewtonian`,
  `AsymptoticValuedField.IsLinearlyNewtonianUpTo`, `AsymptoticValuedField.IsLinearlyNewtonian`.
- `AsymptoticValuedField.IsLambdaFree`, `AsymptoticValuedField.IsOmegaFree`,
  `AsymptoticValuedField.derivBoundSubmodule`, `AsymptoticValuedField.gammaSet`,
  `AsymptoticValuedField.lambdaSet`, `AsymptoticValuedField.deltaSet`,
  `AsymptoticValuedField.IsSchwarzClosedHField`,
  `AsymptoticValuedField.IsPreDValued.ungrounded_and_not_hasGap_of_forall_exists_logDeriv_le`,
  `AsymptoticValuedField.IsHField.gammaSet_subset_Ioi_zero`,
  `AsymptoticValuedField.IsAsymptoticField.deltaSet_eq`,
  `AsymptoticValuedField.IsHField.lambdaSet_lt_deltaSet`.
-/

@[expose] public section

namespace AsymptoticValuedField

/-! ### 1. Differential subfields and Liouville extensions -/

section LiouvilleExtensions

variable {k E : Type*} [CommRing k] [Field E] [Algebra k E]

/-- A subfield $F \subseteq E$ is a *differential subfield* with respect to $d : E \to E$ if
$d(F) \subseteq F$. -/
def IsDiffSubfield (d : Derivation k E E) (F : Subfield E) : Prop :=
  ∀ x ∈ F, d x ∈ F

@[simp] theorem isDiffSubfield_iff {d : Derivation k E E} {F : Subfield E} :
    IsDiffSubfield d F ↔ ∀ x ∈ F, d x ∈ F :=
  Iff.rfl

/-- Iterated subfield adjunction $F(t_1, \dots, t_n) \subseteq E$ along a finite list of generators.
-/
def subfieldAdjoinList (F : Subfield E) : List E → Subfield E
  | [] => F
  | t :: ts => subfieldAdjoinList (F ⊔ Subfield.closure {t}) ts

@[simp] theorem subfieldAdjoinList_nil (F : Subfield E) :
    subfieldAdjoinList F [] = F :=
  rfl

@[simp] theorem subfieldAdjoinList_cons (F : Subfield E) (t : E) (ts : List E) :
    subfieldAdjoinList F (t :: ts) = subfieldAdjoinList (F ⊔ Subfield.closure {t}) ts :=
  rfl

theorem le_subfieldAdjoinList (F : Subfield E) (ts : List E) :
    F ≤ subfieldAdjoinList F ts := by
  induction ts generalizing F with
  | nil => exact le_rfl
  | cons t ts ih => exact le_sup_left.trans (ih _)

theorem subfieldAdjoinList_mono {F₁ F₂ : Subfield E} (h : F₁ ≤ F₂) (ts : List E) :
    subfieldAdjoinList F₁ ts ≤ subfieldAdjoinList F₂ ts := by
  induction ts generalizing F₁ F₂ with
  | nil => exact h
  | cons t ts ih => exact ih (sup_le_sup_right h _)

@[simp] theorem subfieldAdjoinList_append (F : Subfield E) (xs ys : List E) :
    subfieldAdjoinList F (xs ++ ys) = subfieldAdjoinList (subfieldAdjoinList F xs) ys := by
  induction xs generalizing F with
  | nil => rfl
  | cons t xs ih => exact ih (F ⊔ Subfield.closure {t})

/-- An element $t \in E$ is a *Liouville step* over $F \subseteq E$ if $t$ is algebraic over $F$,
$d(t) \in F$, or $d(t) = t a$ for some $a \in F$. -/
def IsLiouvilleStep (d : Derivation k E E) (F : Subfield E) (t : E) : Prop :=
  IsAlgebraic F t ∨ d t ∈ F ∨ ∃ a ∈ F, d t = t * a

/-- A finite sequence `ts` in $E$ is a *Liouville chain* over $F \subseteq E$ if each generator is
a Liouville step over the subfield generated by $F$ and the preceding generators. -/
def IsLiouvilleChain (d : Derivation k E E) : Subfield E → List E → Prop
  | _, [] => True
  | F, t :: ts => IsLiouvilleStep d F t ∧ IsLiouvilleChain d (F ⊔ Subfield.closure {t}) ts

@[simp] theorem isLiouvilleChain_nil (d : Derivation k E E) (F : Subfield E) :
    IsLiouvilleChain d F [] :=
  trivial

@[simp] theorem isLiouvilleChain_cons (d : Derivation k E E) (F : Subfield E) (t : E)
    (ts : List E) :
    IsLiouvilleChain d F (t :: ts) ↔
      IsLiouvilleStep d F t ∧ IsLiouvilleChain d (F ⊔ Subfield.closure {t}) ts :=
  Iff.rfl

/-- Base-change monotonicity of a single Liouville step along $F_1 \subseteq F_2$. -/
theorem IsLiouvilleStep.mono {d : Derivation k E E} {F₁ F₂ : Subfield E} (hF : F₁ ≤ F₂)
    {t : E} (ht : IsLiouvilleStep d F₁ t) : IsLiouvilleStep d F₂ t := by
  rcases ht with ⟨P, hP0, hPt⟩ | hdt | ⟨a, ha, hta⟩
  · left
    let ι : F₁ →+* F₂ := Subfield.inclusion hF
    have hι : Function.Injective ι := ι.injective
    refine ⟨P.map ι,
      fun h0 ↦ hP0 (Polynomial.map_injective ι hι (h0.trans (Polynomial.map_zero ι).symm)),
      ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    exact hPt
  · exact Or.inr (Or.inl (hF hdt))
  · exact Or.inr (Or.inr ⟨a, hF ha, hta⟩)

/-- Base-change monotonicity of Liouville chains along $F_1 \subseteq F_2$. -/
theorem IsLiouvilleChain.mono {d : Derivation k E E} {F₁ F₂ : Subfield E} (hF : F₁ ≤ F₂)
    {ts : List E} (hts : IsLiouvilleChain d F₁ ts) : IsLiouvilleChain d F₂ ts := by
  induction ts generalizing F₁ F₂ with
  | nil => trivial
  | cons t ts ih =>
    exact ⟨hts.1.mono hF, ih (sup_le_sup_right hF _) hts.2⟩

/-- Concatenating Liouville chains produces a Liouville chain. -/
theorem IsLiouvilleChain.append {d : Derivation k E E} {F : Subfield E} {xs ys : List E}
    (hxs : IsLiouvilleChain d F xs) (hys : IsLiouvilleChain d (subfieldAdjoinList F xs) ys) :
    IsLiouvilleChain d F (xs ++ ys) := by
  induction xs generalizing F with
  | nil => exact hys
  | cons t xs ih => exact ⟨hxs.1, ih hxs.2 hys⟩

/-- For differential subfields $K \subseteq L \subseteq E$, $L$ is a *Liouville extension* of $K$
if every $d$-constant of $L$ is algebraic over $K \cap \ker(d)$ and every element of $L$ lies in
$K(t_1, \dots, t_n)$ for some Liouville chain $(t_1, \dots, t_n)$ in $L$ over $K$. -/
def IsLiouvilleSubfieldExt (d : Derivation k E E) (K L : Subfield E) : Prop :=
  K ≤ L ∧
    IsDiffSubfield d K ∧
    IsDiffSubfield d L ∧
    (∀ c ∈ L, d c = 0 → IsAlgebraic ↥(K ⊓ constantSubfield d) c) ∧
    (∀ x ∈ L, ∃ ts : List E, (∀ t ∈ ts, t ∈ L) ∧
      IsLiouvilleChain d K ts ∧ x ∈ subfieldAdjoinList K ts)

/-- Upper-tower property of Liouville extensions: if $K \subseteq L \subseteq M \subseteq E$ are
differential subfields and $M|K$ is a Liouville extension, then $M|L$ is a Liouville extension. -/
theorem IsLiouvilleSubfieldExt.tower_top {d : Derivation k E E} {K L M : Subfield E}
    (hKL : K ≤ L) (hLM : L ≤ M) (hdL : IsDiffSubfield d L)
    (hMK : IsLiouvilleSubfieldExt d K M) :
    IsLiouvilleSubfieldExt d L M := by
  refine ⟨hLM, hdL, hMK.2.2.1, ?_, ?_⟩
  · intro c hc hdc
    obtain ⟨P, hP0, hPc⟩ := hMK.2.2.2.1 c hc hdc
    have hsub : K ⊓ constantSubfield d ≤ L ⊓ constantSubfield d := inf_le_inf_right _ hKL
    let ι := Subfield.inclusion hsub
    have hι : Function.Injective ι := ι.injective
    refine ⟨P.map ι,
      fun h0 ↦ hP0 (Polynomial.map_injective ι hι (h0.trans (Polynomial.map_zero ι).symm)),
      ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    exact hPc
  · intro x hx
    obtain ⟨ts, hts_M, hchain, hx_mem⟩ := hMK.2.2.2.2 x hx
    exact ⟨ts, hts_M, hchain.mono hKL, subfieldAdjoinList_mono hKL ts hx_mem⟩

end LiouvilleExtensions

/-! ### 2. Monotonicity, ungroundedness, gaps, contractive $\psi$, and $v_A$ surjectivity -/

section GapsAndOpValuation

variable {k K : Type*} [CommRing k] [Field K] [Algebra k K]

/-- Logarithmic derivative $g^\dagger := d(g) / g$ on a differential field $(K, d)$ (`0` at `0`).
-/
def logDeriv (d : Derivation k K K) (g : K) : K :=
  d g / g

@[simp] theorem logDeriv_def (d : Derivation k K K) (g : K) :
    logDeriv d g = d g / g :=
  rfl

theorem logDeriv_inv (d : Derivation k K K) {x : K} (hx : x ≠ 0) :
    logDeriv d x⁻¹ = -logDeriv d x := by
  rw [logDeriv_def, logDeriv_def]
  have hmul := congrArg d (mul_inv_cancel₀ hx)
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, d.map_one_eq_zero] at hmul
  have hdx : x * d x⁻¹ = -(x⁻¹ * d x) := eq_neg_of_add_eq_zero_left hmul
  calc
    d x⁻¹ / x⁻¹ = (x * d x⁻¹) / (x * x⁻¹) := (mul_div_mul_left _ _ hx).symm
    _ = -(d x / x) := by
      rw [hdx, mul_inv_cancel₀ hx, div_one]
      field_simp [hx]

theorem logDeriv_mul (d : Derivation k K K) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    logDeriv d (x * y) = logDeriv d x + logDeriv d y := by
  rw [logDeriv_def, logDeriv_def, logDeriv_def, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp [hx, hy]
  ring

theorem logDeriv_div (d : Derivation k K K) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    logDeriv d (x / y) = logDeriv d x - logDeriv d y := by
  rw [div_eq_mul_inv, logDeriv_mul d hx (inv_ne_zero hy), logDeriv_inv d hy, sub_eq_add_neg]

/-- A valued differential field $(K, \mathcal{O}, d)$ is *monotone* if
$f \prec_{\mathcal{O}} 1 \implies d(f) \preceq_{\mathcal{O}} f$. -/
def IsMonotoneValued (𝒪 : ValuationSubring K) (d : Derivation k K K) : Prop :=
  ∀ f : K, AsympLT 𝒪 f 1 → AsympLE 𝒪 (d f) f

@[simp] theorem isMonotoneValued_iff {𝒪 : ValuationSubring K} {d : Derivation k K K} :
    IsMonotoneValued 𝒪 d ↔ ∀ f : K, AsympLT 𝒪 f 1 → AsympLE 𝒪 (d f) f :=
  Iff.rfl

/-- Every monotone valued differential field has small derivation. -/
theorem IsMonotoneValued.hasSmallDerivation {𝒪 : ValuationSubring K} {d : Derivation k K K}
    (hm : IsMonotoneValued 𝒪 d) : HasSmallDerivation 𝒪 d :=
  hasSmallDerivation_iff.mpr fun f hf ↦ (hm f hf).trans_asympLT hf

/-- $(K, \mathcal{O}, d)$ is *ungrounded* if it is an asymptotic field that is not grounded. -/
def IsUngrounded (𝒪 : ValuationSubring K) (d : Derivation k K K) : Prop :=
  IsAsymptoticField 𝒪 d ∧ ¬ IsGrounded 𝒪 d

@[simp] theorem isUngrounded_iff {𝒪 : ValuationSubring K} {d : Derivation k K K} :
    IsUngrounded 𝒪 d ↔ IsAsymptoticField 𝒪 d ∧ ¬ IsGrounded 𝒪 d :=
  Iff.rfl

/-- An element $g \in K^\times$ represents a *gap* in $(K, \mathcal{O}, d)$ if
$d(h) \prec_{\mathcal{O}} g$ for all nonzero $h \prec_{\mathcal{O}} 1$ and
$g \prec_{\mathcal{O}} d(f)/f$ for all nonzero $f \not\asymp_{\mathcal{O}} 1$. -/
def IsGapElement (𝒪 : ValuationSubring K) (d : Derivation k K K) (g : K) : Prop :=
  g ≠ 0 ∧
    (∀ h : K, h ≠ 0 → AsympLT 𝒪 h 1 → AsympLT 𝒪 (d h) g) ∧
    (∀ f : K, f ≠ 0 → ¬ AsympEquiv 𝒪 f 1 → AsympLT 𝒪 g (d f / f))

@[simp] theorem isGapElement_iff {𝒪 : ValuationSubring K} {d : Derivation k K K} {g : K} :
    IsGapElement 𝒪 d g ↔
      g ≠ 0 ∧
        (∀ h : K, h ≠ 0 → AsympLT 𝒪 h 1 → AsympLT 𝒪 (d h) g) ∧
        (∀ f : K, f ≠ 0 → ¬ AsympEquiv 𝒪 f 1 → AsympLT 𝒪 g (d f / f)) :=
  Iff.rfl

/-- $(K, \mathcal{O}, d)$ *has a gap* if it is asymptotic and admits a gap element $g \in K^\times$.
-/
def HasGap (𝒪 : ValuationSubring K) (d : Derivation k K K) : Prop :=
  IsAsymptoticField 𝒪 d ∧ ∃ g : K, IsGapElement 𝒪 d g

@[simp] theorem hasGap_iff {𝒪 : ValuationSubring K} {d : Derivation k K K} :
    HasGap 𝒪 d ↔ IsAsymptoticField 𝒪 d ∧ ∃ g : K, IsGapElement 𝒪 d g :=
  Iff.rfl

/-- Incompatibility of gaps and asymptotic integration: no asymptotic field has both a gap and
asymptotic integration. -/
theorem not_hasGap_and_hasAsymptoticIntegration {𝒪 : ValuationSubring K} {d : Derivation k K K}
    (hgap : HasGap 𝒪 d) : ¬ HasAsymptoticIntegration 𝒪 d := by
  intro hint_all
  rcases hasAsymptoticIntegration_iff.mp hint_all with ⟨_, hint⟩
  rcases hgap with ⟨_, g, hg0, hleft, hright⟩
  obtain ⟨h, hh1, hdh⟩ := hint g hg0
  have hh0 : h ≠ 0 := by
    rintro rfl
    rw [map_zero] at hdh
    exact hg0 (asympEquiv_zero_iff.mp hdh.symm)
  rcases lt_trichotomy (𝒪.valuation h) 1 with hlt | heq | hgt
  · have hh_lt : AsympLT 𝒪 h 1 := by rwa [asympLT_iff, map_one]
    exact (asympLT_iff.mp (hleft h hh0 hh_lt)).ne (asympEquiv_iff.mp hdh)
  · exact hh1 (by rwa [asympEquiv_iff, map_one])
  · have hg_lt : AsympLT 𝒪 g (d h / h) := hright h hh0 hh1
    have hdh_ne : d h ≠ 0 := fun h0 ↦ hg0 (asympEquiv_zero_iff.mp (h0 ▸ hdh.symm))
    have hv_dh : 0 < 𝒪.valuation (d h) := (Valuation.pos_iff 𝒪.valuation).mpr hdh_ne
    have hv_h : 0 < 𝒪.valuation h := (Valuation.pos_iff 𝒪.valuation).mpr hh0
    have hquot_lt : 𝒪.valuation (d h / h) < 𝒪.valuation (d h) := by
      rw [map_div₀, div_lt_iff₀ hv_h]
      have hm := mul_lt_mul_of_pos_left hgt hv_dh
      rwa [mul_one] at hm
    exact (asympLT_iff.mp hg_lt).not_ge (hquot_lt.le.trans (asympEquiv_iff.mp hdh).le)

/-- Contractive property of logarithmic derivatives: if $u_1, u_2 \in K^\times$ satisfy
$d(\varepsilon) \prec_{\mathcal{O}} u_1$ for every nonzero $\varepsilon \prec_{\mathcal{O}} 1$ and
$u_1 \prec_{\mathcal{O}} u_2$, then $(u_2 / u_1)^\dagger \prec_{\mathcal{O}} u_2$. -/
theorem IsAsymptoticField.logDeriv_div_asympLT {𝒪 : ValuationSubring K} {d : Derivation k K K}
    {u₁ u₂ : K} (hu₁0 : u₁ ≠ 0) (hu₁_bound : ∀ ε : K, ε ≠ 0 → AsympLT 𝒪 ε 1 → AsympLT 𝒪 (d ε) u₁)
    (h12 : AsympLT 𝒪 u₁ u₂) :
    AsympLT 𝒪 (logDeriv d (u₂ / u₁)) u₂ := by
  have hu₂0 : u₂ ≠ 0 := by rintro rfl; exact not_asympLT_zero 𝒪 u₁ h12
  set ε : K := u₁ / u₂ with hε_def
  have hε0 : ε ≠ 0 := div_ne_zero hu₁0 hu₂0
  have hv₂ : 0 < 𝒪.valuation u₂ := (Valuation.pos_iff 𝒪.valuation).mpr hu₂0
  have hv₁ : 0 < 𝒪.valuation u₁ := (Valuation.pos_iff 𝒪.valuation).mpr hu₁0
  have hε1 : AsympLT 𝒪 ε 1 := by
    rw [asympLT_iff, map_one, hε_def, map_div₀]
    exact (div_lt_one₀ hv₂).mpr (asympLT_iff.mp h12)
  have hdε : AsympLT 𝒪 (d ε) u₁ := hu₁_bound ε hε0 hε1
  have hinv_eq : u₂ / u₁ = ε⁻¹ := (inv_div u₁ u₂).symm
  rw [hinv_eq, logDeriv_inv d hε0, asympLT_neg_left, logDeriv_def, asympLT_iff, map_div₀]
  have hve : 𝒪.valuation ε = 𝒪.valuation u₁ / 𝒪.valuation u₂ := by rw [hε_def, map_div₀]
  rw [hve, div_lt_iff₀ (div_pos hv₁ hv₂)]
  calc
    𝒪.valuation (d ε) < 𝒪.valuation u₁ := asympLT_iff.mp hdε
    _ = 𝒪.valuation u₂ * (𝒪.valuation u₁ / 𝒪.valuation u₂) :=
      (mul_div_cancel₀ _ hv₂.ne').symm

/-- **Order-$1$ Surjectivity of $v_A$**: in any valued differential field $(K, \mathcal{O}, d)$ with
small derivation, for every linear differential operator $A \in K[\partial_d]$ of natural degree $1$
and every $b \in K^\times$, there exists $y \in K^\times$ such that
`gaussValOp 𝒪 (A * constOp d y) = 𝒪.valuation b`. -/
theorem HasSmallDerivation.exists_gaussValOp_mul_constOp_eq {𝒪 : ValuationSubring K}
    {d : Derivation k K K} (hsmall : HasSmallDerivation 𝒪 d)
    {A : DifferentialOperator.LinearDiffOp d} (hdeg : A.natDegree = 1) {b : K} (hb : b ≠ 0) :
    ∃ y : K, y ≠ 0 ∧ gaussValOp 𝒪 (A * DifferentialOperator.constOp d y) = 𝒪.valuation b := by
  let a₁ := TauCeti.OreExtension.coeff A 1
  let a₀ := TauCeti.OreExtension.coeff A 0
  have ha₁ : a₁ ≠ 0 := by
    have hA0 : A ≠ 0 := by rintro rfl; simp at hdeg
    have hlc : A.leadingCoeff ≠ 0 := TauCeti.OreExtension.leadingCoeff_eq_zero.not.mpr hA0
    rwa [TauCeti.OreExtension.leadingCoeff_def, hdeg] at hlc
  let s : K := -a₀ / a₁
  have hA_eq : A =
      DifferentialOperator.constOp d a₁ *
        (DifferentialOperator.derivOp d - DifferentialOperator.constOp d s) := by
    ext n
    rw [mul_sub, ← map_mul, show a₁ * s = -a₀ by dsimp [s]; field_simp [ha₁], map_neg,
      sub_neg_eq_add, TauCeti.OreExtension.coeff_add, DifferentialOperator.constOp_apply,
      DifferentialOperator.derivOp_def, ← pow_one TauCeti.OreExtension.X,
      TauCeti.OreExtension.C_mul_X_pow_eq_monomial, DifferentialOperator.constOp_apply,
      ← TauCeti.OreExtension.monomial_zero_left, TauCeti.OreExtension.coeff_monomial,
      TauCeti.OreExtension.coeff_monomial]
    rcases n with _ | _ | m
    · simp [a₀]
    · simp [a₁]
    · have hlt : A.natDegree < m + 2 := by omega
      rw [TauCeti.OreExtension.coeff_eq_zero_of_natDegree_lt hlt]
      simp
  have hval_lin : ∀ c : K,
      gaussValOp 𝒪 (DifferentialOperator.derivOp d - DifferentialOperator.constOp d c) =
        max 1 (𝒪.valuation c) := by
    intro c
    let L := DifferentialOperator.derivOp d - DifferentialOperator.constOp d c
    have hcoeff : ∀ n : ℕ, TauCeti.OreExtension.coeff L n =
        if n = 1 then 1 else if n = 0 then -c else 0 := by
      intro n
      dsimp only [L]
      rw [TauCeti.OreExtension.coeff_sub, DifferentialOperator.derivOp_def,
        DifferentialOperator.constOp_apply, ← one_mul TauCeti.OreExtension.X,
        ← TauCeti.OreExtension.C_one, ← pow_one TauCeti.OreExtension.X,
        TauCeti.OreExtension.C_mul_X_pow_eq_monomial, ← TauCeti.OreExtension.monomial_zero_left,
        TauCeti.OreExtension.coeff_monomial, TauCeti.OreExtension.coeff_monomial]
      rcases n with _ | _ | m <;> simp
    refine le_antisymm (gaussValOp_le_iff.mpr fun n ↦ ?_) (max_le ?_ ?_)
    · rw [hcoeff n]
      rcases n with _ | _ | m
      · simp
      · simp
      · simp
    · have h1 := coeff_valuation_le_gaussValOp 𝒪 L 1
      simpa [hcoeff 1] using h1
    · have h0 := coeff_valuation_le_gaussValOp 𝒪 L 0
      simpa [hcoeff 0] using h0
  have hprod : ∀ y : K, y ≠ 0 →
      (DifferentialOperator.derivOp d - DifferentialOperator.constOp d s) *
          DifferentialOperator.constOp d y =
        DifferentialOperator.constOp d y *
          (DifferentialOperator.derivOp d - DifferentialOperator.constOp d (s - d y / y)) := by
    intro y hy
    rw [sub_mul, mul_sub, DifferentialOperator.derivOp_mul_constOp, ← map_mul, ← map_mul]
    have hsy : d y - s * y = -(y * (s - d y / y)) := by field_simp [hy]; ring
    have h1 := congrArg (DifferentialOperator.constOp d) hsy
    rw [map_sub, map_neg] at h1
    calc
      DifferentialOperator.constOp d y * DifferentialOperator.derivOp d +
          DifferentialOperator.constOp d (d y) -
          DifferentialOperator.constOp d (s * y) =
        DifferentialOperator.constOp d y * DifferentialOperator.derivOp d +
          (DifferentialOperator.constOp d (d y) -
            DifferentialOperator.constOp d (s * y)) := by abel
      _ = DifferentialOperator.constOp d y * DifferentialOperator.derivOp d -
          DifferentialOperator.constOp d (y * (s - d y / y)) := by
        rw [h1]
        abel
  let b₀ : K := b / a₁
  have hb₀ : b₀ ≠ 0 := div_ne_zero hb ha₁
  let a : K := s - d b₀ / b₀
  rcases le_or_gt (𝒪.valuation a) 1 with ha_le | ha_gt
  · refine ⟨b₀, hb₀, ?_⟩
    rw [hA_eq, mul_assoc, hprod b₀ hb₀, ← mul_assoc, ← map_mul, gaussValOp_smul, hval_lin,
      show s - d b₀ / b₀ = a from rfl, max_eq_left ha_le, mul_one]
    dsimp only [b₀]
    rw [mul_div_cancel₀ _ ha₁]
  · have ha0 : a ≠ 0 := by
      intro h0
      rw [h0, map_zero] at ha_gt
      exact not_lt_of_ge zero_le ha_gt
    let y : K := b₀ / a
    have hy0 : y ≠ 0 := div_ne_zero hb₀ ha0
    refine ⟨y, hy0, ?_⟩
    have hainv_lt : AsympLT 𝒪 a⁻¹ 1 := by
      rw [asympLT_iff, map_one, map_inv₀]
      exact inv_lt_one_of_one_lt₀ ha_gt
    have hdainv_lt : 𝒪.valuation (d a⁻¹) < 1 := by
      have h := hasSmallDerivation_iff.mp hsmall a⁻¹ hainv_lt
      rwa [asympLT_iff, map_one] at h
    have hdainv_eq : d a⁻¹ = -(d a / a ^ 2) := by
      have h := logDeriv_inv d ha0
      rw [logDeriv_def, logDeriv_def] at h
      have hmul : d a⁻¹ / a⁻¹ * a⁻¹ = -(d a / a) * a⁻¹ := congrArg (· * a⁻¹) h
      field_simp [ha0] at hmul ⊢
      linear_combination hmul
    have hdaa_lt : AsympLT 𝒪 (d a / a) a := by
      rw [hdainv_eq, Valuation.map_neg, map_div₀, map_pow, sq] at hdainv_lt
      have hva : 0 < 𝒪.valuation a := (Valuation.pos_iff 𝒪.valuation).mpr ha0
      have hdiv := (div_lt_one₀ (mul_pos hva hva)).mp hdainv_lt
      rw [asympLT_iff, map_div₀]
      exact (div_lt_iff₀ hva).mpr hdiv
    have hsim : AsympSim 𝒪 a (a + d a / a) := by
      rw [asympSim_iff, show a - (a + d a / a) = -(d a / a) by ring, asympLT_neg_left]
      exact hdaa_lt
    have hs_y : s - d y / y = a + d a / a := by
      have hlog : logDeriv d y = logDeriv d b₀ - logDeriv d a := logDeriv_div d hb₀ ha0
      rw [logDeriv_def, logDeriv_def, logDeriv_def] at hlog
      rw [hlog]
      dsimp only [a]
      ring
    have hv_sy : 𝒪.valuation (s - d y / y) = 𝒪.valuation a := by
      rw [hs_y]
      exact (asympEquiv_iff.mp hsim.asympEquiv).symm
    rw [hA_eq, mul_assoc, hprod y hy0, ← mul_assoc, ← map_mul, gaussValOp_smul, hval_lin, hv_sy,
      max_eq_right ha_gt.le, map_mul, map_div₀, map_div₀]
    have hva_ne : 𝒪.valuation a ≠ 0 := (Valuation.ne_zero_iff 𝒪.valuation).mpr ha0
    have hva₁_ne : 𝒪.valuation a₁ ≠ 0 := (Valuation.ne_zero_iff 𝒪.valuation).mpr ha₁
    calc
      𝒪.valuation a₁ * (𝒪.valuation b / 𝒪.valuation a₁ / 𝒪.valuation a) * 𝒪.valuation a =
          𝒪.valuation a₁ * ((𝒪.valuation b / 𝒪.valuation a₁ / 𝒪.valuation a) * 𝒪.valuation a) :=
        mul_assoc _ _ _
      _ = 𝒪.valuation a₁ * (𝒪.valuation b / 𝒪.valuation a₁) := by
        rw [div_mul_cancel₀ _ hva_ne]
      _ = 𝒪.valuation b := mul_div_cancel₀ _ hva₁_ne

end GapsAndOpValuation

/-! ### 3. Eventual active predicates, Newton degree, $\lambda$- and $\omega$-freeness -/

section OmegaFreeAndSchwarz

variable {k K : Type*} [CommRing k] [Field K] [Algebra k K]

/-- A predicate $S(\phi)$ on active units $\phi \in K^\times$ holds *eventually* if there is an
active unit $\phi_0 \in K^\times$ such that $S(\phi)$ holds for every active unit
$\phi \preceq_{\mathcal{O}} \phi_0$. -/
def EventuallyActive (𝒪 : ValuationSubring K) (d : Derivation k K K) (S : Kˣ → Prop) : Prop :=
  ∃ φ₀ : Kˣ, IsActiveElement 𝒪 d (φ₀ : K) ∧
    ∀ φ : Kˣ, IsActiveElement 𝒪 d (φ : K) → AsympLE 𝒪 (φ : K) (φ₀ : K) → S φ

@[simp] theorem eventuallyActive_iff {𝒪 : ValuationSubring K} {d : Derivation k K K}
    {S : Kˣ → Prop} :
    EventuallyActive 𝒪 d S ↔
      ∃ φ₀ : Kˣ, IsActiveElement 𝒪 d (φ₀ : K) ∧
        ∀ φ : Kˣ, IsActiveElement 𝒪 d (φ : K) → AsympLE 𝒪 (φ : K) (φ₀ : K) → S φ :=
  Iff.rfl

/-- A differential polynomial $P \in K\{Y\}$ has *Newton degree* $n \in \mathbb{N}$ in
$(K, \mathcal{O}, d)$ if $\mathrm{ddeg}_{\mathcal{O}}(P^\phi) = n$ holds eventually for active units
$\phi \in K^\times$. -/
def HasNewtonDegree (𝒪 : ValuationSubring K) (d : Derivation k K K)
    (P : DifferentialJet.UnivariateDiffPoly K) (n : ℕ) : Prop :=
  EventuallyActive 𝒪 d fun φ ↦ domDegree 𝒪 (DifferentialJet.compConj d φ P) = n

@[simp] theorem hasNewtonDegree_iff {𝒪 : ValuationSubring K} {d : Derivation k K K}
    {P : DifferentialJet.UnivariateDiffPoly K} {n : ℕ} :
    HasNewtonDegree 𝒪 d P n ↔
      EventuallyActive 𝒪 d fun φ ↦ domDegree 𝒪 (DifferentialJet.compConj d φ P) = n :=
  Iff.rfl

/-- $(K, \mathcal{O}, d)$ is *$r$-newtonian* if every $P \in K\{Y\}$ of order $\le r$ and Newton
degree $1$ has a zero in $\mathcal{O}$. -/
def IsNewtonianUpTo (𝒪 : ValuationSubring K) (d : Derivation k K K) (r : ℕ) : Prop :=
  ∀ P : DifferentialJet.UnivariateDiffPoly K,
    DifferentialJet.jetOrder P ≤ r → HasNewtonDegree 𝒪 d P 1 →
      ∃ y ∈ 𝒪, DifferentialJet.evalDiffPoly (RingHom.id K) d y P = 0

/-- $(K, \mathcal{O}, d)$ is *newtonian* if it is $r$-newtonian for every $r \in \mathbb{N}$. -/
def IsNewtonian (𝒪 : ValuationSubring K) (d : Derivation k K K) : Prop :=
  ∀ r : ℕ, IsNewtonianUpTo 𝒪 d r

/-- $(K, \mathcal{O}, d)$ is *$r$-linearly newtonian* if every $P \in K\{Y\}$ of order $\le r$,
total degree $1$, and Newton degree $1$ has a zero in $\mathcal{O}$. -/
def IsLinearlyNewtonianUpTo (𝒪 : ValuationSubring K) (d : Derivation k K K) (r : ℕ) : Prop :=
  ∀ P : DifferentialJet.UnivariateDiffPoly K,
    DifferentialJet.jetOrder P ≤ r → MvPolynomial.totalDegree P = 1 → HasNewtonDegree 𝒪 d P 1 →
      ∃ y ∈ 𝒪, DifferentialJet.evalDiffPoly (RingHom.id K) d y P = 0

/-- $(K, \mathcal{O}, d)$ is *linearly newtonian* if it is $r$-linearly newtonian for every
$r \in \mathbb{N}$. -/
def IsLinearlyNewtonian (𝒪 : ValuationSubring K) (d : Derivation k K K) : Prop :=
  ∀ r : ℕ, IsLinearlyNewtonianUpTo 𝒪 d r

theorem IsNewtonianUpTo.isLinearlyNewtonianUpTo {𝒪 : ValuationSubring K} {d : Derivation k K K}
    {r : ℕ} (h : IsNewtonianUpTo 𝒪 d r) : IsLinearlyNewtonianUpTo 𝒪 d r :=
  fun P hord _ hndeg ↦ h P hord hndeg

theorem IsNewtonian.isLinearlyNewtonian {𝒪 : ValuationSubring K} {d : Derivation k K K}
    (h : IsNewtonian 𝒪 d) : IsLinearlyNewtonian 𝒪 d :=
  fun r ↦ (h r).isLinearlyNewtonianUpTo

/-- An $H$-asymptotic field $(K, \mathcal{O}, d)$ is *$\lambda$-free* if it is ungrounded with
$\mathcal{O} \ne \top$ and for every $\lambda \in K$ there exists $g \succ_{\mathcal{O}} 1$ with
$g^\dagger \preceq_{\mathcal{O}} \lambda + g^{\dagger\dagger}$. -/
def IsLambdaFree (𝒪 : ValuationSubring K) (d : Derivation k K K) : Prop :=
  IsHAsymptoticField 𝒪 d ∧
    ¬ IsGrounded 𝒪 d ∧
    𝒪 ≠ ⊤ ∧
    ∀ l : K, ∃ g : K, AsympLT 𝒪 1 g ∧ AsympLE 𝒪 (logDeriv d g) (l + logDeriv d (logDeriv d g))

@[simp] theorem isLambdaFree_iff {𝒪 : ValuationSubring K} {d : Derivation k K K} :
    IsLambdaFree 𝒪 d ↔
      IsHAsymptoticField 𝒪 d ∧
        ¬ IsGrounded 𝒪 d ∧
        𝒪 ≠ ⊤ ∧
        ∀ l : K, ∃ g : K, AsympLT 𝒪 1 g ∧
          AsympLE 𝒪 (logDeriv d g) (l + logDeriv d (logDeriv d g)) :=
  Iff.rfl

/-- An $H$-asymptotic field $(K, \mathcal{O}, d)$ is *$\omega$-free* if it is ungrounded with
$\mathcal{O} \ne \top$ and for every $w \in K$ there exists $g \succ_{\mathcal{O}} 1$ with
$w - \omega_d(-g^{\dagger\dagger}) \prec_{\mathcal{O}} (g^\dagger)^2$. -/
def IsOmegaFree (𝒪 : ValuationSubring K) (d : Derivation k K K) : Prop :=
  IsHAsymptoticField 𝒪 d ∧
    ¬ IsGrounded 𝒪 d ∧
    𝒪 ≠ ⊤ ∧
    ∀ w : K, ∃ g : K, AsympLT 𝒪 1 g ∧
      AsympLT 𝒪 (w - DifferentialOperator.omegaMap d (-logDeriv d (logDeriv d g)))
        (logDeriv d g ^ 2)

@[simp] theorem isOmegaFree_iff {𝒪 : ValuationSubring K} {d : Derivation k K K} :
    IsOmegaFree 𝒪 d ↔
      IsHAsymptoticField 𝒪 d ∧
        ¬ IsGrounded 𝒪 d ∧
        𝒪 ≠ ⊤ ∧
        ∀ w : K, ∃ g : K, AsympLT 𝒪 1 g ∧
          AsympLT 𝒪 (w - DifferentialOperator.omegaMap d (-logDeriv d (logDeriv d g)))
            (logDeriv d g ^ 2) :=
  Iff.rfl

/-- If $(K, \mathcal{O}, d)$ is pre-differential-valued and for every $\lambda \in K$ there exists
$g \succ_{\mathcal{O}} 1$ with $g^\dagger \preceq_{\mathcal{O}} \lambda + g^{\dagger\dagger}$, then
$\mathcal{O} \ne \top$, $(K, \mathcal{O}, d)$ is ungrounded, and $(K, \mathcal{O}, d)$ has no gap.
-/
theorem IsPreDValued.ungrounded_and_not_hasGap_of_forall_exists_logDeriv_le
    {𝒪 : ValuationSubring K} {d : Derivation k K K} (hpdv : IsPreDValued 𝒪 d)
    (hl : ∀ l : K, ∃ g : K, AsympLT 𝒪 1 g ∧
      AsympLE 𝒪 (logDeriv d g) (l + logDeriv d (logDeriv d g))) :
    𝒪 ≠ ⊤ ∧ IsUngrounded 𝒪 d ∧ ¬ HasGap 𝒪 d := by
  rcases isPreDValued_iff.mp hpdv with ⟨hasymp, hpdv_ax⟩
  have hne_top : 𝒪 ≠ ⊤ := by
    intro htop
    obtain ⟨g, hg1, _⟩ := hl 0
    have hg_mem : g ∈ 𝒪 := htop.symm ▸ ValuationSubring.mem_top g
    exact (asympLT_iff.mp hg1).not_ge
      ((𝒪.valuation_le_one_iff g).mpr hg_mem |>.trans (map_one _).symm.le)
  have hobstr : ∀ u : K, u ≠ 0 →
      (∀ ε : K, ε ≠ 0 → AsympLT 𝒪 ε 1 → AsympLT 𝒪 (d ε) u) →
      (∀ g : K, AsympLT 𝒪 1 g → AsympLE 𝒪 u (logDeriv d g)) → False := by
    intro u hu0 hu_eps hu_le
    obtain ⟨g, hg1, hgle⟩ := hl (-logDeriv d u)
    have hg0 : g ≠ 0 := by
      rintro rfl
      rw [asympLT_iff, map_zero, map_one] at hg1
      exact not_lt_of_ge zero_le hg1
    have hg_not1 : ¬ AsympEquiv 𝒪 g 1 := by
      rw [asympEquiv_iff]
      exact (asympLT_iff.mp hg1).ne'
    have hdg0 : d g ≠ 0 := hasymp.deriv_ne_zero_of_not_asympEquiv_one hg0 hg_not1
    have hug0 : logDeriv d g ≠ 0 := div_ne_zero hdg0 hg0
    have hsum : -logDeriv d u + logDeriv d (logDeriv d g) = logDeriv d (logDeriv d g / u) := by
      rw [logDeriv_div d hug0 hu0]
      ring
    rw [hsum] at hgle
    have hlt_or_eq := lt_or_eq_of_le (asympLE_iff.mp (hu_le g hg1))
    rcases hlt_or_eq with hlt | heq
    · have hlt' : AsympLT 𝒪 (logDeriv d (logDeriv d g / u)) (logDeriv d g) :=
        IsAsymptoticField.logDeriv_div_asympLT hu0 hu_eps (asympLT_iff.mpr hlt)
      exact (asympLT_iff.mp hlt').not_ge (asympLE_iff.mp hgle)
    · have hq_le1 : AsympLE 𝒪 (logDeriv d g / u) 1 := by
        rw [asympLE_iff, map_one, map_div₀, ← heq,
          div_self ((Valuation.ne_zero_iff 𝒪.valuation).mpr hu0)]
      have hginv_lt : AsympLT 𝒪 g⁻¹ 1 := by
        rw [asympLT_iff, map_one, map_inv₀]
        exact inv_lt_one_of_one_lt₀ (by rwa [asympLT_iff, map_one] at hg1)
      have hdq : AsympLT 𝒪 (d (logDeriv d g / u)) (d g⁻¹ / g⁻¹) :=
        hpdv_ax _ g⁻¹ hq_le1 (inv_ne_zero hg0) hginv_lt
      have hginv_log : d g⁻¹ / g⁻¹ = -logDeriv d g := logDeriv_inv d hg0
      rw [hginv_log, asympLT_neg_right] at hdq
      have hq_val1 : 𝒪.valuation (logDeriv d g / u) = 1 := by
        rw [map_div₀, ← heq, div_self ((Valuation.ne_zero_iff 𝒪.valuation).mpr hu0)]
      have hlt' : AsympLT 𝒪 (logDeriv d (logDeriv d g / u)) (logDeriv d g) := by
        rw [logDeriv_def, asympLT_iff, map_div₀, hq_val1, div_one]
        exact asympLT_iff.mp hdq
      exact (asympLT_iff.mp hlt').not_ge (asympLE_iff.mp hgle)
  refine ⟨hne_top, ⟨hasymp, fun hgr ↦ ?_⟩, fun ⟨_, u, hu0, hl1, hr1⟩ ↦ ?_⟩
  · rcases isGrounded_iff.mp hgr with ⟨_, f₀, hf₀, hf₀1, hf₀_min⟩
    have hdf₀ : d f₀ ≠ 0 := hasymp.deriv_ne_zero_of_not_asympEquiv_one hf₀ hf₀1
    have hu0 : d f₀ / f₀ ≠ 0 := div_ne_zero hdf₀ hf₀
    refine hobstr (d f₀ / f₀) hu0 (fun ε hε0 hε1 ↦ ?_) (fun g hg1 ↦ ?_)
    · rcases lt_trichotomy (𝒪.valuation f₀) 1 with hlt | heq | hgt
      · exact hasymp.deriv_asympLT_logDeriv hε0 hf₀ hε1 (by rwa [asympLT_iff, map_one])
      · exact (hf₀1 (by rwa [asympEquiv_iff, map_one])).elim
      · have hfinv_lt : AsympLT 𝒪 f₀⁻¹ 1 := by
          rw [asympLT_iff, map_one, map_inv₀]
          exact inv_lt_one_of_one_lt₀ hgt
        have hd := hasymp.deriv_asympLT_logDeriv hε0 (inv_ne_zero hf₀) hε1 hfinv_lt
        have hinv_log : d f₀⁻¹ / f₀⁻¹ = -(d f₀ / f₀) := logDeriv_inv d hf₀
        rwa [hinv_log, asympLT_neg_right] at hd
    · have hg0 : g ≠ 0 := by
        rintro rfl
        rw [asympLT_iff, map_zero, map_one] at hg1
        exact not_lt_of_ge zero_le hg1
      exact hf₀_min g hg0 (by rw [asympEquiv_iff]; exact (asympLT_iff.mp hg1).ne')
  · refine hobstr u hu0 hl1 (fun g hg1 ↦ ?_)
    have hg0 : g ≠ 0 := by
      rintro rfl
      rw [asympLT_iff, map_zero, map_one] at hg1
      exact not_lt_of_ge zero_le hg1
    exact (hr1 g hg0 (by rw [asympEquiv_iff]; exact (asympLT_iff.mp hg1).ne')).asympLE

/-- The $\mathcal{O}$-submodule $\mathrm{I}(K) := \{y \in K \mid \exists f \in \mathcal{O},\,
y \preceq_{\mathcal{O}} d(f)\}$ of elements bounded in valuation by derivatives of valuation-ring
elements. -/
def derivBoundSubmodule (𝒪 : ValuationSubring K) (d : Derivation k K K) : Submodule 𝒪 K where
  carrier := {y : K | ∃ f ∈ 𝒪, AsympLE 𝒪 y (d f)}
  zero_mem' := ⟨0, 𝒪.zero_mem, zero_asympLE 𝒪 (d 0)⟩
  add_mem' {y₁ y₂} hy₁ hy₂ := by
    rcases hy₁ with ⟨f₁, hf₁, h₁⟩
    rcases hy₂ with ⟨f₂, hf₂, h₂⟩
    rcases le_total (𝒪.valuation (d f₁)) (𝒪.valuation (d f₂)) with hle | hle
    · exact ⟨f₂, hf₂, (h₁.trans (asympLE_iff.mpr hle)).add h₂⟩
    · exact ⟨f₁, hf₁, h₁.add (h₂.trans (asympLE_iff.mpr hle))⟩
  smul_mem' c y hy := by
    rcases hy with ⟨f, hf, h⟩
    refine ⟨f, hf, ?_⟩
    change AsympLE 𝒪 ((c : K) * y) (d f)
    rw [asympLE_iff, map_mul]
    have hc : 𝒪.valuation (c : K) ≤ 1 := (𝒪.valuation_le_one_iff (c : K)).mpr c.2
    calc
      𝒪.valuation (c : K) * 𝒪.valuation y ≤ 1 * 𝒪.valuation (d f) :=
        mul_le_mul hc (asympLE_iff.mp h) zero_le zero_le
      _ = 𝒪.valuation (d f) := one_mul _

@[simp] theorem mem_derivBoundSubmodule_iff {𝒪 : ValuationSubring K} {d : Derivation k K K}
    {y : K} :
    y ∈ derivBoundSubmodule 𝒪 d ↔ ∃ f ∈ 𝒪, AsympLE 𝒪 y (d f) :=
  Iff.rfl

section OrderedSubsets

variable [LinearOrder K] [IsStrictOrderedRing K]

/-- The set $\Gamma(K) := \{h^\dagger \mid 1 \prec_{\mathcal{O}} h\} \subseteq K$. -/
def gammaSet (𝒪 : ValuationSubring K) (d : Derivation k K K) : Set K :=
  {x : K | ∃ h : K, AsympLT 𝒪 1 h ∧ x = logDeriv d h}

/-- The set $\Lambda(K) := \{-h^{\dagger\dagger} \mid 1 \prec_{\mathcal{O}} h\} \subseteq K$. -/
def lambdaSet (𝒪 : ValuationSubring K) (d : Derivation k K K) : Set K :=
  {x : K | ∃ h : K, AsympLT 𝒪 1 h ∧ x = -logDeriv d (logDeriv d h)}

/-- The set $\Delta(K) := \{-d(h)^\dagger \mid 0 \ne h \prec_{\mathcal{O}} 1\} \subseteq K$. -/
def deltaSet (𝒪 : ValuationSubring K) (d : Derivation k K K) : Set K :=
  {x : K | ∃ h : K, h ≠ 0 ∧ AsympLT 𝒪 h 1 ∧ x = -logDeriv d (d h)}

/-- An $H$-field $(K, \mathcal{O}, d)$ is *Schwarz closed* if it is Liouville closed,
$\omega_d(K)$ is downward closed (`IsLowerSet`), and $K = \omega_d(K) \cup \sigma_d(K^\times)$. -/
def IsSchwarzClosedHField (𝒪 : ValuationSubring K) (d : Derivation k K K) : Prop :=
  IsLiouvilleClosedHField 𝒪 d ∧
    IsLowerSet (Set.range (DifferentialOperator.omegaMap d)) ∧
    ∀ x : K,
      x ∈ Set.range (DifferentialOperator.omegaMap d) ∨
        ∃ y : Kˣ, DifferentialOperator.sigmaMap d y = x

omit [IsStrictOrderedRing K] in
@[simp] theorem isSchwarzClosedHField_iff {𝒪 : ValuationSubring K} {d : Derivation k K K} :
    IsSchwarzClosedHField 𝒪 d ↔
      IsLiouvilleClosedHField 𝒪 d ∧
        IsLowerSet (Set.range (DifferentialOperator.omegaMap d)) ∧
        ∀ x : K,
          x ∈ Set.range (DifferentialOperator.omegaMap d) ∨
            ∃ y : Kˣ, DifferentialOperator.sigmaMap d y = x :=
  Iff.rfl

/-- In any $H$-field, $\Gamma(K) \subseteq K^{>0}$. -/
theorem IsHField.gammaSet_subset_Ioi_zero {𝒪 : ValuationSubring K} {d : Derivation k K K}
    (hH : IsHField 𝒪 d) : gammaSet 𝒪 d ⊆ Set.Ioi 0 := by
  rcases isHField_iff.mp hH with ⟨_, _, _, hpos_deriv⟩
  rintro x ⟨h, hh1, rfl⟩
  have hh0 : h ≠ 0 := by
    rintro rfl
    rw [asympLT_iff, map_zero, map_one] at hh1
    exact not_lt_of_ge zero_le hh1
  have habs_val : 1 < 𝒪.valuation |h| := by
    have hv : 𝒪.valuation |h| = 𝒪.valuation h := by
      rcases abs_cases h with ⟨heq, -⟩ | ⟨heq, -⟩ <;> simp [heq]
    rw [hv]
    exact by rwa [asympLT_iff, map_one] at hh1
  have hlog_abs : logDeriv d |h| = logDeriv d h := by
    rcases abs_cases h with ⟨heq, -⟩ | ⟨heq, -⟩
    · rw [heq]
    · rw [heq, logDeriv_def, logDeriv_def, map_neg, neg_div_neg_eq]
  rw [Set.mem_Ioi, ← hlog_abs, logDeriv_def]
  exact div_pos (hpos_deriv |h| (abs_pos.mpr hh0) habs_val) (abs_pos.mpr hh0)

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- In any asymptotic field,
$\Delta(K) = \{-g^{\dagger\dagger} + g^\dagger \mid 1 \prec_{\mathcal{O}} g\}$. -/
theorem IsAsymptoticField.deltaSet_eq {𝒪 : ValuationSubring K} {d : Derivation k K K}
    (hasymp : IsAsymptoticField 𝒪 d) :
    deltaSet 𝒪 d =
      {x : K | ∃ g : K, AsympLT 𝒪 1 g ∧ x = -logDeriv d (logDeriv d g) + logDeriv d g} := by
  have hlog_neg : ∀ z : K, logDeriv d (-z) = logDeriv d z := fun z ↦ by
    rw [logDeriv_def, logDeriv_def, map_neg, neg_div_neg_eq]
  ext x
  constructor
  · rintro ⟨h, hh0, hh1, rfl⟩
    let g := h⁻¹
    have hg0 : g ≠ 0 := inv_ne_zero hh0
    have hg1 : AsympLT 𝒪 1 g := by
      rw [asympLT_iff, map_one, map_inv₀]
      have hvh : 0 < 𝒪.valuation h := (Valuation.pos_iff 𝒪.valuation).mpr hh0
      exact (one_lt_inv_iff₀).mpr ⟨hvh, by rwa [asympLT_iff, map_one] at hh1⟩
    have hdg0 : d g ≠ 0 := hasymp.deriv_ne_zero_of_not_asympEquiv_one hg0
      (by rw [asympEquiv_iff]; exact (asympLT_iff.mp hg1).ne')
    have hug0 : logDeriv d g ≠ 0 := div_ne_zero hdg0 hg0
    have hdh_eq : d h = -(logDeriv d g / g) := by
      have hi : h = g⁻¹ := (inv_inv h).symm
      rw [hi]
      have hl := logDeriv_inv d hg0
      rw [logDeriv_def d g⁻¹] at hl
      have hm : d g⁻¹ / g⁻¹ * g⁻¹ = -logDeriv d g * g⁻¹ := congrArg (· * g⁻¹) hl
      field_simp [hg0] at hm ⊢
      linear_combination hm
    refine ⟨g, hg1, ?_⟩
    rw [hdh_eq, hlog_neg, logDeriv_div d hug0 hg0]
    ring
  · rintro ⟨g, hg1, rfl⟩
    have hg0 : g ≠ 0 := by
      rintro rfl
      rw [asympLT_iff, map_zero, map_one] at hg1
      exact not_lt_of_ge zero_le hg1
    let h := g⁻¹
    have hh0 : h ≠ 0 := inv_ne_zero hg0
    have hh1 : AsympLT 𝒪 h 1 := by
      rw [asympLT_iff, map_one, map_inv₀]
      exact inv_lt_one_of_one_lt₀ (by rwa [asympLT_iff, map_one] at hg1)
    have hdg0 : d g ≠ 0 := hasymp.deriv_ne_zero_of_not_asympEquiv_one hg0
      (by rw [asympEquiv_iff]; exact (asympLT_iff.mp hg1).ne')
    have hug0 : logDeriv d g ≠ 0 := div_ne_zero hdg0 hg0
    have hdh_eq : d g⁻¹ = -(logDeriv d g / g) := by
      have hl := logDeriv_inv d hg0
      rw [logDeriv_def d g⁻¹] at hl
      have hm : d g⁻¹ / g⁻¹ * g⁻¹ = -logDeriv d g * g⁻¹ := congrArg (· * g⁻¹) hl
      field_simp [hg0] at hm ⊢
      linear_combination hm
    refine ⟨h, hh0, hh1, ?_⟩
    dsimp only [h]
    rw [hdh_eq, hlog_neg, logDeriv_div d hug0 hg0]
    ring

/-- Strict separation $\Lambda(K) < \Delta(K)$ in any $H$-field $(K, \mathcal{O}, d)$. -/
theorem IsHField.lambdaSet_lt_deltaSet {𝒪 : ValuationSubring K} {d : Derivation k K K}
    (hH : IsHField 𝒪 d) {a b : K} (ha : a ∈ lambdaSet 𝒪 d) (hb : b ∈ deltaSet 𝒪 d) :
    a < b := by
  have hconv : 𝒪.IsOrderConvex := (isHField_iff.mp hH).1
  have hpdv_ax := (isPreDValued_iff.mp hH.isDValued.isPreDValued).2
  rcases ha with ⟨g₁, hg₁1, rfl⟩
  rw [hH.isAsymptoticField.deltaSet_eq] at hb
  rcases hb with ⟨g₂, hg₂1, rfl⟩
  let u₁ := logDeriv d g₁
  let u₂ := logDeriv d g₂
  have hu₁_pos : 0 < u₁ := hH.gammaSet_subset_Ioi_zero ⟨g₁, hg₁1, rfl⟩
  have hu₂_pos : 0 < u₂ := hH.gammaSet_subset_Ioi_zero ⟨g₂, hg₂1, rfl⟩
  suffices hlt : logDeriv d (u₂ / u₁) < u₂ by
    have hdiv : logDeriv d (u₂ / u₁) = logDeriv d u₂ - logDeriv d u₁ :=
      logDeriv_div d hu₂_pos.ne' hu₁_pos.ne'
    dsimp only [u₁, u₂] at hlt hdiv
    linarith
  have q_pos : 0 < u₂ / u₁ := div_pos hu₂_pos hu₁_pos
  rcases lt_trichotomy (𝒪.valuation u₂) (𝒪.valuation u₁) with hlt | heq | hgt
  · have hq_lt1 : AsympLT 𝒪 (u₂ / u₁) 1 := by
      rw [asympLT_iff, map_one, map_div₀]
      exact (div_lt_one₀ ((Valuation.pos_iff 𝒪.valuation).mpr hu₁_pos.ne')).mpr hlt
    have hd_neg : d (u₂ / u₁) < 0 := hH.deriv_neg_of_pos_asympLT_one q_pos hq_lt1
    have hlog_neg : logDeriv d (u₂ / u₁) < 0 := div_neg_of_neg_of_pos hd_neg q_pos
    exact hlog_neg.trans hu₂_pos
  · have hq_val1 : 𝒪.valuation (u₂ / u₁) = 1 := by
      rw [map_div₀, heq, div_self ((Valuation.ne_zero_iff 𝒪.valuation).mpr hu₁_pos.ne')]
    have hg₂0 : g₂ ≠ 0 := by
      rintro rfl
      rw [asympLT_iff, map_zero, map_one] at hg₂1
      exact not_lt_of_ge zero_le hg₂1
    have hg₂inv_lt : AsympLT 𝒪 g₂⁻¹ 1 := by
      rw [asympLT_iff, map_one, map_inv₀]
      exact inv_lt_one_of_one_lt₀ (by rwa [asympLT_iff, map_one] at hg₂1)
    have hdq : AsympLT 𝒪 (d (u₂ / u₁)) (d g₂⁻¹ / g₂⁻¹) :=
      hpdv_ax _ g₂⁻¹
        (by rw [asympLE_iff, map_one, hq_val1]) (inv_ne_zero hg₂0) hg₂inv_lt
    have hinv_log : d g₂⁻¹ / g₂⁻¹ = -u₂ := logDeriv_inv d hg₂0
    rw [hinv_log, asympLT_neg_right] at hdq
    have hlog_lt : AsympLT 𝒪 (logDeriv d (u₂ / u₁) / u₂) 1 := by
      rw [logDeriv_def, asympLT_iff, map_one, map_div₀, map_div₀, hq_val1, div_one]
      exact (div_lt_one₀ ((Valuation.pos_iff 𝒪.valuation).mpr hu₂_pos.ne')).mpr
        (asympLT_iff.mp hdq)
    rcases asympLT_one_iff.mp hlog_lt with ⟨_, hm⟩
    have habs := hconv.abs_lt_one_of_mem_maximalIdeal hm
    have hlt_abs : logDeriv d (u₂ / u₁) / u₂ < 1 := (lt_of_abs_lt habs)
    exact (div_lt_one hu₂_pos).mp hlt_abs
  · have hg₁0 : g₁ ≠ 0 := by
      rintro rfl
      rw [asympLT_iff, map_zero, map_one] at hg₁1
      exact not_lt_of_ge zero_le hg₁1
    have hg₁inv_lt : AsympLT 𝒪 g₁⁻¹ 1 := by
      rw [asympLT_iff, map_one, map_inv₀]
      exact inv_lt_one_of_one_lt₀ (by rwa [asympLT_iff, map_one] at hg₁1)
    have hu₁_bound : ∀ ε : K, ε ≠ 0 → AsympLT 𝒪 ε 1 → AsympLT 𝒪 (d ε) u₁ := by
      intro ε hε0 hε1
      have hd := hH.isAsymptoticField.deriv_asympLT_logDeriv hε0 (inv_ne_zero hg₁0) hε1 hg₁inv_lt
      have hinv_log : d g₁⁻¹ / g₁⁻¹ = -u₁ := logDeriv_inv d hg₁0
      rwa [hinv_log, asympLT_neg_right] at hd
    have hd_lt : AsympLT 𝒪 (logDeriv d (u₂ / u₁)) u₂ :=
      IsAsymptoticField.logDeriv_div_asympLT hu₁_pos.ne' hu₁_bound (asympLT_iff.mpr hgt)
    have hlog_lt : AsympLT 𝒪 (logDeriv d (u₂ / u₁) / u₂) 1 := by
      rw [asympLT_iff, map_one, map_div₀]
      exact (div_lt_one₀ ((Valuation.pos_iff 𝒪.valuation).mpr hu₂_pos.ne')).mpr
        (asympLT_iff.mp hd_lt)
    rcases asympLT_one_iff.mp hlog_lt with ⟨_, hm⟩
    have habs := hconv.abs_lt_one_of_mem_maximalIdeal hm
    exact (div_lt_one hu₂_pos).mp (lt_of_abs_lt habs)

end OrderedSubsets

end OmegaFreeAndSchwarz

end AsymptoticValuedField
