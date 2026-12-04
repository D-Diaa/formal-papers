/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.SpecialHolonomy.G2Algebra

/-!
# Higher-Degree $G_2$ Form Decompositions and $L : \Lambda^5_7 \xrightarrow{\sim} \Lambda^4_7$

Companion to `PaperLib.Geometry.SpecialHolonomy.G2Algebra`, establishing the pointwise
irreducible $G_2$-module splittings in degrees $3, 4$, and $5$ on `EuclideanSpace ℝ (Fin 7)`
together with the $G_2$-equivariant bundle isomorphism $L : \Lambda^5_7 \xrightarrow{\sim}
\Lambda^4_7$, its explicit inverse, its exact scaling relation on $Spin(7)$-reduction torsion
forms, and concrete `[Nontrivial]` separation witnesses.

## Main declarations

- Degree-$3$ orthogonal splitting $\Lambda^3 = \Lambda^3_1 \oplus \Lambda^3_7 \oplus \Lambda^3_{27}$
  (`finrank = 1, 7, 27`, sum `35`):
  - `SpecialHolonomy.g2LambdaThree1`, `SpecialHolonomy.g2LambdaThree7`,
    `SpecialHolonomy.g2LambdaThree27`, and membership characterizations.
  - `SpecialHolonomy.g2OneToThree7`: explicit linear equivalence $\Lambda^1 \simeq \Lambda^3_7$
    with inverse $\gamma \mapsto -\frac{1}{4}\star(\gamma \wedge \varphi_0)$.
  - `SpecialHolonomy.projG2Three1`, `SpecialHolonomy.projG2Three7`,
    `SpecialHolonomy.projG2Three27`: mutually orthogonal, self-adjoint idempotent projectors
    summing to the identity.
  - `SpecialHolonomy.disjoint_g2LambdaThree1_g2LambdaThree7`,
    `SpecialHolonomy.isCompl_sup_g2LambdaThree1_g2LambdaThree7_g2LambdaThree27`.
- Hodge-dual decompositions in degrees $4$ and $5$:
  - `SpecialHolonomy.g2LambdaFour1`, `SpecialHolonomy.g2LambdaFour7`,
    `SpecialHolonomy.g2LambdaFour27` (`finrank = 1, 7, 27`), `SpecialHolonomy.g2LambdaFive7`,
    `SpecialHolonomy.g2LambdaFive14` (`finrank = 7, 14`), with pairwise orthogonality,
    direct-sum splittings, explicit wedge characterizations, and the Hodge-star equivalence
    `SpecialHolonomy.g2LambdaThree27EquivFour27`.
- The isomorphism $L : \Lambda^5_7 \xrightarrow{\sim} \Lambda^4_7$:
  - `SpecialHolonomy.g2MapL`, `SpecialHolonomy.g2MapLInv`, `SpecialHolonomy.g2MapLEquiv`:
    $L(\eta) = \star((\star\eta) \wedge \star\varphi_0) \wedge \varphi_0$, with explicit inverse
    $L^{-1}(\xi) = -\frac{1}{12} \star((\star\xi) \wedge \varphi_0) \wedge \star\varphi_0$.
  - `SpecialHolonomy.g2MapL_wedge_stdG2DualForm`:
    $L(\gamma \wedge \star\varphi_0) = 3(\gamma \wedge \varphi_0)$.
  - `SpecialHolonomy.g2MapL_wedge_stdG2Form_of_mem_g2LambdaTwo7`:
    $L(\beta \wedge \varphi_0) = 2\star(\beta \wedge \star\varphi_0) \wedge \varphi_0$ for
    $\beta \in \Lambda^2_7$.
  - `SpecialHolonomy.g2MapL_torsion_relation` and
    `SpecialHolonomy.g2MapL_torsion_unscaled_coeff_ne`: exact pointwise torsion scaling identity
    $L(T^5_7) = 4 c\, T^4_7$ ($c = s^{4/3}$) and sharpness counterexample refuting the unscaled
    coefficient `4` on $L(7 T^5_7)$.
- Concrete `[Nontrivial]` separation witnesses:
  `SpecialHolonomy.stdG2Three7Witness`, `SpecialHolonomy.stdG2Three27Witness`,
  `SpecialHolonomy.nontrivial_g2LambdaDecompSubmodules`, and `Nontrivial` instances for all
  eight submodules in degrees $3, 4$, and $5$.
-/

public section

noncomputable section

open Module exteriorPower TauCeti Set
open scoped InnerProductSpace

namespace SpecialHolonomy

local notation "V₇" => EuclideanSpace ℝ (Fin 7)
local notation "Ω[" k "]" => (EuclideanSpace ℝ (Fin 7)) [⋀^Fin k]→L[ℝ] ℝ

local notation "⋆₆₁" => stdOrientation7.formHodgeStar (by simp : 6 + 1 = finrank ℝ V₇)
local notation "⋆₂₅" => stdOrientation7.formHodgeStar (by simp : 2 + 5 = finrank ℝ V₇)
local notation "⋆₅₂" => stdOrientation7.formHodgeStar (by simp : 5 + 2 = finrank ℝ V₇)
local notation "⋆₃₄" => stdOrientation7.formHodgeStar (by simp : 3 + 4 = finrank ℝ V₇)
local notation "⋆₄₃" => stdOrientation7.formHodgeStar (by simp : 4 + 3 = finrank ℝ V₇)

private lemma finrank_v7 : finrank ℝ V₇ = 7 := Fact.out

private lemma finrank_forms (k : ℕ) : finrank ℝ Ω[k] = (7 : ℕ).choose k := by
  rw [← (alternatingFormEquiv V₇ k).finrank_eq, exteriorPower.finrank_eq, finrank_v7]

private lemma wedge_zero_left {k l : ℕ} (ψ : Ω[l]) : (0 : Ω[k]).wedge ψ = 0 := by
  rw [← zero_smul ℝ (0 : Ω[k]), ContinuousAlternatingMap.wedge_smul_left, zero_smul]

private lemma wedge_zero_right {k l : ℕ} (φ : Ω[k]) : φ.wedge (0 : Ω[l]) = 0 := by
  rw [← zero_smul ℝ (0 : Ω[l]), ContinuousAlternatingMap.wedge_smul_right, zero_smul]

private lemma wedge_neg_left {k l : ℕ} (φ : Ω[k]) (ψ : Ω[l]) : (-φ).wedge ψ = -(φ.wedge ψ) := by
  apply eq_neg_of_add_eq_zero_left
  rw [← ContinuousAlternatingMap.wedge_add_left, neg_add_cancel, wedge_zero_left]

private lemma wedge_neg_right {k l : ℕ} (φ : Ω[k]) (ψ : Ω[l]) : φ.wedge (-ψ) = -(φ.wedge ψ) := by
  apply eq_neg_of_add_eq_zero_left
  rw [← ContinuousAlternatingMap.wedge_add_right, neg_add_cancel, wedge_zero_right]

private lemma wedge_sub_left {k l : ℕ} (φ₁ φ₂ : Ω[k]) (ψ : Ω[l]) :
    (φ₁ - φ₂).wedge ψ = φ₁.wedge ψ - φ₂.wedge ψ := by
  rw [sub_eq_add_neg, ContinuousAlternatingMap.wedge_add_left, wedge_neg_left, ← sub_eq_add_neg]

private lemma wedge_sub_right {k l : ℕ} (φ : Ω[k]) (ψ₁ ψ₂ : Ω[l]) :
    φ.wedge (ψ₁ - ψ₂) = φ.wedge ψ₁ - φ.wedge ψ₂ := by
  rw [sub_eq_add_neg, ContinuousAlternatingMap.wedge_add_right, wedge_neg_right, ← sub_eq_add_neg]

private lemma comp_fin3 (a b c : Fin 7) :
    stdBasis7 ∘ ![a, b, c] = ![stdBasis7 a, stdBasis7 b, stdBasis7 c] := by
  funext r; fin_cases r <;> rfl

/-! ### Orthogonal decomposition of $\Lambda^3(\mathbb{R}^7)$ -/

/-- The $1$-dimensional $G_2$-module $\Lambda^3_1(\mathbb{R}^7) = \mathbb{R} \cdot \varphi_0$. -/
def g2LambdaThree1 : Submodule ℝ Ω[3] := Submodule.span ℝ {stdG2Form}

/-- Definitional unfolding of `g2LambdaThree1`. -/
theorem g2LambdaThree1_def : g2LambdaThree1 = Submodule.span ℝ {stdG2Form} :=
  g2LambdaThree1.eq_def

/-- Membership characterization for `g2LambdaThree1`. -/
theorem mem_g2LambdaThree1_iff {γ : Ω[3]} :
    γ ∈ g2LambdaThree1 ↔ ∃ c : ℝ, c • stdG2Form = γ := by
  rw [g2LambdaThree1_def, Submodule.mem_span_singleton]

/-- The $7$-dimensional $G_2$-module
$\Lambda^3_7(\mathbb{R}^7) = \mathrm{im}(\alpha \mapsto \star(\alpha \wedge \varphi_0))$. -/
def g2LambdaThree7 : Submodule ℝ Ω[3] := LinearMap.range g2OneToThree7Map

/-- Definitional unfolding of `g2LambdaThree7`. -/
theorem g2LambdaThree7_def : g2LambdaThree7 = LinearMap.range g2OneToThree7Map :=
  g2LambdaThree7.eq_def

/-- Membership characterization for `g2LambdaThree7`. -/
theorem mem_g2LambdaThree7_iff {γ : Ω[3]} :
    γ ∈ g2LambdaThree7 ↔ ∃ α : Ω[1], ⋆₄₃ (α.wedge stdG2Form) = γ := by
  rw [g2LambdaThree7_def, LinearMap.mem_range]
  simp only [g2OneToThree7Map_apply]

/-- The $27$-dimensional $G_2$-module
$\Lambda^3_{27}(\mathbb{R}^7) = \{\gamma \in \Lambda^3 \mid \gamma \wedge \varphi_0 = 0
\text{ and } \gamma \wedge \star\varphi_0 = 0\}$. -/
def g2LambdaThree27 : Submodule ℝ Ω[3] where
  carrier := {γ | γ.wedge stdG2Form = 0 ∧ γ.wedge stdG2DualForm = 0}
  zero_mem' := ⟨wedge_zero_left _, wedge_zero_left _⟩
  add_mem' {γ₁ γ₂} h₁ h₂ := by
    simp only [Set.mem_ofPred_eq, ContinuousAlternatingMap.wedge_add_left, h₁.1, h₂.1, h₁.2, h₂.2,
      add_zero, and_self]
  smul_mem' c {γ} h := by
    simp only [Set.mem_ofPred_eq, ContinuousAlternatingMap.wedge_smul_left, h.1, h.2, smul_zero,
      and_self]

/-- Membership characterization for `g2LambdaThree27`. -/
@[simp, grind =]
theorem mem_g2LambdaThree27_iff {γ : Ω[3]} :
    γ ∈ g2LambdaThree27 ↔ γ.wedge stdG2Form = 0 ∧ γ.wedge stdG2DualForm = 0 := Iff.rfl

/-- Explicit linear equivalence `Λ¹(ℝ⁷) ≃ₗ[ℝ] Λ³_7(ℝ⁷)` via `α ↦ ⋆(α ∧ φ₀)` with inverse
`γ ↦ -(1 / 4) • ⋆(γ ∧ φ₀)`. -/
def g2OneToThree7 : Ω[1] ≃ₗ[ℝ] g2LambdaThree7 :=
  LinearEquiv.ofLinearMap
    { toFun := fun α ↦ ⟨g2OneToThree7Map α, ⟨α, rfl⟩⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add g2OneToThree7Map _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul g2OneToThree7Map _ _) }
    ((1 / 4 : ℝ) • (g2ThreeToOneMap.comp g2LambdaThree7.subtype))
    (LinearMap.ext fun ⟨γ, α, hα⟩ ↦ Subtype.ext <| by
      subst hα
      change g2OneToThree7Map ((1 / 4 : ℝ) • g2ThreeToOneMap (g2OneToThree7Map α)) =
        g2OneToThree7Map α
      rw [g2ThreeToOneMap_comp_g2OneToThree7Map, smul_smul]; norm_num)
    (LinearMap.ext fun α ↦ by
      change (1 / 4 : ℝ) • g2ThreeToOneMap (g2OneToThree7Map α) = α
      rw [g2ThreeToOneMap_comp_g2OneToThree7Map]; module)

@[simp, grind =]
theorem g2OneToThree7_apply (α : Ω[1]) :
    (g2OneToThree7 α : Ω[3]) = ⋆₄₃ (α.wedge stdG2Form) := by
  change g2OneToThree7Map α = _
  rw [g2OneToThree7Map_apply]

@[simp, grind =]
theorem g2OneToThree7_symm_apply (γ : g2LambdaThree7) :
    g2OneToThree7.symm γ = -(1 / 4 : ℝ) • ⋆₆₁ ((γ : Ω[3]).wedge stdG2Form) := by
  change (1 / 4 : ℝ) • g2ThreeToOneMap (γ : Ω[3]) = _
  rw [g2ThreeToOneMap_apply, smul_neg, ← neg_smul]

/-- Every element of `g2LambdaThree7` is orthogonal to `stdG2Form`. -/
theorem inner_g2OneToThree7Map_stdG2Form (α : Ω[1]) :
    alternatingFormInner V₇ 3 (g2OneToThree7Map α) stdG2Form = 0 := by
  rw [inner_g2OneToThree7Map_eq]
  have h0 : g2ThreeToOneMap stdG2Form = 0 := by
    rw [g2ThreeToOneMap_apply, stdG2Form_wedge_stdG2Form, map_zero, neg_zero]
  rw [h0, map_zero]

/-- Orthogonal projector onto $\Lambda^3_1$: `γ ↦ ((1 / 7) * ⟨γ, φ₀⟩) • φ₀`. -/
def projG2Three1 : Ω[3] →ₗ[ℝ] Ω[3] where
  toFun γ := ((1 / 7 : ℝ) * alternatingFormInner V₇ 3 γ stdG2Form) • stdG2Form
  map_add' _ _ := by simp [mul_add, add_smul]
  map_smul' _ _ := by simp [smul_eq_mul, smul_smul]; congr 1; ring

/-- Evaluation of `projG2Three1` (kept off `@[simp]` for `simpNF` compatibility with
`projG2Three1_idem` and cross-projector lemmas). -/
@[grind =]
theorem projG2Three1_apply (γ : Ω[3]) :
    projG2Three1 γ = ((1 / 7 : ℝ) * alternatingFormInner V₇ 3 γ stdG2Form) • stdG2Form := by rfl

/-- Orthogonal projector onto $\Lambda^3_7$: `γ ↦ -(1 / 4) • ⋆(⋆(γ ∧ φ₀) ∧ φ₀)`. -/
def projG2Three7 : Ω[3] →ₗ[ℝ] Ω[3] :=
  (1 / 4 : ℝ) • (g2OneToThree7Map.comp g2ThreeToOneMap)

/-- Evaluation of `projG2Three7` (kept off `@[simp]` for `simpNF` compatibility). -/
@[grind =]
theorem projG2Three7_apply (γ : Ω[3]) :
    projG2Three7 γ = -(1 / 4 : ℝ) • ⋆₄₃ ((⋆₆₁ (γ.wedge stdG2Form)).wedge stdG2Form) := by
  change (1 / 4 : ℝ) • g2OneToThree7Map (g2ThreeToOneMap γ) = _
  rw [g2ThreeToOneMap_apply, g2OneToThree7Map_apply, wedge_neg_left, map_neg, smul_neg, ← neg_smul]

/-- Orthogonal projector onto $\Lambda^3_{27}$: `γ ↦ γ - projG2Three1 γ - projG2Three7 γ`. -/
def projG2Three27 : Ω[3] →ₗ[ℝ] Ω[3] := LinearMap.id - projG2Three1 - projG2Three7

/-- Evaluation of `projG2Three27` (kept off `@[simp]` for `simpNF` compatibility). -/
@[grind =]
theorem projG2Three27_apply (γ : Ω[3]) :
    projG2Three27 γ = γ - projG2Three1 γ - projG2Three7 γ := by rfl

/-- Resolution of the identity on $\Lambda^3$: the three projectors sum to `id`. -/
theorem projG2Three1_add_projG2Three7_add_projG2Three27 (γ : Ω[3]) :
    projG2Three1 γ + projG2Three7 γ + projG2Three27 γ = γ := by
  rw [projG2Three27_apply]; module

/-- The image of `projG2Three1` lies in `g2LambdaThree1`. -/
theorem projG2Three1_mem (γ : Ω[3]) : projG2Three1 γ ∈ g2LambdaThree1 :=
  mem_g2LambdaThree1_iff.2 ⟨_, rfl⟩

/-- The image of `projG2Three7` lies in `g2LambdaThree7`. -/
theorem projG2Three7_mem (γ : Ω[3]) : projG2Three7 γ ∈ g2LambdaThree7 := by
  rw [g2LambdaThree7_def]
  exact ⟨(1 / 4 : ℝ) • g2ThreeToOneMap γ, by rw [map_smul]; rfl⟩

/-- Wedging `projG2Three7 γ` with `φ₀` recovers `γ ∧ φ₀`. -/
theorem projG2Three7_wedge_stdG2Form (γ : Ω[3]) :
    (projG2Three7 γ).wedge stdG2Form = γ.wedge stdG2Form := by
  rw [projG2Three7_apply, ContinuousAlternatingMap.wedge_smul_left]
  set α := ⋆₆₁ (γ.wedge stdG2Form)
  have h := formHodgeStar_one_eq_neg_quarter_wedge_stdG2Form α
  rw [← h, formHodgeStar_invol (by simp) (by simp)]

/-- The image of `projG2Three27` lies in `g2LambdaThree27`. -/
theorem projG2Three27_mem (γ : Ω[3]) : projG2Three27 γ ∈ g2LambdaThree27 := by
  rw [mem_g2LambdaThree27_iff, wedge_stdG2DualForm_eq_zero_iff]
  constructor
  · rw [projG2Three27_apply, wedge_sub_left, wedge_sub_left, projG2Three1_apply,
      ContinuousAlternatingMap.wedge_smul_left, stdG2Form_wedge_stdG2Form, smul_zero, sub_zero,
      projG2Three7_wedge_stdG2Form, sub_self]
  · rw [projG2Three27_apply, map_sub, map_sub, LinearMap.sub_apply, LinearMap.sub_apply,
      projG2Three1_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      alternatingFormInner_stdG2Form_self]
    obtain ⟨α, hα⟩ := (g2LambdaThree7_def ▸ projG2Three7_mem γ)
    rw [← hα, inner_g2OneToThree7Map_stdG2Form]; ring

@[simp, grind =]
theorem projG2Three1_idem (γ : Ω[3]) : projG2Three1 (projG2Three1 γ) = projG2Three1 γ := by
  rw [projG2Three1_apply, projG2Three1_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    alternatingFormInner_stdG2Form_self]; congr 1; ring

@[simp, grind =]
theorem projG2Three7_idem (γ : Ω[3]) : projG2Three7 (projG2Three7 γ) = projG2Three7 γ := by
  rw [projG2Three7_apply (projG2Three7 γ), projG2Three7_wedge_stdG2Form, ← projG2Three7_apply]

@[simp, grind =]
theorem projG2Three1_projG2Three7 (γ : Ω[3]) : projG2Three1 (projG2Three7 γ) = 0 := by
  obtain ⟨α, hα⟩ := (g2LambdaThree7_def ▸ projG2Three7_mem γ)
  rw [projG2Three1_apply, ← hα, inner_g2OneToThree7Map_stdG2Form, mul_zero, zero_smul]

@[simp, grind =]
theorem projG2Three7_projG2Three1 (γ : Ω[3]) : projG2Three7 (projG2Three1 γ) = 0 := by
  rw [projG2Three7_apply, projG2Three1_apply, ContinuousAlternatingMap.wedge_smul_left,
    stdG2Form_wedge_stdG2Form, smul_zero, map_zero, wedge_zero_left, map_zero, smul_zero]

@[simp, grind =]
theorem projG2Three1_projG2Three27 (γ : Ω[3]) : projG2Three1 (projG2Three27 γ) = 0 := by
  rw [projG2Three1_apply, (wedge_stdG2DualForm_eq_zero_iff _).1 (projG2Three27_mem γ).2,
    mul_zero, zero_smul]

@[simp, grind =]
theorem projG2Three7_projG2Three27 (γ : Ω[3]) : projG2Three7 (projG2Three27 γ) = 0 := by
  rw [projG2Three7_apply, (projG2Three27_mem γ).1, map_zero, wedge_zero_left, map_zero, smul_zero]

@[simp, grind =]
theorem projG2Three27_projG2Three1 (γ : Ω[3]) : projG2Three27 (projG2Three1 γ) = 0 := by
  rw [projG2Three27_apply, projG2Three1_idem, projG2Three7_projG2Three1, sub_self, sub_zero]

@[simp, grind =]
theorem projG2Three27_projG2Three7 (γ : Ω[3]) : projG2Three27 (projG2Three7 γ) = 0 := by
  rw [projG2Three27_apply, projG2Three1_projG2Three7, projG2Three7_idem, sub_zero, sub_self]

@[simp, grind =]
theorem projG2Three27_idem (γ : Ω[3]) : projG2Three27 (projG2Three27 γ) = projG2Three27 γ := by
  rw [projG2Three27_apply, projG2Three1_projG2Three27, projG2Three7_projG2Three27, sub_zero,
    sub_zero]

/-- `projG2Three1` fixes every element of `g2LambdaThree1`. -/
theorem projG2Three1_eq_self_of_mem {γ : Ω[3]} (hγ : γ ∈ g2LambdaThree1) :
    projG2Three1 γ = γ := by
  obtain ⟨c, rfl⟩ := mem_g2LambdaThree1_iff.1 hγ
  rw [projG2Three1_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    alternatingFormInner_stdG2Form_self]
  congr 1; ring

/-- `projG2Three7` fixes every element of `g2LambdaThree7`. -/
theorem projG2Three7_eq_self_of_mem {γ : Ω[3]} (hγ : γ ∈ g2LambdaThree7) :
    projG2Three7 γ = γ := by
  obtain ⟨α, rfl⟩ := (g2LambdaThree7_def ▸ hγ)
  change (1 / 4 : ℝ) • g2OneToThree7Map (g2ThreeToOneMap (g2OneToThree7Map α)) = _
  rw [g2ThreeToOneMap_comp_g2OneToThree7Map, map_smul, smul_smul]; norm_num

/-- `projG2Three27` fixes every element of `g2LambdaThree27`. -/
theorem projG2Three27_eq_self_of_mem {γ : Ω[3]} (hγ : γ ∈ g2LambdaThree27) :
    projG2Three27 γ = γ := by
  have h1 : projG2Three1 γ = 0 := by
    rw [projG2Three1_apply, (wedge_stdG2DualForm_eq_zero_iff _).1 hγ.2, mul_zero, zero_smul]
  have h7 : projG2Three7 γ = 0 := by
    rw [projG2Three7_apply, hγ.1, map_zero, wedge_zero_left, map_zero, smul_zero]
  rw [projG2Three27_apply, h1, h7, sub_zero, sub_zero]

/-- `projG2Three1` is self-adjoint with respect to `alternatingFormInner`. -/
theorem projG2Three1_selfAdjoint (α β : Ω[3]) :
    alternatingFormInner V₇ 3 (projG2Three1 α) β =
      alternatingFormInner V₇ 3 α (projG2Three1 β) := by
  rw [projG2Three1_apply, projG2Three1_apply, map_smul, LinearMap.smul_apply, map_smul,
    smul_eq_mul, smul_eq_mul, alternatingFormInner_comm stdG2Form β]
  ring

/-- `projG2Three7` is self-adjoint with respect to `alternatingFormInner`. -/
theorem projG2Three7_selfAdjoint (α β : Ω[3]) :
    alternatingFormInner V₇ 3 (projG2Three7 α) β =
      alternatingFormInner V₇ 3 α (projG2Three7 β) := by
  change alternatingFormInner V₇ 3 ((1 / 4 : ℝ) • g2OneToThree7Map (g2ThreeToOneMap α)) β =
    alternatingFormInner V₇ 3 α ((1 / 4 : ℝ) • g2OneToThree7Map (g2ThreeToOneMap β))
  rw [map_smul, LinearMap.smul_apply, map_smul, smul_eq_mul, smul_eq_mul,
    inner_g2OneToThree7Map_eq, alternatingFormInner_comm α, inner_g2OneToThree7Map_eq,
    alternatingFormInner_comm]

/-- `projG2Three27` is self-adjoint with respect to `alternatingFormInner`. -/
theorem projG2Three27_selfAdjoint (α β : Ω[3]) :
    alternatingFormInner V₇ 3 (projG2Three27 α) β =
      alternatingFormInner V₇ 3 α (projG2Three27 β) := by
  rw [projG2Three27_apply, projG2Three27_apply, map_sub, map_sub, LinearMap.sub_apply,
    LinearMap.sub_apply, map_sub, map_sub, projG2Three1_selfAdjoint, projG2Three7_selfAdjoint]

/-- Pairwise orthogonality: $\Lambda^3_1 \perp \Lambda^3_7$. -/
theorem alternatingFormInner_eq_zero_of_mem_g2LambdaThree1_of_mem_g2LambdaThree7
    {γ₁ γ₇ : Ω[3]} (h₁ : γ₁ ∈ g2LambdaThree1) (h₇ : γ₇ ∈ g2LambdaThree7) :
    alternatingFormInner V₇ 3 γ₁ γ₇ = 0 := by
  obtain ⟨c, rfl⟩ := mem_g2LambdaThree1_iff.1 h₁
  obtain ⟨α, rfl⟩ := (g2LambdaThree7_def ▸ h₇)
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul, alternatingFormInner_comm,
    inner_g2OneToThree7Map_stdG2Form, mul_zero]

/-- Pairwise orthogonality: $\Lambda^3_1 \perp \Lambda^3_{27}$. -/
theorem alternatingFormInner_eq_zero_of_mem_g2LambdaThree1_of_mem_g2LambdaThree27
    {γ₁ γ₂₇ : Ω[3]} (h₁ : γ₁ ∈ g2LambdaThree1) (h₂₇ : γ₂₇ ∈ g2LambdaThree27) :
    alternatingFormInner V₇ 3 γ₁ γ₂₇ = 0 := by
  obtain ⟨c, rfl⟩ := mem_g2LambdaThree1_iff.1 h₁
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul, alternatingFormInner_comm,
    (wedge_stdG2DualForm_eq_zero_iff _).1 h₂₇.2, mul_zero]

/-- Pairwise orthogonality: $\Lambda^3_7 \perp \Lambda^3_{27}$. -/
theorem alternatingFormInner_eq_zero_of_mem_g2LambdaThree7_of_mem_g2LambdaThree27
    {γ₇ γ₂₇ : Ω[3]} (h₇ : γ₇ ∈ g2LambdaThree7) (h₂₇ : γ₂₇ ∈ g2LambdaThree27) :
    alternatingFormInner V₇ 3 γ₇ γ₂₇ = 0 := by
  obtain ⟨α, rfl⟩ := (g2LambdaThree7_def ▸ h₇)
  rw [inner_g2OneToThree7Map_eq]
  have h0 : g2ThreeToOneMap γ₂₇ = 0 := by
    rw [g2ThreeToOneMap_apply, h₂₇.1, map_zero, neg_zero]
  rw [h0, map_zero]

@[simp, grind =]
theorem finrank_g2LambdaThree1 : finrank ℝ g2LambdaThree1 = 1 := by
  rw [g2LambdaThree1_def]
  exact finrank_span_singleton stdG2Form_ne_zero

@[simp, grind =]
theorem finrank_g2LambdaThree7 : finrank ℝ g2LambdaThree7 = 7 := by
  rw [← g2OneToThree7.finrank_eq, finrank_forms 1]; decide

/-- `g2LambdaThree1` and `g2LambdaThree7` are disjoint. -/
theorem disjoint_g2LambdaThree1_g2LambdaThree7 : Disjoint g2LambdaThree1 g2LambdaThree7 := by
  rw [disjoint_iff, Submodule.eq_bot_iff]; intro γ ⟨h1, h7⟩
  exact alternatingFormInner_self_eq_zero.1
    (alternatingFormInner_eq_zero_of_mem_g2LambdaThree1_of_mem_g2LambdaThree7 h1 h7)

/-- Complementary direct-sum splitting
$\Lambda^3(\mathbb{R}^7) = (\Lambda^3_1 \oplus \Lambda^3_7) \oplus \Lambda^3_{27}$. -/
theorem isCompl_sup_g2LambdaThree1_g2LambdaThree7_g2LambdaThree27 :
    IsCompl (g2LambdaThree1 ⊔ g2LambdaThree7) g2LambdaThree27 := by
  refine ⟨?_, ?_⟩
  · rw [disjoint_iff, Submodule.eq_bot_iff]; intro γ ⟨h17, h27⟩
    obtain ⟨γ₁, h₁, γ₇, h₇, rfl⟩ := Submodule.mem_sup.1 h17
    have horth : alternatingFormInner V₇ 3 (γ₁ + γ₇) (γ₁ + γ₇) = 0 := by
      rw [map_add, alternatingFormInner_comm (γ₁ + γ₇),
        alternatingFormInner_eq_zero_of_mem_g2LambdaThree1_of_mem_g2LambdaThree27 h₁ h27,
        alternatingFormInner_comm (γ₁ + γ₇),
        alternatingFormInner_eq_zero_of_mem_g2LambdaThree7_of_mem_g2LambdaThree27 h₇ h27, add_zero]
    exact alternatingFormInner_self_eq_zero.1 horth
  · rw [codisjoint_iff, eq_top_iff]; intro γ _
    rw [← projG2Three1_add_projG2Three7_add_projG2Three27 γ]
    exact Submodule.add_mem_sup
      (Submodule.add_mem_sup (projG2Three1_mem γ) (projG2Three7_mem γ)) (projG2Three27_mem γ)

@[simp, grind =]
theorem finrank_g2LambdaThree27 : finrank ℝ g2LambdaThree27 = 27 := by
  have h1 := Submodule.finrank_add_eq_of_isCompl
    isCompl_sup_g2LambdaThree1_g2LambdaThree7_g2LambdaThree27
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq g2LambdaThree1 g2LambdaThree7
  rw [disjoint_iff.1 disjoint_g2LambdaThree1_g2LambdaThree7, finrank_bot, add_zero,
    finrank_g2LambdaThree1, finrank_g2LambdaThree7] at h2
  rw [h2, finrank_forms 3] at h1
  have h35 : (7 : ℕ).choose 3 = 35 := by decide
  omega

/-- Dimension check: `1 + 7 + 27 = 35 = finrank ℝ Ω[3]`. -/
theorem finrank_g2LambdaThree_sum :
    finrank ℝ g2LambdaThree1 + finrank ℝ g2LambdaThree7 + finrank ℝ g2LambdaThree27 =
      finrank ℝ Ω[3] := by
  rw [finrank_g2LambdaThree1, finrank_g2LambdaThree7, finrank_g2LambdaThree27, finrank_forms 3]
  decide

/-! ### Hodge-dual submodules in degrees 4 and 5 -/

/-- The $1$-dimensional $G_2$-module $\Lambda^4_1(\mathbb{R}^7) = \star\Lambda^3_1$. -/
def g2LambdaFour1 : Submodule ℝ Ω[4] := g2LambdaThree1.map (⋆₃₄).toLinearMap

/-- Definitional unfolding of `g2LambdaFour1`. -/
theorem g2LambdaFour1_def : g2LambdaFour1 = g2LambdaThree1.map (⋆₃₄).toLinearMap :=
  g2LambdaFour1.eq_def

/-- The $7$-dimensional $G_2$-module $\Lambda^4_7(\mathbb{R}^7) = \star\Lambda^3_7$. -/
def g2LambdaFour7 : Submodule ℝ Ω[4] := g2LambdaThree7.map (⋆₃₄).toLinearMap

/-- Definitional unfolding of `g2LambdaFour7`. -/
theorem g2LambdaFour7_def : g2LambdaFour7 = g2LambdaThree7.map (⋆₃₄).toLinearMap :=
  g2LambdaFour7.eq_def

/-- The $27$-dimensional $G_2$-module $\Lambda^4_{27}(\mathbb{R}^7) = \star\Lambda^3_{27}$. -/
def g2LambdaFour27 : Submodule ℝ Ω[4] := g2LambdaThree27.map (⋆₃₄).toLinearMap

/-- Definitional unfolding of `g2LambdaFour27`. -/
theorem g2LambdaFour27_def : g2LambdaFour27 = g2LambdaThree27.map (⋆₃₄).toLinearMap :=
  g2LambdaFour27.eq_def

/-- The $7$-dimensional $G_2$-module $\Lambda^5_7(\mathbb{R}^7) = \star\Lambda^2_7$. -/
def g2LambdaFive7 : Submodule ℝ Ω[5] := g2LambdaTwo7.map (⋆₂₅).toLinearMap

/-- Definitional unfolding of `g2LambdaFive7`. -/
theorem g2LambdaFive7_def : g2LambdaFive7 = g2LambdaTwo7.map (⋆₂₅).toLinearMap :=
  g2LambdaFive7.eq_def

/-- The $14$-dimensional $G_2$-module $\Lambda^5_{14}(\mathbb{R}^7) = \star\Lambda^2_{14}$. -/
def g2LambdaFive14 : Submodule ℝ Ω[5] := g2LambdaTwo14.map (⋆₂₅).toLinearMap

/-- Definitional unfolding of `g2LambdaFive14`. -/
theorem g2LambdaFive14_def : g2LambdaFive14 = g2LambdaTwo14.map (⋆₂₅).toLinearMap :=
  g2LambdaFive14.eq_def

@[simp, grind =]
theorem finrank_g2LambdaFour1 : finrank ℝ g2LambdaFour1 = 1 := by
  rw [g2LambdaFour1_def, LinearEquiv.finrank_map_eq, finrank_g2LambdaThree1]

@[simp, grind =]
theorem finrank_g2LambdaFour7 : finrank ℝ g2LambdaFour7 = 7 := by
  rw [g2LambdaFour7_def, LinearEquiv.finrank_map_eq, finrank_g2LambdaThree7]

@[simp, grind =]
theorem finrank_g2LambdaFour27 : finrank ℝ g2LambdaFour27 = 27 := by
  rw [g2LambdaFour27_def, LinearEquiv.finrank_map_eq, finrank_g2LambdaThree27]

@[simp, grind =]
theorem finrank_g2LambdaFive7 : finrank ℝ g2LambdaFive7 = 7 := by
  rw [g2LambdaFive7_def, LinearEquiv.finrank_map_eq, finrank_g2LambdaTwo7]

@[simp, grind =]
theorem finrank_g2LambdaFive14 : finrank ℝ g2LambdaFive14 = 14 := by
  rw [g2LambdaFive14_def, LinearEquiv.finrank_map_eq, finrank_g2LambdaTwo14]

/-- Characterization of $\Lambda^4_1$: `ξ ∈ g2LambdaFour1 ↔ ∃ c : ℝ, c • ⋆φ₀ = ξ`. -/
theorem mem_g2LambdaFour1_iff {ξ : Ω[4]} :
    ξ ∈ g2LambdaFour1 ↔ ∃ c : ℝ, c • stdG2DualForm = ξ := by
  rw [g2LambdaFour1_def, Submodule.mem_map]
  constructor
  · rintro ⟨γ, hγ, rfl⟩
    obtain ⟨c, rfl⟩ := mem_g2LambdaThree1_iff.1 hγ
    exact ⟨c, by rw [LinearEquiv.coe_coe, map_smul, ← stdG2DualForm_def]⟩
  · rintro ⟨c, rfl⟩
    exact ⟨c • stdG2Form, mem_g2LambdaThree1_iff.2 ⟨c, rfl⟩,
      by rw [LinearEquiv.coe_coe, map_smul, ← stdG2DualForm_def]⟩

/-- Characterization of $\Lambda^4_7$: `ξ ∈ g2LambdaFour7 ↔ ∃ α : Λ¹, α ∧ φ₀ = ξ`. -/
theorem mem_g2LambdaFour7_iff {ξ : Ω[4]} :
    ξ ∈ g2LambdaFour7 ↔ ∃ α : Ω[1], α.wedge stdG2Form = ξ := by
  rw [g2LambdaFour7_def, Submodule.mem_map]
  constructor
  · rintro ⟨γ, hγ, rfl⟩
    obtain ⟨α, rfl⟩ := mem_g2LambdaThree7_iff.1 hγ
    exact ⟨α, by
      rw [LinearEquiv.coe_coe]
      exact (formHodgeStar_invol (by simp) (by simp) (α.wedge stdG2Form)).symm⟩
  · rintro ⟨α, rfl⟩
    exact ⟨g2OneToThree7Map α, mem_g2LambdaThree7_iff.2 ⟨α, (g2OneToThree7Map_apply α).symm⟩, by
      rw [LinearEquiv.coe_coe, g2OneToThree7Map_apply]
      exact formHodgeStar_invol (by simp) (by simp) _⟩

/-- Characterization of $\Lambda^4_{27}$: `ξ ∈ g2LambdaFour27 ↔ ⋆ξ ∈ g2LambdaThree27`. -/
@[simp, grind =]
theorem mem_g2LambdaFour27_iff {ξ : Ω[4]} :
    ξ ∈ g2LambdaFour27 ↔ ⋆₄₃ ξ ∈ g2LambdaThree27 := by
  rw [g2LambdaFour27_def, Submodule.mem_map]
  constructor
  · rintro ⟨γ, hγ, rfl⟩
    rw [LinearEquiv.coe_coe, formHodgeStar_invol (by simp) (by simp)]
    exact hγ
  · intro h
    exact ⟨⋆₄₃ ξ, h, by
      rw [LinearEquiv.coe_coe]
      exact formHodgeStar_invol (by simp) (by simp) ξ⟩

/-- Explicit Hodge-star linear equivalence `g2LambdaThree27 ≃ₗ[ℝ] g2LambdaFour27`. -/
def g2LambdaThree27EquivFour27 : g2LambdaThree27 ≃ₗ[ℝ] g2LambdaFour27 :=
  LinearEquiv.ofLinearMap
    { toFun := fun γ ↦ ⟨⋆₃₄ γ.1, by rw [g2LambdaFour27_def]; exact ⟨γ.1, γ.2, rfl⟩⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add (⋆₃₄) _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul (⋆₃₄) _ _) }
    { toFun := fun ξ ↦ ⟨⋆₄₃ ξ.1, mem_g2LambdaFour27_iff.1 ξ.2⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add (⋆₄₃) _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul (⋆₄₃) _ _) }
    (LinearMap.ext fun ξ ↦ Subtype.ext <| formHodgeStar_invol (by simp) (by simp) ξ.1)
    (LinearMap.ext fun γ ↦ Subtype.ext <| formHodgeStar_invol (by simp) (by simp) γ.1)

@[simp, grind =]
theorem g2LambdaThree27EquivFour27_apply (γ : g2LambdaThree27) :
    (g2LambdaThree27EquivFour27 γ : Ω[4]) = ⋆₃₄ γ.1 := by rfl

@[simp, grind =]
theorem g2LambdaThree27EquivFour27_symm_apply (ξ : g2LambdaFour27) :
    (g2LambdaThree27EquivFour27.symm ξ : Ω[3]) = ⋆₄₃ ξ.1 := by rfl

/-- Degree check for the torsion component $\tau_3$: the Hodge star maps degree `3` to degree `4`
(`7 - 3 = 4`), whereas applying it to a `4`-form yields a `3`-form (`7 - 4 = 3 ≠ 4`), so in
`dφ = τ₀ ⋆φ + 3 τ₁ ∧ φ + ⋆τ₃` the torsion term `τ₃` belongs to `g2LambdaThree27`, not
`g2LambdaFour27`. -/
theorem hodgeStar_degree_three_erratum :
    7 - 3 = 4 ∧ 7 - 4 ≠ 4 ∧ finrank ℝ g2LambdaThree27 = 27 ∧ finrank ℝ g2LambdaFour27 = 27 := by
  exact ⟨rfl, by decide, finrank_g2LambdaThree27, finrank_g2LambdaFour27⟩

/-- Pairwise orthogonality in degree `4`: $\Lambda^4_1 \perp \Lambda^4_7$. -/
theorem alternatingFormInner_eq_zero_of_mem_g2LambdaFour1_of_mem_g2LambdaFour7
    {ξ₁ ξ₇ : Ω[4]} (h₁ : ξ₁ ∈ g2LambdaFour1) (h₇ : ξ₇ ∈ g2LambdaFour7) :
    alternatingFormInner V₇ 4 ξ₁ ξ₇ = 0 := by
  obtain ⟨γ₁, hγ₁, rfl⟩ := g2LambdaFour1_def ▸ h₁
  obtain ⟨γ₇, hγ₇, rfl⟩ := g2LambdaFour7_def ▸ h₇
  rw [LinearEquiv.coe_coe, Orientation.alternatingFormInner_formHodgeStar]
  exact alternatingFormInner_eq_zero_of_mem_g2LambdaThree1_of_mem_g2LambdaThree7 hγ₁ hγ₇

/-- Pairwise orthogonality in degree `4`: $\Lambda^4_1 \perp \Lambda^4_{27}$. -/
theorem alternatingFormInner_eq_zero_of_mem_g2LambdaFour1_of_mem_g2LambdaFour27
    {ξ₁ ξ₂₇ : Ω[4]} (h₁ : ξ₁ ∈ g2LambdaFour1) (h₂₇ : ξ₂₇ ∈ g2LambdaFour27) :
    alternatingFormInner V₇ 4 ξ₁ ξ₂₇ = 0 := by
  obtain ⟨γ₁, hγ₁, rfl⟩ := g2LambdaFour1_def ▸ h₁
  obtain ⟨γ₂₇, hγ₂₇, rfl⟩ := g2LambdaFour27_def ▸ h₂₇
  rw [LinearEquiv.coe_coe, Orientation.alternatingFormInner_formHodgeStar]
  exact alternatingFormInner_eq_zero_of_mem_g2LambdaThree1_of_mem_g2LambdaThree27 hγ₁ hγ₂₇

/-- Pairwise orthogonality in degree `4`: $\Lambda^4_7 \perp \Lambda^4_{27}$. -/
theorem alternatingFormInner_eq_zero_of_mem_g2LambdaFour7_of_mem_g2LambdaFour27
    {ξ₇ ξ₂₇ : Ω[4]} (h₇ : ξ₇ ∈ g2LambdaFour7) (h₂₇ : ξ₂₇ ∈ g2LambdaFour27) :
    alternatingFormInner V₇ 4 ξ₇ ξ₂₇ = 0 := by
  obtain ⟨γ₇, hγ₇, rfl⟩ := g2LambdaFour7_def ▸ h₇
  obtain ⟨γ₂₇, hγ₂₇, rfl⟩ := g2LambdaFour27_def ▸ h₂₇
  rw [LinearEquiv.coe_coe, Orientation.alternatingFormInner_formHodgeStar]
  exact alternatingFormInner_eq_zero_of_mem_g2LambdaThree7_of_mem_g2LambdaThree27 hγ₇ hγ₂₇

/-- `g2LambdaFour1` and `g2LambdaFour7` are disjoint. -/
theorem disjoint_g2LambdaFour1_g2LambdaFour7 : Disjoint g2LambdaFour1 g2LambdaFour7 := by
  rw [disjoint_iff, Submodule.eq_bot_iff]; intro ξ ⟨h1, h7⟩
  exact alternatingFormInner_self_eq_zero.1
    (alternatingFormInner_eq_zero_of_mem_g2LambdaFour1_of_mem_g2LambdaFour7 h1 h7)

/-- Complementary direct-sum splitting
$\Lambda^4(\mathbb{R}^7) = (\Lambda^4_1 \oplus \Lambda^4_7) \oplus \Lambda^4_{27}$. -/
theorem isCompl_sup_g2LambdaFour1_g2LambdaFour7_g2LambdaFour27 :
    IsCompl (g2LambdaFour1 ⊔ g2LambdaFour7) g2LambdaFour27 := by
  refine ⟨?_, ?_⟩
  · rw [disjoint_iff, Submodule.eq_bot_iff]; intro ξ ⟨h17, h27⟩
    obtain ⟨ξ₁, h₁, ξ₇, h₇, rfl⟩ := Submodule.mem_sup.1 h17
    have horth : alternatingFormInner V₇ 4 (ξ₁ + ξ₇) (ξ₁ + ξ₇) = 0 := by
      rw [map_add, alternatingFormInner_comm (ξ₁ + ξ₇),
        alternatingFormInner_eq_zero_of_mem_g2LambdaFour1_of_mem_g2LambdaFour27 h₁ h27,
        alternatingFormInner_comm (ξ₁ + ξ₇),
        alternatingFormInner_eq_zero_of_mem_g2LambdaFour7_of_mem_g2LambdaFour27 h₇ h27, add_zero]
    exact alternatingFormInner_self_eq_zero.1 horth
  · rw [codisjoint_iff, eq_top_iff]; intro ξ _
    obtain ⟨γ, rfl⟩ := (⋆₃₄).surjective ξ
    rw [← projG2Three1_add_projG2Three7_add_projG2Three27 γ, map_add, map_add]
    exact Submodule.add_mem_sup
      (Submodule.add_mem_sup
        (g2LambdaFour1_def ▸ ⟨projG2Three1 γ, projG2Three1_mem γ, rfl⟩)
        (g2LambdaFour7_def ▸ ⟨projG2Three7 γ, projG2Three7_mem γ, rfl⟩))
      (g2LambdaFour27_def ▸ ⟨projG2Three27 γ, projG2Three27_mem γ, rfl⟩)

/-- Characterization of $\Lambda^5_7$: `η ∈ g2LambdaFive7 ↔ ∃ α : Λ¹, α ∧ ⋆φ₀ = η`. -/
theorem mem_g2LambdaFive7_iff {η : Ω[5]} :
    η ∈ g2LambdaFive7 ↔ ∃ α : Ω[1], α.wedge stdG2DualForm = η := by
  rw [g2LambdaFive7_def, Submodule.mem_map]
  constructor
  · rintro ⟨β, hβ, rfl⟩
    let α : Ω[1] := g2OneToTwo7.symm ⟨β, hβ⟩
    refine ⟨α, ?_⟩
    have hβeq : (g2OneToTwo7 α : Ω[2]) = β :=
      congrArg Subtype.val (g2OneToTwo7.apply_symm_apply ⟨β, hβ⟩)
    rw [g2OneToTwo7_apply] at hβeq; rw [LinearEquiv.coe_coe, ← hβeq]
    exact (formHodgeStar_invol (by simp) (by simp) (α.wedge stdG2DualForm)).symm
  · rintro ⟨α, rfl⟩
    refine ⟨(g2OneToTwo7 α : Ω[2]), (g2OneToTwo7 α).2, ?_⟩
    rw [LinearEquiv.coe_coe, g2OneToTwo7_apply]
    exact formHodgeStar_invol (by simp) (by simp) _

/-- Characterization of $\Lambda^5_7$ via $\varphi_0$:
`η ∈ g2LambdaFive7 ↔ ∃ β ∈ g2LambdaTwo7, β ∧ φ₀ = η`. -/
theorem mem_g2LambdaFive7_iff_wedge_stdG2Form {η : Ω[5]} :
    η ∈ g2LambdaFive7 ↔ ∃ β ∈ g2LambdaTwo7, β.wedge stdG2Form = η := by
  rw [g2LambdaFive7_def, Submodule.mem_map]
  constructor
  · rintro ⟨β, hβ, rfl⟩
    refine ⟨(1 / 2 : ℝ) • β, Submodule.smul_mem _ _ hβ, ?_⟩
    have h := congrArg (⋆₂₅) (mem_g2LambdaTwo7_iff.1 hβ)
    rw [g2WedgeStarTwo_apply, formHodgeStar_invol (by simp) (by simp), map_smul] at h
    rw [ContinuousAlternatingMap.wedge_smul_left, h, smul_smul]; norm_num
  · rintro ⟨β, hβ, rfl⟩
    have h := congrArg (⋆₂₅) (mem_g2LambdaTwo7_iff.1 hβ)
    rw [g2WedgeStarTwo_apply, formHodgeStar_invol (by simp) (by simp), map_smul] at h
    exact ⟨(2 : ℝ) • β, Submodule.smul_mem _ _ hβ, by
      rw [LinearEquiv.coe_coe, map_smul, ← h]⟩

/-- Characterization of $\Lambda^5_{14}$: `η ∈ g2LambdaFive14 ↔ (⋆η) ∧ ⋆φ₀ = 0`. -/
@[simp, grind =]
theorem mem_g2LambdaFive14_iff {η : Ω[5]} :
    η ∈ g2LambdaFive14 ↔ (⋆₅₂ η).wedge stdG2DualForm = 0 := by
  rw [g2LambdaFive14_def, Submodule.mem_map]
  constructor
  · rintro ⟨β, hβ, rfl⟩
    rw [LinearEquiv.coe_coe, formHodgeStar_invol (by simp) (by simp)]
    exact (isG2InstantonForm_def β).1 ((isG2InstantonForm_iff_mem_g2LambdaTwo14 β).2 hβ)
  · intro h
    refine ⟨⋆₅₂ η, (isG2InstantonForm_iff_mem_g2LambdaTwo14 _).1
      ((isG2InstantonForm_def _).2 h), ?_⟩
    rw [LinearEquiv.coe_coe]
    exact formHodgeStar_invol (by simp) (by simp) η

/-- Characterization of $\Lambda^5_{14}$ via $\varphi_0$:
`η ∈ g2LambdaFive14 ↔ ∃ β ∈ g2LambdaTwo14, β ∧ φ₀ = η`. -/
theorem mem_g2LambdaFive14_iff_wedge_stdG2Form {η : Ω[5]} :
    η ∈ g2LambdaFive14 ↔ ∃ β ∈ g2LambdaTwo14, β.wedge stdG2Form = η := by
  rw [g2LambdaFive14_def, Submodule.mem_map]
  constructor
  · rintro ⟨β, hβ, rfl⟩
    refine ⟨-β, Submodule.neg_mem _ hβ, ?_⟩
    have h := congrArg (⋆₂₅) (mem_g2LambdaTwo14_iff.1 hβ)
    rw [g2WedgeStarTwo_apply, formHodgeStar_invol (by simp) (by simp), map_neg] at h
    rw [wedge_neg_left, h, neg_neg]; rfl
  · rintro ⟨β, hβ, rfl⟩
    have h := congrArg (⋆₂₅) (mem_g2LambdaTwo14_iff.1 hβ)
    rw [g2WedgeStarTwo_apply, formHodgeStar_invol (by simp) (by simp), map_neg] at h
    exact ⟨-β, Submodule.neg_mem _ hβ, by rw [LinearEquiv.coe_coe, map_neg, ← h]⟩

/-- Pairwise orthogonality in degree `5`: $\Lambda^5_7 \perp \Lambda^5_{14}$. -/
theorem alternatingFormInner_eq_zero_of_mem_g2LambdaFive7_of_mem_g2LambdaFive14
    {η₇ η₁₄ : Ω[5]} (h₇ : η₇ ∈ g2LambdaFive7) (h₁₄ : η₁₄ ∈ g2LambdaFive14) :
    alternatingFormInner V₇ 5 η₇ η₁₄ = 0 := by
  obtain ⟨β₇, hβ₇, rfl⟩ := g2LambdaFive7_def ▸ h₇
  obtain ⟨β₁₄, hβ₁₄, rfl⟩ := g2LambdaFive14_def ▸ h₁₄
  rw [LinearEquiv.coe_coe, Orientation.alternatingFormInner_formHodgeStar]
  exact alternatingFormInner_eq_zero_of_mem_g2LambdaTwo7_of_mem_g2LambdaTwo14 hβ₇ hβ₁₄

/-- Complementary direct-sum splitting $\Lambda^5 = \Lambda^5_7 \oplus \Lambda^5_{14}$. -/
theorem isCompl_g2LambdaFive7_g2LambdaFive14 : IsCompl g2LambdaFive7 g2LambdaFive14 := by
  refine ⟨?_, ?_⟩
  · rw [disjoint_iff, Submodule.eq_bot_iff]
    intro η ⟨h7, h14⟩
    exact alternatingFormInner_self_eq_zero.1
      (alternatingFormInner_eq_zero_of_mem_g2LambdaFive7_of_mem_g2LambdaFive14 h7 h14)
  · rw [codisjoint_iff, eq_top_iff]; intro η _
    obtain ⟨β, rfl⟩ := (⋆₂₅).surjective η
    rw [← projG2Two7_add_projG2Two14 β, map_add]
    exact Submodule.add_mem_sup
      (g2LambdaFive7_def ▸ ⟨projG2Two7 β, projG2Two7_mem β, rfl⟩)
      (g2LambdaFive14_def ▸ ⟨projG2Two14 β, projG2Two14_mem β, rfl⟩)

/-! ### The isomorphism $L : \Lambda^5_7 \xrightarrow{\sim} \Lambda^4_7$ -/

/-- The $G_2$-equivariant linear map `L : Λ⁵ → Λ⁴`, `η ↦ (⋆((⋆η) ∧ ⋆φ₀)) ∧ φ₀`. -/
def g2MapL : Ω[5] →ₗ[ℝ] Ω[4] where
  toFun η := (⋆₆₁ ((⋆₅₂ η).wedge stdG2DualForm)).wedge stdG2Form
  map_add' _ _ := by
    simp only [map_add, ContinuousAlternatingMap.wedge_add_left]
  map_smul' _ _ := by
    simp only [map_smul, ContinuousAlternatingMap.wedge_smul_left, RingHom.id_apply]

/-- Evaluation of `g2MapL` (kept off `@[simp]` to avoid `simpNF` rewriting on algebraic lemmas). -/
@[grind =]
theorem g2MapL_apply (η : Ω[5]) :
    g2MapL η = (⋆₆₁ ((⋆₅₂ η).wedge stdG2DualForm)).wedge stdG2Form := by rfl

/-- The image of `g2MapL` lies in `g2LambdaFour7`. -/
theorem g2MapL_mem_g2LambdaFour7 (η : Ω[5]) : g2MapL η ∈ g2LambdaFour7 :=
  mem_g2LambdaFour7_iff.2 ⟨_, rfl⟩

/-- `g2MapL` vanishes on `g2LambdaFive14`. -/
theorem g2MapL_eq_zero_of_mem_g2LambdaFive14 {η : Ω[5]} (hη : η ∈ g2LambdaFive14) :
    g2MapL η = 0 := by
  rw [g2MapL_apply, mem_g2LambdaFive14_iff.1 hη, map_zero, wedge_zero_left]

/-- Exact action of `g2MapL` on `γ ∧ ⋆φ₀`: `g2MapL (γ ∧ ⋆φ₀) = 3 • (γ ∧ φ₀)`. -/
theorem g2MapL_wedge_stdG2DualForm (γ : Ω[1]) :
    g2MapL (γ.wedge stdG2DualForm) = (3 : ℝ) • (γ.wedge stdG2Form) := by
  rw [g2MapL_apply, ← g2OneToTwoMap_apply, ← g2TwoToOneMap_apply,
    g2TwoToOneMap_comp_g2OneToTwoMap, ContinuousAlternatingMap.wedge_smul_left]

/-- Exact action of `g2MapL` on `β ∧ φ₀` for `β ∈ Λ²_7`:
`g2MapL (β ∧ φ₀) = 2 • (⋆(β ∧ ⋆φ₀) ∧ φ₀)`. -/
theorem g2MapL_wedge_stdG2Form_of_mem_g2LambdaTwo7 {β : Ω[2]} (hβ : β ∈ g2LambdaTwo7) :
    g2MapL (β.wedge stdG2Form) = (2 : ℝ) • (⋆₆₁ (β.wedge stdG2DualForm)).wedge stdG2Form := by
  rw [g2MapL_apply]
  have h := mem_g2LambdaTwo7_iff.1 hβ
  rw [g2WedgeStarTwo_apply] at h
  rw [h, ContinuousAlternatingMap.wedge_smul_left, map_smul,
    ContinuousAlternatingMap.wedge_smul_left]

/-- Exact action of `g2MapL` on `β ∧ φ₀` for `β ∈ Λ²_{14}`: it vanishes identically. -/
theorem g2MapL_wedge_stdG2Form_of_mem_g2LambdaTwo14 {β : Ω[2]} (hβ : β ∈ g2LambdaTwo14) :
    g2MapL (β.wedge stdG2Form) = 0 :=
  g2MapL_eq_zero_of_mem_g2LambdaFive14 (mem_g2LambdaFive14_iff_wedge_stdG2Form.2 ⟨β, hβ, rfl⟩)

/-- The inverse linear map `Λ⁴ → Λ⁵`:
`ξ ↦ -(1 / 12) • (⋆((⋆ξ) ∧ φ₀)) ∧ ⋆φ₀`. -/
def g2MapLInv : Ω[4] →ₗ[ℝ] Ω[5] where
  toFun ξ := -(1 / 12 : ℝ) • (⋆₆₁ ((⋆₄₃ ξ).wedge stdG2Form)).wedge stdG2DualForm
  map_add' _ _ := by
    simp only [map_add, ContinuousAlternatingMap.wedge_add_left, smul_add]
  map_smul' _ _ := by
    simp only [map_smul, ContinuousAlternatingMap.wedge_smul_left, RingHom.id_apply]
    module

/-- Evaluation of `g2MapLInv`. -/
@[grind =]
theorem g2MapLInv_apply (ξ : Ω[4]) :
    g2MapLInv ξ = -(1 / 12 : ℝ) • (⋆₆₁ ((⋆₄₃ ξ).wedge stdG2Form)).wedge stdG2DualForm := by rfl

/-- The image of `g2MapLInv` lies in `g2LambdaFive7`. -/
theorem g2MapLInv_mem (ξ : Ω[4]) : g2MapLInv ξ ∈ g2LambdaFive7 := by
  rw [mem_g2LambdaFive7_iff]
  refine ⟨-(1 / 12 : ℝ) • ⋆₆₁ ((⋆₄₃ ξ).wedge stdG2Form), ?_⟩
  rw [ContinuousAlternatingMap.wedge_smul_left, g2MapLInv_apply]

/-- Exact action of `g2MapLInv` on `α ∧ φ₀`:
`g2MapLInv (α ∧ φ₀) = (1 / 3) • (α ∧ ⋆φ₀)`. -/
theorem g2MapLInv_wedge_stdG2Form (α : Ω[1]) :
    g2MapLInv (α.wedge stdG2Form) = (1 / 3 : ℝ) • (α.wedge stdG2DualForm) := by
  have h' : -⋆₆₁ ((⋆₄₃ (α.wedge stdG2Form)).wedge stdG2Form) = (4 : ℝ) • α := by
    have h := g2ThreeToOneMap_comp_g2OneToThree7Map α
    rwa [g2ThreeToOneMap_apply, g2OneToThree7Map_apply] at h
  have hneg : ⋆₆₁ ((⋆₄₃ (α.wedge stdG2Form)).wedge stdG2Form) = -((4 : ℝ) • α) :=
    neg_eq_iff_eq_neg.1 h'
  rw [g2MapLInv_apply, hneg, wedge_neg_left, ContinuousAlternatingMap.wedge_smul_left]
  module

/-- Linear equivalence `g2MapLEquiv : Λ⁵_7 ≃ₗ[ℝ] Λ⁴_7` restricting `g2MapL`, with explicit inverse
`ξ ↦ -(1 / 12) • (⋆((⋆ξ) ∧ φ₀)) ∧ ⋆φ₀`. -/
def g2MapLEquiv : g2LambdaFive7 ≃ₗ[ℝ] g2LambdaFour7 :=
  LinearEquiv.ofLinearMap
    { toFun := fun η ↦ ⟨g2MapL η.1, g2MapL_mem_g2LambdaFour7 η.1⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add g2MapL _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul g2MapL _ _) }
    { toFun := fun ξ ↦ ⟨g2MapLInv ξ.1, g2MapLInv_mem ξ.1⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add g2MapLInv _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul g2MapLInv _ _) }
    (LinearMap.ext fun ξ ↦ Subtype.ext <| by
      obtain ⟨α, hα⟩ := mem_g2LambdaFour7_iff.1 ξ.2
      change g2MapL (g2MapLInv ξ.1) = ξ.1
      rw [← hα, g2MapLInv_wedge_stdG2Form, map_smul, g2MapL_wedge_stdG2DualForm]; module)
    (LinearMap.ext fun η ↦ Subtype.ext <| by
      obtain ⟨α, hα⟩ := mem_g2LambdaFive7_iff.1 η.2
      change g2MapLInv (g2MapL η.1) = η.1
      rw [← hα, g2MapL_wedge_stdG2DualForm, map_smul, g2MapLInv_wedge_stdG2Form]; module)

@[simp, grind =]
theorem g2MapLEquiv_apply (η : g2LambdaFive7) :
    (g2MapLEquiv η : Ω[4]) = g2MapL η.1 := by rfl

@[simp, grind =]
theorem g2MapLEquiv_symm_apply (ξ : g2LambdaFour7) :
    (g2MapLEquiv.symm ξ : Ω[5]) = g2MapLInv ξ.1 := by rfl

/-- Exact pointwise scaling relation for `g2MapL` on the $Spin(7)$-reduction $7$-dimensional
torsion components (with `c` standing for `s ^ (4 / 3) ≠ 0`, `δ` for `d(s ^ (4 / 3))`,
`β ∈ g2LambdaTwo7` for `(dη)^2_7`, and `τ₁` for the $G_2$ torsion $1$-form):
`L(T⁵_7) = (4 * c) • T⁴_7` and `L(7 • T⁵_7) = (28 * c) • T⁴_7`. -/
theorem g2MapL_torsion_relation {c : ℝ} (hc : c ≠ 0) (τ₁ δ : Ω[1]) {β : Ω[2]}
    (hβ : β ∈ g2LambdaTwo7) :
    let t5 : Ω[5] := (1 / 7 : ℝ) • ((4 : ℝ) • (β.wedge stdG2Form) +
      (4 : ℝ) • (δ.wedge stdG2DualForm) + (4 * c) • (τ₁.wedge stdG2DualForm))
    let t4 : Ω[4] := (1 / 7 : ℝ) • ((2 * c⁻¹) • (⋆₆₁ (β.wedge stdG2DualForm)).wedge stdG2Form +
      (3 * c⁻¹) • (δ.wedge stdG2Form) + (3 : ℝ) • (τ₁.wedge stdG2Form))
    g2MapL t5 = (4 * c) • t4 ∧ g2MapL ((7 : ℝ) • t5) = (28 * c) • t4 := by
  intro t5 t4
  have hL : g2MapL t5 = (4 * c) • t4 := by
    simp only [t5, t4, map_smul, map_add, g2MapL_wedge_stdG2Form_of_mem_g2LambdaTwo7 hβ,
      g2MapL_wedge_stdG2DualForm]
    simp only [smul_add, smul_smul]
    have h1 : (4 * c) * ((1 / 7 : ℝ) * (2 * c⁻¹)) = (1 / 7 : ℝ) * ((4 : ℝ) * (2 : ℝ)) := by
      field_simp [hc]
    have h2 : (4 * c) * ((1 / 7 : ℝ) * (3 * c⁻¹)) = (1 / 7 : ℝ) * ((4 : ℝ) * (3 : ℝ)) := by
      field_simp [hc]
    have h3 : (4 * c) * ((1 / 7 : ℝ) * (3 : ℝ)) = (1 / 7 : ℝ) * ((4 * c) * (3 : ℝ)) := by ring
    rw [h1, h2, h3]
  refine ⟨hL, ?_⟩
  rw [map_smul, hL, smul_smul]
  congr 1; ring

/-- Sharpness witness for the scaling factor on `L(7 T⁵_7)` at `c = 1`, `δ = 0`, `β = 0`,
`τ₁ = dx₀`: `g2MapL (7 • t5) ≠ 4 • t4` (the exact coefficient is `28 = 4 * 7`). -/
theorem g2MapL_torsion_unscaled_coeff_ne :
    let α : Ω[1] := stdBasisForm ![0]
    let t5 : Ω[5] := (4 / 7 : ℝ) • (α.wedge stdG2DualForm)
    let t4 : Ω[4] := (3 / 7 : ℝ) • (α.wedge stdG2Form)
    g2MapL ((7 : ℝ) • t5) ≠ (4 : ℝ) • t4 := by
  intro α t5 t4 h
  have hL : g2MapL ((7 : ℝ) • t5) = (12 : ℝ) • (α.wedge stdG2Form) := by
    simp only [t5, map_smul, g2MapL_wedge_stdG2DualForm, smul_smul]; congr 1; norm_num
  have hR : (4 : ℝ) • t4 = (12 / 7 : ℝ) • (α.wedge stdG2Form) := by
    simp only [t4, smul_smul]; congr 1; norm_num
  rw [hL, hR] at h
  have hnorm : alternatingFormInner V₇ 4 (α.wedge stdG2Form) (α.wedge stdG2Form) = 4 := by
    rw [alternatingFormInner_wedge_stdG2Form]
    have h1 : alternatingFormInner V₇ 1 α α = 1 :=
      inner_stdBasisForm_self (by intro a b _; fin_cases a; fin_cases b; rfl)
    rw [h1, mul_one]
  have hpair := congrArg (fun ω : Ω[4] ↦ alternatingFormInner V₇ 4 ω (α.wedge stdG2Form)) h
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hnorm] at hpair
  norm_num at hpair

/-! ### Concrete positive & negative `[Nontrivial]` witnesses -/

/-- `stdG2Form` belongs to `g2LambdaThree1`. -/
theorem stdG2Form_mem_g2LambdaThree1 : stdG2Form ∈ g2LambdaThree1 :=
  mem_g2LambdaThree1_iff.2 ⟨1, one_smul ℝ _⟩

/-- Negative witness: `stdG2Form` does not belong to `g2LambdaThree7`. -/
theorem stdG2Form_not_mem_g2LambdaThree7 : stdG2Form ∉ g2LambdaThree7 := fun h ↦
  stdG2Form_ne_zero <| alternatingFormInner_self_eq_zero.1 <|
    alternatingFormInner_eq_zero_of_mem_g2LambdaThree1_of_mem_g2LambdaThree7
      stdG2Form_mem_g2LambdaThree1 h

/-- Negative witness: `stdG2Form` does not belong to `g2LambdaThree27`. -/
theorem stdG2Form_not_mem_g2LambdaThree27 : stdG2Form ∉ g2LambdaThree27 := fun h ↦
  stdG2Form_ne_zero <| alternatingFormInner_self_eq_zero.1 <|
    alternatingFormInner_eq_zero_of_mem_g2LambdaThree1_of_mem_g2LambdaThree27
      stdG2Form_mem_g2LambdaThree1 h

/-- Concrete nonzero witness in `g2LambdaThree7`: `⋆(dx₀ ∧ φ₀)`. -/
def stdG2Three7Witness : Ω[3] := g2OneToThree7Map (stdBasisForm ![0])

/-- Definitional unfolding of `stdG2Three7Witness`. -/
theorem stdG2Three7Witness_def : stdG2Three7Witness = g2OneToThree7Map (stdBasisForm ![0]) :=
  stdG2Three7Witness.eq_def

/-- `stdG2Three7Witness` belongs to `g2LambdaThree7`. -/
theorem stdG2Three7Witness_mem : stdG2Three7Witness ∈ g2LambdaThree7 := by
  rw [stdG2Three7Witness_def, g2LambdaThree7_def]; exact ⟨stdBasisForm ![0], rfl⟩

/-- `stdG2Three7Witness` is nonzero. -/
theorem stdG2Three7Witness_ne_zero : stdG2Three7Witness ≠ 0 := fun h ↦ by
  have h0 : g2OneToThree7 (stdBasisForm ![0]) = 0 := Subtype.ext <| by
    rw [g2OneToThree7_apply, ← g2OneToThree7Map_apply, ← stdG2Three7Witness_def, h]; rfl
  have h1 : stdBasisForm ![0] = 0 := by
    have := congrArg g2OneToThree7.symm h0
    rwa [LinearEquiv.symm_apply_apply, map_zero] at this
  have hnorm : alternatingFormInner V₇ 1 (stdBasisForm ![0]) (stdBasisForm ![0]) = 1 :=
    inner_stdBasisForm_self (by intro a b _; fin_cases a; fin_cases b; rfl)
  rw [h1, map_zero] at hnorm; norm_num at hnorm

/-- Negative witness: `stdG2Three7Witness` does not belong to `g2LambdaThree1`. -/
theorem stdG2Three7Witness_not_mem_g2LambdaThree1 : stdG2Three7Witness ∉ g2LambdaThree1 := fun h ↦
  stdG2Three7Witness_ne_zero <| alternatingFormInner_self_eq_zero.1 <|
    alternatingFormInner_eq_zero_of_mem_g2LambdaThree1_of_mem_g2LambdaThree7 h
      stdG2Three7Witness_mem

/-- Negative witness: `stdG2Three7Witness` does not belong to `g2LambdaThree27`. -/
theorem stdG2Three7Witness_not_mem_g2LambdaThree27 : stdG2Three7Witness ∉ g2LambdaThree27 := fun h ↦
  stdG2Three7Witness_ne_zero <| alternatingFormInner_self_eq_zero.1 <|
    alternatingFormInner_eq_zero_of_mem_g2LambdaThree7_of_mem_g2LambdaThree27
      stdG2Three7Witness_mem h

/-- Concrete nonzero witness in `g2LambdaThree27`: `dx₀₁₂ - dx₀₃₄`. -/
def stdG2Three27Witness : Ω[3] := stdBasisForm ![0, 1, 2] - stdBasisForm ![0, 3, 4]

/-- Definitional unfolding of `stdG2Three27Witness`. -/
theorem stdG2Three27Witness_def :
    stdG2Three27Witness = stdBasisForm ![0, 1, 2] - stdBasisForm ![0, 3, 4] :=
  stdG2Three27Witness.eq_def

/-- `stdG2Three27Witness` is nonzero. -/
theorem stdG2Three27Witness_ne_zero : stdG2Three27Witness ≠ 0 := fun h ↦ by
  have h0 := congrArg (fun ω : Ω[3] ↦ ω ![stdBasis7 0, stdBasis7 1, stdBasis7 2]) h
  rw [stdG2Three27Witness_def] at h0
  change stdBasisForm ![0, 1, 2] ![stdBasis7 0, stdBasis7 1, stdBasis7 2] -
    stdBasisForm ![0, 3, 4] ![stdBasis7 0, stdBasis7 1, stdBasis7 2] = 0 at h0
  rw [stdBasisForm_apply_three, stdBasisForm_apply_three] at h0
  have hr : (det3Int 0 1 2 0 1 2 : ℝ) - (det3Int 0 3 4 0 1 2 : ℝ) = 1 := by
    exact_mod_cast (by decide : det3Int 0 1 2 0 1 2 - det3Int 0 3 4 0 1 2 = 1)
  linarith

/-- `stdG2Three27Witness` belongs to `g2LambdaThree27`. -/
theorem stdG2Three27Witness_mem : stdG2Three27Witness ∈ g2LambdaThree27 := by
  rw [mem_g2LambdaThree27_iff, wedge_stdG2DualForm_eq_zero_iff]
  constructor
  · have h012 : (stdBasisForm ![0, 1, 2]).wedge stdG2Form = 0 := by
      rw [stdG2Form_def]; simp only [ContinuousAlternatingMap.wedge_add_right, wedge_sub_right]
      rw [stdBasisForm_wedge_eq_zero ![0, 1, 2] ![0, 1, 2] 0 0 rfl,
        stdBasisForm_wedge_eq_zero ![0, 1, 2] ![0, 3, 4] 0 0 rfl,
        stdBasisForm_wedge_eq_zero ![0, 1, 2] ![0, 5, 6] 0 0 rfl,
        stdBasisForm_wedge_eq_zero ![0, 1, 2] ![1, 3, 5] 1 0 rfl,
        stdBasisForm_wedge_eq_zero ![0, 1, 2] ![1, 4, 6] 1 0 rfl,
        stdBasisForm_wedge_eq_zero ![0, 1, 2] ![2, 3, 6] 2 0 rfl,
        stdBasisForm_wedge_eq_zero ![0, 1, 2] ![2, 4, 5] 2 0 rfl]; simp
    have h034 : (stdBasisForm ![0, 3, 4]).wedge stdG2Form = 0 := by
      rw [stdG2Form_def]; simp only [ContinuousAlternatingMap.wedge_add_right, wedge_sub_right]
      rw [stdBasisForm_wedge_eq_zero ![0, 3, 4] ![0, 1, 2] 0 0 rfl,
        stdBasisForm_wedge_eq_zero ![0, 3, 4] ![0, 3, 4] 0 0 rfl,
        stdBasisForm_wedge_eq_zero ![0, 3, 4] ![0, 5, 6] 0 0 rfl,
        stdBasisForm_wedge_eq_zero ![0, 3, 4] ![1, 3, 5] 1 1 rfl,
        stdBasisForm_wedge_eq_zero ![0, 3, 4] ![1, 4, 6] 2 1 rfl,
        stdBasisForm_wedge_eq_zero ![0, 3, 4] ![2, 3, 6] 1 1 rfl,
        stdBasisForm_wedge_eq_zero ![0, 3, 4] ![2, 4, 5] 2 1 rfl]; simp
    rw [stdG2Three27Witness_def, wedge_sub_left, h012, h034, sub_zero]
  · rw [stdG2Three27Witness_def, map_sub, LinearMap.sub_apply, alternatingFormInner_comm,
      inner_stdBasisForm_eq_apply, alternatingFormInner_comm (stdBasisForm ![0, 3, 4]),
      inner_stdBasisForm_eq_apply, comp_fin3, comp_fin3, stdG2Form_apply_basis,
      stdG2Form_apply_basis]
    exact_mod_cast (by decide : g2TripleSign 0 1 2 - g2TripleSign 0 3 4 = 0)

/-- Negative witness: `stdG2Three27Witness` does not belong to `g2LambdaThree1`. -/
theorem stdG2Three27Witness_not_mem_g2LambdaThree1 : stdG2Three27Witness ∉ g2LambdaThree1 := fun h ↦
  stdG2Three27Witness_ne_zero <| alternatingFormInner_self_eq_zero.1 <|
    alternatingFormInner_eq_zero_of_mem_g2LambdaThree1_of_mem_g2LambdaThree27 h
      stdG2Three27Witness_mem

/-- Negative witness: `stdG2Three27Witness` does not belong to `g2LambdaThree7`. -/
theorem stdG2Three27Witness_not_mem_g2LambdaThree7 : stdG2Three27Witness ∉ g2LambdaThree7 := fun h ↦
  stdG2Three27Witness_ne_zero <| alternatingFormInner_self_eq_zero.1 <|
    alternatingFormInner_eq_zero_of_mem_g2LambdaThree7_of_mem_g2LambdaThree27 h
      stdG2Three27Witness_mem

/-- `Nontrivial` instance for `g2LambdaThree1`. -/
instance instNontrivialG2LambdaThree1 : Nontrivial g2LambdaThree1 :=
  ⟨⟨stdG2Form, stdG2Form_mem_g2LambdaThree1⟩, 0,
    fun h ↦ stdG2Form_ne_zero (congrArg Subtype.val h)⟩

/-- `Nontrivial` instance for `g2LambdaThree7`. -/
instance instNontrivialG2LambdaThree7 : Nontrivial g2LambdaThree7 :=
  ⟨⟨stdG2Three7Witness, stdG2Three7Witness_mem⟩, 0,
    fun h ↦ stdG2Three7Witness_ne_zero (congrArg Subtype.val h)⟩

/-- `Nontrivial` instance for `g2LambdaThree27`. -/
instance instNontrivialG2LambdaThree27 : Nontrivial g2LambdaThree27 :=
  ⟨⟨stdG2Three27Witness, stdG2Three27Witness_mem⟩, 0,
    fun h ↦ stdG2Three27Witness_ne_zero (congrArg Subtype.val h)⟩

/-- `Nontrivial` instance for `g2LambdaFour1`. -/
instance instNontrivialG2LambdaFour1 : Nontrivial g2LambdaFour1 :=
  ⟨⟨stdG2DualForm, mem_g2LambdaFour1_iff.2 ⟨1, one_smul ℝ _⟩⟩, 0,
    fun h ↦ stdG2DualForm_ne_zero (congrArg Subtype.val h)⟩

/-- `Nontrivial` instance for `g2LambdaFour7`. -/
instance instNontrivialG2LambdaFour7 : Nontrivial g2LambdaFour7 :=
  ⟨⟨⋆₃₄ stdG2Three7Witness,
      by rw [g2LambdaFour7_def]; exact ⟨stdG2Three7Witness, stdG2Three7Witness_mem, rfl⟩⟩,
    0, fun h ↦ stdG2Three7Witness_ne_zero ((⋆₃₄).injective <| by
      simpa using congrArg Subtype.val h)⟩

/-- `Nontrivial` instance for `g2LambdaFour27`. -/
instance instNontrivialG2LambdaFour27 : Nontrivial g2LambdaFour27 :=
  ⟨⟨⋆₃₄ stdG2Three27Witness,
      by rw [g2LambdaFour27_def]; exact ⟨stdG2Three27Witness, stdG2Three27Witness_mem, rfl⟩⟩,
    0, fun h ↦ stdG2Three27Witness_ne_zero ((⋆₃₄).injective <| by
      simpa using congrArg Subtype.val h)⟩

/-- `Nontrivial` instance for `g2LambdaFive7`. -/
instance instNontrivialG2LambdaFive7 : Nontrivial g2LambdaFive7 :=
  ⟨⟨⋆₂₅ stdG2Two7Witness,
      by rw [g2LambdaFive7_def]; exact ⟨stdG2Two7Witness, stdG2Two7Witness_mem, rfl⟩⟩,
    0, fun h ↦ stdG2Two7Witness_ne_zero ((⋆₂₅).injective <| by
      simpa using congrArg Subtype.val h)⟩

/-- `Nontrivial` instance for `g2LambdaFive14`. -/
instance instNontrivialG2LambdaFive14 : Nontrivial g2LambdaFive14 :=
  ⟨⟨⋆₂₅ stdG2Two14Witness,
      by rw [g2LambdaFive14_def]; exact ⟨stdG2Two14Witness, stdG2Two14Witness_mem, rfl⟩⟩,
    0, fun h ↦ stdG2Two14Witness_ne_zero ((⋆₂₅).injective <| by
      simpa using congrArg Subtype.val h)⟩

/-- Non-triviality of all eight higher-degree $G_2$-irreducible submodules. -/
theorem nontrivial_g2LambdaDecompSubmodules :
    Nontrivial g2LambdaThree1 ∧ Nontrivial g2LambdaThree7 ∧ Nontrivial g2LambdaThree27 ∧
    Nontrivial g2LambdaFour1 ∧ Nontrivial g2LambdaFour7 ∧ Nontrivial g2LambdaFour27 ∧
    Nontrivial g2LambdaFive7 ∧ Nontrivial g2LambdaFive14 :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance,
   inferInstance, inferInstance, inferInstance, inferInstance⟩

end SpecialHolonomy
end
end
