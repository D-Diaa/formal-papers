module

public import PaperLib.RepresentationTheory.PositiveDefinite.TraceKernelQuotient

/-!
# Tensor-Product Traces and Slice Factorization on Direct Product Groups

This module develops componentwise automorphism actions on binary direct products, bridges inner
conjugation on $\Gamma_1 \times \Gamma_2$ with $\mathrm{ConjAct}\,\Gamma_1 \times
\mathrm{ConjAct}\,\Gamma_2$, defines tensor-product functions $\varphi_1 \otimes \varphi_2$
(`Group.prodPosType`) and shifted slices $S_{\psi, \gamma_2, z}$ (`Group.prodSlice`), and proves
tensor-product positivity and invariance, marginal restrictions, projective-kernel marginal
factorization, positivity and invariance of unit-circle shifted slices, general slice factorization
under an extremal marginal, and the extremality equivalence
$\varphi_1 \otimes \varphi_2 \in \mathrm{Char}(\Gamma_1 \times \Gamma_2, G_1 \times G_2) \iff
\varphi_1 \in \mathrm{Char}(\Gamma_1, G_1) \wedge \varphi_2 \in \mathrm{Char}(\Gamma_2, G_2)$.

## Main declarations

* `Group.prodMulDistribMulAction`, `Group.isAutInvariant_conjAct_prod_iff`,
  `Group.isGroupTrace_prod_iff_isInvariantTrace`,
  `Group.isGroupCharacter_prod_iff_isInvariantCharacter`: scoped componentwise product action
  (`Group.ProdAction`) and bridges to `ConjAct (Γ₁ × Γ₂)`.
* `Group.prodPosType`, `Group.prodSlice`, `Group.prodSlice_polarization`: tensor-product functions,
  shifted slices $S_{\psi, \gamma_2, z}$, and the four-phase polarization identity.
* `Group.IsPositiveType.prodPosType`, `Group.IsInvariantTrace.prodPosType`,
  `Group.IsInvariantTrace.fst_marginal`, `Group.IsInvariantTrace.snd_marginal`,
  `Group.map_prod_eq_mul_of_mem_posTypeProjKernel_fst`,
  `Group.map_prod_eq_mul_of_mem_posTypeProjKernel_snd`: tensor-product positivity, trace marginals,
  and projective-kernel marginal factorization.
* `Group.IsPositiveType.prodSlice`, `Group.eq_fst_marginal_mul_of_dominated`,
  `Group.eq_snd_marginal_mul_of_dominated`, `Group.isInvariantCharacter_prodPosType_iff`,
  `Group.isGroupCharacter_prodPosType_iff`: unit-circle slice positivity, general marginal-character
  slice factorization, and tensor-product character extremality.

## Source correspondence

* Section (`sec:product_characters`), Definition (`def:product_group_functions_and_slices`):
  `Group.prodPosType`, `Group.prodPosType_def`, `Group.prodPosType_apply`, `Group.prodPosType_mk`,
  `Group.prodPosType_one_of_one`, `Group.prodPosType_sub_left`, `Group.prodPosType_sub_right`,
  `Group.prodSlice`, `Group.prodSlice_def`, `Group.prodSlice_apply`, `Group.prodSlice_add_neg`,
  `Group.prodSlice_sub_first`, `Group.prodSlice_polarization`.
* Theorem (`thm:product_group_character_factorization`): `Group.prodMulDistribMulAction`,
  `Group.prodMulDistribMulAction_def`, `Group.isAutInvariant_conjAct_prod_iff`,
  `Group.isGroupTrace_prod_iff_isInvariantTrace`, `Group.groupTraceSet_prod_eq`,
  `Group.groupCharacterSet_prod_eq`, `Group.isGroupCharacter_prod_iff_isInvariantCharacter`,
  `Group.IsPositiveType.prodPosType`, `Group.IsAutInvariant.prodPosType`,
  `Group.IsInvariantTrace.prodPosType`, `Group.IsGroupTrace.prodPosType`,
  `Group.IsPositiveType.fst_marginal`, `Group.IsPositiveType.snd_marginal`,
  `Group.IsInvariantTrace.fst_marginal`, `Group.IsInvariantTrace.snd_marginal`,
  `Group.IsGroupTrace.fst_marginal`, `Group.IsGroupTrace.snd_marginal`,
  `Group.map_prod_eq_mul_of_mem_posTypeProjKernel_fst`,
  `Group.map_prod_eq_mul_of_mem_posTypeProjKernel_snd`, `Group.IsPositiveType.prodSlice`,
  `Group.IsAutInvariant.prodSlice`, `Group.prodSlice_eq_one_mul_of_dominated`,
  `Group.eq_fst_marginal_mul_of_dominated`, `Group.eq_snd_marginal_mul_of_dominated`,
  `Group.IsInvariantTrace.eq_prodPosType_of_isInvariantCharacter_fst`,
  `Group.IsGroupTrace.eq_prodPosType_of_isGroupCharacter_fst`,
  `Group.isInvariantCharacter_prodPosType_iff`, `Group.IsInvariantCharacter.prodPosType`,
  `Group.isGroupCharacter_prodPosType_iff`, `Group.IsGroupCharacter.prodPosType`,
  `Group.isGroupCharacter_prodPosType_permSignChar`,
  `Group.not_isGroupCharacter_prodPosType_permSignChar_midpoint`.
-/

@[expose] public section

namespace Group

section ProdAction
/-- Given multiplicative actions of monoids $G_1$ on $\Gamma_1$ and $G_2$ on $\Gamma_2$ by monoid
endomorphisms, $G_1 \times G_2$ acts componentwise on $\Gamma_1 \times \Gamma_2$ via
$(g_1, g_2) \cdot (\gamma_1, \gamma_2) = (g_1 \cdot \gamma_1, g_2 \cdot \gamma_2)$. -/
@[instance_reducible]
def prodMulDistribMulAction {Γ₁ Γ₂ G₁ G₂ : Type*} [Monoid Γ₁] [Monoid Γ₂]
    [Monoid G₁] [Monoid G₂] [MulDistribMulAction G₁ Γ₁] [MulDistribMulAction G₂ Γ₂] :
    MulDistribMulAction (G₁ × G₂) (Γ₁ × Γ₂) where
  smul g x := (g.1 • x.1, g.2 • x.2)
  one_smul x := Prod.ext (one_smul G₁ x.1) (one_smul G₂ x.2)
  mul_smul g h x := Prod.ext (mul_smul g.1 h.1 x.1) (mul_smul g.2 h.2 x.2)
  smul_mul g x y := Prod.ext (smul_mul' g.1 x.1 y.1) (smul_mul' g.2 x.2 y.2)
  smul_one g := Prod.ext (smul_one g.1) (smul_one g.2)

scoped[Group.ProdAction] attribute [instance] Group.prodMulDistribMulAction
open scoped Group.ProdAction

section MonoidActionAPI
variable {Γ₁ Γ₂ G₁ G₂ : Type*} [Monoid Γ₁] [Monoid Γ₂] [Monoid G₁] [Monoid G₂]
  [MulDistribMulAction G₁ Γ₁] [MulDistribMulAction G₂ Γ₂]

/-- Definitional unfolding of scalar multiplication under `Group.prodMulDistribMulAction`. -/
lemma prodMulDistribMulAction_def (g : G₁ × G₂) (x : Γ₁ × Γ₂) : g • x = (g.1 • x.1, g.2 • x.2) :=
  rfl

@[simp, grind =]
lemma prodMulDistribMulAction_smul_fst (g : G₁ × G₂) (x : Γ₁ × Γ₂) : (g • x).1 = g.1 • x.1 := rfl

@[simp, grind =]
lemma prodMulDistribMulAction_smul_snd (g : G₁ × G₂) (x : Γ₁ × Γ₂) : (g • x).2 = g.2 • x.2 := rfl

@[simp, grind =]
lemma prodMulDistribMulAction_mk_smul_mk (g₁ : G₁) (g₂ : G₂) (x₁ : Γ₁) (x₂ : Γ₂) :
    (g₁, g₂) • (x₁, x₂) = (g₁ • x₁, g₂ • x₂) := rfl
end MonoidActionAPI

section ConjActProdBridge
variable {Γ₁ Γ₂ : Type*} [Group Γ₁] [Group Γ₂]

/-- Invariance of $\varphi : \Gamma_1 \times \Gamma_2 \to \mathbb{C}$ under `ConjAct (Γ₁ × Γ₂)` is
equivalent to invariance under `ConjAct Γ₁ × ConjAct Γ₂`. -/
theorem isAutInvariant_conjAct_prod_iff {φ : Γ₁ × Γ₂ → ℂ} :
    IsAutInvariant (ConjAct (Γ₁ × Γ₂)) φ ↔ IsAutInvariant (ConjAct Γ₁ × ConjAct Γ₂) φ := by
  rw [isAutInvariant_iff, isAutInvariant_iff]
  refine ⟨fun h g γ ↦ ?_, fun h g γ ↦ ?_⟩
  · have h_eq : g • γ = ConjAct.toConjAct (ConjAct.ofConjAct g.1, ConjAct.ofConjAct g.2) • γ := by
      ext <;> simp [ConjAct.smul_def]
    exact h_eq ▸ h _ γ
  · have h_eq : g • γ = (ConjAct.toConjAct (ConjAct.ofConjAct g).1,
        ConjAct.toConjAct (ConjAct.ofConjAct g).2) • γ := by
      ext <;> simp [ConjAct.smul_def]
    exact h_eq ▸ h _ γ

/-- Group traces on $\Gamma_1 \times \Gamma_2$ coincide with `ConjAct Γ₁ × ConjAct Γ₂`-invariant
traces. -/
theorem isGroupTrace_prod_iff_isInvariantTrace {φ : Γ₁ × Γ₂ → ℂ} :
    IsGroupTrace φ ↔ IsInvariantTrace (ConjAct Γ₁ × ConjAct Γ₂) φ := by
  rw [isGroupTrace_iff_isInvariantTrace, isInvariantTrace_iff, isInvariantTrace_iff,
    isAutInvariant_conjAct_prod_iff]

/-- Equality of trace sets for `ConjAct (Γ₁ × Γ₂)` and `ConjAct Γ₁ × ConjAct Γ₂`. -/
theorem groupTraceSet_prod_eq :
    groupTraceSet (Γ₁ × Γ₂) = invariantTraceSet (Γ₁ × Γ₂) (ConjAct Γ₁ × ConjAct Γ₂) :=
  Set.ext fun _ ↦ (mem_groupTraceSet_iff.trans isGroupTrace_prod_iff_isInvariantTrace).trans
    mem_invariantTraceSet_iff.symm

/-- Equality of character sets for `ConjAct (Γ₁ × Γ₂)` and `ConjAct Γ₁ × ConjAct Γ₂`. -/
theorem groupCharacterSet_prod_eq :
    groupCharacterSet (Γ₁ × Γ₂) = invariantCharacterSet (Γ₁ × Γ₂) (ConjAct Γ₁ × ConjAct Γ₂) := by
  rw [groupCharacterSet_def, invariantCharacterSet_def, invariantCharacterSet_def,
    ← groupTraceSet_def, groupTraceSet_prod_eq]

/-- Thoma group characters on $\Gamma_1 \times \Gamma_2$ coincide with invariant characters for
`ConjAct Γ₁ × ConjAct Γ₂`. -/
theorem isGroupCharacter_prod_iff_isInvariantCharacter {φ : Γ₁ × Γ₂ → ℂ} :
    IsGroupCharacter φ ↔ IsInvariantCharacter (ConjAct Γ₁ × ConjAct Γ₂) φ := by
  rw [← mem_groupCharacterSet_iff, groupCharacterSet_prod_eq, mem_invariantCharacterSet_iff]
end ConjActProdBridge
end ProdAction

open scoped Group.ProdAction

section ProdPosType
variable {Γ₁ Γ₂ : Type*}

/-- Given $\varphi_1 : \Gamma_1 \to \mathbb{C}$ and $\varphi_2 : \Gamma_2 \to \mathbb{C}$, their
*tensor-product function* $\varphi_1 \otimes \varphi_2 : \Gamma_1 \times \Gamma_2 \to \mathbb{C}$
is defined by $(\varphi_1 \otimes \varphi_2)(g) = \varphi_1(g_1)\,\varphi_2(g_2)$. -/
def prodPosType (φ₁ : Γ₁ → ℂ) (φ₂ : Γ₂ → ℂ) : Γ₁ × Γ₂ → ℂ := fun g ↦ φ₁ g.1 * φ₂ g.2

/-- Definitional formula for the tensor-product function `Group.prodPosType`. -/
lemma prodPosType_def (φ₁ : Γ₁ → ℂ) (φ₂ : Γ₂ → ℂ) : prodPosType φ₁ φ₂ = fun g ↦ φ₁ g.1 * φ₂ g.2 :=
  rfl

/-- Pointwise evaluation of `Group.prodPosType` at $g \in \Gamma_1 \times \Gamma_2$. -/
@[simp, grind =]
lemma prodPosType_apply (φ₁ : Γ₁ → ℂ) (φ₂ : Γ₂ → ℂ) (g : Γ₁ × Γ₂) :
    prodPosType φ₁ φ₂ g = φ₁ g.1 * φ₂ g.2 := rfl

/-- Pairwise evaluation of `Group.prodPosType` on $(\gamma_1, \gamma_2)$. -/
lemma prodPosType_mk (φ₁ : Γ₁ → ℂ) (φ₂ : Γ₂ → ℂ) (γ₁ : Γ₁) (γ₂ : Γ₂) :
    prodPosType φ₁ φ₂ (γ₁, γ₂) = φ₁ γ₁ * φ₂ γ₂ := rfl

/-- Left subtraction linearity of `Group.prodPosType`. -/
lemma prodPosType_sub_left (φ₁ ψ₁ : Γ₁ → ℂ) (φ₂ : Γ₂ → ℂ) :
    prodPosType (φ₁ - ψ₁) φ₂ = prodPosType φ₁ φ₂ - prodPosType ψ₁ φ₂ := by ext; simp [sub_mul]

/-- Right subtraction linearity of `Group.prodPosType`. -/
lemma prodPosType_sub_right (φ₁ : Γ₁ → ℂ) (φ₂ ψ₂ : Γ₂ → ℂ) :
    prodPosType φ₁ (φ₂ - ψ₂) = prodPosType φ₁ φ₂ - prodPosType φ₁ ψ₂ := by ext; simp [mul_sub]

/-- First marginal of $\varphi_1 \otimes \varphi_2$ recovers $\varphi_1$ whenever
$\varphi_2(1) = 1$. -/
lemma prodPosType_inl_of_one [One Γ₂] (φ₁ : Γ₁ → ℂ) {φ₂ : Γ₂ → ℂ} (h₂ : φ₂ 1 = 1) (γ₁ : Γ₁) :
    prodPosType φ₁ φ₂ (γ₁, 1) = φ₁ γ₁ := by simp [h₂]

/-- Second marginal of $\varphi_1 \otimes \varphi_2$ recovers $\varphi_2$ whenever
$\varphi_1(1) = 1$. -/
lemma prodPosType_inr_of_one [One Γ₁] {φ₁ : Γ₁ → ℂ} (φ₂ : Γ₂ → ℂ) (h₁ : φ₁ 1 = 1) (γ₂ : Γ₂) :
    prodPosType φ₁ φ₂ (1, γ₂) = φ₂ γ₂ := by simp [h₁]

/-- Value of `Group.prodPosType` at the identity $1 \in \Gamma_1 \times \Gamma_2$. -/
lemma prodPosType_one [One Γ₁] [One Γ₂] (φ₁ : Γ₁ → ℂ) (φ₂ : Γ₂ → ℂ) :
    prodPosType φ₁ φ₂ 1 = φ₁ 1 * φ₂ 1 := rfl

/-- If $\varphi_1(1) = 1$ and $\varphi_2(1) = 1$, then $(\varphi_1 \otimes \varphi_2)(1) = 1$. -/
lemma prodPosType_one_of_one [One Γ₁] [One Γ₂] {φ₁ : Γ₁ → ℂ} {φ₂ : Γ₂ → ℂ}
    (h₁ : φ₁ 1 = 1) (h₂ : φ₂ 1 = 1) : prodPosType φ₁ φ₂ 1 = 1 := by simp [h₁, h₂]
end ProdPosType

section ProdSlice
variable {Γ₁ Γ₂ : Type*} [One Γ₂] [Inv Γ₂]

/-- Given $\psi : \Gamma_1 \times \Gamma_2 \to \mathbb{C}$, $\gamma_2 \in \Gamma_2$, and
$z \in \mathbb{C}$, the *shifted slice function* $S_{\psi, \gamma_2, z} : \Gamma_1 \to \mathbb{C}$
is defined by $S_{\psi, \gamma_2, z}(\gamma_1) = 2\psi(\gamma_1, 1) + z\,\psi(\gamma_1, \gamma_2) +
\overline{z}\,\psi(\gamma_1, \gamma_2^{-1})$. -/
def prodSlice (ψ : Γ₁ × Γ₂ → ℂ) (γ₂ : Γ₂) (z : ℂ) : Γ₁ → ℂ :=
  fun γ₁ ↦ 2 * ψ (γ₁, 1) + z * ψ (γ₁, γ₂) + star z * ψ (γ₁, γ₂⁻¹)

/-- Definitional formula for the shifted slice function `Group.prodSlice`. -/
lemma prodSlice_def (ψ : Γ₁ × Γ₂ → ℂ) (γ₂ : Γ₂) (z : ℂ) :
    prodSlice ψ γ₂ z = fun γ₁ ↦ 2 * ψ (γ₁, 1) + z * ψ (γ₁, γ₂) + star z * ψ (γ₁, γ₂⁻¹) := rfl

/-- Pointwise evaluation of the shifted slice function `Group.prodSlice` at
$\gamma_1 \in \Gamma_1$. -/
@[simp, grind =]
lemma prodSlice_apply (ψ : Γ₁ × Γ₂ → ℂ) (γ₂ : Γ₂) (z : ℂ) (γ₁ : Γ₁) :
    prodSlice ψ γ₂ z γ₁ = 2 * ψ (γ₁, 1) + z * ψ (γ₁, γ₂) + star z * ψ (γ₁, γ₂⁻¹) := rfl

/-- Antithetic phase cancellation $S_{\psi, \gamma_2, z}(\gamma_1) +
S_{\psi, \gamma_2, -z}(\gamma_1) = 4\psi(\gamma_1, 1)$ for `Group.prodSlice`. -/
lemma prodSlice_add_neg (ψ : Γ₁ × Γ₂ → ℂ) (γ₂ : Γ₂) (z : ℂ) (γ₁ : Γ₁) :
    prodSlice ψ γ₂ z γ₁ + prodSlice ψ γ₂ (-z) γ₁ = 4 * ψ (γ₁, 1) := by
  simp only [prodSlice_apply, star_neg]; ring

/-- Decomposition of $4\,\Phi(\cdot, 1) - S_{\psi, \gamma_2, z}$ as the sum of shifted slices
$S_{\Phi - \psi, \gamma_2, z} + S_{\Phi, \gamma_2, -z}$. -/
lemma prodSlice_sub_first (Φ ψ : Γ₁ × Γ₂ → ℂ) (γ₂ : Γ₂) (z : ℂ) :
    prodSlice (Φ - ψ) γ₂ z + prodSlice Φ γ₂ (-z) =
      (4 : ℝ) • (fun γ₁ ↦ Φ (γ₁, 1)) - prodSlice ψ γ₂ z := by
  ext γ₁
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, prodSlice_apply, star_neg,
    Complex.real_smul]
  push_cast; ring

/-- **Four-phase polarization identity** for `Group.prodSlice`: linear combination across
$z \in \{1, -1, i, -i\}$ recovers $4\,\psi(\gamma_1, \gamma_2)$. -/
theorem prodSlice_polarization (ψ : Γ₁ × Γ₂ → ℂ) (γ₂ : Γ₂) (γ₁ : Γ₁) :
    prodSlice ψ γ₂ 1 γ₁ - prodSlice ψ γ₂ (-1) γ₁ -
        Complex.I * prodSlice ψ γ₂ Complex.I γ₁ +
        Complex.I * prodSlice ψ γ₂ (-Complex.I) γ₁ =
      4 * ψ (γ₁, γ₂) := by
  simp only [prodSlice_apply, star_one, star_neg, Complex.star_def, Complex.conj_I]
  linear_combination (-2 * ψ (γ₁, γ₂) + 2 * ψ (γ₁, γ₂⁻¹)) * Complex.I_sq
end ProdSlice

section TensorAndMarginalTraces
variable {Γ₁ Γ₂ : Type*} [Group Γ₁] [Group Γ₂]

/-- If $\varphi_1$ and $\varphi_2$ are of positive type, then $\varphi_1 \otimes \varphi_2$ is of
positive type on $\Gamma_1 \times \Gamma_2$. -/
theorem IsPositiveType.prodPosType {φ₁ : Γ₁ → ℂ} {φ₂ : Γ₂ → ℂ}
    (hφ₁ : IsPositiveType φ₁) (hφ₂ : IsPositiveType φ₂) :
    IsPositiveType (Group.prodPosType φ₁ φ₂) :=
  (hφ₁.comp_monoidHom (MonoidHom.fst Γ₁ Γ₂)).mul (hφ₂.comp_monoidHom (MonoidHom.snd Γ₁ Γ₂))

/-- First marginal $\gamma_1 \mapsto \varphi(\gamma_1, 1)$ of a positive-type function on
$\Gamma_1 \times \Gamma_2$. -/
lemma IsPositiveType.fst_marginal {φ : Γ₁ × Γ₂ → ℂ} (hφ : IsPositiveType φ) :
    IsPositiveType (fun γ₁ : Γ₁ ↦ φ (γ₁, 1)) := hφ.comp_monoidHom (MonoidHom.inl Γ₁ Γ₂)

/-- Second marginal $\gamma_2 \mapsto \varphi(1, \gamma_2)$ of a positive-type function on
$\Gamma_1 \times \Gamma_2$. -/
lemma IsPositiveType.snd_marginal {φ : Γ₁ × Γ₂ → ℂ} (hφ : IsPositiveType φ) :
    IsPositiveType (fun γ₂ : Γ₂ ↦ φ (1, γ₂)) := hφ.comp_monoidHom (MonoidHom.inr Γ₁ Γ₂)

/-- Positive-type domination is preserved under tensoring on the right by a positive-type
function. -/
lemma IsPositiveTypeDominated.prodPosType_left {φ₁ ψ₁ : Γ₁ → ℂ} {φ₂ : Γ₂ → ℂ}
    (hdom : IsPositiveTypeDominated φ₁ ψ₁) (hφ₂ : IsPositiveType φ₂) :
    IsPositiveTypeDominated (prodPosType φ₁ φ₂) (prodPosType ψ₁ φ₂) :=
  (isPositiveTypeDominated_iff _ _).mpr
    (prodPosType_sub_left φ₁ ψ₁ φ₂ ▸ hdom.isPositiveType_sub.prodPosType hφ₂)

/-- Positive-type domination is preserved under tensoring on the left by a positive-type
function. -/
lemma IsPositiveTypeDominated.prodPosType_right {φ₁ : Γ₁ → ℂ} {φ₂ ψ₂ : Γ₂ → ℂ}
    (hφ₁ : IsPositiveType φ₁) (hdom : IsPositiveTypeDominated φ₂ ψ₂) :
    IsPositiveTypeDominated (prodPosType φ₁ φ₂) (prodPosType φ₁ ψ₂) :=
  (isPositiveTypeDominated_iff _ _).mpr
    (prodPosType_sub_right φ₁ φ₂ ψ₂ ▸ hφ₁.prodPosType hdom.isPositiveType_sub)

/-- An element $(g_1, 1)$ lies in the projective kernel of a normalized positive-type function
$\varphi$ on $\Gamma_1 \times \Gamma_2$ if and only if $g_1$ lies in the projective kernel of its
first marginal. -/
lemma mem_posTypeProjKernel_inl_iff {φ : Γ₁ × Γ₂ → ℂ}
    (hφ : IsPositiveType φ) (h1 : φ 1 = 1) {g₁ : Γ₁} :
    (g₁, (1 : Γ₂)) ∈ posTypeProjKernel φ hφ h1 ↔
      g₁ ∈ posTypeProjKernel (fun x ↦ φ (x, 1)) hφ.fst_marginal h1 := by simp

/-- An element $(1, g_2)$ lies in the projective kernel of a normalized positive-type function
$\varphi$ on $\Gamma_1 \times \Gamma_2$ if and only if $g_2$ lies in the projective kernel of its
second marginal. -/
lemma mem_posTypeProjKernel_inr_iff {φ : Γ₁ × Γ₂ → ℂ}
    (hφ : IsPositiveType φ) (h1 : φ 1 = 1) {g₂ : Γ₂} :
    ((1 : Γ₁), g₂) ∈ posTypeProjKernel φ hφ h1 ↔
      g₂ ∈ posTypeProjKernel (fun y ↦ φ (1, y)) hφ.snd_marginal h1 := by simp

/-- **Projective-kernel marginal factorization (first coordinate)**: for normalized positive-type
$\varphi : \Gamma_1 \times \Gamma_2 \to \mathbb{C}$ and $g_1$ in the projective kernel of
$x \mapsto \varphi(x, 1)$, $\varphi(g_1, g_2) = \varphi(g_1, 1)\,\varphi(1, g_2)$. -/
theorem map_prod_eq_mul_of_mem_posTypeProjKernel_fst {φ : Γ₁ × Γ₂ → ℂ}
    (hφ : IsPositiveType φ) (h1 : φ 1 = 1) {g₁ : Γ₁}
    (hg₁ : g₁ ∈ posTypeProjKernel (fun x ↦ φ (x, 1)) hφ.fst_marginal h1) (g₂ : Γ₂) :
    φ (g₁, g₂) = φ (g₁, 1) * φ (1, g₂) := by
  simpa using map_mul_of_mem_posTypeProjKernel hφ h1
    ((mem_posTypeProjKernel_inl_iff hφ h1).mpr hg₁) (1, g₂)

/-- **Projective-kernel marginal factorization (second coordinate)**: for normalized positive-type
$\varphi : \Gamma_1 \times \Gamma_2 \to \mathbb{C}$ and $g_2$ in the projective kernel of
$y \mapsto \varphi(1, y)$, $\varphi(g_1, g_2) = \varphi(g_1, 1)\,\varphi(1, g_2)$. -/
theorem map_prod_eq_mul_of_mem_posTypeProjKernel_snd {φ : Γ₁ × Γ₂ → ℂ}
    (hφ : IsPositiveType φ) (h1 : φ 1 = 1) (g₁ : Γ₁) {g₂ : Γ₂}
    (hg₂ : g₂ ∈ posTypeProjKernel (fun y ↦ φ (1, y)) hφ.snd_marginal h1) :
    φ (g₁, g₂) = φ (g₁, 1) * φ (1, g₂) := by
  simpa using map_mul_right_of_mem_posTypeProjKernel hφ h1
    ((mem_posTypeProjKernel_inr_iff hφ h1).mpr hg₂) (g₁, 1)

/-- If $\psi : \Gamma_1 \times \Gamma_2 \to \mathbb{C}$ is of positive type and $\|z\| = 1$, then
`Group.prodSlice ψ γ₂ z` is of positive type on $\Gamma_1$ for every $\gamma_2 \in \Gamma_2$. -/
theorem IsPositiveType.prodSlice {ψ : Γ₁ × Γ₂ → ℂ}
    (hψ : IsPositiveType ψ) (γ₂ : Γ₂) {z : ℂ} (hz : ‖z‖ = 1) :
    IsPositiveType (Group.prodSlice ψ γ₂ z) := by
  have hz_mul : z * star z = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz, one_pow,
      Complex.ofReal_one]
  rw [isPositiveType_iff]
  intro n x c
  let g : Fin (n + n) → Γ₁ × Γ₂ := Fin.append (fun r ↦ (x r, 1)) (fun r ↦ (x r, γ₂⁻¹))
  let w : Fin (n + n) → ℂ := Fin.append c (fun r ↦ star z * c r)
  have hq := (isPositiveType_iff ψ).mp hψ (n + n) g w
  have h_sum :
      (∑ i : Fin n, ∑ j : Fin n, c i * star (c j) * Group.prodSlice ψ γ₂ z ((x j)⁻¹ * x i)) =
        ∑ I : Fin (n + n), ∑ J : Fin (n + n), w I * star (w J) * ψ ((g J)⁻¹ * g I) := by
    symm
    rw [Fin.sum_univ_add]
    simp_rw [Fin.sum_univ_add, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [g, w, Fin.append_left, Fin.append_right, Prod.mk_mul_mk, Prod.inv_mk,
      inv_one, mul_one, one_mul, inv_inv, mul_inv_cancel, star_mul', star_star, prodSlice_apply]
    linear_combination (c i * star (c j) * ψ ((x j)⁻¹ * x i, 1)) * hz_mul
  rwa [h_sum]
end TensorAndMarginalTraces

section EquivariantProductTracesAndSlices
variable {Γ₁ Γ₂ G₁ G₂ : Type*} [Group Γ₁] [Group Γ₂] [Group G₁] [Group G₂]
  [MulDistribMulAction G₁ Γ₁] [MulDistribMulAction G₂ Γ₂]

/-- If $\varphi_1$ is $G_1$-invariant and $\varphi_2$ is $G_2$-invariant, then
$\varphi_1 \otimes \varphi_2$ is $(G_1 \times G_2)$-invariant. -/
lemma IsAutInvariant.prodPosType {φ₁ : Γ₁ → ℂ} {φ₂ : Γ₂ → ℂ}
    (hφ₁ : IsAutInvariant G₁ φ₁) (hφ₂ : IsAutInvariant G₂ φ₂) :
    IsAutInvariant (G₁ × G₂) (Group.prodPosType φ₁ φ₂) := by
  rw [isAutInvariant_iff] at hφ₁ hφ₂ ⊢
  intro g γ
  simp only [prodPosType_apply, prodMulDistribMulAction_smul_fst,
    prodMulDistribMulAction_smul_snd, hφ₁ g.1 γ.1, hφ₂ g.2 γ.2]

/-- If $\varphi : \Gamma_1 \times \Gamma_2 \to \mathbb{C}$ is $(G_1 \times G_2)$-invariant, then
its first marginal $\gamma_1 \mapsto \varphi(\gamma_1, 1)$ is $G_1$-invariant. -/
lemma IsAutInvariant.fst_marginal {φ : Γ₁ × Γ₂ → ℂ} (hφ : IsAutInvariant (G₁ × G₂) φ) :
    IsAutInvariant G₁ (fun γ₁ : Γ₁ ↦ φ (γ₁, 1)) :=
  (isAutInvariant_iff G₁ _).mpr fun g₁ γ₁ ↦ by
    simpa only [prodMulDistribMulAction_mk_smul_mk, smul_one] using
      (isAutInvariant_iff (G₁ × G₂) φ).mp hφ (g₁, 1) (γ₁, 1)

/-- If $\varphi : \Gamma_1 \times \Gamma_2 \to \mathbb{C}$ is $(G_1 \times G_2)$-invariant, then
its second marginal $\gamma_2 \mapsto \varphi(1, \gamma_2)$ is $G_2$-invariant. -/
lemma IsAutInvariant.snd_marginal {φ : Γ₁ × Γ₂ → ℂ} (hφ : IsAutInvariant (G₁ × G₂) φ) :
    IsAutInvariant G₂ (fun γ₂ : Γ₂ ↦ φ (1, γ₂)) :=
  (isAutInvariant_iff G₂ _).mpr fun g₂ γ₂ ↦ by
    simpa only [prodMulDistribMulAction_mk_smul_mk, smul_one] using
      (isAutInvariant_iff (G₁ × G₂) φ).mp hφ (1, g₂) (1, γ₂)

/-- If $\varphi_1 \in \mathrm{Tr}(\Gamma_1, G_1)$ and $\varphi_2 \in \mathrm{Tr}(\Gamma_2, G_2)$,
then $\varphi_1 \otimes \varphi_2 \in \mathrm{Tr}(\Gamma_1 \times \Gamma_2, G_1 \times G_2)$. -/
theorem IsInvariantTrace.prodPosType {φ₁ : Γ₁ → ℂ} {φ₂ : Γ₂ → ℂ}
    (hφ₁ : IsInvariantTrace G₁ φ₁) (hφ₂ : IsInvariantTrace G₂ φ₂) :
    IsInvariantTrace (G₁ × G₂) (Group.prodPosType φ₁ φ₂) :=
  (isInvariantTrace_iff (G₁ × G₂) _).mpr
    ⟨hφ₁.isPositiveType.prodPosType hφ₂.isPositiveType,
      prodPosType_one_of_one hφ₁.map_one hφ₂.map_one,
      hφ₁.autInvariant.prodPosType hφ₂.autInvariant⟩

/-- First marginal of $\varphi \in \mathrm{Tr}(\Gamma_1 \times \Gamma_2, G_1 \times G_2)$ lies in
$\mathrm{Tr}(\Gamma_1, G_1)$. -/
theorem IsInvariantTrace.fst_marginal {φ : Γ₁ × Γ₂ → ℂ} (hφ : IsInvariantTrace (G₁ × G₂) φ) :
    IsInvariantTrace G₁ (fun γ₁ : Γ₁ ↦ φ (γ₁, 1)) :=
  (isInvariantTrace_iff G₁ _).mpr
    ⟨hφ.isPositiveType.fst_marginal, hφ.map_one, hφ.autInvariant.fst_marginal⟩

/-- Second marginal of $\varphi \in \mathrm{Tr}(\Gamma_1 \times \Gamma_2, G_1 \times G_2)$ lies in
$\mathrm{Tr}(\Gamma_2, G_2)$. -/
theorem IsInvariantTrace.snd_marginal {φ : Γ₁ × Γ₂ → ℂ} (hφ : IsInvariantTrace (G₁ × G₂) φ) :
    IsInvariantTrace G₂ (fun γ₂ : Γ₂ ↦ φ (1, γ₂)) :=
  (isInvariantTrace_iff G₂ _).mpr
    ⟨hφ.isPositiveType.snd_marginal, hφ.map_one, hφ.autInvariant.snd_marginal⟩

/-- If $\psi : \Gamma_1 \times \Gamma_2 \to \mathbb{C}$ is $(G_1 \times G_2)$-invariant, then
`Group.prodSlice ψ γ₂ z` is $G_1$-invariant for all $\gamma_2 \in \Gamma_2$ and $z \in \mathbb{C}$.
-/
lemma IsAutInvariant.prodSlice {ψ : Γ₁ × Γ₂ → ℂ} (hψ : IsAutInvariant (G₁ × G₂) ψ)
    (γ₂ : Γ₂) (z : ℂ) : IsAutInvariant G₁ (Group.prodSlice ψ γ₂ z) := by
  rw [isAutInvariant_iff] at hψ ⊢
  intro g₁ γ₁
  have h (y : Γ₂) : ψ (g₁ • γ₁, y) = ψ (γ₁, y) := by
    simpa only [prodMulDistribMulAction_mk_smul_mk, one_smul] using hψ (g₁, 1) (γ₁, y)
  simp only [prodSlice_apply, h 1, h γ₂, h γ₂⁻¹]

/-- If $\Phi : \Gamma_1 \times \Gamma_2 \to \mathbb{C}$ is of positive type with first marginal in
$\mathrm{Char}(\Gamma_1, G_1)$ and dominates a $(G_1 \times G_2)$-invariant positive-type $\psi$,
then $S_{\psi, \gamma_2, z}(\gamma_1) = S_{\psi, \gamma_2, z}(1)\,\Phi(\gamma_1, 1)$ when
$\|z\| = 1$. -/
theorem prodSlice_eq_one_mul_of_dominated {Φ ψ : Γ₁ × Γ₂ → ℂ}
    (hΦ : IsPositiveType Φ) (hφ₁ : IsInvariantCharacter G₁ (fun γ₁ ↦ Φ (γ₁, 1)))
    (hψ : IsPositiveType ψ) (hψ_inv : IsAutInvariant (G₁ × G₂) ψ)
    (hdom : IsPositiveTypeDominated Φ ψ) (γ₂ : Γ₂) {z : ℂ} (hz : ‖z‖ = 1) (γ₁ : Γ₁) :
    prodSlice ψ γ₂ z γ₁ = prodSlice ψ γ₂ z 1 * Φ (γ₁, 1) := by
  let S : Γ₁ → ℂ := prodSlice ψ γ₂ z
  have hS_pos : IsPositiveType S := hψ.prodSlice γ₂ hz
  have hS_inv : IsAutInvariant G₁ S := hψ_inv.prodSlice γ₂ z
  let θ : Γ₁ → ℂ := (4⁻¹ : ℝ) • S
  have hθ_pos : IsPositiveType θ := hS_pos.smul_of_nonneg (by norm_num)
  have hθ_inv : IsAutInvariant G₁ θ :=
    (isAutInvariant_iff G₁ θ).mpr fun g x ↦ by
      simp only [θ, Pi.smul_apply, (isAutInvariant_iff G₁ S).mp hS_inv g x]
  have hθ_dom : IsPositiveTypeDominated (fun x ↦ Φ (x, 1)) θ := by
    have h_diff : (fun x ↦ Φ (x, 1)) - θ =
        (4⁻¹ : ℝ) • (prodSlice (Φ - ψ) γ₂ z + prodSlice Φ γ₂ (-z)) := by
      rw [prodSlice_sub_first, smul_sub, smul_smul]; norm_num [θ, S]
    rw [isPositiveTypeDominated_iff, h_diff]
    exact ((hdom.isPositiveType_sub.prodSlice γ₂ hz).add
      (hΦ.prodSlice γ₂ (by rwa [norm_neg]))).smul_of_nonneg (by norm_num)
  have h_prop := congrFun (hφ₁.eq_re_one_smul_of_dominated hθ_pos hθ_inv hθ_dom) γ₁
  simp only [θ, Pi.smul_apply, Complex.real_smul, Complex.re_ofReal_mul, Complex.ofReal_mul,
    hS_pos.coe_re_one] at h_prop
  exact mul_left_cancel₀ (by norm_num : ((4⁻¹ : ℝ) : ℂ) ≠ 0)
    (by simpa only [mul_assoc] using h_prop)

/-- **General slice factorization (first marginal)**: if $\Phi : \Gamma_1 \times \Gamma_2 \to
\mathbb{C}$ is of positive type with first marginal in $\mathrm{Char}(\Gamma_1, G_1)$, then every
$(G_1 \times G_2)$-invariant positive-type function $\psi$ dominated by $\Phi$ satisfies
$\psi(\gamma_1, \gamma_2) = \Phi(\gamma_1, 1)\,\psi(1, \gamma_2)$. -/
theorem eq_fst_marginal_mul_of_dominated {Φ ψ : Γ₁ × Γ₂ → ℂ}
    (hΦ : IsPositiveType Φ) (hφ₁ : IsInvariantCharacter G₁ (fun γ₁ ↦ Φ (γ₁, 1)))
    (hψ : IsPositiveType ψ) (hψ_inv : IsAutInvariant (G₁ × G₂) ψ)
    (hdom : IsPositiveTypeDominated Φ ψ) (γ₁ : Γ₁) (γ₂ : Γ₂) :
    ψ (γ₁, γ₂) = Φ (γ₁, 1) * ψ (1, γ₂) := by
  have h1 := prodSlice_eq_one_mul_of_dominated hΦ hφ₁ hψ hψ_inv hdom γ₂ norm_one γ₁
  have hm1 := prodSlice_eq_one_mul_of_dominated hΦ hφ₁ hψ hψ_inv hdom γ₂
    (by simp : ‖(-1 : ℂ)‖ = 1) γ₁
  have hI := prodSlice_eq_one_mul_of_dominated hΦ hφ₁ hψ hψ_inv hdom γ₂ Complex.norm_I γ₁
  have hmI := prodSlice_eq_one_mul_of_dominated hΦ hφ₁ hψ hψ_inv hdom γ₂
    (by simp : ‖-Complex.I‖ = 1) γ₁
  have hp_γ₁ := prodSlice_polarization ψ γ₂ γ₁
  have hp_1 := prodSlice_polarization ψ γ₂ 1
  have h4 : 4 * ψ (γ₁, γ₂) = 4 * (Φ (γ₁, 1) * ψ (1, γ₂)) := by
    linear_combination -hp_γ₁ + hp_1 * Φ (γ₁, 1) + h1 - hm1 - Complex.I * hI + Complex.I * hmI
  exact mul_left_cancel₀ (by norm_num : (4 : ℂ) ≠ 0) h4

/-- **General slice factorization (second marginal)**: if $\Phi : \Gamma_1 \times \Gamma_2 \to
\mathbb{C}$ is of positive type with second marginal in $\mathrm{Char}(\Gamma_2, G_2)$, then every
$(G_1 \times G_2)$-invariant positive-type function $\psi$ dominated by $\Phi$ satisfies
$\psi(\gamma_1, \gamma_2) = \psi(\gamma_1, 1)\,\Phi(1, \gamma_2)$. -/
theorem eq_snd_marginal_mul_of_dominated {Φ ψ : Γ₁ × Γ₂ → ℂ}
    (hΦ : IsPositiveType Φ) (hφ₂ : IsInvariantCharacter G₂ (fun γ₂ ↦ Φ (1, γ₂)))
    (hψ : IsPositiveType ψ) (hψ_inv : IsAutInvariant (G₁ × G₂) ψ)
    (hdom : IsPositiveTypeDominated Φ ψ) (γ₁ : Γ₁) (γ₂ : Γ₂) :
    ψ (γ₁, γ₂) = ψ (γ₁, 1) * Φ (1, γ₂) := by
  let e : Γ₂ × Γ₁ ≃* Γ₁ × Γ₂ := MulEquiv.prodComm
  have hψ_swap_inv : IsAutInvariant (G₂ × G₁) (ψ ∘ e) :=
    (isAutInvariant_iff (G₂ × G₁) _).mpr fun g x ↦
      (isAutInvariant_iff (G₁ × G₂) ψ).mp hψ_inv (g.2, g.1) (x.2, x.1)
  have h : ψ (γ₁, γ₂) = Φ (1, γ₂) * ψ (γ₁, 1) :=
    eq_fst_marginal_mul_of_dominated (hΦ.comp_monoidHom e.toMonoidHom) hφ₂
      (hψ.comp_monoidHom e.toMonoidHom) hψ_swap_inv (hdom.comp_monoidHom e.toMonoidHom) γ₂ γ₁
  exact h.trans (mul_comm _ _)

/-- If $\varphi \in \mathrm{Tr}(\Gamma_1 \times \Gamma_2, G_1 \times G_2)$ has first marginal in
$\mathrm{Char}(\Gamma_1, G_1)$, then $\varphi$ factors as the tensor product of its marginals. -/
theorem IsInvariantTrace.eq_prodPosType_of_isInvariantCharacter_fst {φ : Γ₁ × Γ₂ → ℂ}
    (hφ : IsInvariantTrace (G₁ × G₂) φ)
    (hφ₁ : IsInvariantCharacter G₁ (fun γ₁ ↦ φ (γ₁, 1))) :
    φ = Group.prodPosType (fun γ₁ ↦ φ (γ₁, 1)) (fun γ₂ ↦ φ (1, γ₂)) := by
  ext ⟨γ₁, γ₂⟩
  exact eq_fst_marginal_mul_of_dominated hφ.isPositiveType hφ₁ hφ.isPositiveType hφ.autInvariant
    (IsPositiveTypeDominated.refl φ) γ₁ γ₂

/-- **Extremality equivalence for tensor-product traces**: for $\varphi_1 \in
\mathrm{Tr}(\Gamma_1, G_1)$ and $\varphi_2 \in \mathrm{Tr}(\Gamma_2, G_2)$,
$\varphi_1 \otimes \varphi_2 \in \mathrm{Char}(\Gamma_1 \times \Gamma_2, G_1 \times G_2)$ iff
$\varphi_1 \in \mathrm{Char}(\Gamma_1, G_1)$ and $\varphi_2 \in \mathrm{Char}(\Gamma_2, G_2)$. -/
theorem isInvariantCharacter_prodPosType_iff {φ₁ : Γ₁ → ℂ} {φ₂ : Γ₂ → ℂ}
    (hφ₁ : IsInvariantTrace G₁ φ₁) (hφ₂ : IsInvariantTrace G₂ φ₂) :
    IsInvariantCharacter (G₁ × G₂) (prodPosType φ₁ φ₂) ↔
      IsInvariantCharacter G₁ φ₁ ∧ IsInvariantCharacter G₂ φ₂ := by
  constructor
  · intro hchar
    refine ⟨isInvariantCharacter_iff_dominated_proportional.mpr
        ⟨hφ₁, fun ψ₁ hψ₁ hψ₁_inv hdom₁ ↦ ?_⟩,
      isInvariantCharacter_iff_dominated_proportional.mpr
        ⟨hφ₂, fun ψ₂ hψ₂ hψ₂_inv hdom₂ ↦ ?_⟩⟩
    · have h_eq := hchar.eq_re_one_smul_of_dominated (hψ₁.prodPosType hφ₂.isPositiveType)
        (hψ₁_inv.prodPosType hφ₂.autInvariant) (hdom₁.prodPosType_left hφ₂.isPositiveType)
      ext γ₁
      simpa only [prodPosType_apply, hφ₂.map_one, mul_one, Prod.fst_one, Prod.snd_one,
        Pi.smul_apply] using congrFun h_eq (γ₁, 1)
    · have h_eq := hchar.eq_re_one_smul_of_dominated (hφ₁.isPositiveType.prodPosType hψ₂)
        (hφ₁.autInvariant.prodPosType hψ₂_inv)
        (IsPositiveTypeDominated.prodPosType_right hφ₁.isPositiveType hdom₂)
      ext γ₂
      simpa only [prodPosType_apply, hφ₁.map_one, one_mul, Prod.fst_one, Prod.snd_one,
        Pi.smul_apply] using congrFun h_eq (1, γ₂)
  · rintro ⟨hc₁, hc₂⟩
    rw [isInvariantCharacter_iff_dominated_proportional]
    refine ⟨hφ₁.prodPosType hφ₂, fun ψ hψ hψ_inv hdom ↦ ?_⟩
    have hm₁ : (fun γ₁ ↦ prodPosType φ₁ φ₂ (γ₁, 1)) = φ₁ :=
      funext (prodPosType_inl_of_one φ₁ hφ₂.map_one)
    have h_slice := eq_fst_marginal_mul_of_dominated
      (hφ₁.isPositiveType.prodPosType hφ₂.isPositiveType) (hm₁.symm ▸ hc₁) hψ hψ_inv hdom
    let ψ₂ : Γ₂ → ℂ := fun γ₂ ↦ ψ (1, γ₂)
    have hψ₂_dom : IsPositiveTypeDominated φ₂ ψ₂ := by
      have h_sub : φ₂ - ψ₂ = fun γ₂ ↦ (prodPosType φ₁ φ₂ - ψ) (1, γ₂) := by
        ext γ₂; simp only [ψ₂, Pi.sub_apply, prodPosType_inr_of_one φ₂ hφ₁.map_one]
      rw [isPositiveTypeDominated_iff, h_sub]
      exact hdom.isPositiveType_sub.snd_marginal
    have hψ₂_eq := hc₂.eq_re_one_smul_of_dominated hψ.snd_marginal hψ_inv.snd_marginal hψ₂_dom
    ext ⟨γ₁, γ₂⟩
    rw [h_slice γ₁ γ₂, prodPosType_inl_of_one φ₁ hφ₂.map_one]
    have hγ₂ := congrFun hψ₂_eq γ₂
    simp only [Pi.smul_apply, Complex.real_smul] at hγ₂
    rw [hγ₂]
    simp only [Pi.smul_apply, prodPosType_apply, Complex.real_smul, Prod.mk_one_one, mul_left_comm]

/-- Tensor product of $\varphi_1 \in \mathrm{Char}(\Gamma_1, G_1)$ and
$\varphi_2 \in \mathrm{Char}(\Gamma_2, G_2)$ lies in
$\mathrm{Char}(\Gamma_1 \times \Gamma_2, G_1 \times G_2)$. -/
theorem IsInvariantCharacter.prodPosType {φ₁ : Γ₁ → ℂ} {φ₂ : Γ₂ → ℂ}
    (hφ₁ : IsInvariantCharacter G₁ φ₁) (hφ₂ : IsInvariantCharacter G₂ φ₂) :
    IsInvariantCharacter (G₁ × G₂) (Group.prodPosType φ₁ φ₂) :=
  (isInvariantCharacter_prodPosType_iff hφ₁.isInvariantTrace hφ₂.isInvariantTrace).mpr ⟨hφ₁, hφ₂⟩
end EquivariantProductTracesAndSlices

section GroupTraceAndCharacterSpecializations
variable {Γ₁ Γ₂ : Type*} [Group Γ₁] [Group Γ₂]

/-- If $\varphi_1 \in \mathrm{Tr}(\Gamma_1)$ and $\varphi_2 \in \mathrm{Tr}(\Gamma_2)$, then
$\varphi_1 \otimes \varphi_2 \in \mathrm{Tr}(\Gamma_1 \times \Gamma_2)$. -/
theorem IsGroupTrace.prodPosType {φ₁ : Γ₁ → ℂ} {φ₂ : Γ₂ → ℂ}
    (hφ₁ : IsGroupTrace φ₁) (hφ₂ : IsGroupTrace φ₂) :
    IsGroupTrace (Group.prodPosType φ₁ φ₂) :=
  isGroupTrace_prod_iff_isInvariantTrace.mpr
    (((isGroupTrace_iff_isInvariantTrace φ₁).mp hφ₁).prodPosType
      ((isGroupTrace_iff_isInvariantTrace φ₂).mp hφ₂))

/-- First marginal of $\varphi \in \mathrm{Tr}(\Gamma_1 \times \Gamma_2)$ lies in
$\mathrm{Tr}(\Gamma_1)$. -/
theorem IsGroupTrace.fst_marginal {φ : Γ₁ × Γ₂ → ℂ} (hφ : IsGroupTrace φ) :
    IsGroupTrace (fun γ₁ : Γ₁ ↦ φ (γ₁, 1)) := hφ.comp_monoidHom (MonoidHom.inl Γ₁ Γ₂)

/-- Second marginal of $\varphi \in \mathrm{Tr}(\Gamma_1 \times \Gamma_2)$ lies in
$\mathrm{Tr}(\Gamma_2)$. -/
theorem IsGroupTrace.snd_marginal {φ : Γ₁ × Γ₂ → ℂ} (hφ : IsGroupTrace φ) :
    IsGroupTrace (fun γ₂ : Γ₂ ↦ φ (1, γ₂)) := hφ.comp_monoidHom (MonoidHom.inr Γ₁ Γ₂)

/-- If $\varphi \in \mathrm{Tr}(\Gamma_1 \times \Gamma_2)$ has first marginal in
$\mathrm{Char}(\Gamma_1)$, then $\varphi$ factors as the tensor product of its two marginals. -/
theorem IsGroupTrace.eq_prodPosType_of_isGroupCharacter_fst {φ : Γ₁ × Γ₂ → ℂ}
    (hφ : IsGroupTrace φ) (hφ₁ : IsGroupCharacter (fun γ₁ ↦ φ (γ₁, 1))) :
    φ = Group.prodPosType (fun γ₁ ↦ φ (γ₁, 1)) (fun γ₂ ↦ φ (1, γ₂)) :=
  (isGroupTrace_prod_iff_isInvariantTrace.mp hφ).eq_prodPosType_of_isInvariantCharacter_fst
    ((isGroupCharacter_iff _).mp hφ₁)

/-- For $\varphi_1 \in \mathrm{Tr}(\Gamma_1)$ and $\varphi_2 \in \mathrm{Tr}(\Gamma_2)$,
$\varphi_1 \otimes \varphi_2 \in \mathrm{Char}(\Gamma_1 \times \Gamma_2)$ iff
$\varphi_1 \in \mathrm{Char}(\Gamma_1)$ and $\varphi_2 \in \mathrm{Char}(\Gamma_2)$. -/
theorem isGroupCharacter_prodPosType_iff {φ₁ : Γ₁ → ℂ} {φ₂ : Γ₂ → ℂ}
    (hφ₁ : IsGroupTrace φ₁) (hφ₂ : IsGroupTrace φ₂) :
    IsGroupCharacter (prodPosType φ₁ φ₂) ↔ IsGroupCharacter φ₁ ∧ IsGroupCharacter φ₂ := by
  rw [isGroupCharacter_prod_iff_isInvariantCharacter, isGroupCharacter_iff, isGroupCharacter_iff]
  exact isInvariantCharacter_prodPosType_iff
    ((isGroupTrace_iff_isInvariantTrace φ₁).mp hφ₁)
    ((isGroupTrace_iff_isInvariantTrace φ₂).mp hφ₂)

/-- Tensor product of Thoma characters $\varphi_1 \in \mathrm{Char}(\Gamma_1)$ and
$\varphi_2 \in \mathrm{Char}(\Gamma_2)$ lies in $\mathrm{Char}(\Gamma_1 \times \Gamma_2)$. -/
theorem IsGroupCharacter.prodPosType {φ₁ : Γ₁ → ℂ} {φ₂ : Γ₂ → ℂ}
    (hφ₁ : IsGroupCharacter φ₁) (hφ₂ : IsGroupCharacter φ₂) :
    IsGroupCharacter (Group.prodPosType φ₁ φ₂) :=
  (isGroupCharacter_prodPosType_iff hφ₁.isGroupTrace hφ₂.isGroupTrace).mpr ⟨hφ₁, hφ₂⟩
end GroupTraceAndCharacterSpecializations

section ConcreteWitnesses
/-- Non-constant tensor-product Thoma character witness on $S_3 \times S_3$. -/
theorem isGroupCharacter_prodPosType_permSignChar :
    IsGroupCharacter (prodPosType permSignChar permSignChar) ∧
      prodPosType permSignChar permSignChar (Equiv.swap 0 1, 1) ≠ 1 := by
  refine ⟨isGroupCharacter_permSignChar.prodPosType isGroupCharacter_permSignChar, ?_⟩
  rw [prodPosType_mk, permSignChar_swap_eq_neg_one, permSignChar_apply, map_one]; norm_num

/-- Non-extremal tensor-product trace witness on $S_3 \times S_3$: tensoring `Group.permSignChar`
with $\frac{1}{2}(1 + \delta_e)$ yields a trace in $\mathrm{Tr}(S_3 \times S_3)$ outside
$\mathrm{Char}(S_3 \times S_3)$. -/
theorem not_isGroupCharacter_prodPosType_permSignChar_midpoint :
    let μ : Equiv.Perm (Fin 3) → ℂ :=
      (2⁻¹ : ℝ) • (fun _ ↦ (1 : ℂ)) + (2⁻¹ : ℝ) • diracIndicator (Equiv.Perm (Fin 3))
    IsGroupTrace (prodPosType permSignChar μ) ∧
      ¬ IsGroupCharacter (prodPosType permSignChar μ) := by
  intro μ
  have hμ_tr : IsGroupTrace μ := mem_groupTraceSet_iff.mp <|
    convex_groupTraceSet
      (mem_groupTraceSet_iff.mpr isGroupCharacter_const_one.isGroupTrace)
      (mem_groupTraceSet_iff.mpr isGroupTrace_diracIndicator)
      (by norm_num) (by norm_num) (by norm_num)
  refine ⟨isGroupCharacter_permSignChar.isGroupTrace.prodPosType hμ_tr, fun hchar ↦ ?_⟩
  have hμ_char : IsGroupCharacter μ :=
    ((isGroupCharacter_prodPosType_iff isGroupCharacter_permSignChar.isGroupTrace hμ_tr).mp hchar).2
  have h_seg : μ ∈ openSegment ℝ (fun _ : Equiv.Perm (Fin 3) ↦ (1 : ℂ))
      (diracIndicator (Equiv.Perm (Fin 3))) :=
    ⟨2⁻¹, 2⁻¹, by norm_num, by norm_num, by norm_num, rfl⟩
  have h_eq := ((isInvariantCharacter_iff _ μ).mp ((isGroupCharacter_iff μ).mp hμ_char)).2
    (mem_invariantTraceSet_iff.mpr IsInvariantTrace.const_one)
    (mem_invariantTraceSet_iff.mpr IsInvariantTrace.diracIndicator) h_seg
  have h_eval := congrFun h_eq (Equiv.swap 0 1)
  have hne : Equiv.swap (0 : Fin 3) 1 ≠ 1 := by decide
  simp only [μ, Pi.add_apply, Pi.smul_apply, diracIndicator_of_ne_one hne,
    Complex.real_smul] at h_eval
  norm_num at h_eval
end ConcreteWitnesses
end Group
