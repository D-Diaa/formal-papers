module

public import PaperLib.RepresentationTheory.PositiveDefinite.InvariantCharacter
public import Mathlib.Analysis.Complex.Circle

/-!
# Kernels, Projective Kernels, and Quotient Pullbacks of Group Traces

This module develops the subgroup, circle-character, automorphism-invariance, and normality
structure of the kernel $K_\varphi = \{\gamma \in \Gamma \mid \varphi(\gamma) = 1\}$ and projective
kernel $P_\varphi = \{\gamma \in \Gamma \mid \|\varphi(\gamma)\| = 1\}$ of a normalized function
$\varphi : \Gamma \to \mathbb{C}$ of positive type, together with the canonical descent and pullback
bijections for automorphism-invariant traces $\mathrm{Tr}(\Gamma, G)$, extreme-point characters
$\mathrm{Char}(\Gamma, G)$, conjugation-invariant group traces $\mathrm{Tr}(\Gamma)$, and Thoma
characters $\mathrm{Char}(\Gamma)$ along normal quotients, surjective group homomorphisms, and
equivariant group isomorphisms, as well as concrete kernel witnesses for the Dirac indicator and the
alternating sign character on $S_3 = \mathrm{Equiv.Perm}(\mathrm{Fin}\,3)$.

## Main declarations

* `Group.posTypeKernel`, `Group.posTypeProjKernel`, `Group.posTypeProjKernelCircleHom`: kernel
  subgroup $K_\varphi$, projective kernel subgroup $P_\varphi$, and the unit-circle character
  $\varphi|_{P_\varphi} : P_\varphi \to^* \mathbb{S}^1$.
* `Group.IsInvariantTrace.mul_inv_mem_posTypeKernel`, `Group.IsGroupTrace.normal_posTypeKernel`,
  `Group.IsGroupTrace.normal_posTypeProjKernel`: $G$-invariance and normality of $K_\varphi$ and
  $P_\varphi$.
* `Group.isGroupTrace_comp_iff`, `Group.isGroupCharacter_comp_iff`,
  `Group.comp_monoidHom_mem_groupTraceSet`, `Group.restrict_mem_groupTraceSet`: surjective pullback
  equivalences, homomorphism pullback of traces, and subgroup restriction of group traces.
* `Group.groupTraceSetEquivOfMulEquiv`, `Group.groupCharacterSetEquivOfMulEquiv`,
  `Group.invariantTraceSetEquivOfEquivariantMulEquiv`,
  `Group.invariantCharacterSetEquivOfEquivariantMulEquiv`: canonical pullback bijections induced by
  group isomorphisms and $G$-equivariant group isomorphisms.
* `Group.quotientMulDistribMulAction`, `Group.descendQuotient`,
  `Group.quotientInvariantTraceEquiv`, `Group.quotientInvariantCharacterEquiv`,
  `Group.quotientGroupTraceEquiv`, `Group.quotientGroupCharacterEquiv`,
  `Group.quotientGroupTraceKernelEquiv`, `Group.quotientGroupCharacterKernelEquiv`: induced quotient
  $G$-action and canonical normal-quotient pullback bijections in elementwise and kernel-inclusion
  forms.
* `Group.posTypeKernel_diracIndicator_eq_bot`, `Group.posTypeProjKernel_diracIndicator_eq_bot`,
  `Group.posTypeProjKernel_permSignChar_eq_top`, `Group.bot_lt_posTypeKernel_permSignChar`,
  `Group.posTypeKernel_permSignChar_lt_posTypeProjKernel`: Dirac trace kernels and strict separation
  $\bot < K_\varepsilon < P_\varepsilon = \top$ for the alternating sign character on $S_3$.

## Source correspondence

* Section (`sec:trace_kernels_quotients`): trace kernels, projective kernels, quotient pullbacks.
* Definition (`def:group_trace_kernels`): `Group.posTypeKernel`, `Group.mem_posTypeKernel_iff`,
  `Group.le_posTypeKernel_iff`, `Group.posTypeProjKernel`, `Group.mem_posTypeProjKernel_iff`,
  `Group.le_posTypeProjKernel_iff`.
* Proposition (`prop:group_trace_kernels_properties`):
  `Group.IsPositiveType.map_mul_right_of_mem_projKernel`,
  `Group.IsPositiveType.map_mul_of_mem_projKernel`, `Group.map_mul_right_of_mem_posTypeProjKernel`,
  `Group.map_mul_of_mem_posTypeProjKernel`, `Group.posTypeKernel_le_posTypeProjKernel`,
  `Group.posTypeProjKernelCircleHom`, `Group.coe_posTypeProjKernelCircleHom_apply`,
  `Group.posTypeProjKernelCircleHom_eq_one_iff`, `Group.ker_posTypeProjKernelCircleHom`,
  `Group.map_subtype_ker_posTypeProjKernelCircleHom`,
  `Group.IsInvariantTrace.mul_inv_mem_posTypeKernel`, `Group.mem_posTypeKernel_smul_iff`,
  `Group.mem_posTypeProjKernel_smul_iff`, `Group.posTypeProjKernelCircleHom_smul`,
  `Group.IsGroupTrace.normal_posTypeKernel`, `Group.IsGroupTrace.normal_posTypeProjKernel`.
* Theorem (`thm:quotient_and_isomorphism_trace_bijections`): `Group.IsGroupTrace.comp_monoidHom`,
  `Group.comp_monoidHom_mem_groupTraceSet`, `Group.restrict_mem_groupTraceSet`,
  `Group.isGroupTrace_comp_iff`, `Group.isGroupCharacter_comp_iff` (with positive-type surjective
  pullback given by `Group.isPositiveType_comp_of_surjective`),
  `Group.isAutInvariant_conjAct_comp_mulEquiv_iff`, `Group.isGroupTrace_comp_mulEquiv_iff`,
  `Group.groupTraceSetEquivOfMulEquiv`, `Group.isGroupCharacter_comp_mulEquiv_iff`,
  `Group.groupCharacterSetEquivOfMulEquiv`, `Group.symm_map_smul_of_equivariant`,
  `Group.isAutInvariant_comp_equivariant_mulEquiv_iff`,
  `Group.isInvariantTrace_comp_equivariant_mulEquiv_iff`,
  `Group.invariantTraceSetEquivOfEquivariantMulEquiv`,
  `Group.IsInvariantCharacter.comp_equivariant_mulEquiv`,
  `Group.isInvariantCharacter_comp_equivariant_mulEquiv_iff`,
  `Group.invariantCharacterSetEquivOfEquivariantMulEquiv`, `Group.descendQuotient`,
  `Group.isPositiveType_comp_quotientMk'_iff`, `Group.quotientMulDistribMulAction`,
  `Group.quotientMulDistribMulAction_smul_mk`, `Group.quotientInvariantTraceEquiv`,
  `Group.quotientInvariantCharacterEquiv`, `Group.isInvariantTrace_comp_quotientMk'_iff`,
  `Group.image_comp_quotientMk'_invariantTraceSet`,
  `Group.mem_invariantCharacterSet_comp_quotientMk'_iff`,
  `Group.image_comp_quotientMk'_invariantCharacterSet`, `Group.quotientGroupTraceEquiv`,
  `Group.quotientGroupCharacterEquiv`, `Group.quotientGroupTraceKernelEquiv`,
  `Group.quotientGroupCharacterKernelEquiv`.
* Proposition (`prop:trace_kernels_dirac_and_symmetric_group`):
  `Group.posTypeProjKernel_diracIndicator_eq_bot`, `Group.posTypeKernel_diracIndicator_eq_bot`,
  `Group.posTypeProjKernel_permSignChar_eq_top`, `Group.bot_lt_posTypeKernel_permSignChar`,
  `Group.posTypeKernel_permSignChar_lt_posTypeProjKernel`.
-/

@[expose] public section

namespace Group

section TraceKernels

variable {Γ : Type*} [Group Γ]

/-- If $\varphi : \Gamma \to \mathbb{C}$ is of positive type with $\varphi(1) = 1$ and
$\|\varphi(x)\| = 1$, then $\varphi(yx) = \varphi(y)\varphi(x)$ for all $y \in \Gamma$. -/
lemma IsPositiveType.map_mul_right_of_mem_projKernel {φ : Γ → ℂ}
    (hφ : IsPositiveType φ) (h1 : φ 1 = 1) {x : Γ} (hx : ‖φ x‖ = 1) (y : Γ) :
    φ (y * x) = φ y * φ x := by
  have h := hφ.norm_mul_sub_sq_le h1 x y
  rw [hx, one_pow, sub_self] at h
  have h0 : ‖φ (y * x) - φ x * φ y‖ = 0 := by nlinarith [norm_nonneg (φ (y * x) - φ x * φ y)]
  rw [sub_eq_zero.mp (norm_eq_zero.mp h0), mul_comm]

/-- If $\varphi : \Gamma \to \mathbb{C}$ is of positive type with $\varphi(1) = 1$ and
$\|\varphi(x)\| = 1$, then $\varphi(xy) = \varphi(x)\varphi(y)$ for all $y \in \Gamma$. -/
lemma IsPositiveType.map_mul_of_mem_projKernel {φ : Γ → ℂ}
    (hφ : IsPositiveType φ) (h1 : φ 1 = 1) {x : Γ} (hx : ‖φ x‖ = 1) (y : Γ) :
    φ (x * y) = φ x * φ y := by
  have hx_inv : ‖φ x⁻¹‖ = 1 := by rw [hφ.map_inv_eq_star, norm_star, hx]
  have h_star := congrArg star (hφ.map_mul_right_of_mem_projKernel h1 hx_inv y⁻¹)
  have h_inv : (y⁻¹ * x⁻¹)⁻¹ = x * y := by group
  rw [← hφ.map_inv_eq_star (y⁻¹ * x⁻¹), h_inv, star_mul',
    ← hφ.map_inv_eq_star y⁻¹, ← hφ.map_inv_eq_star x⁻¹, inv_inv, inv_inv, mul_comm] at h_star
  exact h_star

/-- The *kernel* $K_\varphi = \{\gamma \in \Gamma \mid \varphi(\gamma) = 1\}$ of a normalized
function $\varphi : \Gamma \to \mathbb{C}$ of positive type as a subgroup of $\Gamma$. -/
def posTypeKernel (φ : Γ → ℂ) (hφ : IsPositiveType φ) (h1 : φ 1 = 1) : Subgroup Γ where
  carrier := {γ : Γ | φ γ = 1}
  one_mem' := h1
  mul_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    have hx_norm : ‖φ x‖ = 1 := by simp only [hx, norm_one]
    rw [hφ.map_mul_of_mem_projKernel h1 hx_norm y, hx, hy, mul_one]
  inv_mem' {x} hx := by
    simp only [Set.mem_ofPred_eq] at hx ⊢
    rw [hφ.map_inv_eq_star x, hx, star_one]

lemma posTypeKernel_def (φ : Γ → ℂ) (hφ : IsPositiveType φ) (h1 : φ 1 = 1) :
    (posTypeKernel φ hφ h1 : Set Γ) = {γ : Γ | φ γ = 1} := rfl

/-- An element $\gamma \in \Gamma$ belongs to $K_\varphi$ if and only if $\varphi(\gamma) = 1$. -/
@[simp, grind =]
lemma mem_posTypeKernel_iff {φ : Γ → ℂ} {hφ : IsPositiveType φ} {h1 : φ 1 = 1} {γ : Γ} :
    γ ∈ posTypeKernel φ hφ h1 ↔ φ γ = 1 := Iff.rfl

/-- A subgroup $N \le \Gamma$ is contained in $K_\varphi$ if and only if $\varphi(n) = 1$ for all
$n \in N$. -/
@[simp, grind =]
lemma le_posTypeKernel_iff {φ : Γ → ℂ} {hφ : IsPositiveType φ} {h1 : φ 1 = 1} {N : Subgroup Γ} :
    N ≤ posTypeKernel φ hφ h1 ↔ ∀ n ∈ N, φ n = 1 := ⟨fun h _ hn ↦ h hn, fun h n hn ↦ h n hn⟩

/-- The *projective kernel* $P_\varphi = \{\gamma \in \Gamma \mid \|\varphi(\gamma)\| = 1\}$ of a
normalized function $\varphi : \Gamma \to \mathbb{C}$ of positive type as a subgroup of $\Gamma$. -/
def posTypeProjKernel (φ : Γ → ℂ) (hφ : IsPositiveType φ) (h1 : φ 1 = 1) : Subgroup Γ where
  carrier := {γ : Γ | ‖φ γ‖ = 1}
  one_mem' := by simp only [Set.mem_ofPred_eq, h1, norm_one]
  mul_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    rw [hφ.map_mul_of_mem_projKernel h1 hx y, norm_mul, hx, hy, mul_one]
  inv_mem' {x} hx := by
    simp only [Set.mem_ofPred_eq] at hx ⊢
    rw [hφ.map_inv_eq_star x, norm_star, hx]

lemma posTypeProjKernel_def (φ : Γ → ℂ) (hφ : IsPositiveType φ) (h1 : φ 1 = 1) :
    (posTypeProjKernel φ hφ h1 : Set Γ) = {γ : Γ | ‖φ γ‖ = 1} := rfl

/-- An element $\gamma \in \Gamma$ belongs to $P_\varphi$ iff $\|\varphi(\gamma)\| = 1$. -/
@[simp, grind =]
lemma mem_posTypeProjKernel_iff {φ : Γ → ℂ} {hφ : IsPositiveType φ} {h1 : φ 1 = 1} {γ : Γ} :
    γ ∈ posTypeProjKernel φ hφ h1 ↔ ‖φ γ‖ = 1 := Iff.rfl

/-- A subgroup $N \le \Gamma$ is contained in $P_\varphi$ iff $\|\varphi(n)\| = 1$ for all
$n \in N$. -/
@[simp, grind =]
lemma le_posTypeProjKernel_iff {φ : Γ → ℂ} {hφ : IsPositiveType φ} {h1 : φ 1 = 1} {N : Subgroup Γ} :
    N ≤ posTypeProjKernel φ hφ h1 ↔ ∀ n ∈ N, ‖φ n‖ = 1 := ⟨fun h _ hn ↦ h hn, fun h n hn ↦ h n hn⟩

/-- Right multiplicativity $\varphi(yx) = \varphi(y)\varphi(x)$ for $x \in P_\varphi$. -/
theorem map_mul_right_of_mem_posTypeProjKernel {φ : Γ → ℂ} (hφ : IsPositiveType φ) (h1 : φ 1 = 1)
    {x : Γ} (hx : x ∈ posTypeProjKernel φ hφ h1) (y : Γ) : φ (y * x) = φ y * φ x :=
  hφ.map_mul_right_of_mem_projKernel h1 (mem_posTypeProjKernel_iff.mp hx) y

/-- Left multiplicativity $\varphi(xy) = \varphi(x)\varphi(y)$ for $x \in P_\varphi$. -/
theorem map_mul_of_mem_posTypeProjKernel {φ : Γ → ℂ} (hφ : IsPositiveType φ) (h1 : φ 1 = 1)
    {x : Γ} (hx : x ∈ posTypeProjKernel φ hφ h1) (y : Γ) : φ (x * y) = φ x * φ y :=
  hφ.map_mul_of_mem_projKernel h1 (mem_posTypeProjKernel_iff.mp hx) y

/-- The kernel $K_\varphi$ is contained in the projective kernel $P_\varphi$. -/
lemma posTypeKernel_le_posTypeProjKernel {φ : Γ → ℂ} (hφ : IsPositiveType φ) (h1 : φ 1 = 1) :
    posTypeKernel φ hφ h1 ≤ posTypeProjKernel φ hφ h1 :=
  fun _ hγ ↦ by simp only [mem_posTypeProjKernel_iff, mem_posTypeKernel_iff.mp hγ, norm_one]

/-- The unit-circle group homomorphism $\varphi|_{P_\varphi} : P_\varphi \to^* \mathbb{S}^1$
induced by restricting a normalized function $\varphi$ of positive type to $P_\varphi$. -/
def posTypeProjKernelCircleHom (φ : Γ → ℂ) (hφ : IsPositiveType φ) (h1 : φ 1 = 1) :
    posTypeProjKernel φ hφ h1 →* Circle where
  toFun x := ⟨φ x.1, mem_sphere_zero_iff_norm.mpr (mem_posTypeProjKernel_iff.mp x.2)⟩
  map_one' := Subtype.ext h1
  map_mul' x y :=
    Subtype.ext (hφ.map_mul_of_mem_projKernel h1 (mem_posTypeProjKernel_iff.mp x.2) y.1)

lemma posTypeProjKernelCircleHom_def (φ : Γ → ℂ) (hφ : IsPositiveType φ) (h1 : φ 1 = 1)
    (x : posTypeProjKernel φ hφ h1) :
    posTypeProjKernelCircleHom φ hφ h1 x =
      ⟨φ x.1, mem_sphere_zero_iff_norm.mpr (mem_posTypeProjKernel_iff.mp x.2)⟩ := rfl

/-- Coercing `Group.posTypeProjKernelCircleHom` to $\mathbb{C}$ recovers $\varphi$. -/
@[simp, grind =]
lemma coe_posTypeProjKernelCircleHom_apply (φ : Γ → ℂ) (hφ : IsPositiveType φ) (h1 : φ 1 = 1)
    (x : posTypeProjKernel φ hφ h1) :
    ((posTypeProjKernelCircleHom φ hφ h1 x : Circle) : ℂ) = φ x.1 := rfl

/-- An element $x \in P_\varphi$ lies in the kernel of $\varphi|_{P_\varphi} : P_\varphi \to^*
\mathbb{S}^1$ if and only if $x \in K_\varphi$. -/
theorem posTypeProjKernelCircleHom_eq_one_iff {φ : Γ → ℂ} (hφ : IsPositiveType φ) (h1 : φ 1 = 1)
    (x : posTypeProjKernel φ hφ h1) :
    posTypeProjKernelCircleHom φ hφ h1 x = 1 ↔ x.1 ∈ posTypeKernel φ hφ h1 := by
  rw [Circle.ext_iff, coe_posTypeProjKernelCircleHom_apply, Circle.coe_one, mem_posTypeKernel_iff]

/-- The group-homomorphism kernel of $\varphi|_{P_\varphi} : P_\varphi \to^* \mathbb{S}^1$ equals
$K_\varphi$ viewed as a subgroup of $P_\varphi$. -/
@[simp]
theorem ker_posTypeProjKernelCircleHom (φ : Γ → ℂ) (hφ : IsPositiveType φ) (h1 : φ 1 = 1) :
    (posTypeProjKernelCircleHom φ hφ h1).ker =
      (posTypeKernel φ hφ h1).subgroupOf (posTypeProjKernel φ hφ h1) := by
  ext x; rw [MonoidHom.mem_ker, posTypeProjKernelCircleHom_eq_one_iff, Subgroup.mem_subgroupOf]

/-- Mapping the kernel of $\varphi|_{P_\varphi} : P_\varphi \to^* \mathbb{S}^1$ into $\Gamma$
recovers $K_\varphi$. -/
theorem map_subtype_ker_posTypeProjKernelCircleHom (φ : Γ → ℂ) (hφ : IsPositiveType φ)
    (h1 : φ 1 = 1) :
    (posTypeProjKernelCircleHom φ hφ h1).ker.map (posTypeProjKernel φ hφ h1).subtype =
      posTypeKernel φ hφ h1 := by
  rw [ker_posTypeProjKernelCircleHom, Subgroup.subgroupOf_map_subtype, inf_eq_left]
  exact posTypeKernel_le_posTypeProjKernel hφ h1

section InvariantTraceKernels

variable {G : Type*} [Group G] [MulDistribMulAction G Γ]

/-- For $\varphi \in \mathrm{Tr}(\Gamma, G)$, $x \in P_\varphi$, and $g \in G$, the displacement
$(g \cdot x)x^{-1}$ lies in $K_\varphi$. -/
lemma IsInvariantTrace.mul_inv_mem_posTypeKernel {φ : Γ → ℂ} (hφ : IsInvariantTrace G φ) {x : Γ}
    (hx : x ∈ posTypeProjKernel φ hφ.isPositiveType hφ.map_one) (g : G) :
    (g • x) * x⁻¹ ∈ posTypeKernel φ hφ.isPositiveType hφ.map_one := by
  have hinv_gx : φ (g • x) = φ x := (isAutInvariant_iff G φ).mp hφ.autInvariant g x
  have hgx : ‖φ (g • x)‖ = 1 := by rw [hinv_gx, mem_posTypeProjKernel_iff.mp hx]
  rw [mem_posTypeKernel_iff, hφ.isPositiveType.map_mul_of_mem_projKernel hφ.map_one hgx x⁻¹,
    hinv_gx, hφ.isPositiveType.map_inv_eq_star x, Complex.star_def, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, mem_posTypeProjKernel_iff.mp hx, one_pow, Complex.ofReal_one]

/-- For $\varphi \in \mathrm{Tr}(\Gamma, G)$, the kernel $K_\varphi$ is $G$-invariant. -/
theorem mem_posTypeKernel_smul_iff {φ : Γ → ℂ} (hφ : IsInvariantTrace G φ) (g : G) (γ : Γ) :
    g • γ ∈ posTypeKernel φ hφ.isPositiveType hφ.map_one ↔
      γ ∈ posTypeKernel φ hφ.isPositiveType hφ.map_one := by
  simp only [mem_posTypeKernel_iff, (isAutInvariant_iff G φ).mp hφ.autInvariant g γ]

/-- For $\varphi \in \mathrm{Tr}(\Gamma, G)$, the projective kernel $P_\varphi$ is $G$-invariant. -/
theorem mem_posTypeProjKernel_smul_iff {φ : Γ → ℂ} (hφ : IsInvariantTrace G φ) (g : G) (γ : Γ) :
    g • γ ∈ posTypeProjKernel φ hφ.isPositiveType hφ.map_one ↔
      γ ∈ posTypeProjKernel φ hφ.isPositiveType hφ.map_one := by
  simp only [mem_posTypeProjKernel_iff, (isAutInvariant_iff G φ).mp hφ.autInvariant g γ]

/-- For $\varphi \in \mathrm{Tr}(\Gamma, G)$, the unit-circle character $\varphi|_{P_\varphi}$ is
$G$-invariant. -/
theorem posTypeProjKernelCircleHom_smul {φ : Γ → ℂ} (hφ : IsInvariantTrace G φ) (g : G)
    (x : posTypeProjKernel φ hφ.isPositiveType hφ.map_one) :
    posTypeProjKernelCircleHom φ hφ.isPositiveType hφ.map_one
      ⟨g • x.1, (mem_posTypeProjKernel_smul_iff hφ g x.1).mpr x.2⟩ =
      posTypeProjKernelCircleHom φ hφ.isPositiveType hφ.map_one x :=
  Subtype.ext ((isAutInvariant_iff G φ).mp hφ.autInvariant g x.1)

end InvariantTraceKernels

/-- For $\varphi \in \mathrm{Tr}(\Gamma)$, $K_\varphi$ is a normal subgroup of $\Gamma$. -/
lemma IsGroupTrace.normal_posTypeKernel {φ : Γ → ℂ} (hφ : IsGroupTrace φ) :
    (posTypeKernel φ hφ.isPositiveType hφ.map_one).Normal :=
  ⟨fun n hn g ↦ by
    rw [mem_posTypeKernel_iff] at hn ⊢
    have h := (isAutInvariant_iff (ConjAct Γ) φ).mp hφ.autInvariant (ConjAct.toConjAct g) n
    simpa only [ConjAct.smul_def, ConjAct.ofConjAct_toConjAct, hn] using h⟩

/-- For $\varphi \in \mathrm{Tr}(\Gamma)$, $P_\varphi$ is a normal subgroup of $\Gamma$. -/
lemma IsGroupTrace.normal_posTypeProjKernel {φ : Γ → ℂ} (hφ : IsGroupTrace φ) :
    (posTypeProjKernel φ hφ.isPositiveType hφ.map_one).Normal :=
  ⟨fun n hn g ↦ by
    rw [mem_posTypeProjKernel_iff] at hn ⊢
    have h := congrArg norm
      ((isAutInvariant_iff (ConjAct Γ) φ).mp hφ.autInvariant (ConjAct.toConjAct g) n)
    simpa only [ConjAct.smul_def, ConjAct.ofConjAct_toConjAct, hn] using h⟩

end TraceKernels

section SurjectiveAndGroupIsomorphismPullbacks

variable {H Λ : Type*} [Group H] [Group Λ]

/-- Pulling back a group trace $\varphi \in \mathrm{Tr}(\Lambda)$ along any group homomorphism
$f : H \to^* \Lambda$ yields a group trace on $H$. -/
theorem IsGroupTrace.comp_monoidHom {φ : Λ → ℂ} (hφ : IsGroupTrace φ) (f : H →* Λ) :
    IsGroupTrace (φ ∘ f) :=
  isGroupTrace_iff.mpr ⟨hφ.isPositiveType.comp_monoidHom f, (congrArg φ f.map_one).trans hφ.map_one,
    fun x y ↦ by simp only [Function.comp_apply, map_mul, hφ.map_mul_comm (f x) (f y)]⟩

/-- Pulling back any $\varphi \in \mathrm{Tr}(\Lambda)$ along a group homomorphism
$f : H \to^* \Lambda$ produces an element of $\mathrm{Tr}(H)$. -/
theorem comp_monoidHom_mem_groupTraceSet (f : H →* Λ) {φ : Λ → ℂ} (hφ : φ ∈ groupTraceSet Λ) :
    φ ∘ f ∈ groupTraceSet H :=
  mem_groupTraceSet_iff.mpr ((mem_groupTraceSet_iff.mp hφ).comp_monoidHom f)

/-- Restricting any $\psi \in \mathrm{Tr}(\Lambda)$ to a subgroup $S \le \Lambda$ yields
$\psi|_S \in \mathrm{Tr}(S)$. -/
theorem restrict_mem_groupTraceSet (S : Subgroup Λ) {ψ : Λ → ℂ} (hψ : ψ ∈ groupTraceSet Λ) :
    (fun k : S ↦ ψ k.1) ∈ groupTraceSet S :=
  comp_monoidHom_mem_groupTraceSet S.subtype hψ

/-- Along a surjective homomorphism $p : H \to^* \Lambda$, $\varphi \circ p \in \mathrm{Tr}(H)$ iff
$\varphi \in \mathrm{Tr}(\Lambda)$. -/
theorem isGroupTrace_comp_iff {p : H →* Λ} (hp : Function.Surjective p) {φ : Λ → ℂ} :
    IsGroupTrace (φ ∘ p) ↔ IsGroupTrace φ := by
  refine ⟨fun h ↦ ?_, fun hφ ↦ hφ.comp_monoidHom p⟩
  rw [isGroupTrace_iff] at h ⊢
  rcases h with ⟨hpos, h1, hcomm⟩
  refine ⟨(isPositiveType_comp_of_surjective hp φ).mp hpos,
    (congrArg φ p.map_one).symm.trans h1, fun x y ↦ ?_⟩
  obtain ⟨x', rfl⟩ := hp x; obtain ⟨y', rfl⟩ := hp y
  simpa only [Function.comp_apply, map_mul] using hcomm x' y'

/-- Along a surjective homomorphism $p : H \to^* \Lambda$, $\varphi \circ p \in \mathrm{Char}(H)$
iff $\varphi \in \mathrm{Char}(\Lambda)$. -/
theorem isGroupCharacter_comp_iff {p : H →* Λ} (hp : Function.Surjective p) {φ : Λ → ℂ} :
    IsGroupCharacter (φ ∘ p) ↔ IsGroupCharacter φ := by
  rw [isGroupCharacter_iff_dominated_proportional, isGroupCharacter_iff_dominated_proportional]
  constructor
  · rintro ⟨htr, hprop⟩
    refine ⟨(isGroupTrace_comp_iff hp).mp htr, fun ψ hψ hψ_comm hdom ↦ ?_⟩
    have hψ_comm' : ∀ x y : H, (ψ ∘ p) (x * y) = (ψ ∘ p) (y * x) := fun x y ↦ by
      simp only [Function.comp_apply, map_mul, hψ_comm (p x) (p y)]
    have h_eq := hprop (ψ ∘ p) (hψ.comp_monoidHom p) hψ_comm' (hdom.comp_monoidHom p)
    ext g; obtain ⟨y, rfl⟩ := hp g
    simpa only [Function.comp_apply, p.map_one, Pi.smul_apply] using congrFun h_eq y
  · rintro ⟨htr, hprop⟩
    refine ⟨(isGroupTrace_comp_iff hp).mpr htr, fun ψ hψ hψ_comm hdom ↦ ?_⟩
    have hΦ1 : (φ ∘ p) 1 = 1 := (congrArg φ p.map_one).trans htr.map_one
    have h_factors : ∀ x y : H, p x = p y → ψ x = ψ y := fun x y hxy ↦ by
      have hk : (φ ∘ p) (x⁻¹ * y) = 1 := by
        simp only [Function.comp_apply, map_mul, map_inv, ← hxy, inv_mul_cancel, htr.map_one]
      simpa only [mul_inv_cancel_left] using
        (apply_mul_eq_of_dominated_of_apply_eq_one hΦ1 hψ hdom hk x).symm
    let ψ_Λ : Λ → ℂ := fun g ↦ ψ (hp g).choose
    have hψ_eq : ψ = ψ_Λ ∘ p := funext fun x ↦
      h_factors x (hp (p x)).choose (hp (p x)).choose_spec.symm
    have hψ_pos : IsPositiveType ψ_Λ :=
      (isPositiveType_comp_of_surjective hp ψ_Λ).mp (hψ_eq ▸ hψ)
    have hψ_Λ_comm : ∀ g₁ g₂ : Λ, ψ_Λ (g₁ * g₂) = ψ_Λ (g₂ * g₁) := by
      intro g₁ g₂; obtain ⟨x₁, rfl⟩ := hp g₁; obtain ⟨x₂, rfl⟩ := hp g₂
      have hx₁₂ : ψ_Λ (p (x₁ * x₂)) = ψ (x₁ * x₂) := (congrFun hψ_eq (x₁ * x₂)).symm
      have hx₂₁ : ψ_Λ (p (x₂ * x₁)) = ψ (x₂ * x₁) := (congrFun hψ_eq (x₂ * x₁)).symm
      rw [← map_mul, ← map_mul, hx₁₂, hx₂₁, hψ_comm x₁ x₂]
    have hψ_dom : IsPositiveTypeDominated φ ψ_Λ := by
      rw [isPositiveTypeDominated_iff, ← isPositiveType_comp_of_surjective hp (φ - ψ_Λ)]
      have h_sub : (φ - ψ_Λ) ∘ p = φ ∘ p - ψ := by
        ext x; simp only [Function.comp_apply, Pi.sub_apply, hψ_eq]
      exact h_sub.symm ▸ hdom.isPositiveType_sub
    have h_eq := hprop ψ_Λ hψ_pos hψ_Λ_comm hψ_dom
    ext x
    have h1 : ψ_Λ 1 = ψ 1 := (congrArg ψ_Λ p.map_one).symm.trans (congrFun hψ_eq 1).symm
    rw [congrFun hψ_eq x]
    simpa only [Function.comp_apply, Pi.smul_apply, h1] using congrFun h_eq (p x)

/-- Precomposition with a group isomorphism $e : H \simeq_* \Lambda$ preserves and reflects
conjugation invariance. -/
theorem isAutInvariant_conjAct_comp_mulEquiv_iff (e : H ≃* Λ) (ψ : Λ → ℂ) :
    IsAutInvariant (ConjAct H) (ψ ∘ e) ↔ IsAutInvariant (ConjAct Λ) ψ := by
  rw [isAutInvariant_conjAct_iff, isAutInvariant_conjAct_iff]
  exact ⟨fun h x' y' ↦ by
      simpa only [Function.comp_apply, map_mul, e.apply_symm_apply] using
        h (e.symm x') (e.symm y'),
    fun h x y ↦ by simpa only [Function.comp_apply, map_mul] using h (e x) (e y)⟩

/-- Precomposition with a group isomorphism $e : H \simeq_* \Lambda$ preserves and reflects group
traces. -/
theorem isGroupTrace_comp_mulEquiv_iff (e : H ≃* Λ) (ψ : Λ → ℂ) :
    IsGroupTrace (ψ ∘ e) ↔ IsGroupTrace ψ :=
  isGroupTrace_comp_iff (p := e.toMonoidHom) e.surjective

/-- Canonical pullback bijection $\mathrm{Tr}(\Lambda) \simeq \mathrm{Tr}(H)$ induced by a group
isomorphism $e : H \simeq_* \Lambda$. -/
def groupTraceSetEquivOfMulEquiv (e : H ≃* Λ) : groupTraceSet Λ ≃ groupTraceSet H where
  toFun ψ := ⟨ψ.1 ∘ e, mem_groupTraceSet_iff.mpr
    ((isGroupTrace_comp_mulEquiv_iff e ψ.1).mpr (mem_groupTraceSet_iff.mp ψ.2))⟩
  invFun χ := ⟨χ.1 ∘ e.symm, mem_groupTraceSet_iff.mpr
    ((isGroupTrace_comp_mulEquiv_iff e.symm χ.1).mpr (mem_groupTraceSet_iff.mp χ.2))⟩
  left_inv ψ := Subtype.ext (funext fun y ↦ congrArg ψ.1 (e.apply_symm_apply y))
  right_inv χ := Subtype.ext (funext fun x ↦ congrArg χ.1 (e.symm_apply_apply x))

lemma groupTraceSetEquivOfMulEquiv_def (e : H ≃* Λ) (ψ : groupTraceSet Λ) :
    (groupTraceSetEquivOfMulEquiv e ψ).1 = ψ.1 ∘ e := rfl

@[simp, grind =]
lemma groupTraceSetEquivOfMulEquiv_apply (e : H ≃* Λ) (ψ : groupTraceSet Λ) (x : H) :
    (groupTraceSetEquivOfMulEquiv e ψ).1 x = ψ.1 (e x) := rfl

@[simp, grind =]
lemma groupTraceSetEquivOfMulEquiv_symm_apply (e : H ≃* Λ) (χ : groupTraceSet H) (y : Λ) :
    ((groupTraceSetEquivOfMulEquiv e).symm χ).1 y = χ.1 (e.symm y) := rfl

@[simp]
lemma groupTraceSetEquivOfMulEquiv_refl :
    groupTraceSetEquivOfMulEquiv (MulEquiv.refl H) = Equiv.refl (groupTraceSet H) := by ext; rfl

@[simp]
lemma groupTraceSetEquivOfMulEquiv_trans {K : Type*} [Group K] (e₁ : H ≃* Λ) (e₂ : Λ ≃* K) :
    groupTraceSetEquivOfMulEquiv (e₁.trans e₂) =
      (groupTraceSetEquivOfMulEquiv e₂).trans (groupTraceSetEquivOfMulEquiv e₁) := by ext; rfl

/-- Precomposition with a group isomorphism $e : H \simeq_* \Lambda$ preserves and reflects Thoma
group characters. -/
theorem isGroupCharacter_comp_mulEquiv_iff (e : H ≃* Λ) (ψ : Λ → ℂ) :
    IsGroupCharacter (ψ ∘ e) ↔ IsGroupCharacter ψ :=
  isGroupCharacter_comp_iff (p := e.toMonoidHom) e.surjective

/-- Canonical pullback bijection $\mathrm{Char}(\Lambda) \simeq \mathrm{Char}(H)$ induced by a
group isomorphism $e : H \simeq_* \Lambda$. -/
def groupCharacterSetEquivOfMulEquiv (e : H ≃* Λ) : groupCharacterSet Λ ≃ groupCharacterSet H where
  toFun ψ := ⟨ψ.1 ∘ e, mem_groupCharacterSet_iff.mpr
    ((isGroupCharacter_comp_mulEquiv_iff e ψ.1).mpr (mem_groupCharacterSet_iff.mp ψ.2))⟩
  invFun χ := ⟨χ.1 ∘ e.symm, mem_groupCharacterSet_iff.mpr
    ((isGroupCharacter_comp_mulEquiv_iff e.symm χ.1).mpr (mem_groupCharacterSet_iff.mp χ.2))⟩
  left_inv ψ := Subtype.ext (funext fun y ↦ congrArg ψ.1 (e.apply_symm_apply y))
  right_inv χ := Subtype.ext (funext fun x ↦ congrArg χ.1 (e.symm_apply_apply x))

lemma groupCharacterSetEquivOfMulEquiv_def (e : H ≃* Λ) (ψ : groupCharacterSet Λ) :
    (groupCharacterSetEquivOfMulEquiv e ψ).1 = ψ.1 ∘ e := rfl

@[simp, grind =]
lemma groupCharacterSetEquivOfMulEquiv_apply (e : H ≃* Λ) (ψ : groupCharacterSet Λ) (x : H) :
    (groupCharacterSetEquivOfMulEquiv e ψ).1 x = ψ.1 (e x) := rfl

@[simp, grind =]
lemma groupCharacterSetEquivOfMulEquiv_symm_apply (e : H ≃* Λ) (χ : groupCharacterSet H) (y : Λ) :
    ((groupCharacterSetEquivOfMulEquiv e).symm χ).1 y = χ.1 (e.symm y) := rfl

@[simp]
lemma groupCharacterSetEquivOfMulEquiv_refl :
    groupCharacterSetEquivOfMulEquiv (MulEquiv.refl H) = Equiv.refl (groupCharacterSet H) := by
  ext; rfl

@[simp]
lemma groupCharacterSetEquivOfMulEquiv_trans {K : Type*} [Group K] (e₁ : H ≃* Λ) (e₂ : Λ ≃* K) :
    groupCharacterSetEquivOfMulEquiv (e₁.trans e₂) =
      (groupCharacterSetEquivOfMulEquiv e₂).trans (groupCharacterSetEquivOfMulEquiv e₁) := by
  ext; rfl

end SurjectiveAndGroupIsomorphismPullbacks

section EquivariantIsomorphismPullbacks

variable {U A G : Type*} [Group U] [Group A] [Group G] [MulDistribMulAction G U]
  [MulDistribMulAction G A]

/-- The inverse of a $G$-equivariant group isomorphism $e : U \simeq_* A$ is $G$-equivariant. -/
lemma symm_map_smul_of_equivariant (e : U ≃* A)
    (he : ∀ (g : G) (u : U), e (g • u) = g • e u) (g : G) (a : A) :
    e.symm (g • a) = g • e.symm a :=
  e.injective (by rw [e.apply_symm_apply, he, e.apply_symm_apply])

/-- Precomposition with a $G$-equivariant group isomorphism $e : U \simeq_* A$ preserves and
reflects $G$-invariance. -/
theorem isAutInvariant_comp_equivariant_mulEquiv_iff (e : U ≃* A)
    (he : ∀ (g : G) (u : U), e (g • u) = g • e u) (ψ : A → ℂ) :
    IsAutInvariant G (ψ ∘ e) ↔ IsAutInvariant G ψ := by
  rw [isAutInvariant_iff, isAutInvariant_iff]
  exact ⟨fun h g a ↦ by
      have h_eq := h g (e.symm a)
      simp only [Function.comp_apply, he, e.apply_symm_apply] at h_eq; exact h_eq,
    fun h g u ↦ by simp only [Function.comp_apply, he, h g (e u)]⟩

/-- Precomposition with a $G$-equivariant group isomorphism $e : U \simeq_* A$ preserves and
reflects $G$-invariant traces. -/
theorem isInvariantTrace_comp_equivariant_mulEquiv_iff (e : U ≃* A)
    (he : ∀ (g : G) (u : U), e (g • u) = g • e u) (ψ : A → ℂ) :
    IsInvariantTrace G (ψ ∘ e) ↔ IsInvariantTrace G ψ := by
  rw [isInvariantTrace_iff, isInvariantTrace_iff, isPositiveType_comp_mulEquiv_iff e ψ,
    isAutInvariant_comp_equivariant_mulEquiv_iff e he ψ]
  simp only [Function.comp_apply, e.map_one]

/-- Canonical pullback bijection $\mathrm{Tr}(A, G) \simeq \mathrm{Tr}(U, G)$ induced by a
$G$-equivariant group isomorphism $e : U \simeq_* A$. -/
def invariantTraceSetEquivOfEquivariantMulEquiv (e : U ≃* A)
    (he : ∀ (g : G) (u : U), e (g • u) = g • e u) :
    invariantTraceSet A G ≃ invariantTraceSet U G where
  toFun ψ := ⟨ψ.1 ∘ e, mem_invariantTraceSet_iff.mpr
    ((isInvariantTrace_comp_equivariant_mulEquiv_iff e he ψ.1).mpr
      (mem_invariantTraceSet_iff.mp ψ.2))⟩
  invFun φ := ⟨φ.1 ∘ e.symm, mem_invariantTraceSet_iff.mpr
    ((isInvariantTrace_comp_equivariant_mulEquiv_iff e.symm
      (symm_map_smul_of_equivariant e he) φ.1).mpr (mem_invariantTraceSet_iff.mp φ.2))⟩
  left_inv ψ := Subtype.ext (funext fun a ↦ congrArg ψ.1 (e.apply_symm_apply a))
  right_inv φ := Subtype.ext (funext fun u ↦ congrArg φ.1 (e.symm_apply_apply u))

lemma invariantTraceSetEquivOfEquivariantMulEquiv_def (e : U ≃* A)
    (he : ∀ (g : G) (u : U), e (g • u) = g • e u) (ψ : invariantTraceSet A G) :
    (invariantTraceSetEquivOfEquivariantMulEquiv e he ψ).1 = ψ.1 ∘ e := rfl

@[simp, grind =]
lemma invariantTraceSetEquivOfEquivariantMulEquiv_apply (e : U ≃* A)
    (he : ∀ (g : G) (u : U), e (g • u) = g • e u) (ψ : invariantTraceSet A G) (u : U) :
    (invariantTraceSetEquivOfEquivariantMulEquiv e he ψ).1 u = ψ.1 (e u) := rfl

@[simp, grind =]
lemma invariantTraceSetEquivOfEquivariantMulEquiv_symm_apply (e : U ≃* A)
    (he : ∀ (g : G) (u : U), e (g • u) = g • e u) (φ : invariantTraceSet U G) (a : A) :
    ((invariantTraceSetEquivOfEquivariantMulEquiv e he).symm φ).1 a = φ.1 (e.symm a) := rfl

/-- Pulling back a $G$-invariant character $\psi \in \mathrm{Char}(A, G)$ along a $G$-equivariant
group isomorphism $e : U \simeq_* A$ yields a $G$-invariant character on $U$. -/
theorem IsInvariantCharacter.comp_equivariant_mulEquiv {ψ : A → ℂ}
    (hψ : IsInvariantCharacter G ψ) (e : U ≃* A)
    (he : ∀ (g : G) (u : U), e (g • u) = g • e u) :
    IsInvariantCharacter G (ψ ∘ e) := by
  rcases (isInvariantCharacter_iff G ψ).mp hψ with ⟨htr, hextr⟩
  refine (isInvariantCharacter_iff G (ψ ∘ e)).mpr ⟨mem_invariantTraceSet_iff.mpr
    ((isInvariantTrace_comp_equivariant_mulEquiv_iff e he ψ).mpr
      (mem_invariantTraceSet_iff.mp htr)),
    fun φ₁ hφ₁ φ₂ hφ₂ ⟨a, b, ha, hb, hab, hcomb⟩ ↦ ?_⟩
  have he_symm := symm_map_smul_of_equivariant e he
  have h₁ : φ₁ ∘ e.symm ∈ invariantTraceSet A G := mem_invariantTraceSet_iff.mpr
    ((isInvariantTrace_comp_equivariant_mulEquiv_iff e.symm he_symm φ₁).mpr
      (mem_invariantTraceSet_iff.mp hφ₁))
  have h₂ : φ₂ ∘ e.symm ∈ invariantTraceSet A G := mem_invariantTraceSet_iff.mpr
    ((isInvariantTrace_comp_equivariant_mulEquiv_iff e.symm he_symm φ₂).mpr
      (mem_invariantTraceSet_iff.mp hφ₂))
  have hseg : ψ ∈ openSegment ℝ (φ₁ ∘ e.symm) (φ₂ ∘ e.symm) :=
    ⟨a, b, ha, hb, hab, funext fun x ↦ by
      simpa only [Function.comp_apply, Pi.add_apply, Pi.smul_apply, e.apply_symm_apply]
        using congrFun hcomb (e.symm x)⟩
  have heq : φ₁ ∘ e.symm = ψ := hextr h₁ h₂ hseg
  exact funext fun u ↦ by
    simpa only [Function.comp_apply, e.symm_apply_apply] using congrFun heq (e u)

/-- Precomposition with a $G$-equivariant group isomorphism $e : U \simeq_* A$ preserves and
reflects $G$-invariant characters. -/
theorem isInvariantCharacter_comp_equivariant_mulEquiv_iff (e : U ≃* A)
    (he : ∀ (g : G) (u : U), e (g • u) = g • e u) (ψ : A → ℂ) :
    IsInvariantCharacter G (ψ ∘ e) ↔ IsInvariantCharacter G ψ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp_equivariant_mulEquiv e he⟩
  have h_symm := h.comp_equivariant_mulEquiv e.symm (symm_map_smul_of_equivariant e he)
  have h_eq : (ψ ∘ e) ∘ e.symm = ψ := funext fun a ↦ congrArg ψ (e.apply_symm_apply a)
  exact h_eq ▸ h_symm

/-- Canonical pullback bijection $\mathrm{Char}(A, G) \simeq \mathrm{Char}(U, G)$ induced by a
$G$-equivariant group isomorphism $e : U \simeq_* A$. -/
def invariantCharacterSetEquivOfEquivariantMulEquiv (e : U ≃* A)
    (he : ∀ (g : G) (u : U), e (g • u) = g • e u) :
    invariantCharacterSet A G ≃ invariantCharacterSet U G where
  toFun ψ := ⟨ψ.1 ∘ e, mem_invariantCharacterSet_iff.mpr
    ((mem_invariantCharacterSet_iff.mp ψ.2).comp_equivariant_mulEquiv e he)⟩
  invFun φ := ⟨φ.1 ∘ e.symm, mem_invariantCharacterSet_iff.mpr
    ((mem_invariantCharacterSet_iff.mp φ.2).comp_equivariant_mulEquiv e.symm
      (symm_map_smul_of_equivariant e he))⟩
  left_inv ψ := Subtype.ext (funext fun a ↦ congrArg ψ.1 (e.apply_symm_apply a))
  right_inv φ := Subtype.ext (funext fun u ↦ congrArg φ.1 (e.symm_apply_apply u))

lemma invariantCharacterSetEquivOfEquivariantMulEquiv_def (e : U ≃* A)
    (he : ∀ (g : G) (u : U), e (g • u) = g • e u) (ψ : invariantCharacterSet A G) :
    (invariantCharacterSetEquivOfEquivariantMulEquiv e he ψ).1 = ψ.1 ∘ e := rfl

@[simp, grind =]
lemma invariantCharacterSetEquivOfEquivariantMulEquiv_apply (e : U ≃* A)
    (he : ∀ (g : G) (u : U), e (g • u) = g • e u) (ψ : invariantCharacterSet A G) (u : U) :
    (invariantCharacterSetEquivOfEquivariantMulEquiv e he ψ).1 u = ψ.1 (e u) := rfl

@[simp, grind =]
lemma invariantCharacterSetEquivOfEquivariantMulEquiv_symm_apply (e : U ≃* A)
    (he : ∀ (g : G) (u : U), e (g • u) = g • e u) (φ : invariantCharacterSet U G) (a : A) :
    ((invariantCharacterSetEquivOfEquivariantMulEquiv e he).symm φ).1 a = φ.1 (e.symm a) := rfl

end EquivariantIsomorphismPullbacks

section QuotientPullbacks

variable {Γ : Type*} [Group Γ] (N : Subgroup Γ)

/-- A normalized function $\psi : \Gamma \to \mathbb{C}$ of positive type equal to $1$ on a
subgroup $N \le \Gamma$ is constant on left cosets of $N$ and descends to $\Gamma \mathbin{/} N$. -/
def descendQuotient (ψ : Γ → ℂ) (hψ : IsPositiveType ψ) (h1 : ψ 1 = 1)
    (hN : ∀ n ∈ N, ψ n = 1) : Γ ⧸ N → ℂ :=
  Quotient.lift ψ fun x y hxy ↦ by
    have hk : ψ (x⁻¹ * y) = ψ 1 := (hN _ (QuotientGroup.leftRel_apply.mp hxy)).trans h1.symm
    simpa only [mul_inv_cancel_left] using (hψ.map_mul_right_of_map_eq_one hk x).symm

lemma descendQuotient_def (ψ : Γ → ℂ) (hψ : IsPositiveType ψ) (h1 : ψ 1 = 1)
    (hN : ∀ n ∈ N, ψ n = 1) : (fun γ : Γ ↦ descendQuotient N ψ hψ h1 hN (γ : Γ ⧸ N)) = ψ := rfl

@[simp, grind =]
lemma descendQuotient_mk' (ψ : Γ → ℂ) (hψ : IsPositiveType ψ) (h1 : ψ 1 = 1)
    (hN : ∀ n ∈ N, ψ n = 1) (γ : Γ) : descendQuotient N ψ hψ h1 hN (γ : Γ ⧸ N) = ψ γ := rfl

variable [N.Normal]

/-- For a normal subgroup $N \trianglelefteq \Gamma$, a function
$\varphi : \Gamma \mathbin{/} N \to \mathbb{C}$ is of positive type if and only if
$\varphi \circ \mathrm{QuotientGroup.mk'}\,N$ is of positive type on $\Gamma$. -/
lemma isPositiveType_comp_quotientMk'_iff {φ : Γ ⧸ N → ℂ} :
    IsPositiveType (φ ∘ QuotientGroup.mk' N) ↔ IsPositiveType φ :=
  isPositiveType_comp_of_surjective (QuotientGroup.mk'_surjective N) φ

section InvariantQuotientPullbacks

variable {G : Type*} [Group G] [MulDistribMulAction G Γ]

/-- Given a $G$-invariant normal subgroup $N \trianglelefteq \Gamma$, the group $G$ acts naturally
by group automorphisms on $\Gamma \mathbin{/} N$ via $g \cdot (xN) = (g \cdot x)N$. -/
@[instance_reducible]
def quotientMulDistribMulAction (hN : ∀ (g : G) (n : Γ), n ∈ N → g • n ∈ N) :
    MulDistribMulAction G (Γ ⧸ N) where
  smul g := Quotient.map' (fun γ ↦ g • γ) fun α β hαβ ↦ by
    rw [QuotientGroup.leftRel_apply] at hαβ ⊢
    have h_eq : (g • α)⁻¹ * (g • β) = g • (α⁻¹ * β) := by rw [← smul_inv', ← smul_mul']
    exact h_eq ▸ hN g (α⁻¹ * β) hαβ
  one_smul := Quotient.ind fun γ ↦ congrArg QuotientGroup.mk (one_smul G γ)
  mul_smul g₁ g₂ := Quotient.ind fun γ ↦ congrArg QuotientGroup.mk (mul_smul g₁ g₂ γ)
  smul_mul g := Quotient.ind₂ fun γ₁ γ₂ ↦ congrArg QuotientGroup.mk (smul_mul' g γ₁ γ₂)
  smul_one g := congrArg QuotientGroup.mk (smul_one g)

lemma quotientMulDistribMulAction_def
    (hN : ∀ (g : G) (n : Γ), n ∈ N → g • n ∈ N) (g : G) (γ : Γ) :
    (quotientMulDistribMulAction N hN).smul g (γ : Γ ⧸ N) = ((g • γ : Γ) : Γ ⧸ N) := rfl

/-- Under `Group.quotientMulDistribMulAction`, the $G$-action on $\Gamma \mathbin{/} N$ commutes
with `QuotientGroup.mk'`. -/
@[simp]
lemma quotientMulDistribMulAction_smul_mk
    (hN : ∀ (g : G) (n : Γ), n ∈ N → g • n ∈ N) (g : G) (γ : Γ) :
    @SMul.smul G (Γ ⧸ N) (quotientMulDistribMulAction N hN).toSMul g (γ : Γ ⧸ N) =
      ((g • γ : Γ) : Γ ⧸ N) := rfl

/-- Canonical pullback bijection between $\mathrm{Tr}(\Gamma \mathbin{/} N, G)$ and
$\{\psi \in \mathrm{Tr}(\Gamma, G) \mid \forall n \in N,\; \psi(n) = 1\}$. -/
def quotientInvariantTraceEquiv (hN : ∀ (g : G) (n : Γ), n ∈ N → g • n ∈ N) :
    @invariantTraceSet (Γ ⧸ N) G _ _ (quotientMulDistribMulAction N hN) ≃
      {ψ : Γ → ℂ // IsInvariantTrace G ψ ∧ ∀ n ∈ N, ψ n = 1} where
  toFun φ := ⟨φ.1 ∘ QuotientGroup.mk' N, by
    let _ : MulDistribMulAction G (Γ ⧸ N) := quotientMulDistribMulAction N hN
    have hφ : IsInvariantTrace G φ.1 := mem_invariantTraceSet_iff.mp φ.2
    refine ⟨(isInvariantTrace_iff G _).mpr
      ⟨(isPositiveType_comp_quotientMk'_iff N).mpr hφ.isPositiveType,
        (congrArg φ.1 (QuotientGroup.mk' N).map_one).trans hφ.map_one,
        (isAutInvariant_iff G _).mpr fun g γ ↦
          (isAutInvariant_iff G φ.1).mp hφ.autInvariant g (QuotientGroup.mk' N γ)⟩,
      fun n hn ↦ by
        simp only [Function.comp_apply, QuotientGroup.mk'_apply,
          (QuotientGroup.eq_one_iff n).mpr hn, hφ.map_one]⟩⟩
  invFun ψ := ⟨descendQuotient N ψ.1 ψ.2.1.isPositiveType ψ.2.1.map_one ψ.2.2, by
    let _ : MulDistribMulAction G (Γ ⧸ N) := quotientMulDistribMulAction N hN
    have h_comp : descendQuotient N ψ.1 ψ.2.1.isPositiveType ψ.2.1.map_one ψ.2.2 ∘
        QuotientGroup.mk' N = ψ.1 := rfl
    refine mem_invariantTraceSet_iff.mpr ((isInvariantTrace_iff G _).mpr
      ⟨(isPositiveType_comp_quotientMk'_iff N).mp (h_comp.symm ▸ ψ.2.1.isPositiveType),
        by rw [← QuotientGroup.mk_one, descendQuotient_mk', ψ.2.1.map_one],
        (isAutInvariant_iff G _).mpr fun g ↦
          Quotient.ind fun γ ↦ (isAutInvariant_iff G ψ.1).mp ψ.2.1.autInvariant g γ⟩)⟩
  left_inv _ := Subtype.ext (funext (Quotient.ind fun _ ↦ rfl))
  right_inv _ := Subtype.ext (funext fun _ ↦ rfl)

lemma quotientInvariantTraceEquiv_def (hN : ∀ (g : G) (n : Γ), n ∈ N → g • n ∈ N)
    (φ : @invariantTraceSet (Γ ⧸ N) G _ _ (quotientMulDistribMulAction N hN)) :
    (quotientInvariantTraceEquiv N hN φ).1 = φ.1 ∘ QuotientGroup.mk' N := rfl

@[simp, grind =]
lemma quotientInvariantTraceEquiv_apply (hN : ∀ (g : G) (n : Γ), n ∈ N → g • n ∈ N)
    (φ : @invariantTraceSet (Γ ⧸ N) G _ _ (quotientMulDistribMulAction N hN)) (γ : Γ) :
    (quotientInvariantTraceEquiv N hN φ).1 γ = φ.1 (QuotientGroup.mk' N γ) := rfl

@[simp, grind =]
lemma quotientInvariantTraceEquiv_symm_apply (hN : ∀ (g : G) (n : Γ), n ∈ N → g • n ∈ N)
    (ψ : {ψ : Γ → ℂ // IsInvariantTrace G ψ ∧ ∀ n ∈ N, ψ n = 1}) (γ : Γ) :
    ((quotientInvariantTraceEquiv N hN).symm ψ).1 (γ : Γ ⧸ N) = ψ.1 γ := rfl

/-- Canonical pullback bijection between $\mathrm{Char}(\Gamma \mathbin{/} N, G)$ and
$\{\psi \in \mathrm{Char}(\Gamma, G) \mid \forall n \in N,\; \psi(n) = 1\}$. -/
def quotientInvariantCharacterEquiv (hN : ∀ (g : G) (n : Γ), n ∈ N → g • n ∈ N) :
    @invariantCharacterSet (Γ ⧸ N) G _ _ (quotientMulDistribMulAction N hN) ≃
      {ψ : Γ → ℂ // IsInvariantCharacter G ψ ∧ ∀ n ∈ N, ψ n = 1} where
  toFun φ := ⟨φ.1 ∘ QuotientGroup.mk' N, by
    let _ : MulDistribMulAction G (Γ ⧸ N) := quotientMulDistribMulAction N hN
    rcases (isInvariantCharacter_iff G φ.1).mp (mem_invariantCharacterSet_iff.mp φ.2) with
      ⟨hφ_mem, hφ_extr⟩
    have h_tr := (quotientInvariantTraceEquiv N hN ⟨φ.1, hφ_mem⟩).2
    refine ⟨(isInvariantCharacter_iff G _).mpr
      ⟨mem_invariantTraceSet_iff.mpr h_tr.1, fun ψ₁ hψ₁ ψ₂ hψ₂ ⟨a, b, ha, hb, hab, hcomb⟩ ↦ ?_⟩,
      h_tr.2⟩
    have hψ₁_tr : IsInvariantTrace G ψ₁ := mem_invariantTraceSet_iff.mp hψ₁
    have hψ₂_tr : IsInvariantTrace G ψ₂ := mem_invariantTraceSet_iff.mp hψ₂
    have hN_one : ∀ n ∈ N, ψ₁ n = 1 ∧ ψ₂ n = 1 := fun n hn ↦ by
      have hn1 : (φ.1 ∘ QuotientGroup.mk' N) n = 1 := h_tr.2 n hn
      have h_eq := congrArg Complex.re (congrFun hcomb n)
      simp only [Pi.add_apply, Pi.smul_apply, Complex.add_re, Complex.real_smul,
        Complex.re_ofReal_mul, hn1, Complex.one_re] at h_eq
      have hle₁ : (ψ₁ n).re ≤ 1 :=
        (Complex.re_le_norm _).trans (hψ₁_tr.isPositiveType.norm_le_one hψ₁_tr.map_one n)
      have hle₂ : (ψ₂ n).re ≤ 1 :=
        (Complex.re_le_norm _).trans (hψ₂_tr.isPositiveType.norm_le_one hψ₂_tr.map_one n)
      exact ⟨hψ₁_tr.isPositiveType.eq_one_of_re_eq_one hψ₁_tr.map_one (by nlinarith),
        hψ₂_tr.isPositiveType.eq_one_of_re_eq_one hψ₂_tr.map_one (by nlinarith)⟩
    let φ₁ := (quotientInvariantTraceEquiv N hN).symm ⟨ψ₁, hψ₁_tr, fun n hn ↦ (hN_one n hn).1⟩
    let φ₂ := (quotientInvariantTraceEquiv N hN).symm ⟨ψ₂, hψ₂_tr, fun n hn ↦ (hN_one n hn).2⟩
    have h_seg : φ.1 ∈ openSegment ℝ φ₁.1 φ₂.1 :=
      ⟨a, b, ha, hb, hab, funext (Quotient.ind fun γ ↦ congrFun hcomb γ)⟩
    exact funext fun γ ↦ congrFun (hφ_extr φ₁.2 φ₂.2 h_seg) (QuotientGroup.mk' N γ)⟩
  invFun ψ := ⟨descendQuotient N ψ.1 ψ.2.1.isInvariantTrace.isPositiveType
      ψ.2.1.isInvariantTrace.map_one ψ.2.2, by
    let _ : MulDistribMulAction G (Γ ⧸ N) := quotientMulDistribMulAction N hN
    rcases (isInvariantCharacter_iff G ψ.1).mp ψ.2.1 with ⟨_, hψ_extr⟩
    have h_tr := ((quotientInvariantTraceEquiv N hN).symm
      ⟨ψ.1, ψ.2.1.isInvariantTrace, ψ.2.2⟩).2
    refine mem_invariantCharacterSet_iff.mpr ((isInvariantCharacter_iff G _).mpr
      ⟨h_tr, fun φ₁ hφ₁ φ₂ hφ₂ ⟨a, b, ha, hb, hab, hcomb⟩ ↦ ?_⟩)
    let ψ₁ := quotientInvariantTraceEquiv N hN ⟨φ₁, hφ₁⟩
    let ψ₂ := quotientInvariantTraceEquiv N hN ⟨φ₂, hφ₂⟩
    have h_seg : ψ.1 ∈ openSegment ℝ ψ₁.1 ψ₂.1 :=
      ⟨a, b, ha, hb, hab, funext fun γ ↦ congrFun hcomb (QuotientGroup.mk' N γ)⟩
    have h_eq := hψ_extr (mem_invariantTraceSet_iff.mpr ψ₁.2.1)
      (mem_invariantTraceSet_iff.mpr ψ₂.2.1) h_seg
    exact funext (Quotient.ind fun γ ↦ congrFun h_eq γ)⟩
  left_inv _ := Subtype.ext (funext (Quotient.ind fun _ ↦ rfl))
  right_inv _ := Subtype.ext (funext fun _ ↦ rfl)

lemma quotientInvariantCharacterEquiv_def (hN : ∀ (g : G) (n : Γ), n ∈ N → g • n ∈ N)
    (φ : @invariantCharacterSet (Γ ⧸ N) G _ _ (quotientMulDistribMulAction N hN)) :
    (quotientInvariantCharacterEquiv N hN φ).1 = φ.1 ∘ QuotientGroup.mk' N := rfl

@[simp, grind =]
lemma quotientInvariantCharacterEquiv_apply (hN : ∀ (g : G) (n : Γ), n ∈ N → g • n ∈ N)
    (φ : @invariantCharacterSet (Γ ⧸ N) G _ _ (quotientMulDistribMulAction N hN)) (γ : Γ) :
    (quotientInvariantCharacterEquiv N hN φ).1 γ = φ.1 (QuotientGroup.mk' N γ) := rfl

@[simp, grind =]
lemma quotientInvariantCharacterEquiv_symm_apply (hN : ∀ (g : G) (n : Γ), n ∈ N → g • n ∈ N)
    (ψ : {ψ : Γ → ℂ // IsInvariantCharacter G ψ ∧ ∀ n ∈ N, ψ n = 1}) (γ : Γ) :
    ((quotientInvariantCharacterEquiv N hN).symm ψ).1 (γ : Γ ⧸ N) = ψ.1 γ := rfl

/-- A function $\varphi : \Gamma \mathbin{/} N \to \mathbb{C}$ lies in
$\mathrm{Tr}(\Gamma \mathbin{/} N, G)$ if and only if
$\varphi \circ \mathrm{QuotientGroup.mk'}\,N \in \mathrm{Tr}(\Gamma, G)$. -/
theorem isInvariantTrace_comp_quotientMk'_iff
    (hN : ∀ (g : G) (n : Γ), n ∈ N → g • n ∈ N) {φ : Γ ⧸ N → ℂ} :
    IsInvariantTrace G (φ ∘ QuotientGroup.mk' N) ↔
      @IsInvariantTrace (Γ ⧸ N) _ G _ (quotientMulDistribMulAction N hN) φ := by
  let _ : MulDistribMulAction G (Γ ⧸ N) := quotientMulDistribMulAction N hN
  exact ⟨fun h ↦ (isInvariantTrace_iff G φ).mpr
    ⟨(isPositiveType_comp_quotientMk'_iff N).mp h.isPositiveType,
      (congrArg φ (QuotientGroup.mk' N).map_one).symm.trans h.map_one,
      (isAutInvariant_iff G φ).mpr fun g ↦
        Quotient.ind fun γ ↦ (isAutInvariant_iff G _).mp h.autInvariant g γ⟩,
    fun h ↦ (quotientInvariantTraceEquiv N hN ⟨φ, mem_invariantTraceSet_iff.mpr h⟩).2.1⟩

/-- Image characterization of the normal-quotient pullback map
$\mathrm{Tr}(\Gamma \mathbin{/} N, G) \to \mathrm{Tr}(\Gamma, G)$. -/
theorem image_comp_quotientMk'_invariantTraceSet (hN : ∀ (g : G) (n : Γ), n ∈ N → g • n ∈ N) :
    (fun φ : Γ ⧸ N → ℂ ↦ φ ∘ QuotientGroup.mk' N) ''
        @invariantTraceSet (Γ ⧸ N) G _ _ (quotientMulDistribMulAction N hN) =
      {ψ : Γ → ℂ | ψ ∈ invariantTraceSet Γ G ∧ ∀ n ∈ N, ψ n = 1} := by
  let _ : MulDistribMulAction G (Γ ⧸ N) := quotientMulDistribMulAction N hN
  ext ψ; simp only [Set.mem_image, mem_invariantTraceSet_iff, Set.mem_ofPred_eq]
  exact ⟨fun ⟨φ, hφ, h⟩ ↦ h ▸
      (quotientInvariantTraceEquiv N hN ⟨φ, mem_invariantTraceSet_iff.mpr hφ⟩).2,
    fun ⟨hψ, hN_one⟩ ↦
      ⟨((quotientInvariantTraceEquiv N hN).symm ⟨ψ, hψ, hN_one⟩).1,
        mem_invariantTraceSet_iff.mp ((quotientInvariantTraceEquiv N hN).symm ⟨ψ, hψ, hN_one⟩).2,
        funext fun γ ↦ quotientInvariantTraceEquiv_symm_apply N hN ⟨ψ, hψ, hN_one⟩ γ⟩⟩

/-- A function $\varphi : \Gamma \mathbin{/} N \to \mathbb{C}$ lies in
$\mathrm{Char}(\Gamma \mathbin{/} N, G)$ if and only if
$\varphi \circ \mathrm{QuotientGroup.mk'}\,N \in \mathrm{Char}(\Gamma, G)$. -/
theorem mem_invariantCharacterSet_comp_quotientMk'_iff
    (hN : ∀ (g : G) (n : Γ), n ∈ N → g • n ∈ N) {φ : Γ ⧸ N → ℂ} :
    φ ∘ QuotientGroup.mk' N ∈ invariantCharacterSet Γ G ↔
      φ ∈ @invariantCharacterSet (Γ ⧸ N) G _ _ (quotientMulDistribMulAction N hN) := by
  let _ : MulDistribMulAction G (Γ ⧸ N) := quotientMulDistribMulAction N hN
  refine ⟨fun h ↦ ?_, fun h ↦ mem_invariantCharacterSet_iff.mpr
    (quotientInvariantCharacterEquiv N hN ⟨φ, h⟩).2.1⟩
  have h_char := mem_invariantCharacterSet_iff.mp h
  have hφ_tr := (isInvariantTrace_comp_quotientMk'_iff N hN).mp h_char.isInvariantTrace
  have hN_one : ∀ n ∈ N, (φ ∘ QuotientGroup.mk' N) n = 1 := fun n hn ↦ by
    simp only [Function.comp_apply, QuotientGroup.mk'_apply,
      (QuotientGroup.eq_one_iff n).mpr hn, hφ_tr.map_one]
  let ψ : {ψ : Γ → ℂ // IsInvariantCharacter G ψ ∧ ∀ n ∈ N, ψ n = 1} :=
    ⟨φ ∘ QuotientGroup.mk' N, h_char, hN_one⟩
  have h_eq : ((quotientInvariantCharacterEquiv N hN).symm ψ).1 = φ :=
    funext (Quotient.ind fun γ ↦ quotientInvariantCharacterEquiv_symm_apply N hN ψ γ)
  exact h_eq ▸ ((quotientInvariantCharacterEquiv N hN).symm ψ).2

/-- Image characterization of the normal-quotient pullback map
$\mathrm{Char}(\Gamma \mathbin{/} N, G) \to \mathrm{Char}(\Gamma, G)$. -/
theorem image_comp_quotientMk'_invariantCharacterSet (hN : ∀ (g : G) (n : Γ), n ∈ N → g • n ∈ N) :
    (fun φ : Γ ⧸ N → ℂ ↦ φ ∘ QuotientGroup.mk' N) ''
        @invariantCharacterSet (Γ ⧸ N) G _ _ (quotientMulDistribMulAction N hN) =
      {ψ : Γ → ℂ | ψ ∈ invariantCharacterSet Γ G ∧ ∀ n ∈ N, ψ n = 1} := by
  let _ : MulDistribMulAction G (Γ ⧸ N) := quotientMulDistribMulAction N hN
  ext ψ; simp only [Set.mem_image, mem_invariantCharacterSet_iff, Set.mem_ofPred_eq]
  exact ⟨fun ⟨φ, hφ, h⟩ ↦ h ▸
      (quotientInvariantCharacterEquiv N hN ⟨φ, mem_invariantCharacterSet_iff.mpr hφ⟩).2,
    fun ⟨hψ, hN_one⟩ ↦
      ⟨((quotientInvariantCharacterEquiv N hN).symm ⟨ψ, hψ, hN_one⟩).1,
        mem_invariantCharacterSet_iff.mp
          ((quotientInvariantCharacterEquiv N hN).symm ⟨ψ, hψ, hN_one⟩).2,
        funext fun γ ↦ quotientInvariantCharacterEquiv_symm_apply N hN ⟨ψ, hψ, hN_one⟩ γ⟩⟩

end InvariantQuotientPullbacks

/-- For a normal subgroup $N \trianglelefteq \Gamma$, canonical pullback bijection
$\mathrm{Tr}(\Gamma \mathbin{/} N) \simeq
\{\psi \in \mathrm{Tr}(\Gamma) \mid \forall n \in N,\; \psi(n) = 1\}$. -/
def quotientGroupTraceEquiv :
    groupTraceSet (Γ ⧸ N) ≃ {ψ : Γ → ℂ // IsGroupTrace ψ ∧ ∀ n ∈ N, ψ n = 1} where
  toFun φ := ⟨φ.1 ∘ QuotientGroup.mk' N, by
    have hφ : IsGroupTrace φ.1 := mem_groupTraceSet_iff.mp φ.2
    exact ⟨(isGroupTrace_comp_iff (QuotientGroup.mk'_surjective N)).mpr hφ, fun n hn ↦ by
      simp only [Function.comp_apply, QuotientGroup.mk'_apply,
        (QuotientGroup.eq_one_iff n).mpr hn, hφ.map_one]⟩⟩
  invFun ψ := ⟨descendQuotient N ψ.1 ψ.2.1.isPositiveType ψ.2.1.map_one ψ.2.2,
    mem_groupTraceSet_iff.mpr ((isGroupTrace_comp_iff (QuotientGroup.mk'_surjective N)).mp ψ.2.1)⟩
  left_inv _ := Subtype.ext (funext (Quotient.ind fun _ ↦ rfl))
  right_inv _ := Subtype.ext (funext fun _ ↦ rfl)

lemma quotientGroupTraceEquiv_def (φ : groupTraceSet (Γ ⧸ N)) :
    (quotientGroupTraceEquiv N φ).1 = φ.1 ∘ QuotientGroup.mk' N := rfl

@[simp, grind =]
lemma quotientGroupTraceEquiv_apply (φ : groupTraceSet (Γ ⧸ N)) (γ : Γ) :
    (quotientGroupTraceEquiv N φ).1 γ = φ.1 (QuotientGroup.mk' N γ) := rfl

@[simp, grind =]
lemma quotientGroupTraceEquiv_symm_apply
    (ψ : {ψ : Γ → ℂ // IsGroupTrace ψ ∧ ∀ n ∈ N, ψ n = 1}) (γ : Γ) :
    ((quotientGroupTraceEquiv N).symm ψ).1 (γ : Γ ⧸ N) = ψ.1 γ := rfl

/-- For a normal subgroup $N \trianglelefteq \Gamma$, canonical pullback bijection
$\mathrm{Char}(\Gamma \mathbin{/} N) \simeq
\{\psi \in \mathrm{Char}(\Gamma) \mid \forall n \in N,\; \psi(n) = 1\}$. -/
def quotientGroupCharacterEquiv :
    groupCharacterSet (Γ ⧸ N) ≃ {ψ : Γ → ℂ // IsGroupCharacter ψ ∧ ∀ n ∈ N, ψ n = 1} where
  toFun φ := ⟨φ.1 ∘ QuotientGroup.mk' N, by
    have hφ : IsGroupCharacter φ.1 := mem_groupCharacterSet_iff.mp φ.2
    exact ⟨(isGroupCharacter_comp_iff (QuotientGroup.mk'_surjective N)).mpr hφ, fun n hn ↦ by
      simp only [Function.comp_apply, QuotientGroup.mk'_apply,
        (QuotientGroup.eq_one_iff n).mpr hn, hφ.isGroupTrace.map_one]⟩⟩
  invFun ψ := ⟨descendQuotient N ψ.1 ψ.2.1.isGroupTrace.isPositiveType
      ψ.2.1.isGroupTrace.map_one ψ.2.2, mem_groupCharacterSet_iff.mpr
      ((isGroupCharacter_comp_iff (QuotientGroup.mk'_surjective N)).mp ψ.2.1)⟩
  left_inv _ := Subtype.ext (funext (Quotient.ind fun _ ↦ rfl))
  right_inv _ := Subtype.ext (funext fun _ ↦ rfl)

lemma quotientGroupCharacterEquiv_def (φ : groupCharacterSet (Γ ⧸ N)) :
    (quotientGroupCharacterEquiv N φ).1 = φ.1 ∘ QuotientGroup.mk' N := rfl

@[simp, grind =]
lemma quotientGroupCharacterEquiv_apply (φ : groupCharacterSet (Γ ⧸ N)) (γ : Γ) :
    (quotientGroupCharacterEquiv N φ).1 γ = φ.1 (QuotientGroup.mk' N γ) := rfl

@[simp, grind =]
lemma quotientGroupCharacterEquiv_symm_apply
    (ψ : {ψ : Γ → ℂ // IsGroupCharacter ψ ∧ ∀ n ∈ N, ψ n = 1}) (γ : Γ) :
    ((quotientGroupCharacterEquiv N).symm ψ).1 (γ : Γ ⧸ N) = ψ.1 γ := rfl

/-- For a normal subgroup $N \trianglelefteq \Gamma$, canonical pullback bijection
$\mathrm{Tr}(\Gamma \mathbin{/} N) \simeq \{\psi \in \mathrm{Tr}(\Gamma) \mid N \le K_\psi\}$ in
kernel-inclusion form. -/
def quotientGroupTraceKernelEquiv :
    groupTraceSet (Γ ⧸ N) ≃
      {ψ : groupTraceSet Γ //
        N ≤ posTypeKernel ψ.1 (mem_groupTraceSet_iff.mp ψ.2).isPositiveType
          (mem_groupTraceSet_iff.mp ψ.2).map_one} where
  toFun φ := ⟨⟨φ.1 ∘ QuotientGroup.mk' N,
      mem_groupTraceSet_iff.mpr (quotientGroupTraceEquiv N φ).2.1⟩,
    le_posTypeKernel_iff.mpr (quotientGroupTraceEquiv N φ).2.2⟩
  invFun ψ := (quotientGroupTraceEquiv N).symm
    ⟨ψ.1.1, mem_groupTraceSet_iff.mp ψ.1.2, le_posTypeKernel_iff.mp ψ.2⟩
  left_inv _ := Subtype.ext (funext (Quotient.ind fun _ ↦ rfl))
  right_inv _ := Subtype.ext (Subtype.ext (funext fun _ ↦ rfl))

lemma quotientGroupTraceKernelEquiv_def (φ : groupTraceSet (Γ ⧸ N)) :
    (quotientGroupTraceKernelEquiv N φ).1.1 = φ.1 ∘ QuotientGroup.mk' N := rfl

@[simp, grind =]
lemma quotientGroupTraceKernelEquiv_apply (φ : groupTraceSet (Γ ⧸ N)) (γ : Γ) :
    (quotientGroupTraceKernelEquiv N φ).1.1 γ = φ.1 (QuotientGroup.mk' N γ) := rfl

@[simp, grind =]
lemma quotientGroupTraceKernelEquiv_symm_apply
    (ψ : {ψ : groupTraceSet Γ //
      N ≤ posTypeKernel ψ.1 (mem_groupTraceSet_iff.mp ψ.2).isPositiveType
        (mem_groupTraceSet_iff.mp ψ.2).map_one}) (γ : Γ) :
    ((quotientGroupTraceKernelEquiv N).symm ψ).1 (γ : Γ ⧸ N) = ψ.1.1 γ := rfl

/-- For a normal subgroup $N \trianglelefteq \Gamma$, canonical pullback bijection
$\mathrm{Char}(\Gamma \mathbin{/} N) \simeq \{\psi \in \mathrm{Char}(\Gamma) \mid N \le K_\psi\}$ in
kernel-inclusion form. -/
def quotientGroupCharacterKernelEquiv :
    groupCharacterSet (Γ ⧸ N) ≃
      {ψ : groupCharacterSet Γ //
        N ≤ posTypeKernel ψ.1
          (mem_groupCharacterSet_iff.mp ψ.2).isGroupTrace.isPositiveType
          (mem_groupCharacterSet_iff.mp ψ.2).isGroupTrace.map_one} where
  toFun φ := ⟨⟨φ.1 ∘ QuotientGroup.mk' N,
      mem_groupCharacterSet_iff.mpr (quotientGroupCharacterEquiv N φ).2.1⟩,
    le_posTypeKernel_iff.mpr (quotientGroupCharacterEquiv N φ).2.2⟩
  invFun ψ := (quotientGroupCharacterEquiv N).symm
    ⟨ψ.1.1, mem_groupCharacterSet_iff.mp ψ.1.2, le_posTypeKernel_iff.mp ψ.2⟩
  left_inv _ := Subtype.ext (funext (Quotient.ind fun _ ↦ rfl))
  right_inv _ := Subtype.ext (Subtype.ext (funext fun _ ↦ rfl))

lemma quotientGroupCharacterKernelEquiv_def (φ : groupCharacterSet (Γ ⧸ N)) :
    (quotientGroupCharacterKernelEquiv N φ).1.1 = φ.1 ∘ QuotientGroup.mk' N := rfl

@[simp, grind =]
lemma quotientGroupCharacterKernelEquiv_apply (φ : groupCharacterSet (Γ ⧸ N)) (γ : Γ) :
    (quotientGroupCharacterKernelEquiv N φ).1.1 γ = φ.1 (QuotientGroup.mk' N γ) := rfl

@[simp, grind =]
lemma quotientGroupCharacterKernelEquiv_symm_apply
    (ψ : {ψ : groupCharacterSet Γ //
      N ≤ posTypeKernel ψ.1
        (mem_groupCharacterSet_iff.mp ψ.2).isGroupTrace.isPositiveType
        (mem_groupCharacterSet_iff.mp ψ.2).isGroupTrace.map_one}) (γ : Γ) :
    ((quotientGroupCharacterKernelEquiv N).symm ψ).1 (γ : Γ ⧸ N) = ψ.1.1 γ := rfl

end QuotientPullbacks

section DiracAndPermWitnesses

/-- For any group $\Gamma$, the projective kernel $P_{\delta_e}$ of the Dirac trace
`Group.diracIndicator` is the trivial subgroup $\bot$. -/
@[simp]
theorem posTypeProjKernel_diracIndicator_eq_bot (Γ : Type*) [Group Γ] :
    posTypeProjKernel (diracIndicator Γ) IsPositiveType.diracIndicator diracIndicator_one = ⊥ := by
  ext γ; rw [mem_posTypeProjKernel_iff, Subgroup.mem_bot]
  refine ⟨fun h ↦ ?_, fun h ↦ by simp only [h, diracIndicator_one, norm_one]⟩
  by_contra hne; rw [diracIndicator_of_ne_one hne, norm_zero] at h; exact zero_ne_one h

/-- For any group $\Gamma$, the kernel $K_{\delta_e}$ of the Dirac trace `Group.diracIndicator` is
the trivial subgroup $\bot$. -/
@[simp]
theorem posTypeKernel_diracIndicator_eq_bot (Γ : Type*) [Group Γ] :
    posTypeKernel (diracIndicator Γ) IsPositiveType.diracIndicator diracIndicator_one = ⊥ :=
  eq_bot_iff.mpr
    ((posTypeKernel_le_posTypeProjKernel _ _).trans_eq (posTypeProjKernel_diracIndicator_eq_bot Γ))

/-- On the non-abelian symmetric group $S_3 = \mathrm{Equiv.Perm}(\mathrm{Fin}\,3)$, the projective
kernel `Group.posTypeProjKernel` of `Group.permSignChar` equals $\top$. -/
@[simp]
theorem posTypeProjKernel_permSignChar_eq_top :
    posTypeProjKernel permSignChar isGroupCharacter_permSignChar.isGroupTrace.isPositiveType
      isGroupCharacter_permSignChar.isGroupTrace.map_one = ⊤ := by
  rw [eq_top_iff]; intro σ _; rw [mem_posTypeProjKernel_iff, permSignChar_apply]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

/-- On the non-abelian symmetric group $S_3 = \mathrm{Equiv.Perm}(\mathrm{Fin}\,3)$, the kernel
`Group.posTypeKernel` of `Group.permSignChar` is strictly larger than $\bot$. -/
theorem bot_lt_posTypeKernel_permSignChar :
    ⊥ < posTypeKernel permSignChar isGroupCharacter_permSignChar.isGroupTrace.isPositiveType
      isGroupCharacter_permSignChar.isGroupTrace.map_one := by
  have hmem : Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 ∈
      posTypeKernel permSignChar isGroupCharacter_permSignChar.isGroupTrace.isPositiveType
        isGroupCharacter_permSignChar.isGroupTrace.map_one := by
    have h01 : (0 : Fin 3) ≠ 1 := by decide
    have h12 : (1 : Fin 3) ≠ 2 := by decide
    rw [mem_posTypeKernel_iff, permSignChar_apply, map_mul, Equiv.Perm.sign_swap h01,
      Equiv.Perm.sign_swap h12]
    norm_num
  have hne : Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 ≠ 1 := by decide
  rw [bot_lt_iff_ne_bot, Subgroup.ne_bot_iff_exists_ne_one]
  exact ⟨⟨Equiv.swap 0 1 * Equiv.swap 1 2, hmem⟩, fun h ↦ hne (congrArg Subtype.val h)⟩

/-- On $S_3 = \mathrm{Equiv.Perm}(\mathrm{Fin}\,3)$, `Group.posTypeKernel` of `Group.permSignChar`
is strictly contained in `Group.posTypeProjKernel`. -/
theorem posTypeKernel_permSignChar_lt_posTypeProjKernel :
    posTypeKernel permSignChar isGroupCharacter_permSignChar.isGroupTrace.isPositiveType
      isGroupCharacter_permSignChar.isGroupTrace.map_one <
    posTypeProjKernel permSignChar isGroupCharacter_permSignChar.isGroupTrace.isPositiveType
      isGroupCharacter_permSignChar.isGroupTrace.map_one := by
  rw [lt_iff_le_and_ne]
  refine ⟨posTypeKernel_le_posTypeProjKernel _ _, fun h ↦ ?_⟩
  rw [posTypeProjKernel_permSignChar_eq_top] at h
  have hmem : Equiv.swap (0 : Fin 3) 1 ∈
      posTypeKernel permSignChar isGroupCharacter_permSignChar.isGroupTrace.isPositiveType
        isGroupCharacter_permSignChar.isGroupTrace.map_one := h.symm ▸ Subgroup.mem_top _
  rw [mem_posTypeKernel_iff, permSignChar_swap_eq_neg_one] at hmem; norm_num at hmem

end DiracAndPermWitnesses

end Group
