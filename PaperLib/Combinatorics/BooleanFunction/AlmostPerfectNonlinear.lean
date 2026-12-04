module

public import PaperLib.FieldTheory.Finite.DifferentialSpectrum
public import PaperLib.FieldTheory.Finite.DifferentialUniformity
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.RingTheory.Trace.Basic

import Mathlib.Algebra.Algebra.ZMod
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-!
# Almost Perfect Nonlinear Functions, EA/CCZ Equivalence, and Ortho-Derivatives

This module develops characterizations and invariants of almost perfect nonlinear
(`Function.IsAPN`) functions between vector spaces over $\mathbb{F}_2 = \mathrm{ZMod}\,2$
and extended affine (`Function.IsEAEquiv`) / Carlet--Charpin--Zinoviev
(`Function.IsCCZEquiv`) equivalences, building on
`PaperLib.FieldTheory.Finite.DifferentialUniformity` and
`PaperLib.FieldTheory.Finite.DifferentialSpectrum`:

- Finite-fiber cardinality (`BooleanFunction.isAPN_iff_card_le_two`), four-sum
  (`BooleanFunction.isAPN_iff_four_sum`), and quadratic polar-form characterizations
  (`BooleanFunction.isAPN_iff_polar_eq_zero`, `BooleanFunction.isAPN_iff_ker_polarBilin`).
- Equivalence properties (`BooleanFunction.isEAEquiv_refl`,
  `BooleanFunction.isEAEquiv_symm`, `BooleanFunction.isEAEquiv_trans`,
  `BooleanFunction.isEAEquiv_symm_iff`) for `Function.IsEAEquiv`.
- Ortho-derivatives (`BooleanFunction.orthoDerivative`) of quadratic APN maps over finite fields
  of characteristic $2$, uniqueness and trace-orthogonality
  (`BooleanFunction.existsUnique_orthoDerivative`, `BooleanFunction.orthoDerivative_ne_zero`,
  `BooleanFunction.trace_orthoDerivative_mul_polar`,
  `BooleanFunction.orthoDerivative_eq_of_ne_zero`), and EA-invariance of the full
  differential spectrum `FiniteField.fullDiffSpectrum`
  (`BooleanFunction.count_fullDiffSpectrum_eq_card_filter`,
  `BooleanFunction.isEAEquiv_count_fullDiffSpectrum_eq`,
  `BooleanFunction.isEAEquiv_fullDiffSpectrum_eq`,
  `BooleanFunction.orthoDerivative_isEAEquiv`,
  `BooleanFunction.isEAEquiv_orthoDerivative_fullDiffSpectrum_eq`).
- Quadratic-map bundling of the Gold cube (`BooleanFunction.goldCubeQuadraticMap`) and
  non-vacuity / sharpness witnesses on $\mathbb{F}_{16} = \mathrm{GaloisField}\,2\,4$
  (`BooleanFunction.goldCube_isAPN_galoisField_two_four`,
  `BooleanFunction.id_not_isAPN_galoisField_two_four`).
-/

public section

namespace BooleanFunction

/-! ### Characteristic-2 Vector Space Identities -/

section CharTwoHelpers

private lemma two_nsmul_eq_zero {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x : M) :
    2 • x = 0 := by
  rw [← Nat.cast_smul_eq_nsmul (ZMod 2), Nat.cast_two]
  exact zero_smul (ZMod 2) x

private lemma two_zsmul_eq_zero {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x : M) :
    (2 : ℤ) • x = 0 := by
  rw [two_zsmul, ← two_nsmul, two_nsmul_eq_zero]

private lemma add_self_eq_zero {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x : M) :
    x + x = 0 := by
  rw [← two_nsmul, two_nsmul_eq_zero]

private lemma neg_eq_self {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x : M) :
    -x = x :=
  neg_eq_iff_add_eq_zero.mpr (add_self_eq_zero x)

private lemma sub_eq_add {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x y : M) :
    x - y = x + y := by
  rw [sub_eq_add_neg, neg_eq_self]

private lemma eq_iff_add_eq_zero {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x y : M) :
    x = y ↔ x + y = 0 := by
  constructor
  · rintro rfl
    exact add_self_eq_zero x
  · intro h
    calc
      x = x + (y + y) := by rw [add_self_eq_zero, add_zero]
      _ = (x + y) + y := (add_assoc x y y).symm
      _ = y := by rw [h, zero_add]

private lemma add_cancel_left {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x y : M) :
    x + (x + y) = y := by
  rw [← add_assoc, add_self_eq_zero, zero_add]

private lemma add_cancel_right {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x y : M) :
    x + y + y = x := by
  rw [add_assoc, add_self_eq_zero, add_zero]

private lemma zmod2_smul_cases {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    (c : ZMod 2) (x : M) : c • x = 0 ∨ c • x = x := by
  fin_cases c
  · exact Or.inl (zero_smul _ _)
  · exact Or.inr (one_smul _ _)

private lemma affineMap_add_diff {V W : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [AddCommGroup W] [Module (ZMod 2) W] (A : V →ᵃ[ZMod 2] W) (x a : V) :
    A (x + a) + A x = A.linear a := by
  have h : A (x + a) = A.linear a + A x := by
    simpa [vadd_eq_add, add_comm a x] using A.map_vadd x a
  rw [h, add_cancel_right]

private lemma affineEquiv_map_add {V W : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [AddCommGroup W] [Module (ZMod 2) W] (A : V ≃ᵃ[ZMod 2] W) (x a : V) :
    A (x + a) = A.linear a + A x := by
  simpa [vadd_eq_add, add_comm a x] using A.map_vadd x a

private lemma affineEquiv_add {V W : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [AddCommGroup W] [Module (ZMod 2) W] (A : V ≃ᵃ[ZMod 2] W) (u v : V) :
    A u + A v = A.linear (u + v) := by
  have hu : A u = A.linear u + A 0 := by
    simpa [vadd_eq_add] using A.map_vadd 0 u
  have hv : A v = A.linear v + A 0 := by
    simpa [vadd_eq_add] using A.map_vadd 0 v
  rw [hu, hv, map_add]
  abel_nf
  rw [two_zsmul_eq_zero, zero_add]

end CharTwoHelpers

/-! ### APN Characterizations on Vector Spaces over `ZMod 2` -/

section APNCharacterizations

variable {V W : Type*} [AddCommGroup V] [Module (ZMod 2) V]
  [AddCommGroup W] [Module (ZMod 2) W]

private lemma finset_card_le_two_iff {α : Type*} (s : Finset α) :
    s.card ≤ 2 ↔ ∀ x₁ ∈ s, ∀ x₂ ∈ s, ∀ x₃ ∈ s, x₁ = x₂ ∨ x₁ = x₃ ∨ x₂ = x₃ := by
  classical
  constructor
  · intro h x₁ hx₁ x₂ hx₂ x₃ hx₃
    by_contra! hne
    rcases hne with ⟨h12, h13, h23⟩
    have hsub : ({x₁, x₂, x₃} : Finset α) ⊆ s := by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl <;> assumption
    have h3 : ({x₁, x₂, x₃} : Finset α).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [h23]
      · simp [h12, h13]
    have := Finset.card_le_card hsub
    omega
  · intro h
    by_cases h0 : s = ∅
    · simp [h0]
    · obtain ⟨x₁, hx₁⟩ := Finset.nonempty_iff_ne_empty.mpr h0
      by_cases h1 : s ⊆ {x₁}
      · exact (Finset.card_le_card h1).trans (by simp)
      · obtain ⟨x₂, hx₂, hx₂_ne⟩ := Finset.not_subset.mp h1
        simp only [Finset.mem_singleton] at hx₂_ne
        have hsub : s ⊆ {x₁, x₂} := by
          intro x₃ hx₃
          rcases h x₁ hx₁ x₂ hx₂ x₃ hx₃ with rfl | rfl | rfl
          · exact absurd rfl hx₂_ne
          · simp
          · simp
        exact (Finset.card_le_card hsub).trans Finset.card_le_two

/-- On nontrivial finite vector spaces over $\mathbb{F}_2$, $F : V \to W$ is APN if and only if
every non-trivial derivative fiber $\{x \in V \mid F(x + a) + F(x) = b\}$ ($a \neq 0$) has
`Finset.card` at most $2$. -/
theorem isAPN_iff_card_le_two [Fintype V] [Nontrivial V] [DecidableEq W] (F : V → W) :
    Function.IsAPN F ↔ ∀ a : V, a ≠ 0 → ∀ b : W,
      Finset.card (Finset.univ.filter fun x : V ↦ F (x + a) + F x = b) ≤ 2 := by
  rw [Function.isAPN_iff_forall_diffTableCount_le_two
    (add_self_eq_zero (M := V)) (add_self_eq_zero (M := W))]
  refine forall₃_congr fun a _ b ↦ ?_
  rw [Function.diffTableCount_eq_card_filter]
  simp_rw [Function.addDeriv_eq_add (add_self_eq_zero (M := W))]

/-- Sidon / four-sum characterization: on a nontrivial finite vector space $V$ over $\mathbb{F}_2$,
$F : V \to W$ is APN if and only if no four pairwise distinct points $x_1, x_2, x_3, x_4 \in V$
satisfy $x_1 + x_2 + x_3 + x_4 = 0$ and $F(x_1) + F(x_2) + F(x_3) + F(x_4) = 0$. -/
theorem isAPN_iff_four_sum [Finite V] [Nontrivial V] (F : V → W) :
    Function.IsAPN F ↔ ∀ x₁ x₂ x₃ x₄ : V,
      x₁ + x₂ + x₃ + x₄ = 0 → F x₁ + F x₂ + F x₃ + F x₄ = 0 →
      x₁ = x₂ ∨ x₁ = x₃ ∨ x₁ = x₄ ∨ x₂ = x₃ ∨ x₂ = x₄ ∨ x₃ = x₄ := by
  rw [Function.isAPN_iff_add_eq_zero
    (add_self_eq_zero (M := V)) (add_self_eq_zero (M := W))]
  constructor
  · intro hF x₁ x₂ x₃ x₄ hx hFx
    have hx4 : x₄ = x₁ + x₂ + x₃ := by
      have := congrArg (· + x₄) hx
      simpa [add_cancel_right, zero_add] using this.symm
    subst hx4
    rcases (hF x₁ x₂ x₃).mp hFx with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · intro hfour x y z
    constructor
    · intro hFxyz
      have hx : x + y + z + (x + y + z) = 0 := add_self_eq_zero _
      rcases hfour x y z (x + y + z) hx hFxyz with h | h | h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · have hyz : y + z = 0 := by
          have := congrArg (x + ·) h
          simpa [add_assoc, add_cancel_left, add_self_eq_zero] using this.symm
        exact Or.inr (Or.inr ((eq_iff_add_eq_zero y z).mpr hyz))
      · exact Or.inr (Or.inr h)
      · have hxz : x + z = 0 := by
          have := congrArg (· + y) h
          have h' : y + y = (x + y + z) + y := this
          rw [add_self_eq_zero] at h'
          have h'' : x + z = 0 := by
            calc
              x + z = x + (y + y) + z := by rw [add_self_eq_zero, add_zero]
              _ = (x + y + z) + y := by abel
              _ = 0 := h'.symm
          exact h''
        exact Or.inr (Or.inl ((eq_iff_add_eq_zero x z).mpr hxz))
      · have hxy : x + y = 0 := by
          have := congrArg (· + z) h
          have h' : z + z = (x + y + z) + z := this
          rw [add_self_eq_zero, add_cancel_right] at h'
          exact h'.symm
        exact Or.inl ((eq_iff_add_eq_zero x y).mpr hxy)
    · rintro (rfl | rfl | rfl)
      · rw [add_self_eq_zero, zero_add, add_self_eq_zero, zero_add, add_self_eq_zero]
      · have h1 : x + y + x = y := by abel_nf; rw [two_zsmul_eq_zero, zero_add]
        rw [h1]
        abel_nf
        rw [two_zsmul_eq_zero, two_zsmul_eq_zero, add_zero]
      · rw [add_assoc x y y, add_self_eq_zero, add_zero]
        abel_nf
        rw [two_zsmul_eq_zero, two_zsmul_eq_zero, add_zero]

end APNCharacterizations

/-! ### Quadratic APN Characterizations -/

section QuadraticAPN

variable {V W : Type*} [AddCommGroup V] [Module (ZMod 2) V]
  [AddCommGroup W] [Module (ZMod 2) W]

private lemma quadraticMap_diff_eq (Q : QuadraticMap (ZMod 2) V W) (x a : V) :
    Q (x + a) + Q x = Q a + QuadraticMap.polar Q a x := by
  have hp : QuadraticMap.polar Q a x = Q (x + a) + Q a + Q x := by
    rw [QuadraticMap.polar, add_comm a x, sub_eq_add, sub_eq_add]
  rw [hp, add_comm (Q (x + a)) (Q a), ← add_assoc (Q a), ← add_assoc (Q a),
    add_self_eq_zero, zero_add]

private lemma quadraticMap_polar_self_zero (Q : QuadraticMap (ZMod 2) V W) (a : V) :
    QuadraticMap.polar Q a a = 0 := by
  rw [QuadraticMap.polar_self, two_nsmul_eq_zero]

/-- A quadratic map $Q : V \to W$ over $\mathbb{F}_2$ (on a nontrivial finite domain $V$) is APN
if and only if for every nonzero $a \in V$, the only solutions to $\mathrm{polar}(Q)(a, x) = 0$
are $x = 0$ and $x = a$. -/
theorem isAPN_iff_polar_eq_zero [Finite V] [Nontrivial V] (Q : QuadraticMap (ZMod 2) V W) :
    Function.IsAPN Q ↔ ∀ a x : V, a ≠ 0 → QuadraticMap.polar Q a x = 0 → x = 0 ∨ x = a := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  rw [isAPN_iff_card_le_two]
  constructor
  · intro hQ a x ha hpol
    let s : Finset V := Finset.univ.filter fun y : V ↦ Q (y + a) + Q y = Q a
    have h0 : (0 : V) ∈ s := by
      simp [s, zero_add, QuadraticMap.map_zero, add_zero]
    have ha_mem : a ∈ s := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [quadraticMap_diff_eq, quadraticMap_polar_self_zero, add_zero]
    have hx_mem : x ∈ s := by
      simp [s, quadraticMap_diff_eq, hpol]
    have hle := (finset_card_le_two_iff s).mp (hQ a ha (Q a))
    rcases hle 0 h0 a ha_mem x hx_mem with h | h | h
    · exact absurd h.symm ha
    · exact Or.inl h.symm
    · exact Or.inr h.symm
  · intro hpol a ha b
    rw [finset_card_le_two_iff]
    intro x₁ hx₁ x₂ hx₂ x₃ hx₃
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, quadraticMap_diff_eq] at hx₁ hx₂ hx₃
    have h12 : QuadraticMap.polar Q a (x₁ + x₂) = 0 := by
      rw [QuadraticMap.polar_add_right]
      have h1 : QuadraticMap.polar Q a x₁ = Q a + b := by
        rw [← hx₁, add_cancel_left]
      have h2 : QuadraticMap.polar Q a x₂ = Q a + b := by
        rw [← hx₂, add_cancel_left]
      rw [h1, h2, add_self_eq_zero]
    have h13 : QuadraticMap.polar Q a (x₁ + x₃) = 0 := by
      rw [QuadraticMap.polar_add_right]
      have h1 : QuadraticMap.polar Q a x₁ = Q a + b := by
        rw [← hx₁, add_cancel_left]
      have h3 : QuadraticMap.polar Q a x₃ = Q a + b := by
        rw [← hx₃, add_cancel_left]
      rw [h1, h3, add_self_eq_zero]
    rcases hpol a (x₁ + x₂) ha h12 with h12_0 | h12_a
    · exact Or.inl ((eq_iff_add_eq_zero x₁ x₂).mpr h12_0)
    · rcases hpol a (x₁ + x₃) ha h13 with h13_0 | h13_a
      · exact Or.inr (Or.inl ((eq_iff_add_eq_zero x₁ x₃).mpr h13_0))
      · right; right
        apply (eq_iff_add_eq_zero x₂ x₃).mpr
        calc
          x₂ + x₃ = (x₁ + x₂) + (x₁ + x₃) := by
            abel_nf
            rw [two_zsmul_eq_zero, add_zero]
          _ = a + a := by rw [h12_a, h13_a]
          _ = 0 := add_self_eq_zero a

/-- A quadratic map $Q : V \to W$ over $\mathbb{F}_2$ (on a nontrivial finite domain $V$) is APN
if and only if for every $a \neq 0$, the kernel of the polar linear map
$x \mapsto \mathrm{polar}(Q)(a, x)$ is the $1$-dimensional subspace
$\mathrm{span}_{\mathbb{F}_2}\{a\}$. -/
theorem isAPN_iff_ker_polarBilin [Finite V] [Nontrivial V] (Q : QuadraticMap (ZMod 2) V W) :
    Function.IsAPN Q ↔ ∀ a : V, a ≠ 0 →
      LinearMap.ker (QuadraticMap.polarBilin Q a) = Submodule.span (ZMod 2) {a} := by
  rw [isAPN_iff_polar_eq_zero]
  constructor
  · intro h a ha
    rw [Submodule.ext_iff]
    intro x
    rw [LinearMap.mem_ker, QuadraticMap.polarBilin_apply_apply, Submodule.mem_span_singleton]
    constructor
    · intro hx
      rcases h a x ha hx with rfl | rfl
      · exact ⟨0, zero_smul _ _⟩
      · exact ⟨1, one_smul _ _⟩
    · rintro ⟨c, rfl⟩
      rcases zmod2_smul_cases c a with hc | hc
      · simp [hc]
      · rw [hc]
        exact quadraticMap_polar_self_zero Q a
  · intro h a x ha hx
    have hx' : x ∈ Submodule.span (ZMod 2) {a} := by
      rw [← h a ha, LinearMap.mem_ker, QuadraticMap.polarBilin_apply_apply]
      exact hx
    rw [Submodule.mem_span_singleton] at hx'
    rcases hx' with ⟨c, rfl⟩
    rcases zmod2_smul_cases c a with hc | hc
    · exact Or.inl hc
    · exact Or.inr hc

end QuadraticAPN

/-! ### Extended Affine Equivalence Convenience Lemmas -/

section EAEquivalence

variable {V W V' W' V'' W'' : Type*}
  [AddCommGroup V] [Module (ZMod 2) V]
  [AddCommGroup W] [Module (ZMod 2) W]
  [AddCommGroup V'] [Module (ZMod 2) V']
  [AddCommGroup W'] [Module (ZMod 2) W']
  [AddCommGroup V''] [Module (ZMod 2) V'']
  [AddCommGroup W''] [Module (ZMod 2) W'']

/-- Extended affine equivalence `Function.IsEAEquiv` is reflexive. -/
theorem isEAEquiv_refl (F : V → W) : Function.IsEAEquiv F F :=
  ⟨AffineEquiv.refl (ZMod 2) V, AffineEquiv.refl (ZMod 2) W, 0, fun x ↦ by simp⟩

/-- Extended affine equivalence `Function.IsEAEquiv` is symmetric. -/
theorem isEAEquiv_symm {F : V → W} {G : V' → W'} (h : Function.IsEAEquiv F G) :
    Function.IsEAEquiv G F := by
  rcases h with ⟨L₁, L₂, A, hFG⟩
  refine ⟨L₁.symm, L₂.symm,
    L₂.symm.linear.toAffineMap.comp (A.comp L₁.toAffineMap), fun y ↦ ?_⟩
  have h1 : F (L₁.symm y) = L₂ (G y) + A y := by
    simpa using hFG (L₁.symm y)
  have h2 : L₂.symm (F (L₁.symm y)) = L₂.symm (L₂ (G y)) + L₂.symm.linear (A y) := by
    rw [h1]
    simpa [vadd_eq_add, add_comm] using L₂.symm.map_vadd (L₂ (G y)) (A y)
  simp only [AffineEquiv.symm_apply_apply, AffineMap.coe_comp, LinearMap.coe_toAffineMap,
    AffineEquiv.coe_toAffineMap, Function.comp_apply, AffineEquiv.apply_symm_apply] at h2 ⊢
  rw [h2, add_assoc]
  change G y = G y + (L₂.symm.linear (A y) + L₂.symm.linear (A y))
  rw [add_self_eq_zero, add_zero]

/-- Extended affine equivalence `Function.IsEAEquiv` is transitive. -/
theorem isEAEquiv_trans {F : V → W} {G : V' → W'} {H : V'' → W''}
    (hFG : Function.IsEAEquiv F G) (hGH : Function.IsEAEquiv G H) :
    Function.IsEAEquiv F H := by
  rcases hFG with ⟨L₁, L₂, A, h1⟩
  rcases hGH with ⟨M₁, M₂, B, h2⟩
  refine ⟨L₁.trans M₁, M₂.trans L₂,
    L₂.linear.toAffineMap.comp B + A.comp M₁.symm.toAffineMap, fun x ↦ ?_⟩
  have hL2 : L₂ (M₂ (H (M₁ (L₁ x))) + B (M₁ (L₁ x))) =
      L₂ (M₂ (H (M₁ (L₁ x)))) + L₂.linear (B (M₁ (L₁ x))) := by
    simpa [vadd_eq_add, add_comm] using L₂.map_vadd (M₂ (H (M₁ (L₁ x)))) (B (M₁ (L₁ x)))
  change F x = L₂ (M₂ (H (M₁ (L₁ x)))) +
    (L₂.linear (B (M₁ (L₁ x))) + A (M₁.symm (M₁ (L₁ x))))
  rw [M₁.symm_apply_apply, h1 x, h2 (L₁ x), hL2, add_assoc]

/-- Symmetric characterization of `Function.IsEAEquiv F G` expressing `G` in terms of `F`. -/
theorem isEAEquiv_symm_iff {F : V → W} {G : V' → W'} :
    Function.IsEAEquiv F G ↔
      ∃ (A₁ : V' ≃ᵃ[ZMod 2] V) (A₂ : W ≃ᵃ[ZMod 2] W') (A₃ : V' →ᵃ[ZMod 2] W'),
        ∀ x : V', G x = A₂ (F (A₁ x)) + A₃ x :=
  ⟨fun h ↦ by
    rcases isEAEquiv_symm h with ⟨A₁, A₂, A₃, hGF⟩
    exact ⟨A₁, A₂, A₃.comp A₁.toAffineMap, fun x ↦ by simpa using hGF x⟩,
   fun ⟨A₁, A₂, A₃, hGF⟩ ↦
    isEAEquiv_symm ⟨A₁, A₂, A₃.comp A₁.symm.toAffineMap, fun x ↦ by simpa using hGF x⟩⟩

end EAEquivalence

/-! ### Ortho-Derivative and Differential Spectrum Invariance -/

section OrthoDerivativeDef

variable {K : Type*} [Field K] [CharP K 2]

/-- Local `Algebra (ZMod 2) K` instance for ortho-derivative definitions. -/
local instance instAlgebraZModTwoDef : Algebra (ZMod 2) K := ZMod.algebra K 2

/-- For a quadratic map $Q : K \to K$ over a field $K$ of characteristic $2$, the
*ortho-derivative* $\pi_Q : K \to K$ vanishes at $0$, and whenever $a \neq 0$ admits a unique
nonzero element orthogonal to $\mathrm{range}(\mathrm{polar}(Q)(a, \cdot))$ with respect to the
trace pairing $(u, v) \mapsto \mathrm{Tr}_{K/\mathbb{F}_2}(uv)$, $\pi_Q(a)$ equals that unique
element. -/
noncomputable def orthoDerivative (Q : QuadraticMap (ZMod 2) K K) (a : K) : K := by
  classical
  exact if h : a ≠ 0 ∧ ∃! u : K,
      u ≠ 0 ∧ ∀ x : K, Algebra.trace (ZMod 2) K (u * QuadraticMap.polar Q a x) = 0
    then Classical.choose h.2.exists
    else 0

/-- The ortho-derivative vanishes at `0`. -/
@[simp]
theorem orthoDerivative_zero (Q : QuadraticMap (ZMod 2) K K) :
    orthoDerivative Q 0 = 0 := by
  classical
  simp [orthoDerivative]

end OrthoDerivativeDef

section OrthoDerivative

variable {K : Type*} [Field K] [Finite K] [CharP K 2]

/-- Local `Algebra (ZMod 2) K` instance for finite-field ortho-derivative proofs. -/
local instance instAlgebraZModTwo : Algebra (ZMod 2) K := ZMod.algebra K 2

private noncomputable def traceDualEquiv :
    K ≃ₗ[ZMod 2] Module.Dual (ZMod 2) K :=
  let _ : Fintype K := Fintype.ofFinite K
  (Algebra.traceForm (ZMod 2) K).toDual (traceForm_nondegenerate (ZMod 2) K)

private lemma traceDualEquiv_apply (u v : K) :
    traceDualEquiv u v = Algebra.trace (ZMod 2) K (u * v) := by
  rw [traceDualEquiv, LinearMap.BilinForm.toDual_def, Algebra.traceForm_apply]

private lemma existsUnique_ortho_of_isAPN {Q : QuadraticMap (ZMod 2) K K}
    (hQ : Function.IsAPN Q) {a : K} (ha : a ≠ 0) :
    ∃! u : K, u ≠ 0 ∧
      ∀ x : K, Algebra.trace (ZMod 2) K (u * QuadraticMap.polar Q a x) = 0 := by
  let _ : Fintype K := Fintype.ofFinite K
  let W : Submodule (ZMod 2) K := LinearMap.range (QuadraticMap.polarBilin Q a)
  let restrictW : K →ₗ[ZMod 2] Module.Dual (ZMod 2) W :=
    (Module.Dual.transpose W.subtype).comp (traceDualEquiv (K := K)).toLinearMap
  have hrestrict_surj : Function.Surjective restrictW := by
    intro φ
    obtain ⟨ψ, hψ⟩ := LinearMap.exists_extend φ
    refine ⟨(traceDualEquiv (K := K)).symm ψ, ?_⟩
    ext ⟨w, hw⟩
    simp only [restrictW, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      LinearEquiv.apply_symm_apply, Module.Dual.transpose_apply]
    exact LinearMap.congr_fun hψ ⟨w, hw⟩
  have hrank_ker_polar :
      Module.finrank (ZMod 2) (LinearMap.ker (QuadraticMap.polarBilin Q a)) = 1 := by
    rw [(isAPN_iff_ker_polarBilin Q).mp hQ a ha, finrank_span_singleton ha]
  have hrank_W : Module.finrank (ZMod 2) W + 1 = Module.finrank (ZMod 2) K := by
    have h := LinearMap.finrank_range_add_finrank_ker (QuadraticMap.polarBilin Q a)
    simpa [W, hrank_ker_polar] using h
  have hrank_dualW :
      Module.finrank (ZMod 2) (Module.Dual (ZMod 2) W) = Module.finrank (ZMod 2) W :=
    Subspace.dual_finrank_eq
  have hrank_ker_r : Module.finrank (ZMod 2) (LinearMap.ker restrictW) = 1 := by
    have h := LinearMap.finrank_range_add_finrank_ker restrictW
    rw [LinearMap.range_eq_top.mpr hrestrict_surj, finrank_top, hrank_dualW] at h
    omega
  let _ : Fintype (LinearMap.ker restrictW) := Fintype.ofFinite _
  have hcard_ker : Fintype.card (LinearMap.ker restrictW) = 2 := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), hrank_ker_r]
    norm_num
  have hker_mem : ∀ u : K, u ∈ LinearMap.ker restrictW ↔
      ∀ x : K, Algebra.trace (ZMod 2) K (u * QuadraticMap.polar Q a x) = 0 := by
    intro u
    rw [LinearMap.mem_ker, LinearMap.ext_iff]
    simp only [LinearMap.zero_apply, restrictW, LinearMap.coe_comp, LinearEquiv.coe_coe,
      Function.comp_apply, Module.Dual.transpose_apply, Submodule.coe_subtype,
      traceDualEquiv_apply, Subtype.forall, W, LinearMap.mem_range,
      QuadraticMap.polarBilin_apply_apply]
    exact ⟨fun h x ↦ h _ ⟨x, rfl⟩, by rintro h _ ⟨x, rfl⟩; exact h x⟩
  have hex : ∃ v : LinearMap.ker restrictW, v ≠ 0 := by
    by_contra! hall
    have hsub : Subsingleton (LinearMap.ker restrictW) :=
      ⟨fun x y ↦ by rw [hall x, hall y]⟩
    have hle : Fintype.card (LinearMap.ker restrictW) ≤ 1 :=
      Fintype.card_le_one_iff_subsingleton.mpr hsub
    omega
  rcases hex with ⟨⟨u₀, hu₀_mem⟩, hu₀_ne⟩
  have hu₀_ne' : u₀ ≠ 0 := fun h ↦ hu₀_ne (Subtype.ext h)
  refine ⟨u₀, ⟨hu₀_ne', (hker_mem u₀).mp hu₀_mem⟩, ?_⟩
  rintro u ⟨hu_ne, hu_orth⟩
  have hu_mem : (⟨u, (hker_mem u).mpr hu_orth⟩ : LinearMap.ker restrictW) ≠ 0 :=
    fun h ↦ hu_ne (congrArg Subtype.val h)
  have h1dim : Module.finrank (ZMod 2) (LinearMap.ker restrictW) ≤ 1 := by omega
  have hspan : Submodule.span (ZMod 2) {(⟨u₀, hu₀_mem⟩ : LinearMap.ker restrictW)} = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_singleton hu₀_ne, hrank_ker_r]
  have hmem_span : (⟨u, (hker_mem u).mpr hu_orth⟩ : LinearMap.ker restrictW) ∈
      Submodule.span (ZMod 2) {(⟨u₀, hu₀_mem⟩ : LinearMap.ker restrictW)} := by
    rw [hspan]
    trivial
  rw [Submodule.mem_span_singleton] at hmem_span
  rcases hmem_span with ⟨c, hc⟩
  rcases zmod2_smul_cases c (⟨u₀, hu₀_mem⟩ : LinearMap.ker restrictW) with h0 | h1
  · rw [h0] at hc
    exact absurd hc.symm hu_mem
  · rw [h1] at hc
    exact (congrArg Subtype.val hc).symm

/-- Existence and uniqueness of the ortho-derivative value at every $a \neq 0$ when $Q$ is APN. -/
theorem existsUnique_orthoDerivative {Q : QuadraticMap (ZMod 2) K K}
    (hQ : Function.IsAPN Q) {a : K} (ha : a ≠ 0) :
    ∃! u : K, u ≠ 0 ∧ ∀ x : K, Algebra.trace (ZMod 2) K (u * QuadraticMap.polar Q a x) = 0 :=
  existsUnique_ortho_of_isAPN hQ ha

/-- For a quadratic APN map $Q$, $\pi_Q(a) \neq 0$ for every $a \neq 0$. -/
theorem orthoDerivative_ne_zero {Q : QuadraticMap (ZMod 2) K K}
    (hQ : Function.IsAPN Q) {a : K} (ha : a ≠ 0) :
    orthoDerivative Q a ≠ 0 := by
  classical
  have hex := existsUnique_orthoDerivative hQ ha
  have hcond : a ≠ 0 ∧ ∃! u : K,
      u ≠ 0 ∧ ∀ x : K, Algebra.trace (ZMod 2) K (u * QuadraticMap.polar Q a x) = 0 := ⟨ha, hex⟩
  rw [orthoDerivative, dite_eq_left_of_eq_true (eq_true hcond)]
  exact (Classical.choose_spec hcond.2.exists).1

/-- For a quadratic APN map $Q$ and $a \neq 0$, $\pi_Q(a)$ is trace-orthogonal to
$\mathrm{polar}(Q)(a, x)$ for all $x \in K$. -/
theorem trace_orthoDerivative_mul_polar {Q : QuadraticMap (ZMod 2) K K}
    (hQ : Function.IsAPN Q) {a : K} (ha : a ≠ 0) (x : K) :
    Algebra.trace (ZMod 2) K (orthoDerivative Q a * QuadraticMap.polar Q a x) = 0 := by
  classical
  have hex := existsUnique_orthoDerivative hQ ha
  have hcond : a ≠ 0 ∧ ∃! u : K,
      u ≠ 0 ∧ ∀ x : K, Algebra.trace (ZMod 2) K (u * QuadraticMap.polar Q a x) = 0 := ⟨ha, hex⟩
  rw [orthoDerivative, dite_eq_left_of_eq_true (eq_true hcond)]
  exact (Classical.choose_spec hcond.2.exists).2 x

/-- Uniqueness characterization: for a quadratic APN map $Q$ and $a \neq 0$, any nonzero element
$u \in K$ trace-orthogonal to $\mathrm{polar}(Q)(a, \cdot)$ equals $\pi_Q(a)$. -/
theorem orthoDerivative_eq_of_ne_zero {Q : QuadraticMap (ZMod 2) K K}
    (hQ : Function.IsAPN Q) {a u : K} (ha : a ≠ 0) (hu : u ≠ 0)
    (horth : ∀ x : K, Algebra.trace (ZMod 2) K (u * QuadraticMap.polar Q a x) = 0) :
    orthoDerivative Q a = u := by
  have hex := existsUnique_orthoDerivative hQ ha
  exact hex.unique ⟨orthoDerivative_ne_zero hQ ha, trace_orthoDerivative_mul_polar hQ ha⟩
    ⟨hu, horth⟩

end OrthoDerivative

section DiffSpectrum

/-- Multiplicity characterization of the canonical differential spectrum
`FiniteField.fullDiffSpectrum f` on finite vector spaces over $\mathbb{F}_2$. -/
theorem count_fullDiffSpectrum_eq_card_filter {V : Type*} [AddCommGroup V]
    [Module (ZMod 2) V] [Fintype V] [DecidableEq V] (f : V → V) (k : ℕ) :
    Multiset.count k (FiniteField.fullDiffSpectrum f) =
      Finset.card (Finset.univ.filter fun p : V × V ↦
        p.1 ≠ 0 ∧ Finset.card (Finset.univ.filter fun x : V ↦ f (x + p.1) + f x = p.2) = k) := by
  rw [FiniteField.count_fullDiffSpectrum, Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  ext ⟨a, b⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  apply and_congr_right
  intro _
  rw [FiniteField.diffEntry_def, Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine iff_of_eq (congrArg (fun s : Finset V ↦ s.card = k) ?_)
  ext x
  simp [FiniteField.discreteDeriv_apply, sub_eq_add]

/-- Extended affine equivalence preserves every multiplicity of `FiniteField.fullDiffSpectrum`. -/
theorem isEAEquiv_count_fullDiffSpectrum_eq {V W : Type*} [AddCommGroup V]
    [Module (ZMod 2) V] [AddCommGroup W] [Module (ZMod 2) W] [Finite V] [Finite W]
    {f : V → V} {g : W → W} (h : Function.IsEAEquiv f g) (k : ℕ) :
    Multiset.count k (FiniteField.fullDiffSpectrum f) =
      Multiset.count k (FiniteField.fullDiffSpectrum g) := by
  classical
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite W
  rw [count_fullDiffSpectrum_eq_card_filter, count_fullDiffSpectrum_eq_card_filter]
  rcases isEAEquiv_symm_iff.mp h with ⟨A₁, A₂, A₃, hfg⟩
  let Φ : (V × V) ≃ (W × W) :=
    { toFun := fun p ↦ (A₁.linear.symm p.1, A₂.linear p.2 + A₃.linear (A₁.linear.symm p.1))
      invFun := fun q ↦ (A₁.linear q.1, A₂.linear.symm (q.2 + A₃.linear q.1))
      left_inv := fun p ↦ by ext <;> simp [add_cancel_right]
      right_inv := fun q ↦ by ext <;> simp [add_cancel_right] }
  refine Finset.card_bij (fun p _ ↦ Φ p) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    change A₁.linear.symm p.1 ≠ 0 ∧
      (Finset.univ.filter fun x : W ↦
        g (x + A₁.linear.symm p.1) + g x =
          A₂.linear p.2 + A₃.linear (A₁.linear.symm p.1)).card = k
    refine ⟨fun h0 ↦ hp.1 (A₁.linear.symm.map_eq_zero_iff.mp h0), ?_⟩
    rw [← hp.2]
    refine Finset.card_bij (fun x _ ↦ A₁ x) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      have hA1 : A₁ (x + A₁.linear.symm p.1) = p.1 + A₁ x := by
        rw [affineEquiv_map_add, LinearEquiv.apply_symm_apply]
      rw [hfg (x + A₁.linear.symm p.1), hfg x, hA1] at hx
      have hG : A₂.linear (f (p.1 + A₁ x) + f (A₁ x)) + A₃.linear (A₁.linear.symm p.1) =
          A₂.linear p.2 + A₃.linear (A₁.linear.symm p.1) := by
        calc
          A₂.linear (f (p.1 + A₁ x) + f (A₁ x)) + A₃.linear (A₁.linear.symm p.1)
              = (A₂ (f (p.1 + A₁ x)) + A₂ (f (A₁ x))) +
                  (A₃ (x + A₁.linear.symm p.1) + A₃ x) := by
                    rw [affineEquiv_add, affineMap_add_diff]
          _ = (A₂ (f (p.1 + A₁ x)) + A₃ (x + A₁.linear.symm p.1)) + (A₂ (f (A₁ x)) + A₃ x) := by
                abel
          _ = A₂.linear p.2 + A₃.linear (A₁.linear.symm p.1) := hx
      have hG' : A₂.linear (f (p.1 + A₁ x) + f (A₁ x)) = A₂.linear p.2 := by
        have := congrArg (· + A₃.linear (A₁.linear.symm p.1)) hG
        simpa [add_cancel_right] using this
      have := A₂.linear.injective hG'
      rwa [add_comm p.1 (A₁ x)] at this
    · intro x₁ _ x₂ _ h12
      exact A₁.injective h12
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      refine ⟨A₁.symm y, ?_, A₁.apply_symm_apply y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hA1 : A₁ (A₁.symm y + A₁.linear.symm p.1) = p.1 + y := by
        rw [affineEquiv_map_add, LinearEquiv.apply_symm_apply, A₁.apply_symm_apply]
      rw [hfg (A₁.symm y + A₁.linear.symm p.1), hfg (A₁.symm y), hA1, A₁.apply_symm_apply y]
      calc
        (A₂ (f (p.1 + y)) + A₃ (A₁.symm y + A₁.linear.symm p.1)) + (A₂ (f y) + A₃ (A₁.symm y))
            = (A₂ (f (y + p.1)) + A₂ (f y)) +
                (A₃ (A₁.symm y + A₁.linear.symm p.1) + A₃ (A₁.symm y)) := by
                  rw [add_comm p.1 y]
                  abel
        _ = A₂.linear (f (y + p.1) + f y) + A₃.linear (A₁.linear.symm p.1) := by
              rw [affineEquiv_add, affineMap_add_diff]
        _ = A₂.linear p.2 + A₃.linear (A₁.linear.symm p.1) := by rw [hy]
  · intro p₁ _ p₂ _ h12
    exact Φ.injective h12
  · intro q hq
    refine ⟨Φ.symm q, ?_, Φ.apply_symm_apply q⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    change A₁.linear q.1 ≠ 0 ∧
      (Finset.univ.filter fun y : V ↦
        f (y + A₁.linear q.1) + f y =
          A₂.linear.symm (q.2 + A₃.linear q.1)).card = k
    refine ⟨fun h0 ↦ hq.1 (A₁.linear.map_eq_zero_iff.mp h0), ?_⟩
    rw [← hq.2]
    refine Finset.card_bij (fun y _ ↦ A₁.symm y) ?_ ?_ ?_
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      have hA1 : A₁ (A₁.symm y + q.1) = y + A₁.linear q.1 := by
        rw [affineEquiv_map_add, A₁.apply_symm_apply, add_comm]
      rw [hfg (A₁.symm y + q.1), hfg (A₁.symm y), hA1, A₁.apply_symm_apply]
      calc
        (A₂ (f (y + A₁.linear q.1)) + A₃ (A₁.symm y + q.1)) + (A₂ (f y) + A₃ (A₁.symm y))
            = (A₂ (f (y + A₁.linear q.1)) + A₂ (f y)) +
                (A₃ (A₁.symm y + q.1) + A₃ (A₁.symm y)) := by abel
        _ = A₂.linear (f (y + A₁.linear q.1) + f y) + A₃.linear q.1 := by
              rw [affineEquiv_add, affineMap_add_diff]
        _ = A₂.linear (A₂.linear.symm (q.2 + A₃.linear q.1)) + A₃.linear q.1 := by rw [hy]
        _ = q.2 := by simp [add_cancel_right]
    · intro y₁ _ y₂ _ h12
      exact A₁.symm.injective h12
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      refine ⟨A₁ x, ?_, A₁.symm_apply_apply x⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hA1 : A₁ (x + q.1) = A₁ x + A₁.linear q.1 := by
        rw [affineEquiv_map_add, add_comm]
      rw [hfg (x + q.1), hfg x, hA1] at hx
      have hG : A₂.linear (f (A₁ x + A₁.linear q.1) + f (A₁ x)) + A₃.linear q.1 = q.2 := by
        calc
          A₂.linear (f (A₁ x + A₁.linear q.1) + f (A₁ x)) + A₃.linear q.1
              = (A₂ (f (A₁ x + A₁.linear q.1)) + A₂ (f (A₁ x))) +
                  (A₃ (x + q.1) + A₃ x) := by
                    rw [affineEquiv_add, affineMap_add_diff]
          _ = (A₂ (f (A₁ x + A₁.linear q.1)) + A₃ (x + q.1)) +
                (A₂ (f (A₁ x)) + A₃ x) := by abel
          _ = q.2 := hx
      have hG' : A₂.linear (f (A₁ x + A₁.linear q.1) + f (A₁ x)) = q.2 + A₃.linear q.1 := by
        have := congrArg (· + A₃.linear q.1) hG
        simpa [add_cancel_right] using this
      have := congrArg A₂.linear.symm hG'
      simpa only [LinearEquiv.symm_apply_apply] using this

/-- Extended affine equivalence preserves `FiniteField.fullDiffSpectrum`. -/
theorem isEAEquiv_fullDiffSpectrum_eq {V W : Type*} [AddCommGroup V]
    [Module (ZMod 2) V] [AddCommGroup W] [Module (ZMod 2) W] [Finite V] [Finite W]
    {f : V → V} {g : W → W} (h : Function.IsEAEquiv f g) :
    FiniteField.fullDiffSpectrum f = FiniteField.fullDiffSpectrum g :=
  Multiset.ext.mpr (isEAEquiv_count_fullDiffSpectrum_eq h)

private lemma polar_eq_of_isEAEquiv {V W : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [AddCommGroup W] [Module (ZMod 2) W] {F G : QuadraticMap (ZMod 2) V W}
    (A₁ : V ≃ᵃ[ZMod 2] V) (A₂ : W ≃ᵃ[ZMod 2] W) (A₃ : V →ᵃ[ZMod 2] W)
    (hFG : ∀ x : V, G x = A₂ (F (A₁ x)) + A₃ x) (a x : V) :
    QuadraticMap.polar G a x =
      A₂.linear (QuadraticMap.polar F (A₁.linear a) (A₁.linear x)) := by
  have h1 : G (a + x) + G a = A₂.linear (F (A₁ (a + x)) + F (A₁ a)) + A₃.linear x := by
    rw [hFG (a + x), hFG a]
    calc
      (A₂ (F (A₁ (a + x))) + A₃ (a + x)) + (A₂ (F (A₁ a)) + A₃ a)
          = (A₂ (F (A₁ (a + x))) + A₂ (F (A₁ a))) + (A₃ (a + x) + A₃ a) := by abel
      _ = A₂.linear (F (A₁ (a + x)) + F (A₁ a)) + A₃.linear x := by
            rw [affineEquiv_add, affineMap_add_diff]
  have h2 : G x + G 0 = A₂.linear (F (A₁ x) + F (A₁ 0)) + A₃.linear x := by
    rw [hFG x, hFG 0]
    calc
      (A₂ (F (A₁ x)) + A₃ x) + (A₂ (F (A₁ 0)) + A₃ 0)
          = (A₂ (F (A₁ x)) + A₂ (F (A₁ 0))) + (A₃ (0 + x) + A₃ 0) := by
              rw [zero_add]; abel
      _ = A₂.linear (F (A₁ x) + F (A₁ 0)) + A₃.linear x := by
            rw [affineEquiv_add, affineMap_add_diff]
  have hG0 : G 0 = 0 := QuadraticMap.map_zero G
  have hA1a : A₁ a = A₁.linear a + A₁ 0 := by
    simpa [vadd_eq_add] using A₁.map_vadd 0 a
  have hA1x : A₁ x = A₁.linear x + A₁ 0 := by
    simpa [vadd_eq_add] using A₁.map_vadd 0 x
  have hF_polar :
      (F (A₁ (a + x)) + F (A₁ a)) + (F (A₁ x) + F (A₁ 0)) =
        QuadraticMap.polar F (A₁.linear a) (A₁.linear x) := by
    rw [affineEquiv_map_add, hA1a, hA1x]
    have hF1 : F (A₁.linear a + (A₁.linear x + A₁ 0)) =
        F (A₁.linear a) + F (A₁.linear x + A₁ 0) +
          QuadraticMap.polar F (A₁.linear a) (A₁.linear x + A₁ 0) := by
      rw [QuadraticMap.polar, sub_eq_add, sub_eq_add]
      abel_nf
      simp only [two_zsmul_eq_zero, zero_add]
    have hF2 : F (A₁.linear a + A₁ 0) =
        F (A₁.linear a) + F (A₁ 0) + QuadraticMap.polar F (A₁.linear a) (A₁ 0) := by
      rw [QuadraticMap.polar, sub_eq_add, sub_eq_add]
      abel_nf
      simp only [two_zsmul_eq_zero, zero_add]
    have hcomm : A₁.linear x + (A₁.linear a + A₁ 0) = A₁.linear a + (A₁.linear x + A₁ 0) := by
      abel
    rw [hcomm, hF1, hF2, QuadraticMap.polar_add_right]
    abel_nf
    simp only [two_zsmul_eq_zero, zero_add, add_zero]
  calc
    QuadraticMap.polar G a x = (G (a + x) + G a) + (G x + G 0) := by
      rw [QuadraticMap.polar, sub_eq_add, sub_eq_add, hG0, add_zero, add_assoc]
    _ = (A₂.linear (F (A₁ (a + x)) + F (A₁ a)) + A₃.linear x) +
          (A₂.linear (F (A₁ x) + F (A₁ 0)) + A₃.linear x) := by rw [h1, h2]
    _ = A₂.linear ((F (A₁ (a + x)) + F (A₁ a)) + (F (A₁ x) + F (A₁ 0))) := by
          rw [map_add A₂.linear (F (A₁ (a + x)) + F (A₁ a))]
          calc
            (A₂.linear (F (A₁ (a + x)) + F (A₁ a)) + A₃.linear x) +
                (A₂.linear (F (A₁ x) + F (A₁ 0)) + A₃.linear x)
                = (A₂.linear (F (A₁ (a + x)) + F (A₁ a)) +
                    A₂.linear (F (A₁ x) + F (A₁ 0))) +
                    (A₃.linear x + A₃.linear x) := by abel
            _ = A₂.linear (F (A₁ (a + x)) + F (A₁ a)) +
                  A₂.linear (F (A₁ x) + F (A₁ 0)) := by
                  rw [add_self_eq_zero, add_zero]
    _ = A₂.linear (QuadraticMap.polar F (A₁.linear a) (A₁.linear x)) := by rw [hF_polar]

end DiffSpectrum

section OrthoDerivativeSpectrum

variable {K : Type*} [Field K] [Finite K] [CharP K 2]

/-- If two quadratic APN maps $F, G : K \to K$ over a finite field $K$ of characteristic $2$
are EA-equivalent, then their ortho-derivatives $\pi_F$ and $\pi_G$ are EA-equivalent. -/
theorem orthoDerivative_isEAEquiv
    {F G : let _ : Algebra (ZMod 2) K := ZMod.algebra K 2; QuadraticMap (ZMod 2) K K}
    (hF : Function.IsAPN F) (hG : Function.IsAPN G)
    (hEA : let _ : Algebra (ZMod 2) K := ZMod.algebra K 2; Function.IsEAEquiv F G) :
    let _ : Algebra (ZMod 2) K := ZMod.algebra K 2
    Function.IsEAEquiv (orthoDerivative F) (orthoDerivative G) := by
  let _ : Algebra (ZMod 2) K := ZMod.algebra K 2
  rcases isEAEquiv_symm_iff.mp hEA with ⟨A₁, A₂, A₃, hFG⟩
  let L₁ : K ≃ₗ[ZMod 2] K := A₁.linear
  let L₂ : K ≃ₗ[ZMod 2] K := A₂.linear
  let L₂Adj : K ≃ₗ[ZMod 2] K :=
    (traceDualEquiv (K := K)).trans
      ((L₂.dualMap : Module.Dual (ZMod 2) K ≃ₗ[ZMod 2] Module.Dual (ZMod 2) K).trans
        (traceDualEquiv (K := K)).symm)
  have hadj : ∀ u v : K,
      Algebra.trace (ZMod 2) K (L₂Adj u * v) = Algebra.trace (ZMod 2) K (u * L₂ v) := by
    intro u v
    change traceDualEquiv (K := K) (L₂Adj u) v = traceDualEquiv (K := K) u (L₂ v)
    simp [L₂Adj]
  have hpi : ∀ a : K, orthoDerivative G a = L₂Adj.symm (orthoDerivative F (L₁ a)) := by
    intro a
    by_cases ha : a = 0
    · subst ha
      simp
    · have hL1a : L₁ a ≠ 0 := fun h ↦ ha (L₁.map_eq_zero_iff.mp h)
      have hu_ne : L₂Adj.symm (orthoDerivative F (L₁ a)) ≠ 0 :=
        fun h ↦ orthoDerivative_ne_zero hF hL1a (L₂Adj.symm.map_eq_zero_iff.mp h)
      refine orthoDerivative_eq_of_ne_zero hG ha hu_ne fun x ↦ ?_
      rw [polar_eq_of_isEAEquiv A₁ A₂ A₃ hFG a x]
      have htr := hadj (L₂Adj.symm (orthoDerivative F (L₁ a)))
        (QuadraticMap.polar F (L₁ a) (L₁ x))
      rw [L₂Adj.apply_symm_apply] at htr
      rw [← htr]
      exact trace_orthoDerivative_mul_polar hF hL1a (L₁ x)
  exact isEAEquiv_symm ⟨L₁.toAffineEquiv, L₂Adj.symm.toAffineEquiv, 0, fun a ↦ by simp [hpi a]⟩

/-- If two quadratic APN maps $F, G : K \to K$ over a finite field $K$ of characteristic $2$
are EA-equivalent, then their ortho-derivatives $\pi_F$ and $\pi_G$ share the exact same
canonical differential spectrum `FiniteField.fullDiffSpectrum`. -/
theorem isEAEquiv_orthoDerivative_fullDiffSpectrum_eq
    {F G : let _ : Algebra (ZMod 2) K := ZMod.algebra K 2; QuadraticMap (ZMod 2) K K}
    (hF : Function.IsAPN F) (hG : Function.IsAPN G)
    (hEA : let _ : Algebra (ZMod 2) K := ZMod.algebra K 2; Function.IsEAEquiv F G) :
    FiniteField.fullDiffSpectrum (orthoDerivative F) =
      FiniteField.fullDiffSpectrum (orthoDerivative G) := by
  let _ : Algebra (ZMod 2) K := ZMod.algebra K 2
  exact isEAEquiv_fullDiffSpectrum_eq (orthoDerivative_isEAEquiv hF hG hEA)

end OrthoDerivativeSpectrum

/-! ### Quadratic Gold Cube and Concrete Witnesses on `GaloisField 2 4` -/

section Examples

/-- The Gold cube map $x \mapsto x^3$ on a field $K$ of characteristic $2$, bundled as a
`QuadraticMap (ZMod 2) K K`. -/
@[expose] def goldCubeQuadraticMap (K : Type*) [Field K] [CharP K 2] :
    let _ : Algebra (ZMod 2) K := ZMod.algebra K 2
    QuadraticMap (ZMod 2) K K :=
  let _ : Algebra (ZMod 2) K := ZMod.algebra K 2
  have h2 : ∀ z : K, z * (2 : K) = 0 := fun z ↦ by
    rw [CharTwo.two_eq_zero, mul_zero]
  have h3 : ∀ z : K, z * (3 : K) = z := fun z ↦ by
    have : (3 : K) = 1 := by
      calc
        (3 : K) = 2 + 1 := by norm_num
        _ = 0 + 1 := by rw [CharTwo.two_eq_zero]
        _ = 1 := zero_add 1
    rw [this, mul_one]
  have h4 : ∀ z : K, z * (4 : K) = 0 := fun z ↦ by
    have : (4 : K) = (2 : K) * 2 := by norm_num
    rw [this, CharTwo.two_eq_zero, zero_mul, mul_zero]
  have h6 : ∀ z : K, z * (6 : K) = 0 := fun z ↦ by
    have : (6 : K) = (2 : K) * 3 := by norm_num
    rw [this, CharTwo.two_eq_zero, zero_mul, mul_zero]
  QuadraticMap.ofPolar
    (fun x : K ↦ x ^ 3)
    (fun c x ↦ by
      fin_cases c
      · change ((0 : ZMod 2) • x) ^ 3 = ((0 : ZMod 2) * (0 : ZMod 2)) • x ^ 3
        rw [zero_smul, zero_mul, zero_smul]
        norm_num
      · change ((1 : ZMod 2) • x) ^ 3 = ((1 : ZMod 2) * (1 : ZMod 2)) • x ^ 3
        rw [one_smul, mul_one, one_smul])
    (fun x x' y ↦ by
      simp only [QuadraticMap.polar]
      calc
        (x + x' + y) ^ 3 - (x + x') ^ 3 - y ^ 3
            = (x + x' + y) ^ 3 + (x + x') ^ 3 + y ^ 3 := by rw [sub_eq_add, sub_eq_add]
        _ = (x ^ 3 + x' ^ 3 + y ^ 3 + x ^ 2 * x' + x * x' ^ 2 + x ^ 2 * y + x * y ^ 2 +
              x' ^ 2 * y + x' * y ^ 2) + (x ^ 3 + x' ^ 3 + x ^ 2 * x' + x * x' ^ 2) + y ^ 3 := by
              ring_nf
              simp only [h2, h3, h6, add_zero, zero_add]
        _ = ((x + y) ^ 3 + x ^ 3 + y ^ 3) + ((x' + y) ^ 3 + x' ^ 3 + y ^ 3) := by
              ring_nf
              simp only [h2, h3, h4, add_zero, zero_add]
        _ = ((x + y) ^ 3 - x ^ 3 - y ^ 3) + ((x' + y) ^ 3 - x' ^ 3 - y ^ 3) := by
              rw [sub_eq_add, sub_eq_add, sub_eq_add, sub_eq_add])
    (fun c x y ↦ by
      fin_cases c
      · change ((0 : ZMod 2) • x + y) ^ 3 - ((0 : ZMod 2) • x) ^ 3 - y ^ 3 =
          (0 : ZMod 2) • ((x + y) ^ 3 - x ^ 3 - y ^ 3)
        rw [zero_smul, zero_add, zero_smul]
        norm_num
      · change ((1 : ZMod 2) • x + y) ^ 3 - ((1 : ZMod 2) • x) ^ 3 - y ^ 3 =
          (1 : ZMod 2) • ((x + y) ^ 3 - x ^ 3 - y ^ 3)
        rw [one_smul, one_smul])

/-- Evaluation of `goldCubeQuadraticMap`. -/
@[simp, grind =]
theorem goldCubeQuadraticMap_apply (K : Type*) [Field K] [CharP K 2] (x : K) :
    goldCubeQuadraticMap K x = x ^ 3 :=
  rfl

/-- Concrete non-vacuity witness: $x \mapsto x^3$ on $\mathbb{F}_{16} = \mathrm{GaloisField}\,2\,4$
is almost perfect nonlinear (`Function.IsAPN`). -/
theorem goldCube_isAPN_galoisField_two_four :
    Function.IsAPN (fun x : GaloisField 2 4 ↦ x ^ 3) :=
  FiniteField.isAPN_cube

/-- Concrete sharpness counterexample: the identity map on
$\mathbb{F}_{16} = \mathrm{GaloisField}\,2\,4$ is not almost perfect nonlinear. -/
theorem id_not_isAPN_galoisField_two_four :
    ¬ Function.IsAPN (id : GaloisField 2 4 → GaloisField 2 4) := by
  intro hapn
  have hle := (Function.isAPN_iff_forall_diffTableCount_le_two
    CharTwo.add_self_eq_zero CharTwo.add_self_eq_zero).mp hapn 1 one_ne_zero 1
  have hcard : Function.diffTableCount (id : GaloisField 2 4 → GaloisField 2 4) 1 1 = 16 := by
    rw [Function.diffTableCount_def]
    have heq : {x : GaloisField 2 4 // Function.addDeriv id 1 x = 1} ≃ GaloisField 2 4 :=
      { toFun := Subtype.val
        invFun := fun x ↦ ⟨x, by
          rw [Function.addDeriv_apply, id_eq, id_eq, sub_eq_add_neg, CharTwo.neg_eq,
            add_comm x 1, add_assoc, CharTwo.add_self_eq_zero, add_zero]⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hfin : Module.finrank (ZMod 2) (GaloisField 2 4) = 4 :=
      GaloisField.finrank 2 (n := 4) (by decide)
    let _ := Fintype.ofFinite (GaloisField 2 4)
    rw [Nat.card_congr heq, Nat.card_eq_fintype_card,
      Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, hfin]
    norm_num
  omega

end Examples

end BooleanFunction
