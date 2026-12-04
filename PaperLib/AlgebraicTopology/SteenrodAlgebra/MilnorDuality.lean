/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.CharacteristicClass.MilnorBasis
public import PaperLib.AlgebraicTopology.SteenrodAlgebra.Defs
public import PaperLib.AlgebraicTopology.SteenrodAlgebra.TruncatedMilnor

import PaperLib.AlgebraicTopology.SteenrodAlgebra.MilnorBasis

/-!
# Linear Milnor Antipode, Coproduct, and $Q_2$-Duality on $\mathcal{A}(2)$ and $\mathcal{B}(2)$

This module transports the truncated Milnor polynomial antipode, coproduct, top-degree complement
involutions, and $Q_2$-extension short exact duality directly onto the finite $\mathbb{F}_2$-linear
Milnor basis coordinate spaces `AlgebraicTopology.SteenrodA2` and `AlgebraicTopology.SteenrodB2` of
$\mathcal{A}(2)^* \cong P(3, 2, 1)$ and $\mathcal{B}(2)^* \cong P(3, 2)$. All results are proved
unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.AlgebraicTopology.SteenrodAlgebra.compMilnorA2`,
  `PaperLib.AlgebraicTopology.SteenrodAlgebra.compMilnorB2`: top-degree complement involutions
  $(r_1, r_2, r_3) \mapsto (7 - r_1, 3 - r_2, 1 - r_3)$ and $(r_1, r_2) \mapsto (7 - r_1, 3 - r_2)$
  reversing topological degree on $I_{\mathcal{A}(2)}$ and $I_{\mathcal{B}(2)}$.
- `PaperLib.AlgebraicTopology.SteenrodAlgebra.chiMilnorA2`,
  `PaperLib.AlgebraicTopology.SteenrodAlgebra.chiMilnorB2`: $\mathbb{F}_2$-linear Milnor
  antipodes on `AlgebraicTopology.SteenrodA2` and `AlgebraicTopology.SteenrodB2`.
- `PaperLib.AlgebraicTopology.SteenrodAlgebra.psiMilnorA2`,
  `PaperLib.AlgebraicTopology.SteenrodAlgebra.psiMilnorB2`: $\mathbb{F}_2$-linear Milnor
  coproducts on `AlgebraicTopology.SteenrodA2` and `AlgebraicTopology.SteenrodB2`.

## Main results

- `PaperLib.AlgebraicTopology.SteenrodAlgebra.chiMonB_zero_third`,
  `PaperLib.AlgebraicTopology.SteenrodAlgebra.chiMonZMod_zero_third`: vanishing of the Milnor
  antipode on $P(3, 2)$ at positive $\xi_3$-exponents.
- `PaperLib.AlgebraicTopology.SteenrodAlgebra.compMilnorA2_compMilnorA2`,
  `PaperLib.AlgebraicTopology.SteenrodAlgebra.deg_compMilnorA2_add`,
  `PaperLib.AlgebraicTopology.SteenrodAlgebra.compMilnorA2_unit`,
  `PaperLib.AlgebraicTopology.SteenrodAlgebra.compMilnorA2_top`,
  `PaperLib.AlgebraicTopology.SteenrodAlgebra.compMilnorB2_compMilnorB2`,
  `PaperLib.AlgebraicTopology.SteenrodAlgebra.deg_compMilnorB2_add`,
  `PaperLib.AlgebraicTopology.SteenrodAlgebra.compMilnorB2_unit`,
  `PaperLib.AlgebraicTopology.SteenrodAlgebra.compMilnorB2_top`: involutivity, degree-sum
  duality, and unit/top swapping for the complement involutions.
- `PaperLib.AlgebraicTopology.SteenrodAlgebra.chiMilnorA2_basisA2`,
  `PaperLib.AlgebraicTopology.SteenrodAlgebra.chiMilnorB2_basisB2`,
  `PaperLib.AlgebraicTopology.SteenrodAlgebra.chiMilnorA2_basisA2_top`,
  `PaperLib.AlgebraicTopology.SteenrodAlgebra.chiMilnorB2_basisB2_top`,
  `PaperLib.AlgebraicTopology.SteenrodAlgebra.chiMilnorA2_comp_embedB2`: basis evaluation,
  top-class invariance, and compatibility with `AlgebraicTopology.embedB2`.
- `PaperLib.AlgebraicTopology.SteenrodAlgebra.psiMilnorA2_basisA2`,
  `PaperLib.AlgebraicTopology.SteenrodAlgebra.psiMilnorB2_basisB2`,
  `PaperLib.AlgebraicTopology.SteenrodAlgebra.psiMilnorA2_top_eq_left`,
  `PaperLib.AlgebraicTopology.SteenrodAlgebra.psiMilnorA2_top_eq_right`,
  `PaperLib.AlgebraicTopology.SteenrodAlgebra.psiMilnorB2_top_eq_left`,
  `PaperLib.AlgebraicTopology.SteenrodAlgebra.psiMilnorB2_top_eq_right`: basis evaluation and
  top-class conjugate coproduct identities on `SteenrodA2` and `SteenrodB2`.
- `PaperLib.AlgebraicTopology.SteenrodAlgebra.isShortExactLinear_iotaQ2_projB2`,
  `PaperLib.AlgebraicTopology.SteenrodAlgebra.isShortExactLinear_dualMap_projB2_iotaQ2`: short
  exactness of the $Q_2$-extension
  $0 \to \Sigma^7 \mathcal{B}(2) \xrightarrow{\iota_{Q_2}} \mathcal{A}(2)
  \xrightarrow{\pi_{\mathcal{B}(2)}} \mathcal{B}(2) \to 0$ and its $\mathbb{F}_2$-linear dual.

## References

* J. Milnor (1958), *The Steenrod algebra and its dual*, Ann. of Math. (2) **67**, 150–171,
  doi:10.2307/1969932.
* H. R. Margolis (1983), *Spectra and the Steenrod Algebra: Modules over the Steenrod Algebra and
  the Spectra of Modules*, North-Holland Mathematical Library **29**, North-Holland Publishing Co.,
  Amsterdam, Ch. 12–15.
* N. E. Steenrod and D. B. A. Epstein (1962), *Cohomology Operations*, Annals of Mathematics
  Studies **50**, Princeton University Press, Chapters I–II.
* [A. Hatcher, *Algebraic topology*][hatcher02] (2002), Cambridge: Cambridge University Press,
  Section 4.L, ISBN 0-521-79540-0, Zbl 1044.55001.
* [S. Lang, *Algebra*][serge_lang_algebra] (2002), Springer New York, NY, 3rd ed., Ch. III,
  Sections 1–4, doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.

## Tags

Steenrod algebra, Milnor basis, Milnor antipode, Milnor coproduct, Q2-duality, short exact sequence
-/

public section

open AlgebraicTopology

namespace PaperLib.AlgebraicTopology.SteenrodAlgebra

/-! ### Milnor basis complement involutions, linear antipode/coproduct, and $Q_2$-duality -/

section MilnorBasisDualityBridge

private lemma sum_basisVec_mul {I : Type} [Fintype I] [DecidableEq I]
    (r : I) (g : I → ZMod 2) :
    (∑ x : I, basisVec r x * g x) = g r := by
  simp [basisVec_apply]

private lemma shiftPB_zero_third (m₁ m₂ : ℕ) {f : ℕ → ℕ → ℕ → Bool}
    (hf : ∀ x y z, z ≠ 0 → f x y z = false) (x y z : ℕ) (hz : z ≠ 0) :
    shiftPB m₁ m₂ 0 f x y z = false := by
  rw [shiftPB_def]
  split_ifs <;> [exact hf _ _ z hz; rfl]

/-- For every $(r_1, r_2) \in \mathbb{N}^2$, the conjugate monomial $\chi(\xi(r_1, r_2, 0))$ has
zero coefficient at every monomial $\xi(a_1, a_2, a_3)$ with $a_3 \ne 0$. -/
theorem chiMonB_zero_third (r₁ r₂ a₁ a₂ a₃ : ℕ) (ha₃ : a₃ ≠ 0) :
    chiMonB r₁ r₂ 0 a₁ a₂ a₃ = false := by
  have hm : ∀ g : ℕ → ℕ → ℕ → Bool, mulChi1B g = shiftPB 1 0 0 g := fun _ ↦ rfl
  have h2 : ∀ {f : ℕ → ℕ → ℕ → Bool}, (∀ x y z, z ≠ 0 → f x y z = false) →
      ∀ x y z, z ≠ 0 → mulChi2B f x y z = false := by
    intro f hf x y z hz
    rw [mulChi2B_def, hm f, shiftPB_comp, shiftPB_zero_third 0 1 hf x y z hz,
      shiftPB_zero_third (2 + 1) (0 + 0) hf x y z hz]
    rfl
  have h3 : ∀ n {f : ℕ → ℕ → ℕ → Bool}, (∀ x y z, z ≠ 0 → f x y z = false) →
      ∀ x y z, z ≠ 0 → (mulChi2B^[n]) f x y z = false := by
    intro n
    induction n with
    | zero => intro _ hf; exact hf
    | succ _ ih => intro _ hf; exact ih (h2 hf)
  rw [chiMonB_def, mulChi1B_iterate, Function.iterate_zero, id_eq]
  refine shiftPB_zero_third r₁ 0 (h3 r₂ ?_) a₁ a₂ a₃ ha₃
  intro x y z hz
  simp [onePB_def, hz]

/-- Over $\mathbb{Z}/2\mathbb{Z}$ (`ZMod 2`), the conjugate monomial $\chi(\xi(r_1, r_2, 0))$ has
zero coefficient at every monomial $\xi(a_1, a_2, a_3)$ with $a_3 \ne 0$. -/
theorem chiMonZMod_zero_third (r₁ r₂ a₁ a₂ a₃ : ℕ) (ha₃ : a₃ ≠ 0) :
    chiMonZMod r₁ r₂ 0 a₁ a₂ a₃ = 0 := by
  simp [chiMonZMod_def, chiMonB_zero_third r₁ r₂ a₁ a₂ a₃ ha₃]

/-- Top-degree complement involution $(r_1, r_2, r_3) \mapsto (7 - r_1, 3 - r_2, 1 - r_3)$ on the
Milnor basis index set `AlgebraicTopology.MilnorBasisA2` of $P(3, 2, 1) \cong \mathcal{A}(2)^*$. -/
@[expose] def compMilnorA2 (r : MilnorBasisA2) : MilnorBasisA2 :=
  (⟨7 - r.1.val, by omega⟩, ⟨3 - r.2.1.val, by omega⟩, ⟨1 - r.2.2.val, by omega⟩)

/-- Definitional unfolding of `PaperLib.AlgebraicTopology.SteenrodAlgebra.compMilnorA2`. -/
theorem compMilnorA2_def (r : MilnorBasisA2) :
    compMilnorA2 r =
      (⟨7 - r.1.val, by omega⟩, ⟨3 - r.2.1.val, by omega⟩, ⟨1 - r.2.2.val, by omega⟩) :=
  rfl

/-- Involutivity of `PaperLib.AlgebraicTopology.SteenrodAlgebra.compMilnorA2`. -/
@[simp, grind =] theorem compMilnorA2_compMilnorA2 (r : MilnorBasisA2) :
    compMilnorA2 (compMilnorA2 r) = r := by
  rcases r with ⟨⟨r₁, hr₁⟩, ⟨r₂, hr₂⟩, ⟨r₃, hr₃⟩⟩
  simp only [compMilnorA2, Prod.mk.injEq, Fin.ext_iff]
  omega

/-- For every $r \in I_{\mathcal{A}(2)}$, the degrees of $r$ and `compMilnorA2 r` sum to $23$. -/
@[simp] theorem deg_compMilnorA2_add (r : MilnorBasisA2) :
    (compMilnorA2 r).deg + r.deg = 23 := by
  rcases r with ⟨⟨r₁, hr₁⟩, ⟨r₂, hr₂⟩, ⟨r₃, hr₃⟩⟩
  simp only [compMilnorA2, MilnorBasisA2.deg_mk]
  omega

/-- The complement involution `PaperLib.AlgebraicTopology.SteenrodAlgebra.compMilnorA2` sends
`AlgebraicTopology.MilnorBasisA2.unit` to `AlgebraicTopology.MilnorBasisA2.top`. -/
@[simp, grind =] theorem compMilnorA2_unit :
    compMilnorA2 MilnorBasisA2.unit = MilnorBasisA2.top := rfl

/-- The complement involution `PaperLib.AlgebraicTopology.SteenrodAlgebra.compMilnorA2` sends
`AlgebraicTopology.MilnorBasisA2.top` to `AlgebraicTopology.MilnorBasisA2.unit`. -/
@[simp, grind =] theorem compMilnorA2_top :
    compMilnorA2 MilnorBasisA2.top = MilnorBasisA2.unit := rfl

/-- Top-degree complement involution $(r_1, r_2) \mapsto (7 - r_1, 3 - r_2)$ on the Milnor basis
index set `AlgebraicTopology.MilnorBasisB2` of $P(3, 2) \cong \mathcal{B}(2)^*$. -/
@[expose] def compMilnorB2 (s : MilnorBasisB2) : MilnorBasisB2 :=
  (⟨7 - s.1.val, by omega⟩, ⟨3 - s.2.val, by omega⟩)

/-- Definitional unfolding of `PaperLib.AlgebraicTopology.SteenrodAlgebra.compMilnorB2`. -/
theorem compMilnorB2_def (s : MilnorBasisB2) :
    compMilnorB2 s = (⟨7 - s.1.val, by omega⟩, ⟨3 - s.2.val, by omega⟩) := rfl

/-- Involutivity of `PaperLib.AlgebraicTopology.SteenrodAlgebra.compMilnorB2`. -/
@[simp, grind =] theorem compMilnorB2_compMilnorB2 (s : MilnorBasisB2) :
    compMilnorB2 (compMilnorB2 s) = s := by
  rcases s with ⟨⟨r₁, hr₁⟩, ⟨r₂, hr₂⟩⟩
  simp only [compMilnorB2, Prod.mk.injEq, Fin.ext_iff]
  omega

/-- For every $s \in I_{\mathcal{B}(2)}$, the degrees of $s$ and `compMilnorB2 s` sum to $16$. -/
@[simp] theorem deg_compMilnorB2_add (s : MilnorBasisB2) :
    (compMilnorB2 s).deg + s.deg = 16 := by
  rcases s with ⟨⟨r₁, hr₁⟩, ⟨r₂, hr₂⟩⟩
  simp only [compMilnorB2, MilnorBasisB2.deg_mk]
  omega

/-- The complement involution `PaperLib.AlgebraicTopology.SteenrodAlgebra.compMilnorB2` sends
`AlgebraicTopology.MilnorBasisB2.unit` to `AlgebraicTopology.MilnorBasisB2.top`. -/
@[simp, grind =] theorem compMilnorB2_unit :
    compMilnorB2 MilnorBasisB2.unit = MilnorBasisB2.top := rfl

/-- The complement involution `PaperLib.AlgebraicTopology.SteenrodAlgebra.compMilnorB2` sends
`AlgebraicTopology.MilnorBasisB2.top` to `AlgebraicTopology.MilnorBasisB2.unit`. -/
@[simp, grind =] theorem compMilnorB2_top :
    compMilnorB2 MilnorBasisB2.top = MilnorBasisB2.unit := rfl

/-- The $\mathbb{F}_2$-linear Milnor antipode endomorphism $\chi : P(3, 2, 1) \to P(3, 2, 1)$ on
`AlgebraicTopology.SteenrodA2`. -/
def chiMilnorA2 : SteenrodA2 →ₗ[ZMod 2] SteenrodA2 where
  toFun x a := ∑ r : MilnorBasisA2,
    x r * chiMonZMod r.1.val r.2.1.val r.2.2.val a.1.val a.2.1.val a.2.2.val
  map_add' _ _ := by ext a; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' _ _ := by
    ext a; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, Finset.mul_sum]

/-- Pointwise evaluation formula for `PaperLib.AlgebraicTopology.SteenrodAlgebra.chiMilnorA2`. -/
theorem chiMilnorA2_def (x : SteenrodA2) (a : MilnorBasisA2) :
    chiMilnorA2 x a = ∑ r : MilnorBasisA2,
      x r * chiMonZMod r.1.val r.2.1.val r.2.2.val a.1.val a.2.1.val a.2.2.val := by rfl

/-- The $\mathbb{F}_2$-linear Milnor antipode endomorphism $\chi : P(3, 2) \to P(3, 2)$ on
`AlgebraicTopology.SteenrodB2`. -/
def chiMilnorB2 : SteenrodB2 →ₗ[ZMod 2] SteenrodB2 where
  toFun y a := ∑ s : MilnorBasisB2,
    y s * chiMonZMod s.1.val s.2.val 0 a.1.val a.2.val 0
  map_add' _ _ := by ext a; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' _ _ := by
    ext a; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, Finset.mul_sum]

/-- Pointwise evaluation formula for `PaperLib.AlgebraicTopology.SteenrodAlgebra.chiMilnorB2`. -/
theorem chiMilnorB2_def (y : SteenrodB2) (a : MilnorBasisB2) :
    chiMilnorB2 y a = ∑ s : MilnorBasisB2,
      y s * chiMonZMod s.1.val s.2.val 0 a.1.val a.2.val 0 := by rfl

/-- Basis evaluation of `PaperLib.AlgebraicTopology.SteenrodAlgebra.chiMilnorA2` in terms of
`AlgebraicTopology.chiMonZMod`. -/
@[simp, grind =] theorem chiMilnorA2_basisA2 (r a : MilnorBasisA2) :
    chiMilnorA2 (basisVec r) a =
      chiMonZMod r.1.val r.2.1.val r.2.2.val a.1.val a.2.1.val a.2.2.val := by
  rw [chiMilnorA2_def]
  exact sum_basisVec_mul r _

/-- Basis evaluation of `PaperLib.AlgebraicTopology.SteenrodAlgebra.chiMilnorB2` in terms of
`AlgebraicTopology.chiMonZMod`. -/
@[simp, grind =] theorem chiMilnorB2_basisB2 (s a : MilnorBasisB2) :
    chiMilnorB2 (basisVec s) a = chiMonZMod s.1.val s.2.val 0 a.1.val a.2.val 0 := by
  rw [chiMilnorB2_def]
  exact sum_basisVec_mul s _

/-- The linear antipode `PaperLib.AlgebraicTopology.SteenrodAlgebra.chiMilnorA2` fixes the
top-degree basis element $\xi(7, 3, 1)$ (`AlgebraicTopology.MilnorBasisA2.top`). -/
theorem chiMilnorA2_basisA2_top :
    chiMilnorA2 (basisA2 MilnorBasisA2.top) = basisA2 MilnorBasisA2.top := by
  ext ⟨⟨a₁, ha₁⟩, ⟨a₂, ha₂⟩, ⟨a₃, ha₃⟩⟩
  rw [chiMilnorA2_basisA2, MilnorBasisA2.top_def]
  change _ = basisVec _ _
  rw [basisVec_apply]
  simp only [Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.mod_succ]
  rw [chiMonZMod_top_321 a₁ a₂ a₃ ha₁ ha₂ ha₃]
  by_cases h : a₁ = 7 ∧ a₂ = 3 ∧ a₃ = 1
  · rcases h with ⟨rfl, rfl, rfl⟩; rfl
  · have hne :
        ((⟨a₁, ha₁⟩, ⟨a₂, ha₂⟩, ⟨a₃, ha₃⟩) : MilnorBasisA2) ≠ (7, 3, 1) := by
      simp only [ne_eq, Prod.mk.injEq, Fin.ext_iff]
      omega
    have hb : (a₁ == 7 && a₂ == 3 && a₃ == 1) = false := by
      simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
      omega
    rw [hb, boolToZMod2_false, eq_comm, ite_eq_right_iff]
    exact fun heq ↦ absurd heq hne

/-- The linear antipode `PaperLib.AlgebraicTopology.SteenrodAlgebra.chiMilnorB2` fixes the
top-degree basis element $\xi(7, 3)$ (`AlgebraicTopology.MilnorBasisB2.top`). -/
theorem chiMilnorB2_basisB2_top :
    chiMilnorB2 (basisB2 MilnorBasisB2.top) = basisB2 MilnorBasisB2.top := by
  ext ⟨⟨a₁, ha₁⟩, ⟨a₂, ha₂⟩⟩
  rw [chiMilnorB2_basisB2, MilnorBasisB2.top_def]
  change _ = basisVec _ _
  rw [basisVec_apply]
  simp only [Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.mod_succ]
  rw [chiMonZMod_top_320 a₁ a₂ 0 ha₁ ha₂ Nat.zero_lt_one]
  by_cases h : a₁ = 7 ∧ a₂ = 3
  · rcases h with ⟨rfl, rfl⟩; rfl
  · have hne : ((⟨a₁, ha₁⟩, ⟨a₂, ha₂⟩) : MilnorBasisB2) ≠ (7, 3) := by
      simp only [ne_eq, Prod.mk.injEq, Fin.ext_iff]
      omega
    have hb : (a₁ == 7 && a₂ == 3 && (0 : ℕ) == 0) = false := by
      simp only [beq_self_eq_true, Bool.and_true, Bool.and_eq_false_iff, beq_eq_false_iff_ne,
        ne_eq]
      omega
    rw [hb, boolToZMod2_false, eq_comm, ite_eq_right_iff]
    exact fun heq ↦ absurd heq hne

/-- Compatibility of the Milnor antipode with the subalgebra embedding
`AlgebraicTopology.embedB2` from $P(3, 2)$ into $P(3, 2, 1)$. -/
theorem chiMilnorA2_comp_embedB2 :
    chiMilnorA2.comp embedB2 = embedB2.comp chiMilnorB2 := by
  refine linearMap_ext_basisVec fun s _ ↦ ?_
  rcases s with ⟨s₁, s₂⟩
  ext ⟨a₁, a₂, a₃⟩
  rw [LinearMap.comp_apply, LinearMap.comp_apply,
    (rfl : basisVec (s₁, s₂) = basisB2 (s₁, s₂)), embedB2_basisB2,
    chiMilnorA2_basisA2, embedB2_apply]
  rcases eq_or_ne a₃ 0 with rfl | hne
  · simp [chiMilnorB2_basisB2, MilnorBasisA2.toB2_mk]
  · obtain rfl := Fin.eq_one_of_ne_zero a₃ hne
    simp [chiMonZMod_def, chiMonB_zero_third s₁.val s₂.val a₁.val a₂.val 1]

/-- The $\mathbb{F}_2$-linear Milnor coproduct $\psi : P(3, 2, 1) \to P(3, 2, 1) \otimes P(3, 2, 1)$
on `AlgebraicTopology.SteenrodA2`. -/
def psiMilnorA2 : SteenrodA2 →ₗ[ZMod 2] (MilnorBasisA2 → MilnorBasisA2 → ZMod 2) where
  toFun x a b := ∑ r : MilnorBasisA2,
    x r *
      psiMonZMod r.1.val r.2.1.val r.2.2.val a.1.val a.2.1.val a.2.2.val b.1.val b.2.1.val b.2.2.val
  map_add' _ _ := by ext a b; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' _ _ := by
    ext a b; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, Finset.mul_sum]

/-- Pointwise evaluation formula for `PaperLib.AlgebraicTopology.SteenrodAlgebra.psiMilnorA2`. -/
theorem psiMilnorA2_def (x : SteenrodA2) (a b : MilnorBasisA2) :
    psiMilnorA2 x a b = ∑ r : MilnorBasisA2,
      x r * psiMonZMod r.1.val r.2.1.val r.2.2.val
        a.1.val a.2.1.val a.2.2.val b.1.val b.2.1.val b.2.2.val := by rfl

/-- The $\mathbb{F}_2$-linear Milnor coproduct $\psi : P(3, 2) \to P(3, 2) \otimes P(3, 2)$ on
`AlgebraicTopology.SteenrodB2`. -/
def psiMilnorB2 : SteenrodB2 →ₗ[ZMod 2] (MilnorBasisB2 → MilnorBasisB2 → ZMod 2) where
  toFun y a b := ∑ s : MilnorBasisB2,
    y s * psiMonZMod s.1.val s.2.val 0 a.1.val a.2.val 0 b.1.val b.2.val 0
  map_add' _ _ := by ext a b; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' _ _ := by
    ext a b; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, Finset.mul_sum]

/-- Pointwise evaluation formula for `PaperLib.AlgebraicTopology.SteenrodAlgebra.psiMilnorB2`. -/
theorem psiMilnorB2_def (y : SteenrodB2) (a b : MilnorBasisB2) :
    psiMilnorB2 y a b = ∑ s : MilnorBasisB2,
      y s * psiMonZMod s.1.val s.2.val 0 a.1.val a.2.val 0 b.1.val b.2.val 0 := by rfl

/-- Basis evaluation of `PaperLib.AlgebraicTopology.SteenrodAlgebra.psiMilnorA2` in terms of
`AlgebraicTopology.psiMonZMod`. -/
@[simp, grind =] theorem psiMilnorA2_basisA2 (r a b : MilnorBasisA2) :
    psiMilnorA2 (basisVec r) a b =
      psiMonZMod r.1.val r.2.1.val r.2.2.val a.1.val a.2.1.val a.2.2.val
        b.1.val b.2.1.val b.2.2.val := by
  rw [psiMilnorA2_def]
  exact sum_basisVec_mul r _

/-- Basis evaluation of `PaperLib.AlgebraicTopology.SteenrodAlgebra.psiMilnorB2` in terms of
`AlgebraicTopology.psiMonZMod`. -/
@[simp, grind =] theorem psiMilnorB2_basisB2 (s a b : MilnorBasisB2) :
    psiMilnorB2 (basisVec s) a b =
      psiMonZMod s.1.val s.2.val 0 a.1.val a.2.val 0 b.1.val b.2.val 0 := by
  rw [psiMilnorB2_def]
  exact sum_basisVec_mul s _

/-- Left-conjugate top-class coproduct formula on `AlgebraicTopology.MilnorBasisA2`: for all
$a, b \in I_{\mathcal{A}(2)}$, the $(a, b)$-coefficient of $\psi(\xi(7, 3, 1))$ equals the
$a$-coefficient of $\chi(\xi((7, 3, 1) - b))$. -/
theorem psiMilnorA2_top_eq_left (a b : MilnorBasisA2) :
    psiMilnorA2 (basisA2 MilnorBasisA2.top) a b =
      chiMilnorA2 (basisA2 (compMilnorA2 b)) a := by
  rw [psiMilnorA2_basisA2, chiMilnorA2_basisA2, MilnorBasisA2.top_def, compMilnorA2_def]
  simp only [Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.mod_succ]
  have hb₁ : b.1.val ≤ 7 := by omega
  have hb₂ : b.2.1.val ≤ 3 := by omega
  have hb₃ : b.2.2.val ≤ 1 := by omega
  rw [top_coproduct_left_zmod_321 a.1.val b.1.val a.2.1.val b.2.1.val a.2.2.val b.2.2.val
    a.1.isLt b.1.isLt a.2.1.isLt b.2.1.isLt a.2.2.isLt b.2.2.isLt]
  simp [rhsLeftZMod_def, rhsLeftB_def, chiMonZMod_def, hb₁, hb₂, hb₃]

/-- Right-conjugate top-class coproduct formula on `AlgebraicTopology.MilnorBasisA2`: for all
$a, b \in I_{\mathcal{A}(2)}$, the $(a, b)$-coefficient of $\psi(\xi(7, 3, 1))$ equals the
$b$-coefficient of $\chi(\xi((7, 3, 1) - a))$. -/
theorem psiMilnorA2_top_eq_right (a b : MilnorBasisA2) :
    psiMilnorA2 (basisA2 MilnorBasisA2.top) a b =
      chiMilnorA2 (basisA2 (compMilnorA2 a)) b := by
  rw [psiMilnorA2_basisA2, chiMilnorA2_basisA2, MilnorBasisA2.top_def, compMilnorA2_def]
  simp only [Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.mod_succ]
  have ha₁ : a.1.val ≤ 7 := by omega
  have ha₂ : a.2.1.val ≤ 3 := by omega
  have ha₃ : a.2.2.val ≤ 1 := by omega
  rw [top_coproduct_right_zmod_321 a.1.val b.1.val a.2.1.val b.2.1.val a.2.2.val b.2.2.val
    a.1.isLt b.1.isLt a.2.1.isLt b.2.1.isLt a.2.2.isLt b.2.2.isLt]
  simp [rhsRightZMod_def, rhsRightB_def, chiMonZMod_def, ha₁, ha₂, ha₃]

/-- Left-conjugate top-class coproduct formula on `AlgebraicTopology.MilnorBasisB2`: for all
$a, b \in I_{\mathcal{B}(2)}$, the $(a, b)$-coefficient of $\psi(\xi(7, 3))$ equals the
$a$-coefficient of $\chi(\xi((7, 3) - b))$. -/
theorem psiMilnorB2_top_eq_left (a b : MilnorBasisB2) :
    psiMilnorB2 (basisB2 MilnorBasisB2.top) a b =
      chiMilnorB2 (basisB2 (compMilnorB2 b)) a := by
  rw [psiMilnorB2_basisB2, chiMilnorB2_basisB2, MilnorBasisB2.top_def, compMilnorB2_def]
  simp only [Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.mod_succ]
  have hb₁ : b.1.val ≤ 7 := by omega
  have hb₂ : b.2.val ≤ 3 := by omega
  rw [top_coproduct_left_zmod_320 a.1.val b.1.val a.2.val b.2.val 0 0
    a.1.isLt b.1.isLt a.2.isLt b.2.isLt Nat.zero_lt_one Nat.zero_lt_one]
  simp [rhsLeftZMod_def, rhsLeftB_def, chiMonZMod_def, hb₁, hb₂]

/-- Right-conjugate top-class coproduct formula on `AlgebraicTopology.MilnorBasisB2`: for all
$a, b \in I_{\mathcal{B}(2)}$, the $(a, b)$-coefficient of $\psi(\xi(7, 3))$ equals the
$b$-coefficient of $\chi(\xi((7, 3) - a))$. -/
theorem psiMilnorB2_top_eq_right (a b : MilnorBasisB2) :
    psiMilnorB2 (basisB2 MilnorBasisB2.top) a b =
      chiMilnorB2 (basisB2 (compMilnorB2 a)) b := by
  rw [psiMilnorB2_basisB2, chiMilnorB2_basisB2, MilnorBasisB2.top_def, compMilnorB2_def]
  simp only [Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.mod_succ]
  have ha₁ : a.1.val ≤ 7 := by omega
  have ha₂ : a.2.val ≤ 3 := by omega
  rw [top_coproduct_right_zmod_320 a.1.val b.1.val a.2.val b.2.val 0 0
    a.1.isLt b.1.isLt a.2.isLt b.2.isLt Nat.zero_lt_one Nat.zero_lt_one]
  simp [rhsRightZMod_def, rhsRightB_def, chiMonZMod_def, ha₁, ha₂]

/-- The $Q_2$-extension $0 \to \Sigma^7 \mathcal{B}(2) \xrightarrow{\iota_{Q_2}} \mathcal{A}(2)
\xrightarrow{\pi_{\mathcal{B}(2)}} \mathcal{B}(2) \to 0$ on Milnor basis coordinate spaces forms a
short exact sequence in the sense of `AlgebraicTopology.IsShortExactLinear`. -/
theorem isShortExactLinear_iotaQ2_projB2 : IsShortExactLinear iotaQ2 projB2 := by
  rw [IsShortExactLinear.iff_range_eq_ker]
  refine ⟨injective_iotaQ2, surjective_projB2, ?_⟩
  ext x
  simp only [LinearMap.mem_range, LinearMap.mem_ker]
  refine ⟨by rintro ⟨y, rfl⟩; exact projB2_iotaQ2 y, fun hx ↦ ⟨coeffQ2 x, ?_⟩⟩
  have hdecomp := embedB2_projB2_add_iotaQ2_coeffQ2 x
  rwa [hx, map_zero, zero_add] at hdecomp

/-- Linear dual short exact sequence
$0 \to P(3, 2) \xrightarrow{\pi_{\mathcal{B}(2)}^*} P(3, 2, 1) \xrightarrow{\iota_{Q_2}^*}
(\Sigma^7 \mathcal{B}(2))^* \to 0$ obtained by dualizing
`PaperLib.AlgebraicTopology.SteenrodAlgebra.isShortExactLinear_iotaQ2_projB2`. -/
theorem isShortExactLinear_dualMap_projB2_iotaQ2 :
    IsShortExactLinear projB2.dualMap iotaQ2.dualMap :=
  isShortExactLinear_iotaQ2_projB2.dual_transpose

-- Non-degeneracy sanity check on concrete Milnor basis elements:
-- χ(ξ₂) = ξ₂ + ξ₁³ (so χ(ξ₂) has coefficient 1 at ξ₁³ and 0 at ξ₃),
-- compMilnorA2 swaps (1, 2, 0) with (6, 1, 1), and ψ(ξ(7, 3, 1)) pairs unit with top.
example :
    compMilnorA2 (1, 2, 0) = (6, 1, 1) ∧
    chiMilnorA2 (basisA2 (0, 1, 0)) (3, 0, 0) = 1 ∧
    chiMilnorA2 (basisA2 (0, 1, 0)) (0, 0, 1) = 0 ∧
    psiMilnorA2 (basisA2 MilnorBasisA2.top) (0, 0, 0) MilnorBasisA2.top = 1 := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · rw [chiMilnorA2_basisA2]; decide
  · rw [chiMilnorA2_basisA2]; decide
  · rw [psiMilnorA2_basisA2, MilnorBasisA2.top_def]
    simp only [Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.mod_succ]
    rw [top_coproduct_left_zmod_321 0 7 0 3 0 1
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    decide

end MilnorBasisDualityBridge

end PaperLib.AlgebraicTopology.SteenrodAlgebra
