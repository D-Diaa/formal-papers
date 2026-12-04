module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.Algebra.Group.NormalizerQuotient.Basic
public import TauCeti.Analysis.Matrix.UnitaryGroup.Torus
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Basic
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Block

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Stabilizer Normalizers and Unitary Block Normalizers

This module develops the group-theoretic theory of subgroup normalizers and Weyl quotients
$N_G(H)/H$ arising from group actions and block decompositions of the complex unitary group
$\mathrm{U}(n)$ (under standard Lean axioms):

1. **Stabilizer normalizers from group actions**: for any action of a group $G$ on a type $X$ and
   any point $x \in X$, membership in $N_G(G_x)$ is equivalent to $G_{g \cdot x} = G_x$, inducing
   a canonical injection from $N_G(G_x)/G_x$ into the same-stabilizer locus
   $\{y \in X \mid G_y = G_x\}$ (a bijection when $G$ acts pretransitively on $X$) together with
   exact self-normalizing criteria, plus transport of Weyl quotients along group isomorphisms.
2. **Center, two-block, line, vector, multi-block, and maximal-torus normalizers in
   $\mathrm{U}(n)$**: characterization of the center $Z(\mathrm{U}(\iota)) \cong S^1$ for any
   finite index type $\iota$; self-normalizing behavior of
   $\mathrm{U}(d) \times \mathrm{U}(m) \le \mathrm{U}(d \oplus m)$ whenever $d \neq m$ and
   $\mathbb{Z}/2\mathbb{Z}$ Weyl quotient when $d = m > 0$; normalizers of coordinate-line and
   unit-vector stabilizers in $\mathrm{U}(1 \oplus n)$ (with Weyl quotient $S^1$ for the vector
   stabilizer); identification of the Weyl quotient of $\prod_{i=1}^k \mathrm{U}(d_i)$ for
   $d_i > 0$ with the subgroup of block permutations preserving dimensions $d \circ \sigma = d$;
   and specialization at $d_i = 1$ recovering the symmetric group $S_n$ as the Weyl quotient of
   the diagonal maximal torus of $\mathrm{U}(n)$.

## Main declarations

- `MulAction.mem_normalizer_stabilizer_iff`,
  `MulAction.normalizerQuotientToSameStabilizer`,
  `MulAction.normalizerQuotientToSameStabilizer_injective`,
  `MulAction.normalizerQuotientEquivSameStabilizer`,
  `MulAction.normalizer_stabilizer_eq_self_iff`,
  `MulAction.subsingleton_normalizerQuotient_stabilizer_of_unique`,
  `Subgroup.normalizerQuotientMapMulEquiv`.
- `Matrix.unitaryCenterHom`, `Matrix.mem_center_unitaryGroup_iff`,
  `Matrix.range_unitaryCenterHom`,
  `Matrix.unitaryBlockDiag`, `Matrix.unitaryBlockDiagMulEquiv`,
  `Matrix.normalizer_unitaryBlockDiag_of_ne`,
  `Matrix.normalizer_unitaryBlockDiag_self`,
  `Matrix.unitaryBlockDiagSelfNormalizerQuotientMulEquiv`,
  `Matrix.normalizer_unitaryBlockDiag_one_eq_self_iff`,
  `Matrix.unitaryVecStab`, `Matrix.normalizer_unitaryVecStab`,
  `Matrix.unitaryVecStabNormalizerQuotientMulEquivCircle`,
  `Matrix.unitaryMultiBlock`, `Matrix.blockDimPermSubgroup`,
  `Matrix.unitaryMultiBlockNormalizerQuotientMulEquiv`,
  `Matrix.unitaryMultiBlockOnesNormalizerQuotientMulEquiv`,
  `Matrix.diagonalUnitaryTorusNormalizerQuotientMulEquiv`.

## Source correspondence

- `sec:unitary-block-norm` — Module overview of stabilizer normalizers and unitary block
  normalizers.
- `prop:unitary-block-norm-stabilizer` — `MulAction.mem_normalizer_stabilizer_iff`,
  `MulAction.stabilizer_smul_of_mem_normalizer`,
  `MulAction.normalizerQuotientToSameStabilizer`,
  `MulAction.normalizerQuotientToSameStabilizer_injective`,
  `MulAction.normalizerQuotientEquivSameStabilizer`,
  `MulAction.normalizer_stabilizer_eq_self_iff`,
  `MulAction.normalizer_stabilizer_eq_self_of_unique`,
  `MulAction.subsingleton_normalizerQuotient_stabilizer_of_unique`,
  `Subgroup.normalizerQuotientMapMulEquiv`.
- `def:unitary-block-norm-blocks` — `Matrix.unitaryCenterHom`, `Matrix.unitaryBlockDiag`,
  `Matrix.unitaryBlockDiagMulEquiv`, `Matrix.unitaryBlockSwap`, `Matrix.unitaryVecStab`,
  `Matrix.unitaryMultiBlockHom`, `Matrix.unitaryMultiBlock`, `Matrix.blockDimPermSubgroup`.
- `thm:unitary-block-norm-two-block` — `Matrix.mem_center_unitaryGroup_iff`,
  `Matrix.range_unitaryCenterHom`,
  `Matrix.mem_unitaryBlockDiag_iff`,
  `Matrix.normalizer_unitaryBlockDiag_of_ne`,
  `Matrix.subsingleton_normalizerQuotient_unitaryBlockDiag_of_ne`,
  `Matrix.unitaryBlockSwap_mem_normalizer`,
  `Matrix.mem_normalizer_unitaryBlockDiag_self_iff`,
  `Matrix.normalizer_unitaryBlockDiag_self`,
  `Matrix.unitaryBlockDiagSelfNormalizerQuotientMulEquiv`,
  `Matrix.natCard_normalizerQuotient_unitaryBlockDiag_self`.
- `cor:unitary-block-norm-line-vec` — `Matrix.normalizer_unitaryBlockDiag_one_eq_self_iff`,
  `Matrix.natCard_normalizerQuotient_unitaryBlockDiag_one_one`,
  `Matrix.mem_unitaryVecStab_iff`,
  `Matrix.normalizer_unitaryVecStab`,
  `Matrix.unitaryVecStabNormalizerQuotientMulEquivCircle`.
- `thm:unitary-block-norm-multiblock` — `Matrix.unitaryMultiBlockHom_injective`,
  `Matrix.mem_unitaryMultiBlock_iff`,
  `Matrix.unitaryMultiBlockNormalizerQuotientMulEquiv`,
  `Matrix.unitaryMultiBlockOnesNormalizerQuotientMulEquiv`,
  `Matrix.diagonalUnitaryTorusNormalizerQuotientMulEquiv`.
-/

public section

/-! ### 1. Stabilizer normalizers from group actions and isomorphism transport -/

namespace MulAction

section StabilizerNormalizer

variable {G X : Type*} [Group G] [MulAction G X]

/-- An element $g \in G$ normalizes the point stabilizer $G_x$ if and only if $g \cdot x$ has the
same stabilizer as $x$. -/
theorem mem_normalizer_stabilizer_iff (x : X) {g : G} :
    g ∈ Subgroup.normalizer (stabilizer G x : Set G) ↔
      stabilizer G (g • x) = stabilizer G x := by
  rw [stabilizer_smul_eq_stabilizer_map_conj, Subgroup.mem_normalizer_iff]
  constructor
  · intro hg; ext h
    simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    refine ⟨fun ⟨k, hk, hkg⟩ ↦ hkg ▸ (hg k).mp hk,
      fun hh ↦ ⟨g⁻¹ * h * g, (hg _).mpr (by simpa [mul_assoc] using hh), by group⟩⟩
  · intro heq h
    have hmem := SetLike.ext_iff.mp heq (g * h * g⁻¹)
    simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hmem
    refine ⟨fun hh ↦ hmem.mp ⟨h, hh, rfl⟩, fun hgh ↦ ?_⟩
    rcases hmem.mpr hgh with ⟨k, hk, hgk⟩
    exact (show k = h by simpa [mul_assoc] using congrArg (fun a ↦ g⁻¹ * a * g) hgk) ▸ hk

/-- Acting by an element of $N_G(G_x)$ preserves the locus of points sharing the stabilizer
$G_x$. -/
theorem stabilizer_smul_of_mem_normalizer {x y : X} {g : G}
    (hg : g ∈ Subgroup.normalizer (stabilizer G x : Set G))
    (hy : stabilizer G y = stabilizer G x) :
    stabilizer G (g • y) = stabilizer G x := by
  rw [stabilizer_smul_eq_stabilizer_map_conj, hy, ← stabilizer_smul_eq_stabilizer_map_conj]
  exact (mem_normalizer_stabilizer_iff x).mp hg

/-- Canonical map from the Weyl quotient $N_G(G_x)/G_x$ to the locus
$\{y \in X \mid G_y = G_x\}$, sending a coset $[g]$ to $g \cdot x$. -/
@[expose] def normalizerQuotientToSameStabilizer (x : X) :
    (stabilizer G x).normalizerQuotient → {y : X // stabilizer G y = stabilizer G x} :=
  Quotient.lift
    (fun g : Subgroup.normalizer (stabilizer G x : Set G) ↦
      ⟨(g : G) • x, (mem_normalizer_stabilizer_iff x).mp g.2⟩)
    (fun a b hab ↦ Subtype.ext <| by
      have hrel : (QuotientGroup.leftRel ((stabilizer G x).subgroupOf
          (Subgroup.normalizer (stabilizer G x : Set G)))) a b := hab
      have hmem : (a : G)⁻¹ * (b : G) ∈ stabilizer G x :=
        Subgroup.mem_subgroupOf.mp ((QuotientGroup.leftRel_apply).mp hrel)
      simpa [mul_smul] using
        (congrArg ((a : G) • ·) (show ((a : G)⁻¹ * b) • x = x from hmem)).symm)

@[simp]
theorem coe_normalizerQuotientToSameStabilizer_mk (x : X)
    (g : Subgroup.normalizer (stabilizer G x : Set G)) :
    (normalizerQuotientToSameStabilizer x (g : (stabilizer G x).normalizerQuotient) : X) =
      (g : G) • x :=
  rfl

/-- The orbit evaluation map $N_G(G_x)/G_x \to \{y \in X \mid G_y = G_x\}$ is injective for every
group action. -/
theorem normalizerQuotientToSameStabilizer_injective (x : X) :
    Function.Injective (normalizerQuotientToSameStabilizer (G := G) x) := by
  intro q₁ q₂ hq
  obtain ⟨g₁, rfl⟩ := Subgroup.normalizerQuotientMk_surjective (stabilizer G x) q₁
  obtain ⟨g₂, rfl⟩ := Subgroup.normalizerQuotientMk_surjective (stabilizer G x) q₂
  have hsmul : (g₁ : G) • x = (g₂ : G) • x := by simpa using congrArg Subtype.val hq
  rw [Subgroup.normalizerQuotientMk_eq_iff_div_mem]
  have hstab : stabilizer G ((g₂ : G) • x) = stabilizer G x :=
    (mem_normalizer_stabilizer_iff x).mp g₂.2
  exact (SetLike.ext_iff.mp hstab _).mp
    (by rw [mem_stabilizer_iff, div_eq_mul_inv, mul_smul, inv_smul_smul, hsmul])

/-- When $G$ acts pretransitively on $X$, the Weyl quotient $N_G(G_x)/G_x$ bijects onto the
same-stabilizer locus $\{y \in X \mid G_y = G_x\}$. -/
noncomputable def normalizerQuotientEquivSameStabilizer (x : X) [IsPretransitive G X] :
    (stabilizer G x).normalizerQuotient ≃ {y : X // stabilizer G y = stabilizer G x} :=
  Equiv.ofBijective (normalizerQuotientToSameStabilizer x)
    ⟨normalizerQuotientToSameStabilizer_injective x, fun ⟨y, hy⟩ ↦ by
      obtain ⟨g, rfl⟩ := exists_smul_eq G x y
      exact ⟨Subgroup.normalizerQuotientMk (stabilizer G x)
        ⟨g, (mem_normalizer_stabilizer_iff x).mpr hy⟩, Subtype.ext (by simp)⟩⟩

@[simp]
theorem coe_normalizerQuotientEquivSameStabilizer_mk (x : X) [IsPretransitive G X]
    (g : Subgroup.normalizer (stabilizer G x : Set G)) :
    (normalizerQuotientEquivSameStabilizer x (g : (stabilizer G x).normalizerQuotient) : X) =
      (g : G) • x :=
  coe_normalizerQuotientToSameStabilizer_mk x g

/-- Exact criterion for $G_x$ to be self-normalizing in $G$: every orbit point $g \cdot x$ with
stabilizer $G_x$ coincides with $x$. -/
theorem normalizer_stabilizer_eq_self_iff (x : X) :
    Subgroup.normalizer (stabilizer G x : Set G) = stabilizer G x ↔
      ∀ g : G, stabilizer G (g • x) = stabilizer G x → g • x = x :=
  ⟨fun h g hg ↦ mem_stabilizer_iff.mp
      ((SetLike.ext_iff.mp h g).mp ((mem_normalizer_stabilizer_iff x).mpr hg)),
    fun h ↦ le_antisymm (fun g hg ↦ h g ((mem_normalizer_stabilizer_iff x).mp hg))
      Subgroup.le_normalizer⟩

/-- If $x$ is the unique point of $X$ whose stabilizer equals $G_x$, then $G_x$ is
self-normalizing in $G$. -/
theorem normalizer_stabilizer_eq_self_of_unique (x : X)
    (h : ∀ y : X, stabilizer G y = stabilizer G x → y = x) :
    Subgroup.normalizer (stabilizer G x : Set G) = stabilizer G x :=
  (normalizer_stabilizer_eq_self_iff x).mpr fun g hg ↦ h (g • x) hg

/-- If $x$ is the unique point of $X$ whose stabilizer equals $G_x$, then the Weyl quotient
$N_G(G_x)/G_x$ is a subsingleton. -/
theorem subsingleton_normalizerQuotient_stabilizer_of_unique (x : X)
    (h : ∀ y : X, stabilizer G y = stabilizer G x → y = x) :
    Subsingleton (stabilizer G x).normalizerQuotient := by
  have : Subsingleton {y : X // stabilizer G y = stabilizer G x} :=
    ⟨fun a b ↦ Subtype.ext ((h a.1 a.2).trans (h b.1 b.2).symm)⟩
  exact (normalizerQuotientToSameStabilizer_injective x).subsingleton

end StabilizerNormalizer

end MulAction

namespace Subgroup

/-- A group isomorphism $e : G \simeq_* G'$ carrying $H \le G$ onto $H' \le G'$ induces a
canonical multiplicative isomorphism $N_G(H)/H \simeq_* N_{G'}(H')/H'$ on Weyl quotients. -/
noncomputable def normalizerQuotientMapMulEquiv {G G' : Type*} [Group G] [Group G']
    {H : Subgroup G} {H' : Subgroup G'} (e : G ≃* G')
    (he : H.map e.toMonoidHom = H') :
    H.normalizerQuotient ≃* H'.normalizerQuotient := by
  have hmem : ∀ x : G, e x ∈ H' ↔ x ∈ H := fun x ↦ by
    rw [← he, Subgroup.mem_map]
    exact ⟨fun ⟨y, hy, hxy⟩ ↦ e.injective hxy ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
  have hnorm : ∀ g : G, g ∈ normalizer (H : Set G) → e g ∈ normalizer (H' : Set G') := by
    intro g hg; rw [mem_normalizer_iff] at hg ⊢; intro y
    obtain ⟨x, rfl⟩ := e.surjective y
    simp only [← map_inv, ← map_mul, hmem]; exact hg x
  let φ : normalizer (H : Set G) →* H'.normalizerQuotient :=
    (normalizerQuotientMk H').comp
      { toFun := fun g ↦ ⟨e g, hnorm g g.2⟩
        map_one' := by ext; simp
        map_mul' := fun a b ↦ by ext; simp }
  have hφ_eq_one : ∀ g : normalizer (H : Set G), φ g = 1 ↔ (g : G) ∈ H := fun g ↦
    (normalizerQuotientMk_eq_one_iff H' ⟨e g, hnorm g g.2⟩).trans (hmem g)
  refine MulEquiv.ofBijective
    (normalizerQuotientLift H φ fun g hg ↦ (hφ_eq_one g).mpr hg)
    ⟨(normalizerQuotientLift_injective_iff H φ _).mpr hφ_eq_one, ?_⟩
  rw [normalizerQuotientLift_surjective_iff]; intro q
  obtain ⟨g', rfl⟩ := normalizerQuotientMk_surjective H' q
  obtain ⟨g, hg_eq⟩ := e.surjective (g' : G')
  have hg : g ∈ normalizer (H : Set G) := by
    rw [mem_normalizer_iff]; intro x
    rw [← hmem, ← hmem, map_mul, map_mul, map_inv, hg_eq]
    exact mem_normalizer_iff.mp g'.2 (e x)
  exact ⟨⟨g, hg⟩, congrArg H'.normalizerQuotientMk (Subtype.ext hg_eq)⟩

end Subgroup

/-! ### 2. Center, block-diagonal, line, vector, and multi-block normalizers in $\mathrm{U}(n)$ -/

namespace Matrix

section UnitaryBlocks

private theorem circle_mul_star_self (z : Circle) : (z : ℂ) * star (z : ℂ) = 1 := by
  have hnorm : ‖(z : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.mp z.2
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm, one_pow,
    Complex.ofReal_one]

private theorem norm_eq_one_of_mul_star_self {c : ℂ} (hc : c * star c = 1) : ‖c‖ = 1 := by
  have hsq : ‖c‖ ^ 2 = 1 := by
    have h1 := congrArg Complex.re hc
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.one_re,
      Complex.normSq_eq_norm_sq] at h1
    exact h1
  nlinarith [norm_nonneg c]

private theorem permMatrix_mul_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) (M : Matrix ι ι ℂ) (i j : ι) :
    (σ.permMatrix ℂ * M) i j = M (σ i) j := by
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul]

private theorem mul_permMatrix_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (σ : Equiv.Perm ι) (i j : ι) :
    (M * σ.permMatrix ℂ) i j = M i (σ.symm j) := by
  simp [Equiv.Perm.permMatrix, Matrix.mul_apply, PEquiv.toMatrix_apply,
    Equiv.toPEquiv_apply, ← Equiv.eq_symm_apply]

private theorem coe_conj_permutationUnitary_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) (M : Matrix ι ι ℂ) (i j : ι) :
    ((permutationUnitary (R := ℂ) σ : Matrix ι ι ℂ) * M *
      ((permutationUnitary (R := ℂ) σ)⁻¹ : unitaryGroup ι ℂ).1) i j =
      M (σ.symm i) (σ.symm j) := by
  rw [← map_inv, coe_permutationUnitary, coe_permutationUnitary, inv_inv,
    mul_permMatrix_apply, permMatrix_mul_apply]
  rfl

private theorem unitary_conj_eq_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : unitaryGroup ι ℂ) (A B : Matrix ι ι ℂ) :
    (u : Matrix ι ι ℂ) * A * (u⁻¹ : unitaryGroup ι ℂ).1 = B ↔
      A = (u⁻¹ : unitaryGroup ι ℂ).1 * B * (u : Matrix ι ι ℂ) := by
  have h1 : (u : Matrix ι ι ℂ) * (u⁻¹ : unitaryGroup ι ℂ).1 = 1 := mem_unitaryGroup_iff.mp u.2
  have h2 : (u⁻¹ : unitaryGroup ι ℂ).1 * (u : Matrix ι ι ℂ) = 1 := mem_unitaryGroup_iff'.mp u.2
  constructor
  · rintro rfl
    calc
      A = ((u⁻¹ : unitaryGroup ι ℂ).1 * (u : Matrix ι ι ℂ)) * A *
          ((u⁻¹ : unitaryGroup ι ℂ).1 * (u : Matrix ι ι ℂ)) := by rw [h2]; simp
      _ = (u⁻¹ : unitaryGroup ι ℂ).1 *
          ((u : Matrix ι ι ℂ) * A * (u⁻¹ : unitaryGroup ι ℂ).1) *
          (u : Matrix ι ι ℂ) := by simp only [Matrix.mul_assoc]
  · rintro rfl
    calc
      (u : Matrix ι ι ℂ) *
          ((u⁻¹ : unitaryGroup ι ℂ).1 * B * (u : Matrix ι ι ℂ)) *
          (u⁻¹ : unitaryGroup ι ℂ).1 =
          ((u : Matrix ι ι ℂ) * (u⁻¹ : unitaryGroup ι ℂ).1) * B *
            ((u : Matrix ι ι ℂ) * (u⁻¹ : unitaryGroup ι ℂ).1) := by simp only [Matrix.mul_assoc]
      _ = B := by rw [h1]; simp

private theorem circle_eq_one_or_neg_one_of_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i₀ : ι) {g : unitaryGroup ι ℂ} {z : Circle}
    (hz : (g : Matrix ι ι ℂ) = (z : ℂ) • 1) (hsq : g * g = 1) :
    (z : ℂ) = 1 ∨ (z : ℂ) = -1 := by
  have h1 := congrArg (fun x : unitaryGroup ι ℂ ↦ (x : Matrix ι ι ℂ) i₀ i₀) hsq
  simp only [Submonoid.coe_mul, hz, OneMemClass.coe_one, Matrix.mul_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h1
  exact sq_eq_one_iff.mp (by linear_combination h1)

/-- Scalar inclusion $S^1 \to \mathrm{U}(\iota)$ sending $z \in S^1$ to $z I_\iota$. -/
def unitaryCenterHom (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Circle →* unitaryGroup ι ℂ where
  toFun z := ⟨(z : ℂ) • 1, by
    rw [mem_unitaryGroup_iff]
    ext i j
    by_cases hij : i = j
    · subst hij
      simpa [Matrix.mul_apply, Matrix.one_apply] using circle_mul_star_self z
    · simp [Matrix.mul_apply, Matrix.one_apply, hij]⟩
  map_one' := by ext; simp
  map_mul' z w := by ext i j; simp [smul_smul, mul_comm]

@[simp]
theorem coe_unitaryCenterHom (ι : Type*) [Fintype ι] [DecidableEq ι] (z : Circle) :
    (unitaryCenterHom ι z : Matrix ι ι ℂ) = (z : ℂ) • 1 := by
  rfl

/-- An element of $\mathrm{U}(\iota)$ lies in the center $Z(\mathrm{U}(\iota))$ if and only if it
is a unit-modulus scalar multiple of the identity matrix. -/
theorem mem_center_unitaryGroup_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {g : unitaryGroup ι ℂ} :
    g ∈ Subgroup.center (unitaryGroup ι ℂ) ↔
      ∃ z : Circle, (g : Matrix ι ι ℂ) = (z : ℂ) • 1 := by
  constructor
  · intro hg
    by_cases hι : Nonempty ι
    · obtain ⟨i₀⟩ := hι
      have hdiag : ∀ i j : ι, i ≠ j → (g : Matrix ι ι ℂ) i j = 0 := by
        intro i j hij
        have hm1 : (-1 : ℂ) ∈ unitary ℂ := Unitary.mem_iff.mpr ⟨by norm_num, by norm_num⟩
        let u : unitaryGroup ι ℂ := ⟨diagonal (Function.update 1 j (-1)),
          (diagonal_update_one_mem_unitary_iff (a := (-1 : ℂ)) (i := j)).mpr hm1⟩
        have hcomm := congrArg (fun x : unitaryGroup ι ℂ ↦ (x : Matrix ι ι ℂ) i j)
          (Subgroup.mem_center_iff.mp hg u)
        simp only [u, Submonoid.coe_mul, diagonal_mul, mul_diagonal,
          Function.update_self, Function.update_of_ne hij, Pi.one_apply, one_mul, mul_neg,
          mul_one] at hcomm
        linear_combination hcomm / 2
      have hconst : ∀ i j : ι,
          (g : Matrix ι ι ℂ) i i = (g : Matrix ι ι ℂ) j j := by
        intro i j
        have hconj : permutationUnitary (Equiv.swap i j) * g *
            (permutationUnitary (Equiv.swap i j))⁻¹ = g := by
          rw [Subgroup.mem_center_iff.mp hg (permutationUnitary (Equiv.swap i j)),
            mul_inv_cancel_right]
        have hcomm := congrArg (fun x : unitaryGroup ι ℂ ↦ (x : Matrix ι ι ℂ) j j) hconj
        rw [Submonoid.coe_mul, Submonoid.coe_mul, coe_conj_permutationUnitary_apply] at hcomm
        simpa using hcomm
      let c : ℂ := (g : Matrix ι ι ℂ) i₀ i₀
      have hgs : (g : Matrix ι ι ℂ) = c • 1 := by
        ext i j
        by_cases hij : i = j
        · subst hij; simp [c, hconst i i₀]
        · simp [Matrix.one_apply_ne hij, hdiag i j hij]
      have hunit : c * star c = 1 := by
        have h0 := congrArg (fun M : Matrix ι ι ℂ ↦ M i₀ i₀) (mem_unitaryGroup_iff.mp g.2)
        simpa [hgs, Matrix.mul_apply, Matrix.one_apply] using h0
      exact ⟨⟨c, mem_sphere_zero_iff_norm.mpr (norm_eq_one_of_mul_star_self hunit)⟩, hgs⟩
    · have : IsEmpty ι := not_nonempty_iff.mp hι
      exact ⟨1, by ext i; exact (IsEmpty.false i).elim⟩
  · rintro ⟨z, hz⟩
    rw [Subgroup.mem_center_iff]
    intro h
    ext i j
    simp [Submonoid.coe_mul, hz, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]

/-- The range of the scalar circle inclusion equals the center of $\mathrm{U}(\iota)$. -/
theorem range_unitaryCenterHom (ι : Type*) [Fintype ι] [DecidableEq ι] :
    (unitaryCenterHom ι).range = Subgroup.center (unitaryGroup ι ℂ) := by
  ext g
  simp only [MonoidHom.mem_range, mem_center_unitaryGroup_iff]
  exact ⟨fun ⟨z, h⟩ ↦ ⟨z, congrArg Subtype.val h.symm⟩, fun ⟨z, hz⟩ ↦ ⟨z, Subtype.ext hz.symm⟩⟩

/-- Block-diagonal subgroup $\mathrm{U}(d) \times \mathrm{U}(m)$ inside
$\mathrm{U}(d \oplus m)$. -/
def unitaryBlockDiag (d m : ℕ) : Subgroup (unitaryGroup (Fin d ⊕ Fin m) ℂ) :=
  (UnitaryGroup.sum (n := Fin d) (m := Fin m) (α := ℂ)).range

theorem unitaryBlockDiag_def (d m : ℕ) :
    unitaryBlockDiag d m = (UnitaryGroup.sum (n := Fin d) (m := Fin m) (α := ℂ)).range := by
  rfl

/-- Canonical multiplicative isomorphism from $\mathrm{U}(d) \times \mathrm{U}(m)$ onto the
block-diagonal subgroup in $\mathrm{U}(d \oplus m)$. -/
noncomputable def unitaryBlockDiagMulEquiv (d m : ℕ) :
    unitaryGroup (Fin d) ℂ × unitaryGroup (Fin m) ℂ ≃* unitaryBlockDiag d m :=
  MonoidHom.ofInjective UnitaryGroup.sum_injective

@[simp]
theorem coe_unitaryBlockDiagMulEquiv_apply (d m : ℕ)
    (p : unitaryGroup (Fin d) ℂ × unitaryGroup (Fin m) ℂ) :
    ((unitaryBlockDiagMulEquiv d m p : unitaryGroup (Fin d ⊕ Fin m) ℂ) :
      Matrix (Fin d ⊕ Fin m) (Fin d ⊕ Fin m) ℂ) =
      fromBlocks (p.1 : Matrix (Fin d) (Fin d) ℂ) 0 0 (p.2 : Matrix (Fin m) (Fin m) ℂ) := by
  change ((UnitaryGroup.sum p : unitaryGroup (Fin d ⊕ Fin m) ℂ) :
    Matrix (Fin d ⊕ Fin m) (Fin d ⊕ Fin m) ℂ) = _
  exact UnitaryGroup.coe_sum p

private def blockGradingInvolution (d m : ℕ) : unitaryGroup (Fin d ⊕ Fin m) ℂ :=
  UnitaryGroup.sum (-1, 1)

private theorem coe_blockGradingInvolution (d m : ℕ) :
    (blockGradingInvolution d m : Matrix (Fin d ⊕ Fin m) (Fin d ⊕ Fin m) ℂ) =
      fromBlocks (-1) 0 0 1 := by
  change ((UnitaryGroup.sum (-1, 1) : unitaryGroup (Fin d ⊕ Fin m) ℂ) :
    Matrix (Fin d ⊕ Fin m) (Fin d ⊕ Fin m) ℂ) = _
  rw [UnitaryGroup.coe_sum, Unitary.coe_neg, OneMemClass.coe_one, OneMemClass.coe_one]

private theorem comm_blockGradingInvolution_of_mem {d m : ℕ}
    {x : unitaryGroup (Fin d ⊕ Fin m) ℂ} (hx : x ∈ unitaryBlockDiag d m) :
    x * blockGradingInvolution d m = blockGradingInvolution d m * x := by
  obtain ⟨p, rfl⟩ := hx
  change UnitaryGroup.sum p * UnitaryGroup.sum (-1, 1) =
    UnitaryGroup.sum (-1, 1) * UnitaryGroup.sum p
  rw [← map_mul, ← map_mul]
  congr 1; ext <;> simp

/-- A unitary matrix in $\mathrm{U}(d \oplus m)$ belongs to $\mathrm{U}(d) \times \mathrm{U}(m)$
if and only if both off-diagonal blocks vanish. -/
theorem mem_unitaryBlockDiag_iff {d m : ℕ} {g : unitaryGroup (Fin d ⊕ Fin m) ℂ} :
    g ∈ unitaryBlockDiag d m ↔
      (∀ i : Fin d, ∀ j : Fin m,
        (g : Matrix (Fin d ⊕ Fin m) (Fin d ⊕ Fin m) ℂ) (Sum.inl i) (Sum.inr j) = 0) ∧
      (∀ j : Fin m, ∀ i : Fin d,
        (g : Matrix (Fin d ⊕ Fin m) (Fin d ⊕ Fin m) ℂ) (Sum.inr j) (Sum.inl i) = 0) := by
  constructor
  · rintro ⟨p, rfl⟩
    rw [UnitaryGroup.coe_sum]
    simp
  · rintro ⟨h12, h21⟩
    have hB : (g : Matrix (Fin d ⊕ Fin m) (Fin d ⊕ Fin m) ℂ).toBlocks₁₂ = 0 := Matrix.ext h12
    have hC : (g : Matrix (Fin d ⊕ Fin m) (Fin d ⊕ Fin m) ℂ).toBlocks₂₁ = 0 := Matrix.ext h21
    have hfb : (g : Matrix (Fin d ⊕ Fin m) (Fin d ⊕ Fin m) ℂ) =
        fromBlocks (g : Matrix (Fin d ⊕ Fin m) (Fin d ⊕ Fin m) ℂ).toBlocks₁₁ 0 0
          (g : Matrix (Fin d ⊕ Fin m) (Fin d ⊕ Fin m) ℂ).toBlocks₂₂ := by
      have h := (fromBlocks_toBlocks (g : Matrix (Fin d ⊕ Fin m) (Fin d ⊕ Fin m) ℂ)).symm
      rwa [hB, hC] at h
    have hmemU : fromBlocks (g : Matrix (Fin d ⊕ Fin m) (Fin d ⊕ Fin m) ℂ).toBlocks₁₁ 0 0
        (g : Matrix (Fin d ⊕ Fin m) (Fin d ⊕ Fin m) ℂ).toBlocks₂₂ ∈
        unitaryGroup (Fin d ⊕ Fin m) ℂ := by
      rw [← hfb]
      exact g.2
    have hAD := fromBlocks_zero_zero_mem_unitaryGroup_iff.mp hmemU
    refine ⟨(⟨_, hAD.1⟩, ⟨_, hAD.2⟩), Subtype.ext ?_⟩
    rw [UnitaryGroup.coe_sum]
    exact hfb.symm

private theorem mem_unitaryBlockDiag_iff_comm_grading {d m : ℕ}
    {g : unitaryGroup (Fin d ⊕ Fin m) ℂ} :
    g ∈ unitaryBlockDiag d m ↔
      (g : Matrix (Fin d ⊕ Fin m) (Fin d ⊕ Fin m) ℂ) *
        (blockGradingInvolution d m : Matrix (Fin d ⊕ Fin m) (Fin d ⊕ Fin m) ℂ) =
      (blockGradingInvolution d m : Matrix (Fin d ⊕ Fin m) (Fin d ⊕ Fin m) ℂ) *
        (g : Matrix (Fin d ⊕ Fin m) (Fin d ⊕ Fin m) ℂ) := by
  have hgrad : (blockGradingInvolution d m : Matrix (Fin d ⊕ Fin m) (Fin d ⊕ Fin m) ℂ) =
      diagonal (Sum.elim (fun _ ↦ (-1 : ℂ)) (fun _ ↦ 1)) := by
    rw [coe_blockGradingInvolution]
    ext x y; cases x <;> cases y <;>
      simp [Matrix.one_apply, Matrix.diagonal_apply, eq_comm]
    split_ifs <;> norm_num
  rw [hgrad, mem_unitaryBlockDiag_iff]
  refine ⟨fun ⟨h12, h21⟩ ↦ ?_, fun hcomm ↦ ⟨fun i j ↦ ?_, fun j i ↦ ?_⟩⟩
  · ext x y; rw [mul_diagonal, diagonal_mul]; cases x <;> cases y <;> simp [h12, h21]
  · have hij := congrArg
      (fun X : Matrix (Fin d ⊕ Fin m) (Fin d ⊕ Fin m) ℂ ↦ X (Sum.inl i) (Sum.inr j)) hcomm
    simp only [mul_diagonal, diagonal_mul, Sum.elim_inl, Sum.elim_inr, mul_one,
      neg_one_mul] at hij
    linear_combination hij / 2
  · have hji := congrArg
      (fun X : Matrix (Fin d ⊕ Fin m) (Fin d ⊕ Fin m) ℂ ↦ X (Sum.inr j) (Sum.inl i)) hcomm
    simp only [mul_diagonal, diagonal_mul, Sum.elim_inl, Sum.elim_inr, one_mul,
      mul_neg_one] at hji
    linear_combination -hji / 2

private theorem conj_grading_of_mem_normalizer {d m : ℕ}
    {u : unitaryGroup (Fin d ⊕ Fin m) ℂ}
    (hu : u ∈ Subgroup.normalizer
      (unitaryBlockDiag d m : Set (unitaryGroup (Fin d ⊕ Fin m) ℂ))) :
    ∃ a b : ℂ, (a = 1 ∨ a = -1) ∧ (b = 1 ∨ b = -1) ∧
      (u * blockGradingInvolution d m * u⁻¹ : unitaryGroup (Fin d ⊕ Fin m) ℂ).1 =
        fromBlocks (a • 1) 0 0 (b • 1) := by
  let s := blockGradingInvolution d m
  obtain ⟨⟨g₁, g₂⟩, hg⟩ := (Subgroup.mem_normalizer_iff.mp hu s).mp ⟨(-1, 1), rfl⟩
  have hg_comm : ∀ (h₁ : unitaryGroup (Fin d) ℂ) (h₂ : unitaryGroup (Fin m) ℂ),
      (g₁ * h₁, g₂ * h₂) = (h₁ * g₁, h₂ * g₂) := fun h₁ h₂ ↦ by
    let x : unitaryGroup (Fin d ⊕ Fin m) ℂ := UnitaryGroup.sum (h₁, h₂)
    have hx_pre : u⁻¹ * x * u ∈ unitaryBlockDiag d m := by
      simpa using (Subgroup.mem_normalizer_iff.mp (Subgroup.inv_mem _ hu) x).mp ⟨(h₁, h₂), rfl⟩
    have hxc : (u * s * u⁻¹) * x = x * (u * s * u⁻¹) := by
      calc (u * s * u⁻¹) * x = u * (s * (u⁻¹ * x * u)) * u⁻¹ := by group
        _ = u * ((u⁻¹ * x * u) * s) * u⁻¹ := by rw [comm_blockGradingInvolution_of_mem hx_pre]
        _ = x * (u * s * u⁻¹) := by group
    rw [← hg] at hxc
    exact UnitaryGroup.sum_injective (by simpa [x, ← map_mul] using hxc)
  obtain ⟨z₁, hz₁⟩ := mem_center_unitaryGroup_iff.mp
    (Subgroup.mem_center_iff.mpr fun h₁ ↦ (Prod.mk.inj (hg_comm h₁ 1)).1.symm)
  obtain ⟨z₂, hz₂⟩ := mem_center_unitaryGroup_iff.mp
    (Subgroup.mem_center_iff.mpr fun h₂ ↦ (Prod.mk.inj (hg_comm 1 h₂)).2.symm)
  have hsq : (u * s * u⁻¹) * (u * s * u⁻¹) = 1 := by
    have hs2 : s * s = 1 := by
      change UnitaryGroup.sum (-1, 1) * UnitaryGroup.sum (-1, 1) = 1
      rw [← map_mul, show ((-1, 1) * (-1, 1) :
        unitaryGroup (Fin d) ℂ × unitaryGroup (Fin m) ℂ) = 1 by ext <;> simp, map_one]
    calc (u * s * u⁻¹) * (u * s * u⁻¹) = u * (s * s) * u⁻¹ := by group
      _ = 1 := by simp [hs2]
  rw [← hg, ← map_mul] at hsq
  have hp2 : (g₁ * g₁, g₂ * g₂) = (1, 1) :=
    UnitaryGroup.sum_injective (hsq.trans (map_one _).symm)
  have ha : (if d = 0 then (1 : ℂ) else (z₁ : ℂ)) = 1 ∨
      (if d = 0 then (1 : ℂ) else (z₁ : ℂ)) = -1 := by
    split_ifs with hd
    · exact Or.inl rfl
    · exact circle_eq_one_or_neg_one_of_sq ⟨0, Nat.pos_of_ne_zero hd⟩ hz₁ (Prod.mk.inj hp2).1
  have hb : (if m = 0 then (1 : ℂ) else (z₂ : ℂ)) = 1 ∨
      (if m = 0 then (1 : ℂ) else (z₂ : ℂ)) = -1 := by
    split_ifs with hm
    · exact Or.inl rfl
    · exact circle_eq_one_or_neg_one_of_sq ⟨0, Nat.pos_of_ne_zero hm⟩ hz₂ (Prod.mk.inj hp2).2
  refine ⟨if d = 0 then 1 else (z₁ : ℂ), if m = 0 then 1 else (z₂ : ℂ), ha, hb, ?_⟩
  rw [← hg, UnitaryGroup.coe_sum, hz₁, hz₂]
  congr 1 <;> split_ifs with h0
  · subst h0; ext i; exact i.elim0
  · rfl
  · subst h0; ext j; exact j.elim0
  · rfl

private theorem trace_fromBlocks_smul_one (d m : ℕ) (a b : ℂ) :
    (fromBlocks (a • (1 : Matrix (Fin d) (Fin d) ℂ)) 0 0
      (b • (1 : Matrix (Fin m) (Fin m) ℂ))).trace = d * a + m * b := by
  simp [Matrix.trace, Fintype.sum_sum_type]

private theorem trace_blockGradingInvolution (d m : ℕ) :
    (blockGradingInvolution d m : Matrix (Fin d ⊕ Fin m) (Fin d ⊕ Fin m) ℂ).trace =
      -(d : ℂ) + (m : ℂ) := by
  rw [coe_blockGradingInvolution]; simp [Matrix.trace, Fintype.sum_sum_type]

private theorem trace_unitary_conj {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : unitaryGroup ι ℂ) (M : Matrix ι ι ℂ) :
    ((u : Matrix ι ι ℂ) * M * (u⁻¹ : unitaryGroup ι ℂ)).trace = M.trace := by
  rw [show (u⁻¹ : unitaryGroup ι ℂ).1 = star (u : Matrix ι ι ℂ) from rfl, Matrix.trace_mul_cycle,
    show star (u : Matrix ι ι ℂ) * (u : Matrix ι ι ℂ) = 1 from mem_unitaryGroup_iff'.mp u.2,
    one_mul]

/-- When $d \neq m$, the block-diagonal subgroup $\mathrm{U}(d) \times \mathrm{U}(m)$ is
self-normalizing in $\mathrm{U}(d \oplus m)$. -/
theorem normalizer_unitaryBlockDiag_of_ne {d m : ℕ} (hdm : d ≠ m) :
    Subgroup.normalizer (unitaryBlockDiag d m : Set (unitaryGroup (Fin d ⊕ Fin m) ℂ)) =
      unitaryBlockDiag d m := by
  apply le_antisymm _ Subgroup.le_normalizer
  intro u hu
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact mem_unitaryBlockDiag_iff.mpr ⟨fun i ↦ i.elim0, fun _ i ↦ i.elim0⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact mem_unitaryBlockDiag_iff.mpr ⟨fun _ j ↦ j.elim0, fun j ↦ j.elim0⟩
  obtain ⟨a, b, ha, hb, hconj⟩ := conj_grading_of_mem_normalizer hu
  have htr : (d : ℂ) * a + (m : ℂ) * b = -(d : ℂ) + (m : ℂ) := by
    have h1 := congrArg Matrix.trace hconj
    rw [Submonoid.coe_mul, Submonoid.coe_mul, trace_unitary_conj,
      trace_blockGradingInvolution, trace_fromBlocks_smul_one] at h1
    exact h1.symm
  have hdmℂ : (d : ℂ) ≠ (m : ℂ) := Nat.cast_injective.ne hdm
  have hdℂ : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hmℂ : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exfalso; apply hdℂ; linear_combination htr / 2
  · exfalso; apply hdmℂ; linear_combination htr / 2
  · rw [mem_unitaryBlockDiag_iff_comm_grading]
    have hfix : (u * blockGradingInvolution d m * u⁻¹ : unitaryGroup (Fin d ⊕ Fin m) ℂ).1 =
        (blockGradingInvolution d m).1 := by
      rw [hconj, coe_blockGradingInvolution]; simp
    calc (u : Matrix (Fin d ⊕ Fin m) (Fin d ⊕ Fin m) ℂ) * (blockGradingInvolution d m).1
        = ((u * blockGradingInvolution d m * u⁻¹ :
            unitaryGroup (Fin d ⊕ Fin m) ℂ) * u).1 := by simp [mul_assoc]
      _ = (blockGradingInvolution d m).1 * (u : Matrix (Fin d ⊕ Fin m) (Fin d ⊕ Fin m) ℂ) := by
          rw [Submonoid.coe_mul, hfix]
  · exfalso; apply hmℂ; linear_combination -htr / 2

/-- When $d \neq m$, the Weyl quotient of $\mathrm{U}(d) \times \mathrm{U}(m)$ in
$\mathrm{U}(d \oplus m)$ is trivial. -/
theorem subsingleton_normalizerQuotient_unitaryBlockDiag_of_ne {d m : ℕ} (hdm : d ≠ m) :
    Subsingleton (unitaryBlockDiag d m).normalizerQuotient := by
  refine ⟨fun q₁ q₂ ↦ ?_⟩
  obtain ⟨g₁, rfl⟩ := Subgroup.normalizerQuotientMk_surjective _ q₁
  obtain ⟨g₂, rfl⟩ := Subgroup.normalizerQuotientMk_surjective _ q₂
  rw [Subgroup.normalizerQuotientMk_eq_iff_div_mem]
  exact (SetLike.ext_iff.mp (normalizer_unitaryBlockDiag_of_ne hdm) _).mp
    (Subgroup.div_mem _ g₁.2 g₂.2)

/-- Block-swap unitary in $\mathrm{U}(d \oplus d)$ interchanging the two $\mathbb{C}^d$
summands. -/
@[expose] def unitaryBlockSwap (d : ℕ) : unitaryGroup (Fin d ⊕ Fin d) ℂ :=
  permutationUnitary (Equiv.sumComm (Fin d) (Fin d))

theorem unitaryBlockSwap_def (d : ℕ) :
    unitaryBlockSwap d = permutationUnitary (Equiv.sumComm (Fin d) (Fin d)) :=
  rfl

private theorem unitaryBlockSwap_sq (d : ℕ) : unitaryBlockSwap d * unitaryBlockSwap d = 1 := by
  rw [unitaryBlockSwap_def, ← map_mul]
  rw [show Equiv.sumComm (Fin d) (Fin d) * Equiv.sumComm (Fin d) (Fin d) = 1 from
    Equiv.ext fun x ↦ by cases x <;> rfl, map_one]

private theorem unitaryBlockSwap_inv (d : ℕ) : (unitaryBlockSwap d)⁻¹ = unitaryBlockSwap d :=
  inv_eq_of_mul_eq_one_right (unitaryBlockSwap_sq d)

private theorem unitaryBlockSwap_conj_sum (d : ℕ) (A B : unitaryGroup (Fin d) ℂ) :
    unitaryBlockSwap d * UnitaryGroup.sum (A, B) * (unitaryBlockSwap d)⁻¹ =
      UnitaryGroup.sum (B, A) := by
  apply Subtype.ext; ext x y
  change ((permutationUnitary (R := ℂ) (Equiv.sumComm (Fin d) (Fin d)) :
      Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℂ) *
    (UnitaryGroup.sum (A, B) : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℂ) *
    ((permutationUnitary (R := ℂ) (Equiv.sumComm (Fin d) (Fin d)))⁻¹ :
      unitaryGroup (Fin d ⊕ Fin d) ℂ).1) x y =
    (UnitaryGroup.sum (B, A) : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℂ) x y
  rw [coe_conj_permutationUnitary_apply, UnitaryGroup.coe_sum, UnitaryGroup.coe_sum]
  cases x <;> cases y <;> simp

/-- The block-swap unitary normalizes $\mathrm{U}(d) \times \mathrm{U}(d)$. -/
theorem unitaryBlockSwap_mem_normalizer (d : ℕ) :
    unitaryBlockSwap d ∈
      Subgroup.normalizer (unitaryBlockDiag d d : Set (unitaryGroup (Fin d ⊕ Fin d) ℂ)) := by
  rw [Subgroup.mem_normalizer_iff]; intro g
  refine ⟨fun ⟨⟨A, B⟩, hAB⟩ ↦ ⟨(B, A), hAB ▸ (unitaryBlockSwap_conj_sum d A B).symm⟩,
    fun ⟨⟨B, A⟩, hBA⟩ ↦ ⟨(A, B), ?_⟩⟩
  have h := unitaryBlockSwap_conj_sum d B A; rw [hBA, unitaryBlockSwap_inv] at h
  calc UnitaryGroup.sum (A, B) = unitaryBlockSwap d * (unitaryBlockSwap d * g * unitaryBlockSwap d)
        * unitaryBlockSwap d := h.symm
    _ = (unitaryBlockSwap d * unitaryBlockSwap d) * g *
        (unitaryBlockSwap d * unitaryBlockSwap d) := by group
    _ = g := by simp [unitaryBlockSwap_sq]

/-- Membership criterion for the normalizer of $\mathrm{U}(d) \times \mathrm{U}(d)$ in
$\mathrm{U}(d \oplus d)$: every normalizing element lies in either the identity coset or the
block-swap coset. -/
theorem mem_normalizer_unitaryBlockDiag_self_iff {d : ℕ}
    {u : unitaryGroup (Fin d ⊕ Fin d) ℂ} :
    u ∈ Subgroup.normalizer (unitaryBlockDiag d d : Set (unitaryGroup (Fin d ⊕ Fin d) ℂ)) ↔
      u ∈ unitaryBlockDiag d d ∨ unitaryBlockSwap d * u ∈ unitaryBlockDiag d d := by
  constructor
  · intro hu
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · exact Or.inl (mem_unitaryBlockDiag_iff.mpr ⟨fun i ↦ i.elim0, fun j ↦ j.elim0⟩)
    obtain ⟨a, b, ha, hb, hconj⟩ := conj_grading_of_mem_normalizer hu
    have htr : (d : ℂ) * a + (d : ℂ) * b = 0 := by
      have h1 := congrArg Matrix.trace hconj
      rw [Submonoid.coe_mul, Submonoid.coe_mul, trace_unitary_conj,
        trace_blockGradingInvolution, trace_fromBlocks_smul_one] at h1
      linear_combination -h1
    have hdℂ : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exfalso; apply hdℂ; linear_combination htr / 2
    · right; rw [mem_unitaryBlockDiag_iff_comm_grading]
      have prod_fix : ((unitaryBlockSwap d * u) * blockGradingInvolution d d *
          (unitaryBlockSwap d * u)⁻¹).1 = (blockGradingInvolution d d).1 := by
        have hstep : (unitaryBlockSwap d * u) * blockGradingInvolution d d *
            (unitaryBlockSwap d * u)⁻¹ = unitaryBlockSwap d * (u * blockGradingInvolution d d * u⁻¹)
              * (unitaryBlockSwap d)⁻¹ := by group
        have hu_eq : u * blockGradingInvolution d d * u⁻¹ = UnitaryGroup.sum (1, -1) := by
          apply Subtype.ext; rw [hconj, UnitaryGroup.coe_sum, Unitary.coe_neg, OneMemClass.coe_one]
          simp
        rw [hstep, hu_eq, unitaryBlockSwap_conj_sum]; rfl
      calc (unitaryBlockSwap d * u : unitaryGroup (Fin d ⊕ Fin d) ℂ).1 *
            (blockGradingInvolution d d).1 =
            (((unitaryBlockSwap d * u) * blockGradingInvolution d d *
              (unitaryBlockSwap d * u)⁻¹) * (unitaryBlockSwap d * u)).1 := by simp [mul_assoc]
        _ = (blockGradingInvolution d d).1 *
            (unitaryBlockSwap d * u : unitaryGroup (Fin d ⊕ Fin d) ℂ).1 := by
          rw [Submonoid.coe_mul, prod_fix]
    · left; rw [mem_unitaryBlockDiag_iff_comm_grading]
      have hfix : (u * blockGradingInvolution d d * u⁻¹).1 = (blockGradingInvolution d d).1 := by
        rw [hconj, coe_blockGradingInvolution]; simp
      calc (u : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℂ) * (blockGradingInvolution d d).1
          = ((u * blockGradingInvolution d d * u⁻¹) * u).1 := by simp [mul_assoc]
        _ = (blockGradingInvolution d d).1 * (u : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℂ) := by
          rw [Submonoid.coe_mul, hfix]
    · exfalso; apply hdℂ; linear_combination -htr / 2
  · rintro (hu | hsu)
    · exact Subgroup.le_normalizer hu
    · have hmem := Subgroup.mul_mem _
        (unitaryBlockSwap_mem_normalizer d) (Subgroup.le_normalizer hsu)
      simpa [← mul_assoc, unitaryBlockSwap_sq] using hmem

/-- The normalizer of $\mathrm{U}(d) \times \mathrm{U}(d)$ in $\mathrm{U}(d \oplus d)$ is generated
by $\mathrm{U}(d) \times \mathrm{U}(d)$ and the block-swap unitary. -/
theorem normalizer_unitaryBlockDiag_self (d : ℕ) :
    Subgroup.normalizer (unitaryBlockDiag d d : Set (unitaryGroup (Fin d ⊕ Fin d) ℂ)) =
      unitaryBlockDiag d d ⊔ Subgroup.zpowers (unitaryBlockSwap d) := by
  apply le_antisymm
  · intro u hu
    rcases mem_normalizer_unitaryBlockDiag_self_iff.mp hu with hu0 | hsu
    · exact Subgroup.mem_sup_left hu0
    · have h1 : unitaryBlockSwap d ∈
          unitaryBlockDiag d d ⊔ Subgroup.zpowers (unitaryBlockSwap d) :=
        Subgroup.mem_sup_right (Subgroup.mem_zpowers _)
      simpa [← mul_assoc, unitaryBlockSwap_inv, unitaryBlockSwap_sq] using
        Subgroup.mul_mem _ (Subgroup.inv_mem _ h1) (Subgroup.mem_sup_left hsu)
  · exact sup_le Subgroup.le_normalizer
      (Subgroup.zpowers_le.mpr (unitaryBlockSwap_mem_normalizer d))

private theorem unitaryBlockSwap_not_mem {d : ℕ} (hd : 0 < d) :
    unitaryBlockSwap d ∉ unitaryBlockDiag d d := by
  rw [mem_unitaryBlockDiag_iff]; rintro ⟨h12, _⟩
  have h0 := h12 ⟨0, hd⟩ ⟨0, hd⟩
  simp [unitaryBlockSwap_def, coe_permutationUnitary, Equiv.Perm.permMatrix,
    PEquiv.toMatrix_apply, Equiv.toPEquiv_apply] at h0

private theorem not_mem_of_swap_mul_mem {d : ℕ} (hd : 0 < d)
    {u : unitaryGroup (Fin d ⊕ Fin d) ℂ} (hsu : unitaryBlockSwap d * u ∈ unitaryBlockDiag d d) :
    u ∉ unitaryBlockDiag d d := fun hu ↦
  unitaryBlockSwap_not_mem hd (by simpa using Subgroup.mul_mem _ hsu (Subgroup.inv_mem _ hu))

private noncomputable def equalBlockSignHom {d : ℕ} (hd : 0 < d) :
    Subgroup.normalizer (unitaryBlockDiag d d : Set (unitaryGroup (Fin d ⊕ Fin d) ℂ)) →*
      Multiplicative (ZMod 2) where
  toFun u := by
    classical
    exact if (u : unitaryGroup (Fin d ⊕ Fin d) ℂ) ∈ unitaryBlockDiag d d then 1
      else Multiplicative.ofAdd (1 : ZMod 2)
  map_one' := by simp
  map_mul' u v := by
    classical
    have h2 : (1 : ZMod 2) + 1 = 0 := by decide
    rcases mem_normalizer_unitaryBlockDiag_self_iff.mp u.2 with hu | hu <;>
      rcases mem_normalizer_unitaryBlockDiag_self_iff.mp v.2 with hv | hv
    · simp [hu, hv, Subgroup.mul_mem _ hu hv]
    · have hv' := not_mem_of_swap_mul_mem hd hv
      have huv : (u : unitaryGroup (Fin d ⊕ Fin d) ℂ) * v ∉ unitaryBlockDiag d d := fun hc ↦
        hv' (by simpa using Subgroup.mul_mem _ (Subgroup.inv_mem _ hu) hc)
      simp [hu, hv', huv]
    · have hu' := not_mem_of_swap_mul_mem hd hu
      have huv : (u : unitaryGroup (Fin d ⊕ Fin d) ℂ) * v ∉ unitaryBlockDiag d d := fun hc ↦
        hu' (by simpa [mul_assoc] using Subgroup.mul_mem _ hc (Subgroup.inv_mem _ hv))
      simp [hu', hv, huv]
    · have hu' := not_mem_of_swap_mul_mem hd hu
      have hv' := not_mem_of_swap_mul_mem hd hv
      have huw : (u : unitaryGroup (Fin d ⊕ Fin d) ℂ) * unitaryBlockSwap d ∈
          unitaryBlockDiag d d := by
        have hconj := (Subgroup.mem_normalizer_iff.mp (unitaryBlockSwap_mem_normalizer d)
          (unitaryBlockSwap d * u)).mp hu
        simpa [← mul_assoc, unitaryBlockSwap_inv, unitaryBlockSwap_sq] using hconj
      have huv : (u : unitaryGroup (Fin d ⊕ Fin d) ℂ) * v ∈ unitaryBlockDiag d d := by
        simpa [mul_assoc, ← mul_assoc (unitaryBlockSwap d) (unitaryBlockSwap d),
          unitaryBlockSwap_sq] using Subgroup.mul_mem _ huw hv
      simp [hu', hv', huv, ← ofAdd_add, h2]

/-- For $d > 0$, the Weyl quotient of $\mathrm{U}(d) \times \mathrm{U}(d)$ in
$\mathrm{U}(d \oplus d)$ is canonically isomorphic to $\mathbb{Z}/2\mathbb{Z}$. -/
noncomputable def unitaryBlockDiagSelfNormalizerQuotientMulEquiv {d : ℕ} (hd : 0 < d) :
    (unitaryBlockDiag d d).normalizerQuotient ≃* Multiplicative (ZMod 2) := by
  have hswap_not := unitaryBlockSwap_not_mem hd
  refine MulEquiv.ofBijective
    (Subgroup.normalizerQuotientLift (unitaryBlockDiag d d) (equalBlockSignHom hd)
      (fun g hg ↦ by simp [equalBlockSignHom, hg])) ⟨?_, ?_⟩
  · rw [Subgroup.normalizerQuotientLift_injective_iff]; intro g; classical
    simp only [equalBlockSignHom, MonoidHom.coe_mk, OneHom.coe_mk]
    split_ifs with hg
    · simp [hg]
    · simp only [hg, iff_false]; exact fun h1 ↦ one_ne_zero (Multiplicative.ofAdd.injective h1)
  · rw [Subgroup.normalizerQuotientLift_surjective_iff]; intro z
    rcases Multiplicative.toAdd.surjective z with ⟨a, rfl⟩; fin_cases a
    · exact ⟨1, by simp [equalBlockSignHom]; rfl⟩
    · refine ⟨⟨unitaryBlockSwap d, unitaryBlockSwap_mem_normalizer d⟩, ?_⟩
      simp only [equalBlockSignHom, MonoidHom.coe_mk, OneHom.coe_mk, hswap_not, ↓reduceIte]; rfl

/-- For $d > 0$, the Weyl quotient of $\mathrm{U}(d) \times \mathrm{U}(d)$ in
$\mathrm{U}(d \oplus d)$ has cardinality $2$. -/
theorem natCard_normalizerQuotient_unitaryBlockDiag_self {d : ℕ} (hd : 0 < d) :
    Nat.card (unitaryBlockDiag d d).normalizerQuotient = 2 := by
  rw [Nat.card_congr (unitaryBlockDiagSelfNormalizerQuotientMulEquiv hd).toEquiv]; simp

/-- The coordinate-line stabilizer $\mathrm{U}(1) \times \mathrm{U}(n)$ in $\mathrm{U}(1 \oplus n)$
is self-normalizing if and only if $n \neq 1$. -/
theorem normalizer_unitaryBlockDiag_one_eq_self_iff (n : ℕ) :
    Subgroup.normalizer (unitaryBlockDiag 1 n : Set (unitaryGroup (Fin 1 ⊕ Fin n) ℂ)) =
      unitaryBlockDiag 1 n ↔ n ≠ 1 :=
  ⟨fun h hn ↦ unitaryBlockSwap_not_mem Nat.one_pos
    ((SetLike.ext_iff.mp (hn ▸ h) _).mp (unitaryBlockSwap_mem_normalizer 1)),
    fun hn ↦ normalizer_unitaryBlockDiag_of_ne hn.symm⟩

/-- At $n = 1$, the coordinate-line stabilizer $\mathrm{U}(1) \times \mathrm{U}(1)$ in
$\mathrm{U}(1 \oplus 1)$ has Weyl quotient of order $2$. -/
theorem natCard_normalizerQuotient_unitaryBlockDiag_one_one :
    Nat.card (unitaryBlockDiag 1 1).normalizerQuotient = 2 :=
  natCard_normalizerQuotient_unitaryBlockDiag_self Nat.one_pos

/-- Subgroup $\{1\} \times \mathrm{U}(n) \le \mathrm{U}(1 \oplus n)$ fixing the first basis vector
$e_{\mathrm{inl}(0)}$. -/
@[expose] def unitaryVecStab (n : ℕ) : Subgroup (unitaryGroup (Fin 1 ⊕ Fin n) ℂ) :=
  ((UnitaryGroup.sum (n := Fin 1) (m := Fin n) (α := ℂ)).comp
    (MonoidHom.inr (unitaryGroup (Fin 1) ℂ) (unitaryGroup (Fin n) ℂ))).range

theorem unitaryVecStab_def (n : ℕ) :
    unitaryVecStab n =
      ((UnitaryGroup.sum (n := Fin 1) (m := Fin n) (α := ℂ)).comp
        (MonoidHom.inr (unitaryGroup (Fin 1) ℂ) (unitaryGroup (Fin n) ℂ))).range :=
  rfl

/-- A unitary matrix in $\mathrm{U}(1 \oplus n)$ belongs to $\{1\} \times \mathrm{U}(n)$ if and
only if it fixes the standard unit vector $e_{\mathrm{inl}(0)}$. -/
@[simp]
theorem mem_unitaryVecStab_iff {n : ℕ} {g : unitaryGroup (Fin 1 ⊕ Fin n) ℂ} :
    g ∈ unitaryVecStab n ↔
      (g : Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) ℂ) *ᵥ
        Pi.single (Sum.inl (0 : Fin 1)) (1 : ℂ) =
      Pi.single (Sum.inl (0 : Fin 1)) (1 : ℂ) := by
  let e₀ : Fin 1 ⊕ Fin n → ℂ := Pi.single (Sum.inl (0 : Fin 1)) 1
  constructor
  · rintro ⟨B, rfl⟩; ext x
    rw [MonoidHom.coe_comp, Function.comp_apply, MonoidHom.inr_apply,
      UnitaryGroup.coe_sum, mulVec_single_one, col_apply]
    cases x with | inl i => fin_cases i; simp | inr j => simp
  · intro hfix
    have hinveq : (g⁻¹ : unitaryGroup (Fin 1 ⊕ Fin n) ℂ).1 *ᵥ e₀ = e₀ := by
      calc (g⁻¹ : unitaryGroup (Fin 1 ⊕ Fin n) ℂ).1 *ᵥ e₀
          = (g⁻¹ : unitaryGroup (Fin 1 ⊕ Fin n) ℂ).1 *ᵥ
              ((g : Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) ℂ) *ᵥ e₀) := by rw [hfix]
        _ = ((g⁻¹ * g : unitaryGroup (Fin 1 ⊕ Fin n) ℂ) :
            Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) ℂ) *ᵥ e₀ := by
          rw [Submonoid.coe_mul, mulVec_mulVec]
        _ = e₀ := by simp
    have hfix' : (g : Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) ℂ) *ᵥ
        Pi.single (Sum.inl (0 : Fin 1)) 1 = e₀ := hfix
    have hinveq' : (g⁻¹ : unitaryGroup (Fin 1 ⊕ Fin n) ℂ).1 *ᵥ
        Pi.single (Sum.inl (0 : Fin 1)) 1 = e₀ := hinveq
    rw [mulVec_single_one] at hfix' hinveq'
    have h21 : ∀ j : Fin n, ∀ i : Fin 1,
        (g : Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) ℂ) (Sum.inr j) (Sum.inl i) = 0 := fun j i ↦ by
      fin_cases i; simpa [e₀, col_apply] using congrFun hfix' (Sum.inr j)
    have h12 : ∀ i : Fin 1, ∀ j : Fin n,
        (g : Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) ℂ) (Sum.inl i) (Sum.inr j) = 0 := fun i j ↦ by
      fin_cases i
      exact star_eq_zero.mp (by simpa [e₀, col_apply] using congrFun hinveq' (Sum.inr j))
    obtain ⟨⟨A, B⟩, hAB⟩ := (mem_unitaryBlockDiag_iff (d := 1) (m := n)).mpr ⟨h12, h21⟩
    have hA : A = 1 := by
      ext i j; fin_cases i; fin_cases j
      have h00 := congrFun hfix' (Sum.inl (0 : Fin 1))
      rw [← hAB, UnitaryGroup.coe_sum] at h00; simpa [e₀, col_apply] using h00
    exact ⟨B, by simpa [hA] using hAB⟩

/-- The normalizer of the unit-vector stabilizer $\{1\} \times \mathrm{U}(n)$ in
$\mathrm{U}(1 \oplus n)$ is the line stabilizer $\mathrm{U}(1) \times \mathrm{U}(n)$ for every
$n \ge 0$. -/
theorem normalizer_unitaryVecStab (n : ℕ) :
    Subgroup.normalizer (unitaryVecStab n : Set (unitaryGroup (Fin 1 ⊕ Fin n) ℂ)) =
      unitaryBlockDiag 1 n := by
  apply le_antisymm
  · intro u hu
    let s₀ : unitaryGroup (Fin 1 ⊕ Fin n) ℂ := UnitaryGroup.sum (1, -1)
    let e₀ : Fin 1 ⊕ Fin n → ℂ := Pi.single (Sum.inl (0 : Fin 1)) 1
    have hcol : ∀ v : unitaryGroup (Fin 1 ⊕ Fin n) ℂ,
        v ∈ Subgroup.normalizer (unitaryVecStab n : Set (unitaryGroup (Fin 1 ⊕ Fin n) ℂ)) →
        ∀ j : Fin n,
          (v : Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) ℂ) (Sum.inr j) (Sum.inl (0 : Fin 1)) = 0 := by
      intro v hv j
      have hconj : v⁻¹ * s₀ * v ∈ unitaryVecStab n := by
        simpa using (Subgroup.mem_normalizer_iff.mp (Subgroup.inv_mem _ hv) s₀).mp ⟨-1, rfl⟩
      have hfix : (v⁻¹ * s₀ * v : unitaryGroup (Fin 1 ⊕ Fin n) ℂ).1 *ᵥ e₀ = e₀ :=
        mem_unitaryVecStab_iff.mp hconj
      have heig : (s₀ : Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) ℂ) *ᵥ
          ((v : Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) ℂ) *ᵥ e₀) =
          (v : Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) ℂ) *ᵥ e₀ := by
        rw [mulVec_mulVec, ← Submonoid.coe_mul, show s₀ * v = v * (v⁻¹ * s₀ * v) by group,
          Submonoid.coe_mul, ← mulVec_mulVec, hfix]
      change (s₀ : Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) ℂ) *ᵥ
          ((v : Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) ℂ) *ᵥ
            Pi.single (Sum.inl (0 : Fin 1)) 1) =
        (v : Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) ℂ) *ᵥ
          Pi.single (Sum.inl (0 : Fin 1)) 1 at heig
      rw [mulVec_single_one] at heig
      have hj := congrFun heig (Sum.inr j)
      rw [show (s₀ : Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) ℂ) = fromBlocks 1 0 0 (-1) by
        change ((UnitaryGroup.sum (1, -1) : unitaryGroup (Fin 1 ⊕ Fin n) ℂ) :
          Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) ℂ) = _
        rw [UnitaryGroup.coe_sum, Unitary.coe_neg, OneMemClass.coe_one, OneMemClass.coe_one]] at hj
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, fromBlocks_apply₂₁,
        fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, zero_add,
        Matrix.neg_apply, col_apply, neg_mul] at hj
      rw [show (∑ x : Fin n, -((1 : Matrix (Fin n) (Fin n) ℂ) j x *
          (v : Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) ℂ) (Sum.inr x) (Sum.inl 0))) =
          -(v : Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) ℂ) (Sum.inr j) (Sum.inl 0) by
        simp [Matrix.one_apply]] at hj
      linear_combination -hj / 2
    exact mem_unitaryBlockDiag_iff.mpr
      ⟨fun i j ↦ by fin_cases i; exact star_eq_zero.mp (hcol u⁻¹ (Subgroup.inv_mem _ hu) j),
       fun j i ↦ by fin_cases i; exact hcol u hu j⟩
  · rintro _ ⟨⟨A, B⟩, rfl⟩
    rw [Subgroup.mem_normalizer_iff]; intro g; constructor
    · rintro ⟨D, rfl⟩; refine ⟨B * D * B⁻¹, ?_⟩
      change UnitaryGroup.sum (1, B * D * B⁻¹) =
        UnitaryGroup.sum (A, B) * UnitaryGroup.sum (1, D) * (UnitaryGroup.sum (A, B))⁻¹
      rw [← map_inv, ← map_mul, ← map_mul]; congr 1; ext <;> simp
    · rintro ⟨D, hD⟩; refine ⟨B⁻¹ * D * B, ?_⟩
      rw [← (show (UnitaryGroup.sum (A, B))⁻¹ * (UnitaryGroup.sum (A, B) * g *
          (UnitaryGroup.sum (A, B))⁻¹) * UnitaryGroup.sum (A, B) = g by group), ← hD]
      change UnitaryGroup.sum (1, B⁻¹ * D * B) =
        (UnitaryGroup.sum (A, B))⁻¹ * UnitaryGroup.sum (1, D) * UnitaryGroup.sum (A, B)
      rw [← map_inv, ← map_mul, ← map_mul]; congr 1; ext <;> simp

private def vecStabNormalizerToCircle (n : ℕ) :
    Subgroup.normalizer (unitaryVecStab n : Set (unitaryGroup (Fin 1 ⊕ Fin n) ℂ)) →* Circle where
  toFun u := ⟨((u : unitaryGroup (Fin 1 ⊕ Fin n) ℂ) :
      Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) ℂ) (Sum.inl (0 : Fin 1)) (Sum.inl (0 : Fin 1)), by
    obtain ⟨h12, _⟩ := mem_unitaryBlockDiag_iff.mp
      ((SetLike.ext_iff.mp (normalizer_unitaryVecStab n) _).mp u.2)
    have hU := congrArg (fun M : Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) ℂ ↦
      M (Sum.inl (0 : Fin 1)) (Sum.inl (0 : Fin 1)))
      (mem_unitaryGroup_iff.mp (u : unitaryGroup (Fin 1 ⊕ Fin n) ℂ).2)
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_one, star_apply,
      one_apply_eq] at hU
    have hzero : ∑ x : Fin n, ((u : unitaryGroup (Fin 1 ⊕ Fin n) ℂ) :
        Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) ℂ) (Sum.inl (0 : Fin 1)) (Sum.inr x) *
        star (((u : unitaryGroup (Fin 1 ⊕ Fin n) ℂ) :
          Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) ℂ) (Sum.inl (0 : Fin 1)) (Sum.inr x)) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by rw [h12 0 j, zero_mul]
    rw [hzero, add_zero] at hU
    exact mem_sphere_zero_iff_norm.mpr (norm_eq_one_of_mul_star_self hU)⟩
  map_one' := Subtype.ext (by simp)
  map_mul' u v := by
    apply Subtype.ext
    change ((u * v : Subgroup.normalizer _) : unitaryGroup (Fin 1 ⊕ Fin n) ℂ).1
      (Sum.inl (0 : Fin 1)) (Sum.inl (0 : Fin 1)) =
      ((u : unitaryGroup (Fin 1 ⊕ Fin n) ℂ).1 (Sum.inl (0 : Fin 1)) (Sum.inl (0 : Fin 1))) *
      ((v : unitaryGroup (Fin 1 ⊕ Fin n) ℂ).1 (Sum.inl (0 : Fin 1)) (Sum.inl (0 : Fin 1)))
    obtain ⟨h12, _⟩ := mem_unitaryBlockDiag_iff.mp
      ((SetLike.ext_iff.mp (normalizer_unitaryVecStab n) _).mp u.2)
    simp only [Subgroup.coe_mul, Submonoid.coe_mul, Matrix.mul_apply,
      Fintype.sum_sum_type, Fin.sum_univ_one]
    have hzero : ∑ x : Fin n, ((u : unitaryGroup (Fin 1 ⊕ Fin n) ℂ) :
        Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) ℂ) (Sum.inl (0 : Fin 1)) (Sum.inr x) *
        ((v : unitaryGroup (Fin 1 ⊕ Fin n) ℂ) :
          Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) ℂ) (Sum.inr x) (Sum.inl (0 : Fin 1)) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by rw [h12 0 j, zero_mul]
    rw [hzero, add_zero]

/-- For every $n \ge 0$, the Weyl quotient of the unit-vector stabilizer
$\{1\} \times \mathrm{U}(n)$ in $\mathrm{U}(1 \oplus n)$ is isomorphic to $S^1$. -/
noncomputable def unitaryVecStabNormalizerQuotientMulEquivCircle (n : ℕ) :
    (unitaryVecStab n).normalizerQuotient ≃* Circle := by
  have hker : ∀ g : Subgroup.normalizer
      (unitaryVecStab n : Set (unitaryGroup (Fin 1 ⊕ Fin n) ℂ)),
      (g : unitaryGroup (Fin 1 ⊕ Fin n) ℂ) ∈ unitaryVecStab n →
      vecStabNormalizerToCircle n g = 1 := by
    rintro g ⟨B, hB⟩; apply Subtype.ext
    change ((g : unitaryGroup (Fin 1 ⊕ Fin n) ℂ) :
      Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) ℂ) (Sum.inl (0 : Fin 1)) (Sum.inl (0 : Fin 1)) = 1
    rw [← hB, MonoidHom.coe_comp, Function.comp_apply, MonoidHom.inr_apply,
      UnitaryGroup.coe_sum]; simp
  refine MulEquiv.ofBijective
    (Subgroup.normalizerQuotientLift (unitaryVecStab n) (vecStabNormalizerToCircle n) hker)
    ⟨?_, ?_⟩
  · rw [Subgroup.normalizerQuotientLift_injective_iff]; intro g
    refine ⟨fun hg1 ↦ ?_, hker g⟩
    have h00 : ((g : unitaryGroup (Fin 1 ⊕ Fin n) ℂ) :
        Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) ℂ)
        (Sum.inl (0 : Fin 1)) (Sum.inl (0 : Fin 1)) = 1 := congrArg Subtype.val hg1
    obtain ⟨_, h21⟩ := mem_unitaryBlockDiag_iff.mp
      ((SetLike.ext_iff.mp (normalizer_unitaryVecStab n) _).mp g.2)
    rw [mem_unitaryVecStab_iff, mulVec_single_one]; ext x
    cases x with
    | inl i => fin_cases i; simpa [col_apply] using h00
    | inr j => simpa [col_apply] using h21 j 0
  · rw [Subgroup.normalizerQuotientLift_surjective_iff]; intro z
    let g : unitaryGroup (Fin 1 ⊕ Fin n) ℂ := UnitaryGroup.sum (unitaryCenterHom (Fin 1) z, 1)
    have hg : g ∈ Subgroup.normalizer
        (unitaryVecStab n : Set (unitaryGroup (Fin 1 ⊕ Fin n) ℂ)) :=
      (SetLike.ext_iff.mp (normalizer_unitaryVecStab n) _).mpr
        ⟨(unitaryCenterHom (Fin 1) z, 1), rfl⟩
    refine ⟨⟨g, hg⟩, Subtype.ext ?_⟩
    change (g : Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) ℂ)
      (Sum.inl (0 : Fin 1)) (Sum.inl (0 : Fin 1)) = (z : ℂ)
    rw [show (g : Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) ℂ) =
      fromBlocks (unitaryCenterHom (Fin 1) z : Matrix (Fin 1) (Fin 1) ℂ) 0 0 1 from
      UnitaryGroup.coe_sum _]
    simp

/-- Multi-block diagonal inclusion $\prod_{i=1}^k \mathrm{U}(d_i) \to
\mathrm{U}(\Sigma_i \mathrm{Fin}(d_i))$. -/
@[expose] def unitaryMultiBlockHom {k : ℕ} (d : Fin k → ℕ) :
    (∀ i : Fin k, unitaryGroup (Fin (d i)) ℂ) →* unitaryGroup (Σ i : Fin k, Fin (d i)) ℂ where
  toFun U := ⟨blockDiagonal' (fun i ↦ (U i : Matrix (Fin (d i)) (Fin (d i)) ℂ)), by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, blockDiagonal'_conjTranspose,
      ← blockDiagonal'_mul]
    have h1 : (fun i ↦ (U i : Matrix (Fin (d i)) (Fin (d i)) ℂ) *
        (U i : Matrix (Fin (d i)) (Fin (d i)) ℂ)ᴴ) =
        fun i ↦ (1 : Matrix (Fin (d i)) (Fin (d i)) ℂ) :=
      funext fun i ↦ mem_unitaryGroup_iff.mp (U i).2
    rw [h1]; exact blockDiagonal'_one⟩
  map_one' := Subtype.ext blockDiagonal'_one
  map_mul' U V := Subtype.ext (by
    change blockDiagonal' (fun i ↦ ((U * V) i : Matrix (Fin (d i)) (Fin (d i)) ℂ)) =
      blockDiagonal' (fun i ↦ (U i : Matrix (Fin (d i)) (Fin (d i)) ℂ)) *
        blockDiagonal' (fun i ↦ (V i : Matrix (Fin (d i)) (Fin (d i)) ℂ))
    exact blockDiagonal'_mul _ _)

@[simp]
theorem coe_unitaryMultiBlockHom {k : ℕ} (d : Fin k → ℕ)
    (U : ∀ i : Fin k, unitaryGroup (Fin (d i)) ℂ) :
    (unitaryMultiBlockHom d U : Matrix (Σ i : Fin k, Fin (d i)) (Σ i : Fin k, Fin (d i)) ℂ) =
      blockDiagonal' (fun i ↦ (U i : Matrix (Fin (d i)) (Fin (d i)) ℂ)) :=
  rfl

/-- The multi-block diagonal homomorphism is injective. -/
theorem unitaryMultiBlockHom_injective {k : ℕ} (d : Fin k → ℕ) :
    Function.Injective (unitaryMultiBlockHom d) := by
  intro U V hUV; funext i; ext a b
  simpa [coe_unitaryMultiBlockHom, blockDiagonal'_apply_eq] using congrArg
    (fun g : unitaryGroup (Σ j : Fin k, Fin (d j)) ℂ ↦
      (g : Matrix (Σ j : Fin k, Fin (d j)) (Σ j : Fin k, Fin (d j)) ℂ) ⟨i, a⟩ ⟨i, b⟩) hUV

/-- Multi-block subgroup $\prod_{i=1}^k \mathrm{U}(d_i)$ inside
$\mathrm{U}(\Sigma_i \mathrm{Fin}(d_i))$. -/
@[expose] def unitaryMultiBlock {k : ℕ} (d : Fin k → ℕ) :
    Subgroup (unitaryGroup (Σ i : Fin k, Fin (d i)) ℂ) :=
  (unitaryMultiBlockHom d).range

theorem unitaryMultiBlock_def {k : ℕ} (d : Fin k → ℕ) :
    unitaryMultiBlock d = (unitaryMultiBlockHom d).range :=
  rfl

/-- A unitary matrix belongs to the multi-block subgroup $\prod_i \mathrm{U}(d_i)$ if and only if
all entries between distinct summands vanish. -/
theorem mem_unitaryMultiBlock_iff {k : ℕ} {d : Fin k → ℕ}
    {g : unitaryGroup (Σ i : Fin k, Fin (d i)) ℂ} :
    g ∈ unitaryMultiBlock d ↔
      ∀ x y : Σ i : Fin k, Fin (d i), x.1 ≠ y.1 →
        (g : Matrix (Σ i : Fin k, Fin (d i)) (Σ i : Fin k, Fin (d i)) ℂ) x y = 0 := by
  constructor
  · rintro ⟨U, rfl⟩ x y hxy; simp [coe_unitaryMultiBlockHom, blockDiagonal'_apply, hxy]
  · intro hoff
    let M : ∀ i : Fin k, Matrix (Fin (d i)) (Fin (d i)) ℂ :=
      fun i a b ↦ (g : Matrix (Σ l : Fin k, Fin (d l)) (Σ l : Fin k, Fin (d l)) ℂ) ⟨i, a⟩ ⟨i, b⟩
    have hbd : (g : Matrix (Σ i : Fin k, Fin (d i)) (Σ i : Fin k, Fin (d i)) ℂ) =
        blockDiagonal' M := by
      ext ⟨i, a⟩ ⟨j, b⟩
      by_cases hij : i = j
      · subst hij; rw [blockDiagonal'_apply_eq]
      · rw [blockDiagonal'_apply_ne _ _ _ hij, hoff ⟨i, a⟩ ⟨j, b⟩ hij]
    have hU : ∀ i : Fin k, M i ∈ unitaryGroup (Fin (d i)) ℂ := fun i ↦ by
      rw [mem_unitaryGroup_iff]
      have hgU := mem_unitaryGroup_iff.mp g.2
      rw [hbd, star_eq_conjTranspose, blockDiagonal'_conjTranspose,
        ← blockDiagonal'_mul, ← blockDiagonal'_one] at hgU
      ext a b
      simpa [blockDiagonal'_apply_eq, star_eq_conjTranspose] using congrArg
        (fun X : Matrix (Σ j : Fin k, Fin (d j)) (Σ j : Fin k, Fin (d j)) ℂ ↦
          X ⟨i, a⟩ ⟨i, b⟩) hgU
    refine ⟨fun i ↦ ⟨M i, hU i⟩, Subtype.ext ?_⟩
    rw [coe_unitaryMultiBlockHom]; exact hbd.symm

/-- Subgroup of permutations $\sigma \in S_k$ preserving the block-dimension tuple
$d \circ \sigma = d$. -/
def blockDimPermSubgroup {k : ℕ} (d : Fin k → ℕ) : Subgroup (Equiv.Perm (Fin k)) where
  carrier := {σ | d ∘ σ = d}
  one_mem' := rfl
  mul_mem' {σ τ} hσ hτ := funext fun i ↦ (congrFun hσ (τ i)).trans (congrFun hτ i)
  inv_mem' {σ} hσ := funext fun i ↦ by
    simpa [Function.comp_apply] using (congrFun hσ (σ⁻¹ i)).symm

@[simp]
theorem mem_blockDimPermSubgroup_iff {k : ℕ} {d : Fin k → ℕ} {σ : Equiv.Perm (Fin k)} :
    σ ∈ blockDimPermSubgroup d ↔ d ∘ σ = d :=
  Iff.rfl

private def multiBlockProj {k : ℕ} (d : Fin k → ℕ) (i : Fin k) :
    Matrix (Σ j : Fin k, Fin (d j)) (Σ j : Fin k, Fin (d j)) ℂ :=
  diagonal (fun x ↦ if x.1 = i then 1 else 0)

private def multiBlockGrading {k : ℕ} (d : Fin k → ℕ) (i : Fin k) :
    unitaryGroup (Σ j : Fin k, Fin (d j)) ℂ :=
  unitaryMultiBlockHom d (fun j ↦ if j = i then -1 else 1)

private theorem coe_multiBlockGrading {k : ℕ} (d : Fin k → ℕ) (i : Fin k) :
    (multiBlockGrading d i : Matrix (Σ j : Fin k, Fin (d j)) (Σ j : Fin k, Fin (d j)) ℂ) =
      1 - (2 : ℂ) • multiBlockProj d i := by
  ext ⟨j, a⟩ ⟨l, b⟩
  by_cases hjl : j = l
  · subst hjl; by_cases hab : a = b
    · subst hab; by_cases hji : j = i
      · subst hji; simp [multiBlockGrading, multiBlockProj, Unitary.coe_neg]; norm_num
      · simp [multiBlockGrading, multiBlockProj, hji]
    · have hne : (⟨j, a⟩ : Σ m, Fin (d m)) ≠ ⟨j, b⟩ := by
        intro h; rw [Sigma.mk.inj_iff, heq_eq_eq] at h; exact hab h.2
      by_cases hji : j = i <;> simp [multiBlockGrading, multiBlockProj, hji, Unitary.coe_neg,
        Matrix.one_apply_ne hne, Matrix.diagonal_apply_ne _ hne, Matrix.one_apply_ne hab]
  · have hne : (⟨j, a⟩ : Σ m, Fin (d m)) ≠ ⟨l, b⟩ := fun h ↦ hjl (Sigma.mk.inj h).1
    simp [multiBlockGrading, multiBlockProj, blockDiagonal'_apply_ne _ _ _ hjl,
      Matrix.one_apply_ne hne, Matrix.diagonal_apply_ne _ hne]

private theorem comm_multiBlockGrading_of_mem {k : ℕ} (d : Fin k → ℕ) (i : Fin k)
    {x : unitaryGroup (Σ j : Fin k, Fin (d j)) ℂ} (hx : x ∈ unitaryMultiBlock d) :
    x * multiBlockGrading d i = multiBlockGrading d i * x := by
  obtain ⟨U, rfl⟩ := hx
  change unitaryMultiBlockHom d U * multiBlockGrading d i =
    multiBlockGrading d i * unitaryMultiBlockHom d U
  rw [multiBlockGrading, ← map_mul, ← map_mul]
  congr 1; funext j; by_cases hji : j = i <;> simp [hji]

private theorem conj_multiBlockProj_diagonal {k : ℕ} {d : Fin k → ℕ} (hd : ∀ i, 0 < d i)
    {u : unitaryGroup (Σ j : Fin k, Fin (d j)) ℂ}
    (hu : u ∈ Subgroup.normalizer
      (unitaryMultiBlock d : Set (unitaryGroup (Σ j : Fin k, Fin (d j)) ℂ))) (i : Fin k) :
    ∃ c : Fin k → ℂ, (∀ j, c j = 0 ∨ c j = 1) ∧
      (u : Matrix (Σ j : Fin k, Fin (d j)) (Σ j : Fin k, Fin (d j)) ℂ) *
        multiBlockProj d i * (u⁻¹ : unitaryGroup (Σ j : Fin k, Fin (d j)) ℂ).1 =
        diagonal (fun x ↦ c x.1) := by
  let s := multiBlockGrading d i
  obtain ⟨V, hV⟩ := (Subgroup.mem_normalizer_iff.mp hu s).mp ⟨_, rfl⟩
  have hV_center : ∀ j : Fin k, V j ∈ Subgroup.center (unitaryGroup (Fin (d j)) ℂ) := fun j ↦ by
    rw [Subgroup.mem_center_iff]; intro W; classical
    let U' : ∀ l : Fin k, unitaryGroup (Fin (d l)) ℂ := Function.update 1 j W
    let x := unitaryMultiBlockHom d U'
    have hx_pre : u⁻¹ * x * u ∈ unitaryMultiBlock d := by
      simpa using (Subgroup.mem_normalizer_iff.mp (Subgroup.inv_mem _ hu) x).mp ⟨U', rfl⟩
    have hxc : (u * s * u⁻¹) * x = x * (u * s * u⁻¹) := by
      calc (u * s * u⁻¹) * x = u * (s * (u⁻¹ * x * u)) * u⁻¹ := by group
        _ = u * ((u⁻¹ * x * u) * s) * u⁻¹ := by rw [comm_multiBlockGrading_of_mem d i hx_pre]
        _ = x * (u * s * u⁻¹) := by group
    rw [← hV, ← map_mul, ← map_mul] at hxc
    have hinj := congrFun (unitaryMultiBlockHom_injective d hxc) j
    simpa [U'] using hinj.symm
  have hV_sq : V * V = 1 := by
    have hs2 : s * s = 1 := by
      change multiBlockGrading d i * multiBlockGrading d i = 1
      rw [multiBlockGrading, ← map_mul]
      rw [show ((fun j : Fin k ↦ if j = i then (-1 : unitaryGroup (Fin (d j)) ℂ) else 1) *
          (fun j : Fin k ↦ if j = i then (-1 : unitaryGroup (Fin (d j)) ℂ) else 1)) = 1 from
        funext fun j ↦ by by_cases hji : j = i <;> simp [hji], map_one]
    have hcsq : (u * s * u⁻¹) * (u * s * u⁻¹) = 1 := by
      calc (u * s * u⁻¹) * (u * s * u⁻¹) = u * (s * s) * u⁻¹ := by group
        _ = 1 := by simp [hs2]
    rw [← hV, ← map_mul] at hcsq
    exact unitaryMultiBlockHom_injective d (hcsq.trans (map_one _).symm)
  choose z hz using fun j ↦ mem_center_unitaryGroup_iff.mp (hV_center j)
  let w : Fin k → ℂ := fun j ↦ (z j : ℂ)
  have hw_pm : ∀ j : Fin k, w j = 1 ∨ w j = -1 := fun j ↦
    circle_eq_one_or_neg_one_of_sq ⟨0, hd j⟩ (hz j) (congrFun hV_sq j)
  refine ⟨fun j ↦ (1 - w j) / 2, fun j ↦ ?_, ?_⟩
  · rcases hw_pm j with h1 | hm1
    · left; dsimp only; rw [h1]; norm_num
    · right; dsimp only; rw [hm1]; norm_num
  · have hmat : (u : Matrix (Σ j : Fin k, Fin (d j)) (Σ j : Fin k, Fin (d j)) ℂ) *
        (s : Matrix (Σ j : Fin k, Fin (d j)) (Σ j : Fin k, Fin (d j)) ℂ) *
        (u⁻¹ : unitaryGroup (Σ j : Fin k, Fin (d j)) ℂ).1 =
        diagonal (fun x ↦ w x.1) := by
      have hc := congrArg Subtype.val hV.symm
      rw [Submonoid.coe_mul, Submonoid.coe_mul, coe_unitaryMultiBlockHom] at hc
      rw [hc]; ext ⟨j, a⟩ ⟨l, b⟩
      by_cases hjl : j = l
      · subst hjl; by_cases hab : a = b
        · subst hab; simp [w, hz j]
        · have hne : (⟨j, a⟩ : Σ m, Fin (d m)) ≠ ⟨j, b⟩ := by
            intro h; rw [Sigma.mk.inj_iff, heq_eq_eq] at h; exact hab h.2
          simp [w, hz j, Matrix.one_apply_ne hab, Matrix.diagonal_apply_ne _ hne]
      · have hne : (⟨j, a⟩ : Σ m, Fin (d m)) ≠ ⟨l, b⟩ := fun h ↦ hjl (Sigma.mk.inj h).1
        simp [blockDiagonal'_apply_ne _ _ _ hjl, Matrix.diagonal_apply_ne _ hne]
    rw [coe_multiBlockGrading, mul_sub, sub_mul, mul_one,
      show (u : Matrix (Σ j : Fin k, Fin (d j)) (Σ j : Fin k, Fin (d j)) ℂ) *
        (u⁻¹ : unitaryGroup (Σ j : Fin k, Fin (d j)) ℂ).1 = 1 from mem_unitaryGroup_iff.mp u.2,
      Algebra.mul_smul_comm, Algebra.smul_mul_assoc] at hmat
    ext x y
    have hxy := congrArg
      (fun M : Matrix (Σ j : Fin k, Fin (d j)) (Σ j : Fin k, Fin (d j)) ℂ ↦ M x y) hmat
    by_cases heq : x = y
    · subst heq; simp only [Matrix.sub_apply, one_apply_eq, Matrix.smul_apply, smul_eq_mul,
        diagonal_apply_eq] at hxy ⊢; linear_combination -hxy / 2
    · simp only [Matrix.sub_apply, Matrix.one_apply_ne heq, Matrix.smul_apply, smul_eq_mul,
        Matrix.diagonal_apply_ne _ heq, zero_sub] at hxy ⊢; linear_combination -hxy / 2

private lemma multiBlockProj_ne_zero {k : ℕ} {d : Fin k → ℕ} (hd : ∀ i, 0 < d i) (i : Fin k) :
    multiBlockProj d i ≠ 0 := fun h0 ↦ by
  have h1 := congrArg (fun M : Matrix _ _ ℂ ↦ M ⟨i, ⟨0, hd i⟩⟩ ⟨i, ⟨0, hd i⟩⟩) h0
  simp [multiBlockProj] at h1

private theorem existsUnique_conj_multiBlockProj {k : ℕ} {d : Fin k → ℕ} (hd : ∀ i, 0 < d i)
    {u : unitaryGroup (Σ j : Fin k, Fin (d j)) ℂ}
    (hu : u ∈ Subgroup.normalizer
      (unitaryMultiBlock d : Set (unitaryGroup (Σ j : Fin k, Fin (d j)) ℂ))) (i : Fin k) :
    ∃! j : Fin k,
      (u : Matrix (Σ l : Fin k, Fin (d l)) (Σ l : Fin k, Fin (d l)) ℂ) *
        multiBlockProj d i * (u⁻¹ : unitaryGroup (Σ l : Fin k, Fin (d l)) ℂ).1 =
        multiBlockProj d j := by
  obtain ⟨c, hc01, hQ⟩ := conj_multiBlockProj_diagonal hd hu i
  have hQ_ne : diagonal (fun x : Σ j, Fin (d j) ↦ c x.1) ≠ 0 := fun h0 ↦
    multiBlockProj_ne_zero hd i <| by
      have h := (unitary_conj_eq_iff u (multiBlockProj d i) 0).mp (hQ.trans h0)
      simpa using h
  obtain ⟨j, hj1⟩ : ∃ j : Fin k, c j = 1 := by
    by_contra! hall; apply hQ_ne; ext x y
    rcases hc01 x.1 with hx0 | hx1
    · by_cases hxy : x = y
      · subst hxy; simp [hx0]
      · simp [Matrix.diagonal_apply_ne _ hxy]
    · exact False.elim (hall x.1 hx1)
  obtain ⟨c', hc'01, hR⟩ := conj_multiBlockProj_diagonal hd (Subgroup.inv_mem _ hu) j
  rw [show ((u⁻¹ : unitaryGroup _ ℂ)⁻¹ : unitaryGroup _ ℂ).1 = (u : Matrix _ _ ℂ) by simp] at hR
  have hQPj : ((u : Matrix _ _ ℂ) * multiBlockProj d i * (u⁻¹ : unitaryGroup _ ℂ).1) *
      multiBlockProj d j = multiBlockProj d j := by
    rw [hQ, multiBlockProj, diagonal_mul_diagonal]; ext x y
    by_cases hxy : x = y
    · subst hxy; by_cases hxj : x.1 = j <;> simp [hxj, hj1]
    · simp [Matrix.diagonal_apply_ne _ hxy]
  have hPiR : multiBlockProj d i *
      ((u⁻¹ : unitaryGroup _ ℂ).1 * multiBlockProj d j * (u : Matrix _ _ ℂ)) =
      (u⁻¹ : unitaryGroup _ ℂ).1 * multiBlockProj d j * (u : Matrix _ _ ℂ) := by
    have h1 : (u⁻¹ : unitaryGroup _ ℂ).1 * (u : Matrix _ _ ℂ) = 1 := mem_unitaryGroup_iff'.mp u.2
    calc multiBlockProj d i * ((u⁻¹ : unitaryGroup _ ℂ).1 * multiBlockProj d j * (u : Matrix _ _ ℂ))
        = ((u⁻¹ : unitaryGroup _ ℂ).1 * (u : Matrix _ _ ℂ) * multiBlockProj d i) *
            ((u⁻¹ : unitaryGroup _ ℂ).1 * multiBlockProj d j * (u : Matrix _ _ ℂ)) := by
          rw [h1, Matrix.one_mul]
      _ = (u⁻¹ : unitaryGroup _ ℂ).1 *
            (((u : Matrix _ _ ℂ) * multiBlockProj d i * (u⁻¹ : unitaryGroup _ ℂ).1) *
              multiBlockProj d j) * (u : Matrix _ _ ℂ) := by simp only [Matrix.mul_assoc]
      _ = (u⁻¹ : unitaryGroup _ ℂ).1 * multiBlockProj d j * (u : Matrix _ _ ℂ) := by rw [hQPj]
  have hR_ne : diagonal (fun x : Σ l, Fin (d l) ↦ c' x.1) ≠ 0 := fun h0 ↦
    multiBlockProj_ne_zero hd j <| by
      have h := (unitary_conj_eq_iff u⁻¹ (multiBlockProj d j) 0).mp (by simpa [h0] using hR)
      simpa using h
  have hc'_other : ∀ l : Fin k, l ≠ i → c' l = 0 := fun l hli ↦ by
    rw [hR, multiBlockProj, diagonal_mul_diagonal] at hPiR
    simpa [hli] using (congrArg
      (fun M : Matrix _ _ ℂ ↦ M ⟨l, ⟨0, hd l⟩⟩ ⟨l, ⟨0, hd l⟩⟩) hPiR).symm
  have hc'_i : c' i = 1 := by
    rcases hc'01 i with hi0 | hi1
    · exfalso; apply hR_ne; ext x y
      by_cases hxy : x = y
      · subst hxy; by_cases hxi : x.1 = i <;> simp [hxi, hi0, hc'_other x.1]
      · simp [Matrix.diagonal_apply_ne _ hxy]
    · exact hi1
  have hR_eq : (u⁻¹ : unitaryGroup _ ℂ).1 * multiBlockProj d j * (u : Matrix _ _ ℂ) =
      multiBlockProj d i := by
    rw [hR, multiBlockProj]; congr 1; funext x
    by_cases hxi : x.1 = i <;> simp [hxi, hc'_i, hc'_other x.1]
  have hConj : (u : Matrix _ _ ℂ) * multiBlockProj d i * (u⁻¹ : unitaryGroup _ ℂ).1 =
      multiBlockProj d j := (unitary_conj_eq_iff u (multiBlockProj d i) (multiBlockProj d j)).mpr
    hR_eq.symm
  refine ⟨j, hConj, fun j' hj' ↦ ?_⟩
  have hval := congrArg (fun M : Matrix _ _ ℂ ↦ M ⟨j', ⟨0, hd j'⟩⟩ ⟨j', ⟨0, hd j'⟩⟩)
    (hj'.symm.trans hConj)
  simp only [multiBlockProj, diagonal_apply_eq, ↓reduceIte] at hval
  by_contra hjne; simp [hjne] at hval

private theorem trace_multiBlockProj {k : ℕ} (d : Fin k → ℕ) (i : Fin k) :
    (multiBlockProj d i).trace = (d i : ℂ) := by
  simp only [Matrix.trace, Matrix.diag_apply, multiBlockProj, diagonal_apply_eq]
  rw [Fintype.sum_sigma]
  have hsplit : ∀ j : Fin k,
      (∑ _ : Fin (d j), (if j = i then (1 : ℂ) else 0)) = if j = i then (d i : ℂ) else 0 := by
    intro j; by_cases hji : j = i <;> simp [hji]
  simp [hsplit]

private noncomputable def multiBlockPermFun {k : ℕ} {d : Fin k → ℕ} (hd : ∀ i, 0 < d i)
    (u : Subgroup.normalizer
      (unitaryMultiBlock d : Set (unitaryGroup (Σ j : Fin k, Fin (d j)) ℂ)))
    (i : Fin k) : Fin k :=
  (existsUnique_conj_multiBlockProj hd u.2 i).choose

private theorem multiBlockPermFun_spec {k : ℕ} {d : Fin k → ℕ} (hd : ∀ i, 0 < d i)
    (u : Subgroup.normalizer
      (unitaryMultiBlock d : Set (unitaryGroup (Σ j : Fin k, Fin (d j)) ℂ))) (i : Fin k) :
    ((u : unitaryGroup (Σ j : Fin k, Fin (d j)) ℂ) :
        Matrix (Σ j : Fin k, Fin (d j)) (Σ j : Fin k, Fin (d j)) ℂ) *
      multiBlockProj d i *
      (((u : unitaryGroup (Σ j : Fin k, Fin (d j)) ℂ)⁻¹ : unitaryGroup _ ℂ).1) =
      multiBlockProj d (multiBlockPermFun hd u i) :=
  (existsUnique_conj_multiBlockProj hd u.2 i).choose_spec.1

private theorem multiBlockPermFun_eq_of_conj {k : ℕ} {d : Fin k → ℕ} (hd : ∀ i, 0 < d i)
    (u : Subgroup.normalizer
      (unitaryMultiBlock d : Set (unitaryGroup (Σ j : Fin k, Fin (d j)) ℂ))) {i j : Fin k}
    (h : ((u : unitaryGroup (Σ l : Fin k, Fin (d l)) ℂ) :
          Matrix (Σ l : Fin k, Fin (d l)) (Σ l : Fin k, Fin (d l)) ℂ) *
        multiBlockProj d i *
        (((u : unitaryGroup (Σ l : Fin k, Fin (d l)) ℂ)⁻¹ : unitaryGroup _ ℂ).1) =
        multiBlockProj d j) :
    multiBlockPermFun hd u i = j :=
  ((existsUnique_conj_multiBlockProj hd u.2 i).choose_spec.2 j h).symm

private noncomputable def multiBlockNormalizerToPerm {k : ℕ} {d : Fin k → ℕ} (hd : ∀ i, 0 < d i) :
    Subgroup.normalizer
      (unitaryMultiBlock d : Set (unitaryGroup (Σ j : Fin k, Fin (d j)) ℂ)) →*
      blockDimPermSubgroup d where
  toFun u :=
    let u₀ : unitaryGroup (Σ j : Fin k, Fin (d j)) ℂ := u
    let toF := multiBlockPermFun hd u
    let invF := multiBlockPermFun hd u⁻¹
    have hinv : ∀ j, (u₀⁻¹ : unitaryGroup _ ℂ).1 * multiBlockProj d j * u₀.1 =
        multiBlockProj d (invF j) :=
      fun j ↦ by simpa [u₀] using multiBlockPermFun_spec hd u⁻¹ j
    ⟨⟨toF, invF,
      fun i ↦ by
        have h1 : (u₀⁻¹ : unitaryGroup _ ℂ).1 * u₀.1 = 1 := mem_unitaryGroup_iff'.mp u₀.2
        have heq : multiBlockProj d (invF (toF i)) = multiBlockProj d i := by
          rw [← hinv (toF i), ← multiBlockPermFun_spec hd u i]
          calc (u₀⁻¹ : unitaryGroup _ ℂ).1 * (u₀.1 * multiBlockProj d i *
                (u₀⁻¹ : unitaryGroup _ ℂ).1) * u₀.1 =
                ((u₀⁻¹ : unitaryGroup _ ℂ).1 * u₀.1) * multiBlockProj d i *
                  ((u₀⁻¹ : unitaryGroup _ ℂ).1 * u₀.1) := by simp only [Matrix.mul_assoc]
            _ = multiBlockProj d i := by rw [h1]; simp
        have hval := congrArg (fun M : Matrix _ _ ℂ ↦ M ⟨i, ⟨0, hd i⟩⟩ ⟨i, ⟨0, hd i⟩⟩) heq
        simp only [multiBlockProj, diagonal_apply_eq, ↓reduceIte] at hval
        by_contra hne; simp [Ne.symm hne] at hval,
      fun j ↦ by
        have h1 : u₀.1 * (u₀⁻¹ : unitaryGroup _ ℂ).1 = 1 := mem_unitaryGroup_iff.mp u₀.2
        have heq : multiBlockProj d (toF (invF j)) = multiBlockProj d j := by
          rw [← multiBlockPermFun_spec hd u (invF j), ← hinv j]
          calc u₀.1 * ((u₀⁻¹ : unitaryGroup _ ℂ).1 * multiBlockProj d j * u₀.1) *
                (u₀⁻¹ : unitaryGroup _ ℂ).1 =
                (u₀.1 * (u₀⁻¹ : unitaryGroup _ ℂ).1) * multiBlockProj d j *
                  (u₀.1 * (u₀⁻¹ : unitaryGroup _ ℂ).1) := by simp only [Matrix.mul_assoc]
            _ = multiBlockProj d j := by rw [h1]; simp
        have hval := congrArg (fun M : Matrix _ _ ℂ ↦ M ⟨j, ⟨0, hd j⟩⟩ ⟨j, ⟨0, hd j⟩⟩) heq
        simp only [multiBlockProj, diagonal_apply_eq, ↓reduceIte] at hval
        by_contra hne; simp [Ne.symm hne] at hval⟩,
     by
       funext i
       have htr := congrArg Matrix.trace (multiBlockPermFun_spec hd u i)
       rw [trace_unitary_conj, trace_multiBlockProj, trace_multiBlockProj] at htr
       exact Nat.cast_injective htr.symm⟩
  map_one' := Subtype.ext (Equiv.ext fun i ↦ multiBlockPermFun_eq_of_conj hd 1 (by simp))
  map_mul' u v := Subtype.ext (Equiv.ext fun i ↦ multiBlockPermFun_eq_of_conj hd (u * v) <| by
    have hu := multiBlockPermFun_spec hd u (multiBlockPermFun hd v i)
    have hv := multiBlockPermFun_spec hd v i
    calc
      ((u * v : Subgroup.normalizer _) : unitaryGroup _ ℂ).1 * multiBlockProj d i *
          (((u * v : Subgroup.normalizer _) : unitaryGroup _ ℂ)⁻¹).1 =
          (u : unitaryGroup _ ℂ).1 *
            ((v : unitaryGroup _ ℂ).1 * multiBlockProj d i * ((v : unitaryGroup _ ℂ)⁻¹).1) *
            ((u : unitaryGroup _ ℂ)⁻¹).1 := by
        simp [Submonoid.coe_mul, Matrix.mul_assoc]
      _ = multiBlockProj d (multiBlockPermFun hd u (multiBlockPermFun hd v i)) := by rw [hv, hu])

private lemma sigma_fin_eq {α : Type*} {d : α → ℕ} {i j : α} (hij : i = j)
    {a : Fin (d i)} {b : Fin (d j)} (hv : (a : ℕ) = b) :
    (⟨i, a⟩ : Σ x, Fin (d x)) = ⟨j, b⟩ := by
  subst hij; congr 1; exact Fin.ext hv

private def sigmaBlockPerm {k : ℕ} {d : Fin k → ℕ} (σ : blockDimPermSubgroup d) :
    Equiv.Perm (Σ i : Fin k, Fin (d i)) where
  toFun x := ⟨(σ : Equiv.Perm (Fin k)) x.1, Fin.cast (congrFun σ.2 x.1).symm x.2⟩
  invFun x :=
    ⟨(σ : Equiv.Perm (Fin k))⁻¹ x.1,
      Fin.cast (congrFun (σ⁻¹).2 x.1).symm x.2⟩
  left_inv := fun ⟨_, _⟩ ↦ sigma_fin_eq (by simp) rfl
  right_inv := fun ⟨_, _⟩ ↦ sigma_fin_eq (by simp) rfl

/-- When every block has positive dimension $d_i > 0$, the Weyl quotient of
$\prod_{i=1}^k \mathrm{U}(d_i)$ in $\mathrm{U}(\Sigma_i \mathrm{Fin}(d_i))$ is canonically
isomorphic to the subgroup of permutations $\sigma \in S_k$ satisfying $d \circ \sigma = d$. -/
noncomputable def unitaryMultiBlockNormalizerQuotientMulEquiv {k : ℕ} (d : Fin k → ℕ)
    (hd : ∀ i, 0 < d i) :
    (unitaryMultiBlock d).normalizerQuotient ≃* blockDimPermSubgroup d := by
  have hker : ∀ g : Subgroup.normalizer
      (unitaryMultiBlock d : Set (unitaryGroup (Σ i : Fin k, Fin (d i)) ℂ)),
      (g : unitaryGroup (Σ i : Fin k, Fin (d i)) ℂ) ∈ unitaryMultiBlock d →
      multiBlockNormalizerToPerm hd g = 1 := by
    rintro g ⟨U, hU⟩
    refine Subtype.ext (Equiv.ext fun i ↦ multiBlockPermFun_eq_of_conj hd g ?_)
    have hcomm : (g : unitaryGroup _ ℂ).1 * multiBlockProj d i =
        multiBlockProj d i * (g : unitaryGroup _ ℂ).1 := by
      rw [← hU, coe_unitaryMultiBlockHom]; ext ⟨j, a⟩ ⟨l, b⟩
      by_cases hjl : j = l
      · subst hjl; simp [multiBlockProj]
      · simp [multiBlockProj, blockDiagonal'_apply_ne _ _ _ hjl]
    let g₀ : unitaryGroup (Σ j : Fin k, Fin (d j)) ℂ := g
    change g₀.1 * multiBlockProj d i * (g₀⁻¹ : unitaryGroup _ ℂ).1 = multiBlockProj d i
    rw [hcomm, Matrix.mul_assoc, show (g₀⁻¹ : unitaryGroup _ ℂ).1 = star g₀.1 from rfl,
      mem_unitaryGroup_iff.mp g₀.2, Matrix.mul_one]
  refine MulEquiv.ofBijective
    (Subgroup.normalizerQuotientLift (unitaryMultiBlock d) (multiBlockNormalizerToPerm hd) hker)
    ⟨?_, ?_⟩
  · rw [Subgroup.normalizerQuotientLift_injective_iff]; intro g
    refine ⟨fun hg1 ↦ mem_unitaryMultiBlock_iff.mpr fun x y hxy ↦ ?_, hker g⟩
    have hspec := multiBlockPermFun_spec hd g y.1
    rw [show multiBlockPermFun hd g y.1 =
      (multiBlockNormalizerToPerm hd g : Equiv.Perm (Fin k)) y.1 from rfl, hg1] at hspec
    let g₀ : unitaryGroup (Σ j : Fin k, Fin (d j)) ℂ := g
    have h1 : (g₀⁻¹ : unitaryGroup _ ℂ).1 * g₀.1 = 1 := mem_unitaryGroup_iff'.mp g₀.2
    have hcomm : g₀.1 * multiBlockProj d y.1 = multiBlockProj d y.1 * g₀.1 := by
      calc g₀.1 * multiBlockProj d y.1
          = g₀.1 * multiBlockProj d y.1 * ((g₀⁻¹ : unitaryGroup _ ℂ).1 * g₀.1) := by
            rw [h1, Matrix.mul_one]
        _ = (g₀.1 * multiBlockProj d y.1 * (g₀⁻¹ : unitaryGroup _ ℂ).1) * g₀.1 := by
            simp only [Matrix.mul_assoc]
        _ = multiBlockProj d y.1 * g₀.1 := by rw [hspec]; simp
    simpa [g₀, multiBlockProj, mul_diagonal, diagonal_mul, hxy] using congrArg
      (fun M : Matrix (Σ m : Fin k, Fin (d m)) (Σ m : Fin k, Fin (d m)) ℂ ↦ M x y) hcomm
  · rw [Subgroup.normalizerQuotientLift_surjective_iff]; intro σ
    let w : unitaryGroup (Σ i : Fin k, Fin (d i)) ℂ := permutationUnitary (sigmaBlockPerm σ)
    have hfst : ∀ x : Σ i : Fin k, Fin (d i),
        ((sigmaBlockPerm σ) x).1 = (σ : Equiv.Perm (Fin k)) x.1 := fun _ ↦ rfl
    have hsfst : ∀ x : Σ i : Fin k, Fin (d i),
        ((sigmaBlockPerm σ).symm x).1 = (σ : Equiv.Perm (Fin k))⁻¹ x.1 := fun _ ↦ rfl
    have hw_norm : w ∈ Subgroup.normalizer
        (unitaryMultiBlock d : Set (unitaryGroup (Σ i : Fin k, Fin (d i)) ℂ)) := by
      rw [Subgroup.mem_normalizer_iff]; intro g
      rw [mem_unitaryMultiBlock_iff, mem_unitaryMultiBlock_iff]
      refine ⟨fun hg x y hxy ↦ ?_, fun hwg x y hxy ↦ ?_⟩
      · rw [Submonoid.coe_mul, Submonoid.coe_mul, coe_conj_permutationUnitary_apply]
        exact hg _ _ fun heq ↦ hxy ((σ : Equiv.Perm (Fin k))⁻¹.injective
          (by simpa [hsfst] using heq))
      · have h := hwg ((sigmaBlockPerm σ) x) ((sigmaBlockPerm σ) y)
          (fun heq ↦ hxy ((σ : Equiv.Perm (Fin k)).injective (by simpa [hfst] using heq)))
        rwa [Submonoid.coe_mul, Submonoid.coe_mul, coe_conj_permutationUnitary_apply,
          Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h
    refine ⟨⟨w, hw_norm⟩, Subtype.ext (Equiv.ext fun i ↦ ?_)⟩
    refine multiBlockPermFun_eq_of_conj hd ⟨w, hw_norm⟩ ?_; ext x y
    rw [coe_conj_permutationUnitary_apply]
    by_cases hxy : x = y
    · subst hxy; simp only [multiBlockProj, diagonal_apply_eq, hsfst]
      change (if (σ : Equiv.Perm (Fin k)).symm x.1 = i then (1 : ℂ) else 0) =
        if x.1 = (σ : Equiv.Perm (Fin k)) i then 1 else 0
      simp only [Equiv.symm_apply_eq]
    · simp [multiBlockProj, Matrix.diagonal_apply_ne _ hxy,
        Matrix.diagonal_apply_ne _ ((sigmaBlockPerm σ).symm.injective.ne hxy)]

/-- For all-unit block sizes $d_i = 1$, the multi-block subgroup $\prod_{i=1}^n \mathrm{U}(1)$ has
Weyl quotient canonically isomorphic to the symmetric group $S_n$. -/
noncomputable def unitaryMultiBlockOnesNormalizerQuotientMulEquiv (n : ℕ) :
    (unitaryMultiBlock (fun _ : Fin n ↦ 1)).normalizerQuotient ≃* Equiv.Perm (Fin n) :=
  (unitaryMultiBlockNormalizerQuotientMulEquiv (fun _ : Fin n ↦ 1) (fun _ ↦ Nat.one_pos)).trans
    ((MulEquiv.subgroupCongr (by ext σ; simp; rfl)).trans Subgroup.topEquiv)

private def unitaryReindexMulEquiv {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) :
    unitaryGroup α ℂ ≃* unitaryGroup β ℂ where
  toFun u := ⟨(u : Matrix α α ℂ).submatrix e.symm e.symm, by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_submatrix,
      submatrix_mul_equiv, ← star_eq_conjTranspose, mem_unitaryGroup_iff.mp u.2,
      submatrix_one_equiv]⟩
  invFun v := ⟨(v : Matrix β β ℂ).submatrix e e, by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_submatrix,
      submatrix_mul_equiv, ← star_eq_conjTranspose, mem_unitaryGroup_iff.mp v.2,
      submatrix_one_equiv]⟩
  left_inv u := by ext i j; simp
  right_inv v := by ext i j; simp
  map_mul' u₁ u₂ := by ext i j; simp [Submonoid.coe_mul, submatrix_mul_equiv]

/-- Specialization of the multi-block normalizer theorem at $d_i = 1$: the diagonal maximal torus
of $\mathrm{U}(n)$ has Weyl quotient isomorphic to $S_n$. -/
noncomputable def diagonalUnitaryTorusNormalizerQuotientMulEquiv (n : ℕ) :
    (TauCeti.unitaryTorus (Fin n)).normalizerQuotient ≃* Equiv.Perm (Fin n) :=
  (Subgroup.normalizerQuotientMapMulEquiv
    (unitaryReindexMulEquiv (Equiv.sigmaUnique (Fin n) (fun _ ↦ Fin 1)))
    (by
      let e := Equiv.sigmaUnique (Fin n) (fun _ ↦ Fin 1)
      ext g
      rw [Subgroup.mem_map, TauCeti.mem_unitaryTorus_iff]
      refine ⟨?_, fun hdiag ↦ ⟨(unitaryReindexMulEquiv e).symm g,
        mem_unitaryMultiBlock_iff.mpr fun x y hxy ↦ hdiag (by simpa [e] using hxy),
        (unitaryReindexMulEquiv e).apply_symm_apply g⟩⟩
      rintro ⟨u, hu, rfl⟩ i j hij
      exact mem_unitaryMultiBlock_iff.mp hu (e.symm i) (e.symm j) fun hf ↦
        hij (e.symm.injective (Sigma.ext hf (heq_of_eq (Subsingleton.elim _ _)))))).symm.trans
    (unitaryMultiBlockOnesNormalizerQuotientMulEquiv n)

end UnitaryBlocks

end Matrix
