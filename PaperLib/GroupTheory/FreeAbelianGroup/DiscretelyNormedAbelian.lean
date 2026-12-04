module

public import Mathlib.Basic.Real.Basic
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.LinearAlgebra.Dimension.Free

import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Basic.Denumerable
import Mathlib.LinearAlgebra.DirectSum.Basis
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Finiteness.Finsupp
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Discretely Normed Abelian Groups, Pontryagin's Criterion, and Lawrence's Theorem

This module develops discrete group norms on abelian groups, pure closures, finite-rank pigeonhole
finiteness, Pontryagin's freeness criterion for countable torsion-free abelian groups, Lawrence's
theorem (1984) that every countable discretely normed abelian group is free over $\mathbb{Z}$,
and positive and sharpness witnesses.

## Main declarations

- `PaperLib.AddCommGroup.IsDiscreteGroupNorm`, `PaperLib.CommGroup.IsDiscreteGroupNorm`,
  `PaperLib.CommGroup.IsDiscreteGroupNorm.toAdditive`: discrete group norms, torsion-freeness,
  and injective pullbacks.
- `PaperLib.AddCommGroup.pureClosure`, `PaperLib.AddCommGroup.isTorsionFree_quotient_pureClosure`,
  `PaperLib.AddCommGroup.IsDiscreteGroupNorm.finite_quotient_of_torsion_extension`,
  `PaperLib.AddCommGroup.IsDiscreteGroupNorm.fg_pureClosure`: pure closures and subcube pigeonhole.
- `PaperLib.AddCommGroup.module_free_of_countable_of_fg_pureClosure`: Pontryagin's freeness
  criterion.
- `PaperLib.AddCommGroup.IsDiscreteGroupNorm.module_free`,
  `PaperLib.CommGroup.IsDiscreteGroupNorm.module_free_additive`,
  `PaperLib.AddCommGroup.exists_basis_nat_of_free_of_countable_of_not_finite`,
  `PaperLib.AddCommGroup.rank_eq_aleph0_of_free_of_countable_of_not_finite`,
  `PaperLib.CommGroup.exists_basis_nat_additive_of_isDiscreteGroupNorm`,
  `PaperLib.CommGroup.rank_additive_eq_aleph0_of_isDiscreteGroupNorm`: Lawrence's theorem.
- `PaperLib.AddCommGroup.isDiscreteGroupNorm_int_abs`,
  `PaperLib.AddCommGroup.isDiscreteGroupNorm_finsupp_int`,
  `PaperLib.AddCommGroup.not_isDiscreteGroupNorm_rat_abs`,
  `PaperLib.AddCommGroup.not_module_free_rat`: positive and sharpness witnesses on
  $\mathbb{Z}$, $\mathbb{N} \to_0 \mathbb{Z}$, and $\mathbb{Q}$.
-/

public section

namespace PaperLib

namespace AddCommGroup

/-! ### 1. Discrete group norms on additive abelian groups -/

/-- A **discrete group norm** on an additive abelian group $A$ is a nonnegative real-valued
function $N : A \to \mathbb{R}$ vanishing only at $0$, satisfying
$N(m \cdot x) = \lvert m \rvert N(x)$ for $m \in \mathbb{Z}$, subadditive, and bounded away from
$0$ by a uniform constant $\varepsilon > 0$ on $A \setminus \{0\}$. -/
structure IsDiscreteGroupNorm {A : Type*} [AddCommGroup A] (N : A → ℝ) : Prop where
  /-- Nonnegativity of the norm. -/
  nonneg : ∀ x, 0 ≤ N x
  /-- Definiteness: the norm vanishes precisely at $0$. -/
  eq_zero_iff : ∀ x, N x = 0 ↔ x = 0
  /-- Absolute homogeneity with respect to integer scalar multiplication. -/
  zsmul_eq : ∀ (m : ℤ) (x : A), N (m • x) = |(m : ℝ)| * N x
  /-- Triangle inequality (subadditivity). -/
  add_le : ∀ x y, N (x + y) ≤ N x + N y
  /-- Discreteness: a uniform strictly positive lower bound on nonzero elements. -/
  exists_pos_le : ∃ ε > 0, ∀ x, x ≠ 0 → ε ≤ N x

namespace IsDiscreteGroupNorm

variable {A : Type*} [AddCommGroup A] {N : A → ℝ}

/-- A discrete group norm vanishes at `0`. -/
theorem map_zero (hN : IsDiscreteGroupNorm N) : N 0 = 0 := (hN.eq_zero_iff 0).mpr rfl

/-- A discrete group norm is invariant under negation. -/
theorem map_neg (hN : IsDiscreteGroupNorm N) (x : A) : N (-x) = N x := by
  simpa using hN.zsmul_eq (-1) x

/-- Natural-number scaling of a discrete group norm: $N(n \cdot x) = n \cdot N(x)$. -/
theorem nsmul_eq (hN : IsDiscreteGroupNorm N) (n : ℕ) (x : A) : N (n • x) = (n : ℝ) * N x := by
  simpa using hN.zsmul_eq (n : ℤ) x

/-- Triangle inequality for subtraction under a discrete group norm. -/
theorem sub_le (hN : IsDiscreteGroupNorm N) (x y : A) : N (x - y) ≤ N x + N y := by
  rw [sub_eq_add_neg]; exact (hN.add_le x (-y)).trans_eq (by rw [hN.map_neg])

/-- Triangle inequality for finite sums under a discrete group norm. -/
theorem sum_le (hN : IsDiscreteGroupNorm N) {ι : Type*} (s : Finset ι) (f : ι → A) :
    N (∑ i ∈ s, f i) ≤ ∑ i ∈ s, N (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hN.map_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (hN.add_le _ _).trans (add_le_add le_rfl ih)

/-- Every discretely normed abelian group is $\mathbb{Z}$-torsion-free. -/
theorem module_isTorsionFree (hN : IsDiscreteGroupNorm N) : Module.IsTorsionFree ℤ A := by
  refine Module.IsTorsionFree.of_smul_eq_zero fun m x hm ↦ ?_
  have hmul : |(m : ℝ)| * N x = 0 := by rw [← hN.zsmul_eq m x, hm, hN.map_zero]
  rcases mul_eq_zero.mp hmul with hm0 | hx0
  · exact Or.inl (Int.cast_eq_zero.mp (abs_eq_zero.mp hm0))
  · exact Or.inr ((hN.eq_zero_iff x).mp hx0)

/-- Every discretely normed abelian group satisfies `IsAddTorsionFree`. -/
theorem isAddTorsionFree (hN : IsDiscreteGroupNorm N) : IsAddTorsionFree A :=
  have := Module.isTorsionFree_int_iff_hasUniqueDiv.mp hN.module_isTorsionFree
  inferInstance

/-- Pullback of a discrete group norm along an injective additive homomorphism. -/
theorem comp_injective {B : Type*} [AddCommGroup B] (hN : IsDiscreteGroupNorm N)
    {f : B →+ A} (hf : Function.Injective f) : IsDiscreteGroupNorm (N ∘ f) where
  nonneg x := hN.nonneg (f x)
  eq_zero_iff x := (hN.eq_zero_iff (f x)).trans (map_eq_zero_iff f hf)
  zsmul_eq m x := by simp only [Function.comp_apply, map_zsmul, hN.zsmul_eq]
  add_le x y := by simp only [Function.comp_apply, map_add, hN.add_le]
  exists_pos_le :=
    let ⟨ε, hε, hle⟩ := hN.exists_pos_le
    ⟨ε, hε, fun x hx ↦ hle (f x) fun h ↦ hx (hf (h.trans (_root_.map_zero f).symm))⟩

end IsDiscreteGroupNorm

end AddCommGroup

namespace CommGroup

/-! ### 2. Discrete group norms on multiplicative commutative groups -/

/-- A **discrete group norm** on a multiplicative commutative group $G$ is a nonnegative
real-valued function $N : G \to \mathbb{R}$ vanishing only at $1$, satisfying
$N(x^m) = \lvert m \rvert N(x)$ for $m \in \mathbb{Z}$, subadditive under multiplication, and
bounded away from $0$ by a uniform constant $\varepsilon > 0$ on $G \setminus \{1\}$. -/
structure IsDiscreteGroupNorm {G : Type*} [CommGroup G] (N : G → ℝ) : Prop where
  /-- Nonnegativity of the norm. -/
  nonneg : ∀ x, 0 ≤ N x
  /-- Definiteness: the norm vanishes precisely at $1$. -/
  eq_one_iff : ∀ x, N x = 0 ↔ x = 1
  /-- Absolute homogeneity with respect to integer powers. -/
  zpow_eq : ∀ (m : ℤ) (x : G), N (x ^ m) = |(m : ℝ)| * N x
  /-- Subadditivity under multiplication. -/
  mul_le : ∀ x y, N (x * y) ≤ N x + N y
  /-- Discreteness: a uniform strictly positive lower bound on non-identity elements. -/
  exists_pos_le : ∃ ε > 0, ∀ x, x ≠ 1 → ε ≤ N x

namespace IsDiscreteGroupNorm

variable {G : Type*} [CommGroup G] {N : G → ℝ}

/-- Transfer of a multiplicative discrete group norm on `G` to an additive discrete group norm on
`Additive G`. -/
theorem toAdditive (hN : IsDiscreteGroupNorm N) :
    AddCommGroup.IsDiscreteGroupNorm (fun x : Additive G ↦ N x.toMul) where
  nonneg x := hN.nonneg x.toMul
  eq_zero_iff x := (hN.eq_one_iff x.toMul).trans toMul_eq_one
  zsmul_eq m x := by simp only [toMul_zsmul, hN.zpow_eq]
  add_le x y := hN.mul_le x.toMul y.toMul
  exists_pos_le := by
    obtain ⟨ε, hε, hle⟩ := hN.exists_pos_le
    exact ⟨ε, hε, fun x hx ↦ hle x.toMul (mt toMul_eq_one.mp hx)⟩

/-- A multiplicative discrete group norm vanishes at `1`. -/
theorem map_one (hN : IsDiscreteGroupNorm N) : N 1 = 0 := (hN.eq_one_iff 1).mpr rfl

/-- A multiplicative discrete group norm is invariant under inversion. -/
theorem map_inv (hN : IsDiscreteGroupNorm N) (x : G) : N x⁻¹ = N x := by
  simpa using hN.zpow_eq (-1) x

/-- Natural-number power scaling of a multiplicative discrete group norm. -/
theorem npow_eq (hN : IsDiscreteGroupNorm N) (n : ℕ) (x : G) : N (x ^ n) = (n : ℝ) * N x := by
  simpa using hN.zpow_eq (n : ℤ) x

/-- Triangle inequality for division under a multiplicative discrete group norm. -/
theorem div_le (hN : IsDiscreteGroupNorm N) (x y : G) : N (x / y) ≤ N x + N y := by
  rw [div_eq_mul_inv]; exact (hN.mul_le x y⁻¹).trans_eq (by rw [hN.map_inv])

/-- Every discretely normed multiplicative commutative group satisfies `IsMulTorsionFree`. -/
theorem isMulTorsionFree (hN : IsDiscreteGroupNorm N) : IsMulTorsionFree G := by
  have := hN.toAdditive.isAddTorsionFree
  exact ⟨fun n hn a b _ hab ↦
    Additive.ofMul.injective (eq_of_nsmul_eq_nsmul_of_addCommute hn (AddCommute.all _ _) hab)⟩

/-- Pullback of a multiplicative discrete group norm along an injective group homomorphism. -/
theorem comp_injective {H : Type*} [CommGroup H] (hN : IsDiscreteGroupNorm N)
    {f : H →* G} (hf : Function.Injective f) : IsDiscreteGroupNorm (N ∘ f) where
  nonneg x := hN.nonneg (f x)
  eq_one_iff x := (hN.eq_one_iff (f x)).trans (map_eq_one_iff f hf)
  zpow_eq m x := by simp only [Function.comp_apply, map_zpow, hN.zpow_eq]
  mul_le x y := by simp only [Function.comp_apply, map_mul, hN.mul_le]
  exists_pos_le :=
    let ⟨ε, hε, hle⟩ := hN.exists_pos_le
    ⟨ε, hε, fun x hx ↦ hle (f x) fun h ↦ hx (hf (h.trans (_root_.map_one f).symm))⟩

end IsDiscreteGroupNorm

end CommGroup

namespace AddCommGroup

/-! ### 3. Pure closure and finite-rank pigeonhole finiteness -/

section PureClosure

variable {A : Type*} [AddCommGroup A]

/-- The **pure closure** (saturation) of a $\mathbb{Z}$-submodule $M \le A$:
$\{x \in A \mid \exists m \in \mathbb{N},\; 0 < m \wedge m \cdot x \in M\}$. -/
def pureClosure (M : Submodule ℤ A) : Submodule ℤ A where
  carrier := {x : A | ∃ m : ℕ, 0 < m ∧ m • x ∈ M}
  zero_mem' := ⟨1, one_pos, by simp⟩
  add_mem' := by
    rintro x y ⟨m₁, hm₁, hx⟩ ⟨m₂, hm₂, hy⟩
    refine ⟨m₁ * m₂, Nat.mul_pos hm₁ hm₂, ?_⟩
    have hmul : (m₁ * m₂) • (x + y) = m₂ • (m₁ • x) + m₁ • (m₂ • y) := by
      rw [nsmul_add]; nth_rw 1 [mul_comm m₁ m₂]; rw [mul_nsmul', mul_nsmul']
    exact hmul ▸ M.add_mem (M.nsmul_mem hx m₂) (M.nsmul_mem hy m₁)
  smul_mem' := by
    rintro c x ⟨m, hm, hx⟩
    refine ⟨m, hm, ?_⟩
    rw [← natCast_zsmul, smul_comm (m : ℤ) c x, natCast_zsmul]
    exact M.smul_mem c hx

/-- Definitional carrier equality for `PaperLib.AddCommGroup.pureClosure`. -/
theorem pureClosure_def (M : Submodule ℤ A) :
    (pureClosure M : Set A) = {x : A | ∃ m : ℕ, 0 < m ∧ m • x ∈ M} := by rfl

/-- Membership characterization for `PaperLib.AddCommGroup.pureClosure`. -/
@[grind =]
theorem mem_pureClosure_iff {M : Submodule ℤ A} {x : A} :
    x ∈ pureClosure M ↔ ∃ m : ℕ, 0 < m ∧ m • x ∈ M := by rfl

/-- Every submodule is contained in its pure closure. -/
theorem le_pureClosure (M : Submodule ℤ A) : M ≤ pureClosure M :=
  fun _ hx ↦ ⟨1, one_pos, by simpa using hx⟩

/-- Pure closure is monotone with respect to submodule inclusion. -/
theorem pureClosure_mono {M₁ M₂ : Submodule ℤ A} (h : M₁ ≤ M₂) :
    pureClosure M₁ ≤ pureClosure M₂ :=
  fun _ ⟨m, hm, hx⟩ ↦ ⟨m, hm, h hx⟩

/-- In a $\mathbb{Z}$-torsion-free abelian group, the pure closure of `⊥` is `⊥`. -/
@[simp]
theorem pureClosure_bot_eq_bot [Module.IsTorsionFree ℤ A] :
    pureClosure (⊥ : Submodule ℤ A) = ⊥ := by
  refine le_antisymm ?_ bot_le
  intro x ⟨m, hm, hx⟩
  rw [Submodule.mem_bot, ← natCast_zsmul, smul_eq_zero] at hx
  rcases hx with hm0 | rfl
  · exact absurd (Int.ofNat.inj hm0) hm.ne'
  · rfl

/-- Pure closure is idempotent: `pureClosure (pureClosure M) = pureClosure M`. -/
@[simp]
theorem pureClosure_idempotent (M : Submodule ℤ A) :
    pureClosure (pureClosure M) = pureClosure M := by
  refine le_antisymm ?_ (le_pureClosure _)
  rintro x ⟨m, hm, k, hk, hkx⟩
  refine ⟨k * m, Nat.mul_pos hk hm, ?_⟩
  rwa [mul_nsmul']

private theorem mem_pureClosure_of_zsmul_mem {M : Submodule ℤ A} {c : ℤ} {x : A}
    (hc : c ≠ 0) (hcx : c • x ∈ pureClosure M) : x ∈ pureClosure M := by
  have hnat : c.natAbs • x ∈ pureClosure M := by
    rcases Int.natAbs_eq c with hc_eq | hc_eq
    · rwa [← natCast_zsmul, ← hc_eq]
    · have hneg : (c.natAbs : ℤ) • x = -(c • x) := by conv_rhs => rw [hc_eq, neg_smul, neg_neg]
      rw [← natCast_zsmul, hneg]
      exact (pureClosure M).neg_mem hcx
  rw [← pureClosure_idempotent M]
  exact ⟨c.natAbs, Int.natAbs_pos.mpr hc, hnat⟩

/-- The quotient of any abelian group by the pure closure of a submodule is $\mathbb{Z}$-torsion-
free. -/
theorem isTorsionFree_quotient_pureClosure (M : Submodule ℤ A) :
    Module.IsTorsionFree ℤ (A ⧸ pureClosure M) := by
  refine Module.IsTorsionFree.of_smul_eq_zero fun c q hcq ↦ ?_
  by_cases hc : c = 0
  · exact Or.inl hc
  · right
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hcq
    exact (Submodule.Quotient.mk_eq_zero _).mpr (mem_pureClosure_of_zsmul_mem hc hcq)

end PureClosure

section FiniteRankPigeonhole

private lemma torsion_extension_coset_rep {A : Type*} [AddCommGroup A] {F B : Submodule ℤ A}
    (hFB : F ≤ B) {r : ℕ} {b : Fin r → A} (hb : Submodule.span ℤ (Set.range b) = F)
    (htor : ∀ x ∈ B, ∃ m : ℕ, 0 < m ∧ m • x ∈ F) (q : B ⧸ F.comap B.subtype) :
    ∃ (x' : B) (m : ℕ) (u : Fin r → ℕ),
      (F.comap B.subtype).mkQ x' = q ∧ 0 < m ∧ (∀ i, u i < m) ∧
        (m : ℤ) • (x' : A) = ∑ i, (u i : ℤ) • b i := by
  have hb_mem : ∀ i, b i ∈ F := fun i ↦ hb ▸ Submodule.subset_span (Set.mem_range_self i)
  obtain ⟨x₀, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  obtain ⟨m, hm, hm_mem⟩ := htor x₀.1 x₀.2
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp (hb.symm ▸ hm_mem)
  let yA : A := ∑ i, (c i / (m : ℤ)) • b i
  have hyF : yA ∈ F := F.sum_mem fun i _ ↦ F.smul_mem _ (hb_mem i)
  let x' : B := x₀ - ⟨yA, hFB hyF⟩
  have hmk : (F.comap B.subtype).mkQ x' = (F.comap B.subtype).mkQ x₀ := by
    rw [map_sub, sub_eq_self, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact hyF
  refine ⟨x', m, fun i ↦ (c i % (m : ℤ)).toNat, hmk, hm, fun i ↦ ?_, ?_⟩
  · have hm_pos : (0 : ℤ) < (m : ℤ) := Int.natCast_pos.mpr hm
    exact Int.ofNat_lt.mp <|
      (Int.toNat_of_nonneg (Int.emod_nonneg _ hm_pos.ne')).symm ▸ Int.emod_lt_of_pos _ hm_pos
  · have hm_ne : (m : ℤ) ≠ 0 := Int.ofNat_ne_zero.mpr hm.ne'
    have hx'A : (x' : A) = (x₀ : A) - yA := rfl
    rw [hx'A, smul_sub, natCast_zsmul, ← hc, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_smul, ← sub_smul, Int.toNat_of_nonneg (Int.emod_nonneg _ hm_ne)]
    congr 1
    linarith [Int.mul_ediv_add_emod (c i) (m : ℤ)]

private lemma pigeonhole_bucket_bound {m₁ m₂ u₁ u₂ K : ℕ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hK : 0 < K) (hb : (u₁ * K) / m₁ = (u₂ * K) / m₂) :
    |((m₂ : ℤ) * (u₁ : ℤ) - (m₁ : ℤ) * (u₂ : ℤ) : ℝ)| ≤ (m₁ : ℝ) * (m₂ : ℝ) / (K : ℝ) := by
  set c : ℕ := (u₁ * K) / m₁
  have hm₁_r : (0 : ℝ) < m₁ := Nat.cast_pos.mpr hm₁
  have hm₂_r : (0 : ℝ) < m₂ := Nat.cast_pos.mpr hm₂
  have hK_r : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have h1_lo : (c : ℝ) * m₁ ≤ (u₁ : ℝ) * K := by exact_mod_cast Nat.div_mul_le_self _ _
  have h1_hi : (u₁ : ℝ) * K < ((c : ℝ) + 1) * m₁ := by
    exact_mod_cast (Nat.lt_mul_div_succ (u₁ * K) hm₁).trans_eq (mul_comm _ _)
  have h2_lo : (c : ℝ) * m₂ ≤ (u₂ : ℝ) * K := by
    rw [show c = (u₂ * K) / m₂ from hb]; exact_mod_cast Nat.div_mul_le_self _ _
  have h2_hi : (u₂ : ℝ) * K < ((c : ℝ) + 1) * m₂ := by
    rw [show c = (u₂ * K) / m₂ from hb]
    exact_mod_cast (Nat.lt_mul_div_succ (u₂ * K) hm₂).trans_eq (mul_comm _ _)
  have habs : |((m₂ : ℤ) * (u₁ : ℤ) - (m₁ : ℤ) * (u₂ : ℤ) : ℝ)| * K < m₁ * m₂ := by
    push_cast
    rw [← abs_of_pos hK_r, ← abs_mul, abs_lt]
    constructor <;> nlinarith
  exact (le_div_iff₀ hK_r).mpr habs.le

/-- **Lawrence's subcube pigeonhole lemma.** Let $N$ be a discrete group norm on an additive
abelian group $A$, and let $F \le B \le A$ be $\mathbb{Z}$-submodules such that $F$ is finitely
generated and $B / F$ is torsion ($\forall x \in B,\; \exists m > 0,\; m \cdot x \in F$). Then
$B / F$ is finite. -/
theorem IsDiscreteGroupNorm.finite_quotient_of_torsion_extension {A : Type*} [AddCommGroup A]
    {N : A → ℝ} (hN : IsDiscreteGroupNorm N) {F B : Submodule ℤ A} (hFB : F ≤ B) (hF : F.FG)
    (htor : ∀ x ∈ B, ∃ m : ℕ, 0 < m ∧ m • x ∈ F) :
    Finite (B ⧸ F.comap B.subtype) := by
  classical
  obtain ⟨r, b, hb⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hF
  obtain ⟨ε, hε_pos, hε_le⟩ := hN.exists_pos_le
  let S : ℝ := ∑ i : Fin r, N (b i)
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ hN.nonneg (b i)
  let K : ℕ := Nat.ceil (2 * S / ε) + 1
  have hK_pos : 0 < K := Nat.succ_pos _
  have hK_gt : 2 * S / ε < (K : ℝ) := by
    have hceil : 2 * S / ε ≤ (Nat.ceil (2 * S / ε) : ℝ) := Nat.le_ceil _
    push_cast [K]; linarith
  choose x' m u hq hm hu hsum using torsion_extension_coset_rep hFB hb htor
  let bucket : (B ⧸ F.comap B.subtype) → (Fin r → Fin K) := fun q i ↦
    ⟨(u q i * K) / m q, Nat.div_lt_of_lt_mul (Nat.mul_lt_mul_of_pos_right (hu q i) hK_pos)⟩
  refine Finite.of_injective bucket fun q₁ q₂ hbuck ↦ ?_
  by_contra hqne
  have hd_ne : (x' q₁ : A) - (x' q₂ : A) ≠ 0 := fun h0 ↦
    hqne (by rw [← hq q₁, ← hq q₂, Subtype.ext (sub_eq_zero.mp h0)])
  have hm₁ : (0 : ℝ) < m q₁ := Nat.cast_pos.mpr (hm q₁)
  have hm₂ : (0 : ℝ) < m q₂ := Nat.cast_pos.mpr (hm q₂)
  have hK_real : (0 : ℝ) < K := Nat.cast_pos.mpr hK_pos
  have hsmul_eq :
      ((m q₁ : ℤ) * (m q₂ : ℤ)) • ((x' q₁ : A) - (x' q₂ : A)) =
        ∑ i : Fin r, ((m q₂ : ℤ) * (u q₁ i : ℤ) - (m q₁ : ℤ) * (u q₂ i : ℤ)) • b i := by
    rw [smul_sub]
    nth_rw 1 [mul_comm (m q₁ : ℤ) (m q₂ : ℤ)]
    rw [mul_smul, hsum q₁, mul_smul, hsum q₂, Finset.smul_sum, Finset.smul_sum,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul, smul_smul, sub_smul]
  have hnorm_rhs :
      N (((m q₁ : ℤ) * (m q₂ : ℤ)) • ((x' q₁ : A) - (x' q₂ : A))) ≤
        (m q₁ : ℝ) * (m q₂ : ℝ) / (K : ℝ) * S := by
    rw [hsmul_eq]
    refine (hN.sum_le Finset.univ _).trans ?_
    calc
      ∑ i : Fin r, N (((m q₂ : ℤ) * (u q₁ i : ℤ) - (m q₁ : ℤ) * (u q₂ i : ℤ)) • b i)
          = ∑ i : Fin r,
              |((m q₂ : ℤ) * (u q₁ i : ℤ) - (m q₁ : ℤ) * (u q₂ i : ℤ) : ℝ)| * N (b i) := by
            exact Finset.sum_congr rfl fun i _ ↦ by rw [hN.zsmul_eq]; push_cast; rfl
      _ ≤ ∑ i : Fin r, ((m q₁ : ℝ) * (m q₂ : ℝ) / (K : ℝ)) * N (b i) :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
              (pigeonhole_bucket_bound (hm q₁) (hm q₂) hK_pos
                (congrArg (fun f : Fin r → Fin K ↦ (f i).val) hbuck))
              (hN.nonneg _)
      _ = (m q₁ : ℝ) * (m q₂ : ℝ) / (K : ℝ) * S := by rw [← Finset.mul_sum]
  have hbound : (m q₁ : ℝ) * m q₂ * ε ≤ (m q₁ : ℝ) * m q₂ * (S / K) := by
    calc (m q₁ : ℝ) * m q₂ * ε
        ≤ (m q₁ : ℝ) * m q₂ * N ((x' q₁ : A) - (x' q₂ : A)) :=
          mul_le_mul_of_nonneg_left (hε_le _ hd_ne) (mul_pos hm₁ hm₂).le
      _ = N (((m q₁ : ℤ) * m q₂) • ((x' q₁ : A) - (x' q₂ : A))) := by
          rw [hN.zsmul_eq, Int.cast_mul, Int.cast_natCast, Int.cast_natCast,
            abs_of_pos (mul_pos hm₁ hm₂)]
      _ ≤ (m q₁ : ℝ) * m q₂ / K * S := hnorm_rhs
      _ = (m q₁ : ℝ) * m q₂ * (S / K) := by ring
  have hεK_le : ε * K ≤ S :=
    (le_div_iff₀ hK_real).mp (le_of_mul_le_mul_left hbound (mul_pos hm₁ hm₂))
  have htwoS : 2 * S < ε * K := (div_lt_iff₀' hε_pos).mp hK_gt
  linarith

/-- Any torsion extension $B$ of a finitely generated subgroup $F$ in a discretely normed abelian
group is finitely generated. -/
theorem IsDiscreteGroupNorm.fg_of_torsion_extension {A : Type*} [AddCommGroup A]
    {N : A → ℝ} (hN : IsDiscreteGroupNorm N) {F B : Submodule ℤ A} (hFB : F ≤ B) (hF : F.FG)
    (htor : ∀ x ∈ B, ∃ m : ℕ, 0 < m ∧ m • x ∈ F) : B.FG := by
  have : Finite (B ⧸ F.comap B.subtype) := hN.finite_quotient_of_torsion_extension hFB hF htor
  have : Module.Finite ℤ (F.comap B.subtype) := Module.Finite.iff_fg.mpr <|
    Submodule.fg_of_fg_map_injective B.subtype Subtype.val_injective
      (by rwa [Submodule.map_comap_subtype, inf_of_le_right hFB])
  have : Module.Finite ℤ (B ⧸ F.comap B.subtype) := Module.Finite.of_finite
  have : Module.Finite ℤ B := Module.Finite.of_submodule_quotient (F.comap B.subtype)
  exact Module.Finite.iff_fg.mp inferInstance

/-- In a discretely normed abelian group, the pure closure of any finitely generated submodule is
finitely generated. -/
theorem IsDiscreteGroupNorm.fg_pureClosure {A : Type*} [AddCommGroup A]
    {N : A → ℝ} (hN : IsDiscreteGroupNorm N) {M : Submodule ℤ A} (hM : M.FG) :
    (pureClosure M).FG :=
  hN.fg_of_torsion_extension (le_pureClosure M) hM fun _ hx ↦ mem_pureClosure_iff.mp hx

end FiniteRankPigeonhole

/-! ### 4. Pontryagin's freeness criterion and Lawrence's theorem -/

section PontryaginAndLawrence

private lemma split_pure_step {A : Type*} [AddCommGroup A] {P₁ P₂ : Submodule ℤ A}
    (hP₁_pure : pureClosure P₁ = P₁) (hP₁₂ : P₁ ≤ P₂) (hP₂_fg : P₂.FG) :
    ∃ Q : Submodule ℤ A,
      Q ≤ P₂ ∧ P₁ ⊔ Q = P₂ ∧ Disjoint P₁ Q ∧ Module.Free ℤ Q := by
  let P_sub : Submodule ℤ P₂ := P₁.comap P₂.subtype
  have : Module.Finite ℤ P₂ := Module.Finite.iff_fg.mpr hP₂_fg
  have : Module.Finite ℤ (P₂ ⧸ P_sub) := inferInstance
  have : Module.IsTorsionFree ℤ (P₂ ⧸ P_sub) := by
    refine Module.IsTorsionFree.of_smul_eq_zero fun c q hcq ↦ ?_
    by_cases hc : c = 0
    · exact Or.inl hc
    · right; obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective P_sub q
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hcq
      have hx : (x : A) ∈ P₁ := hP₁_pure ▸ mem_pureClosure_of_zsmul_mem hc (hP₁_pure.symm ▸ hcq)
      exact (Submodule.Quotient.mk_eq_zero P_sub).mpr hx
  have : Module.Free ℤ (P₂ ⧸ P_sub) := Module.free_of_finite_type_torsion_free'
  have : Module.Projective ℤ (P₂ ⧸ P_sub) := Module.Projective.of_free
  obtain ⟨s, hs⟩ := P_sub.mkQ.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (Submodule.mkQ_surjective P_sub))
  let Q : Submodule ℤ A := (LinearMap.range s).map P₂.subtype
  have hQP₂ : Q ≤ P₂ := P₂.map_subtype_le _
  have hsup : P₁ ⊔ Q = P₂ := by
    refine le_antisymm (sup_le hP₁₂ hQP₂) fun x hx ↦ ?_
    let x' : P₂ := ⟨x, hx⟩; let y' : P₂ := s (P_sub.mkQ x')
    have hxy : x' - y' ∈ P_sub := by
      rw [← Submodule.ker_mkQ P_sub, LinearMap.mem_ker, map_sub,
        show P_sub.mkQ y' = P_sub.mkQ x' from DFunLike.congr_fun hs (P_sub.mkQ x'), sub_self]
    rw [show x = (x' - y' : A) + (y' : A) by simp [x']]
    exact Submodule.add_mem_sup hxy ⟨y', ⟨P_sub.mkQ x', rfl⟩, rfl⟩
  have hdisj : Disjoint P₁ Q := by
    rw [Submodule.disjoint_def]
    intro x hx₁ hxQ
    obtain ⟨y', ⟨q, hqy⟩, hyx⟩ := hxQ
    have hq0 : q = 0 := by
      have hyP : y' ∈ P_sub := by change (y' : A) ∈ P₁; rw [← Submodule.coe_subtype, hyx]; exact hx₁
      have hmk0 : P_sub.mkQ y' = 0 := (Submodule.Quotient.mk_eq_zero P_sub).mpr hyP
      calc q = P_sub.mkQ (s q) := (DFunLike.congr_fun hs q).symm
        _ = P_sub.mkQ y' := by rw [hqy]
        _ = 0 := hmk0
    rw [← hyx, Submodule.coe_subtype, ← hqy, hq0, map_zero, P₂.coe_zero]
  have hs_inj : Function.Injective (P₂.subtype ∘ₗ s) := by
    refine Subtype.val_injective.comp fun q₁ q₂ h ↦ ?_
    have hs' : ∀ q, P_sub.mkQ (s q) = q := DFunLike.congr_fun hs
    simpa [hs'] using congrArg P_sub.mkQ h
  let e : (P₂ ⧸ P_sub) ≃ₗ[ℤ] Q :=
    (LinearEquiv.ofInjective (P₂.subtype ∘ₗ s) hs_inj).trans
      (LinearEquiv.ofEq _ Q (LinearMap.range_comp s P₂.subtype))
  exact ⟨Q, hQP₂, hsup, hdisj, Module.Free.of_equiv e⟩

/-- **Pontryagin's freeness criterion.** Let $A$ be a countable $\mathbb{Z}$-torsion-free abelian
group. If every finitely generated submodule of $A$ has a finitely generated pure closure, then $A$
is a free $\mathbb{Z}$-module. -/
theorem module_free_of_countable_of_fg_pureClosure {A : Type*} [AddCommGroup A] [Countable A]
    [Module.IsTorsionFree ℤ A] (hpure : ∀ M : Submodule ℤ A, M.FG → (pureClosure M).FG) :
    Module.Free ℤ A := by
  classical
  obtain ⟨a, ha⟩ := exists_surjective_nat A
  let P : ℕ → Submodule ℤ A := fun n ↦ pureClosure (Submodule.span ℤ (a '' {k | k < n}))
  have hP_fg : ∀ n, (P n).FG := fun n ↦ hpure _ (Submodule.fg_span ((Set.finite_lt_nat n).image a))
  have hP_mono : Monotone P := fun m n hmn ↦
    pureClosure_mono (Submodule.span_mono (Set.image_mono fun _ hk ↦ lt_of_lt_of_le hk hmn))
  have hP0 : P 0 = ⊥ := by simp [P]
  have hP_top : ⨆ n, P n = ⊤ := eq_top_iff.mpr fun x _ ↦ by
    obtain ⟨k, rfl⟩ := ha x
    exact Submodule.mem_iSup_of_mem (k + 1)
      (le_pureClosure _ (Submodule.subset_span ⟨k, Nat.lt_succ_self k, rfl⟩))
  choose Q hQP hsup hdisj hQfree using fun n ↦
    split_pure_step (pureClosure_idempotent _) (hP_mono (Nat.le_succ n)) (hP_fg (n + 1))
  have hP_le_supQ : ∀ n, P n ≤ ⨆ k, Q k := fun n ↦ by
    induction n with
    | zero => rw [hP0]; exact bot_le
    | succ n ih => rw [← hsup n]; exact sup_le ih (le_iSup Q n)
  have hQ_top : ⨆ n, Q n = ⊤ := eq_top_iff.mpr (hP_top ▸ iSup_le hP_le_supQ)
  have hQ_indep : iSupIndep Q := by
    rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
    have hstrong : ∀ N (s : Finset ℕ) (v : ℕ → A),
        (∀ i ∈ s, i < N) → (∀ i ∈ s, v i ∈ Q i) → (∑ i ∈ s, v i = 0) →
          ∀ i ∈ s, v i = 0 := by
      intro N
      induction N with
      | zero => intro s _ hs _ _ i hi; exact absurd (hs i hi) (Nat.not_lt_zero i)
      | succ N ih =>
        intro s v hs_lt hv hsum
        by_cases hN : N ∈ s
        · have hlt_erase : ∀ i ∈ s.erase N, i < N := fun i hi ↦
            lt_of_le_of_ne (Nat.lt_succ_iff.mp (hs_lt i (Finset.mem_of_mem_erase hi)))
              (Finset.ne_of_mem_erase hi)
          have hsum_split : v N + ∑ i ∈ s.erase N, v i = 0 := by rwa [Finset.add_sum_erase s v hN]
          have hmem_erase : (∑ i ∈ s.erase N, v i) ∈ P N := (P N).sum_mem fun i hi ↦
            hP_mono (Nat.succ_le_of_lt (hlt_erase i hi)) (hQP i (hv i (Finset.mem_of_mem_erase hi)))
          have hvN_zero : v N = 0 := (Submodule.disjoint_def.mp (hdisj N)) _
            ((eq_neg_of_add_eq_zero_left hsum_split) ▸ (P N).neg_mem hmem_erase) (hv N hN)
          have ih_res := ih (s.erase N) v hlt_erase
            (fun i hi ↦ hv i (Finset.mem_of_mem_erase hi)) (by simpa [hvN_zero] using hsum_split)
          intro i hi
          rcases eq_or_ne i N with rfl | hne
          · exact hvN_zero
          · exact ih_res i (Finset.mem_erase.mpr ⟨hne, hi⟩)
        · exact ih s v (fun i hi ↦ lt_of_le_of_ne (Nat.lt_succ_iff.mp (hs_lt i hi))
            (fun heq ↦ hN (heq ▸ hi))) hv hsum
    intro s v hv hsum i hi
    exact hstrong (s.sup id + 1) s v (fun j hj ↦ Nat.lt_succ_of_le (Finset.le_sup (f := id) hj))
      hv hsum i hi
  have hds : DirectSum.IsInternal Q :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hQ_indep hQ_top
  have : ∀ n, Module.Free ℤ (Q n) := hQfree
  exact Module.Free.of_equiv (LinearEquiv.ofBijective (DirectSum.coeLinearMap Q) hds)

/-- **Lawrence's theorem (1984).** Every countable additive abelian group admitting a discrete
group norm is a free $\mathbb{Z}$-module. -/
theorem IsDiscreteGroupNorm.module_free {A : Type*} [AddCommGroup A] [Countable A]
    {N : A → ℝ} (hN : IsDiscreteGroupNorm N) : Module.Free ℤ A :=
  have := hN.module_isTorsionFree
  module_free_of_countable_of_fg_pureClosure fun _ hM ↦ hN.fg_pureClosure hM

/-- A countable non-finitely-generated free abelian group admits an $\mathbb{N}$-indexed basis
over $\mathbb{Z}$. -/
theorem exists_basis_nat_of_free_of_countable_of_not_finite {A : Type*} [AddCommGroup A]
    [Countable A] [Module.Free ℤ A] (hfg : ¬ Module.Finite ℤ A) :
    Nonempty (Module.Basis ℕ ℤ A) := by
  let b := Module.Free.chooseBasis ℤ A
  have : Infinite (Module.Free.ChooseBasisIndex ℤ A) :=
    not_finite_iff_infinite.mp fun hfin ↦ hfg (Module.Finite.of_basis b)
  have : Countable (Module.Free.ChooseBasisIndex ℤ A) :=
    Function.Injective.countable b.injective
  obtain ⟨e⟩ := nonempty_equiv_of_countable (α := Module.Free.ChooseBasisIndex ℤ A) (β := ℕ)
  exact ⟨b.reindex e⟩

/-- A countable non-finitely-generated free abelian group has $\mathbb{Z}$-rank equal to
$\aleph_0$. -/
theorem rank_eq_aleph0_of_free_of_countable_of_not_finite {A : Type*} [AddCommGroup A]
    [Countable A] [Module.Free ℤ A] (hfg : ¬ Module.Finite ℤ A) :
    Module.rank ℤ A = Cardinal.aleph0 := by
  obtain ⟨b⟩ := exists_basis_nat_of_free_of_countable_of_not_finite hfg
  rw [← Cardinal.lift_uzero (Module.rank ℤ A), ← b.mk_eq_rank, Cardinal.mk_nat,
    Cardinal.lift_aleph0]

end PontryaginAndLawrence

end AddCommGroup

namespace CommGroup

section LawrenceCommGroup

private lemma not_module_finite_additive {G : Type*} [CommGroup G] (hfg : ¬ Group.FG G) :
    ¬ Module.Finite ℤ (Additive G) :=
  fun hfin ↦ hfg (GroupFG.iff_add_fg.mpr (Module.Finite.iff_addGroup_fg.mp hfin))

/-- **Lawrence's theorem (1984, multiplicative version).** For any countable commutative group $G$
admitting a discrete group norm, `Additive G` is a free $\mathbb{Z}$-module. -/
theorem IsDiscreteGroupNorm.module_free_additive {G : Type*} [CommGroup G] [Countable G]
    {N : G → ℝ} (hN : IsDiscreteGroupNorm N) : Module.Free ℤ (Additive G) :=
  have : Countable (Additive G) := Function.Injective.countable Additive.toMul.injective
  hN.toAdditive.module_free

/-- If a countable commutative group $G$ admits a discrete group norm and is not finitely generated,
then `Additive G` admits an $\mathbb{N}$-indexed $\mathbb{Z}$-basis. -/
theorem exists_basis_nat_additive_of_isDiscreteGroupNorm {G : Type*} [CommGroup G] [Countable G]
    {N : G → ℝ} (hN : IsDiscreteGroupNorm N) (hfg : ¬ Group.FG G) :
    Nonempty (Module.Basis ℕ ℤ (Additive G)) :=
  have : Countable (Additive G) := Function.Injective.countable Additive.toMul.injective
  have : Module.Free ℤ (Additive G) := hN.module_free_additive
  AddCommGroup.exists_basis_nat_of_free_of_countable_of_not_finite (not_module_finite_additive hfg)

/-- If a countable commutative group $G$ admits a discrete group norm and is not finitely generated,
then `Additive G` has $\mathbb{Z}$-rank $\aleph_0$. -/
theorem rank_additive_eq_aleph0_of_isDiscreteGroupNorm {G : Type*} [CommGroup G] [Countable G]
    {N : G → ℝ} (hN : IsDiscreteGroupNorm N) (hfg : ¬ Group.FG G) :
    Module.rank ℤ (Additive G) = Cardinal.aleph0 :=
  have : Countable (Additive G) := Function.Injective.countable Additive.toMul.injective
  have : Module.Free ℤ (Additive G) := hN.module_free_additive
  AddCommGroup.rank_eq_aleph0_of_free_of_countable_of_not_finite (not_module_finite_additive hfg)

end LawrenceCommGroup

end CommGroup

namespace AddCommGroup

/-! ### 5. Concrete positive and sharpness witnesses -/

section Witnesses

/-- The standard absolute value $n \mapsto \lvert n \rvert$ is a discrete group norm on
$\mathbb{Z}$. -/
theorem isDiscreteGroupNorm_int_abs : IsDiscreteGroupNorm (fun n : ℤ ↦ |(n : ℝ)|) where
  nonneg n := abs_nonneg (n : ℝ)
  eq_zero_iff n := by simp
  zsmul_eq m n := by simp [abs_mul]
  add_le m n := by simp [abs_add_le]
  exists_pos_le := ⟨1, one_pos, fun n hn ↦ by exact_mod_cast Int.one_le_abs hn⟩

/-- The $\ell^1$ norm $f \mapsto \sum_{i \in \mathrm{supp}(f)} \lvert f(i) \rvert$ is a discrete
group norm on the countably infinite-rank free abelian group $\mathbb{N} \to_0 \mathbb{Z}$. -/
theorem isDiscreteGroupNorm_finsupp_int :
    IsDiscreteGroupNorm (fun f : ℕ →₀ ℤ ↦ ∑ i ∈ f.support, |(f i : ℝ)|) where
  nonneg f := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
  eq_zero_iff f := by
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ abs_nonneg _)]
    refine ⟨fun h ↦ Finsupp.ext fun i ↦ ?_, fun h ↦ by simp [h]⟩
    by_cases hi : f i = 0
    · exact hi
    · simpa using h i (Finsupp.mem_support_iff.mpr hi)
  zsmul_eq m f := by
    by_cases hm : m = 0
    · simp [hm]
    · have hsupp : (m • f).support = f.support := by ext i; simp [Finsupp.mem_support_iff, hm]
      rw [hsupp, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [abs_mul]
  add_le f g := by
    classical
    let U := f.support ∪ g.support
    rw [Finset.sum_subset (s₂ := U) Finsupp.support_add (fun i _ hi ↦ by simp_all),
      Finset.sum_subset (s₂ := U) Finset.subset_union_left (fun i _ hi ↦ by simp_all),
      Finset.sum_subset (s₂ := U) Finset.subset_union_right (fun i _ hi ↦ by simp_all),
      ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ by simpa using abs_add_le (f i : ℝ) (g i : ℝ)
  exists_pos_le := by
    refine ⟨1, one_pos, fun f hf ↦ ?_⟩
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hf
    have h1 : (1 : ℝ) ≤ |(f i : ℝ)| := by
      exact_mod_cast Int.one_le_abs (Finsupp.mem_support_iff.mp hi)
    exact h1.trans (Finset.single_le_sum (fun j _ ↦ abs_nonneg (f j : ℝ)) hi)

/-- The rational numbers $\mathbb{Q}$ with the usual absolute value do not carry a discrete group
norm. -/
theorem not_isDiscreteGroupNorm_rat_abs :
    ¬ IsDiscreteGroupNorm (fun q : ℚ ↦ |(q : ℝ)|) := by
  intro hN
  obtain ⟨ε, hε, hle⟩ := hN.exists_pos_le
  let n : ℕ := Nat.ceil (1 / ε)
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  let q : ℚ := (1 : ℚ) / ((n : ℚ) + 1)
  have hge := hle q (by positivity)
  rw [show |(q : ℝ)| = 1 / ((n : ℝ) + 1) by
    push_cast [q]; exact abs_of_pos (div_pos one_pos hn_pos)] at hge
  have hlt : 1 / ((n : ℝ) + 1) < ε := by
    rw [div_lt_iff₀ hn_pos]
    have hmul : 1 ≤ ε * (n : ℝ) := (div_le_iff₀' hε).mp (Nat.le_ceil _)
    nlinarith
  exact hlt.not_ge hge

/-- Sharpness of discreteness: $\mathbb{Q}$ is countable and $\mathbb{Z}$-torsion-free, yet is
not a free $\mathbb{Z}$-module. -/
theorem not_module_free_rat : ¬ Module.Free ℤ ℚ := by
  intro hfree
  let b := Module.Free.chooseBasis ℤ ℚ
  obtain ⟨i⟩ := b.index_nonempty
  have hdiv : (2 : ℤ) • (b i / 2) = b i := by rw [two_zsmul]; ring
  have hcoeff := congrArg (fun v : _ →₀ ℤ ↦ v i) (congrArg b.repr hdiv)
  simp only [map_zsmul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
    Module.Basis.repr_self, Finsupp.single_eq_same] at hcoeff
  omega

end Witnesses

end AddCommGroup

end PaperLib
