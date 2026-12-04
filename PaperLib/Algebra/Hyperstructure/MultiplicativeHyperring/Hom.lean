/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Hyperstructure.MultiplicativeHyperring.Constructions
public import PaperLib.Algebra.Hyperstructure.MultiplicativeHyperring.Radical

/-!
# Kernels, Correspondence, and Direct-Product Decomposition of Hyperideals

This module develops kernel and correspondence theorems along surjective good homomorphisms,
transfer of maximal $\mathbf{C}$-hyperideals and Jacobson radicals, and direct-product
decompositions of hyperideals and radicals in multiplicative hyperrings, building on
`PaperLib.Algebra.Hyperstructure.MultiplicativeHyperring.Constructions` and
`PaperLib.Algebra.Hyperstructure.MultiplicativeHyperring.Radical`. All results are proved under
standard Lean axioms.

1. **Kernels and pullback--pushforward correspondence**: the kernel `ker f = (⊥).comap f` of a
   good homomorphism `f : HyperringGoodHom R₁ R₂`, the membership characterization
   `x ∈ ker f ↔ f x = 0` under zero absorption, the inverse correspondence identities
   `comap_mapOfSurjective_eq_self` and `mapOfSurjective_comap_eq_self` for surjective good
   homomorphisms, and `ker (QuotHyperring.mkHom I) = I`.
2. **Maximal $\mathbf{C}$-hyperideal and Jacobson radical transfer**: pullback and surjective
   pushforward preserve `IsMaximalC` (`isMaximalC_comap`, `isMaximalC_mapOfSurjective`), yielding
   `J(R₁) ≤ f⁻¹(J(R₂))` (`jacobson_le_comap_jacobson`) and `f⁻¹(J(R₂)) = J(R₁)` whenever
   `ker f ≤ J(R₁)` (`comap_jacobson_eq_jacobson_of_ker_le`).
3. **Direct-product hyperideal decomposition and radical formulas**: coordinate projections `fst`
   and `snd` of a hyperideal `K` of `R₁ × R₂`, the splitting theorem `K = K.fst.prodHyperideal
   K.snd`
   (`eq_prod_fst_snd`), and product characterizations of $\mathbf{C}$-hyperideals, prime
   $\mathbf{C}$-hyperideals, maximal $\mathbf{C}$-hyperideals, the Jacobson radical, and the
   $\mathbf{C}$-prime radical (`isCHyperideal_prod_iff`, `isPrimeC_prod_iff`,
   `isMaximalC_prod_iff`, `jacobson_prod`, `cPrimeRadical_prod`).

## Main definitions

- `PaperLib.Hyperring.Hyperideal.ker`: kernel hyperideal `f⁻¹(⊥)` of a good homomorphism.
- `PaperLib.Hyperring.Hyperideal.fst`, `PaperLib.Hyperring.Hyperideal.snd`: coordinate
  projections of a hyperideal in a direct product `R₁ × R₂`.

## Main results

- `PaperLib.Hyperring.Hyperideal.comap_mapOfSurjective_eq_self`,
  `PaperLib.Hyperring.Hyperideal.mapOfSurjective_comap_eq_self`,
  `PaperLib.Hyperring.Hyperideal.ker_quotHyperring_mkHom`: pullback--pushforward correspondence
  along surjective good homomorphisms and the kernel of `QuotHyperring.mkHom`.
- `PaperLib.Hyperring.Hyperideal.isMaximalC_comap`,
  `PaperLib.Hyperring.Hyperideal.isMaximalC_mapOfSurjective`,
  `PaperLib.Hyperring.Hyperideal.jacobson_le_comap_jacobson`,
  `PaperLib.Hyperring.Hyperideal.comap_jacobson_eq_jacobson_of_ker_le`: transfer of maximal
  $\mathbf{C}$-hyperideals and Jacobson radicals along surjective good homomorphisms.
- `PaperLib.Hyperring.Hyperideal.eq_prod_fst_snd`,
  `PaperLib.Hyperring.Hyperideal.isCHyperideal_prod_iff`,
  `PaperLib.Hyperring.Hyperideal.isPrimeC_prod_iff`,
  `PaperLib.Hyperring.Hyperideal.isMaximalC_prod_iff`,
  `PaperLib.Hyperring.Hyperideal.jacobson_prod`,
  `PaperLib.Hyperring.Hyperideal.cPrimeRadical_prod`: hyperideal splitting and radical formulas
  in direct products of multiplicative hyperrings.

## References

- R. Rota, *Sugli iperanelli moltiplicativi*, Rend. Mat. (7) **2** (1982), no. 4, 711–724.
- R. Rota, *Strongly distributive multiplicative hyperrings*, J. Geom. **39** (1990), 130–138,
  `doi:10.1007/bf01222145`.
- P. Corsini and V. Leoreanu, *Applications of Hyperstructure Theory*, Springer, 2003,
  `doi:10.1007/978-1-4757-3714-1`.
- U. Dasgupta, *On prime and primary hyperideals of a multiplicative hyperring*,
  An. Ştiinţ. Univ. Al. I. Cuza Iaşi. Mat. (N.S.) **58** (2012), no. 1, 19–37,
  `doi:10.2478/v10157-011-0039-7`.
- T. Y. Lam, *Lectures on Modules and Rings*, Springer, 1999,
  `doi:10.1007/978-1-4612-0525-8`.
-/

public section

namespace PaperLib.Hyperring.Hyperideal

/-! ### Section 1: Kernels and Pullback–Pushforward Correspondence -/

section KernelCorrespondence
variable {R₁ R₂ : Type*} [AddCommGroup R₁] [HyperMul R₁] [AddCommGroup R₂] [HyperMul R₂]

/-- Kernel hyperideal `ker f = f⁻¹(⊥)` of a good homomorphism `f : HyperringGoodHom R₁ R₂`. -/
@[expose] def ker (f : HyperringGoodHom R₁ R₂) : Hyperideal R₁ :=
  (⊥ : Hyperideal R₂).comap f

/-- Under `HyperringZeroAbsorb R₂`, `x ∈ ker f ↔ f x = 0`. -/
@[simp, grind =] lemma mem_ker [HyperringZeroAbsorb R₂] {f : HyperringGoodHom R₁ R₂} {x : R₁} :
    x ∈ ker f ↔ f x = 0 :=
  mem_bot

private lemma mem_of_map_eq_zero_of_ker_le {f : HyperringGoodHom R₁ R₂} {I₁ : Hyperideal R₁}
    (hker : ker f ≤ I₁) {x : R₁} (hx : f x = 0) : x ∈ I₁ :=
  hker (by rw [ker, mem_comap_iff, hx]; exact zero_mem _)

private lemma comap_top (f : HyperringGoodHom R₁ R₂) :
    (⊤ : Hyperideal R₂).comap f = (⊤ : Hyperideal R₁) :=
  eq_top_iff.mpr fun _ _ ↦ mem_top _

private lemma mapOfSurjective_top (f : HyperringGoodHom R₁ R₂) (hf : Function.Surjective f) :
    (⊤ : Hyperideal R₁).mapOfSurjective f hf = (⊤ : Hyperideal R₂) := by
  refine eq_top_iff.mpr fun y _ ↦ ?_
  obtain ⟨x, rfl⟩ := hf y
  exact (mem_mapOfSurjective_iff hf).mpr ⟨x, mem_top x, rfl⟩

/-- `(I₁.mapOfSurjective f hf).comap f = I₁` whenever `f` is surjective and `ker f ≤ I₁`. -/
lemma comap_mapOfSurjective_eq_self (f : HyperringGoodHom R₁ R₂) (hf : Function.Surjective f)
    {I₁ : Hyperideal R₁} (hker : ker f ≤ I₁) :
    (I₁.mapOfSurjective f hf).comap f = I₁ := by
  apply SetLike.ext
  intro x
  rw [mem_comap_iff, mem_mapOfSurjective_iff hf]
  constructor
  · rintro ⟨y, hyI, hfy⟩
    have hsub : x - y ∈ I₁ :=
      mem_of_map_eq_zero_of_ker_le hker (by rw [f.map_sub, hfy, sub_self])
    simpa using I₁.add_mem hsub hyI
  · intro hx
    exact ⟨x, hx, rfl⟩

/-- `(I₂.comap f).mapOfSurjective f hf = I₂` for any surjective good homomorphism `f`. -/
lemma mapOfSurjective_comap_eq_self (f : HyperringGoodHom R₁ R₂) (hf : Function.Surjective f)
    (I₂ : Hyperideal R₂) :
    (I₂.comap f).mapOfSurjective f hf = I₂ := by
  apply SetLike.ext
  intro y
  rw [mem_mapOfSurjective_iff hf]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hx
  · intro hy
    obtain ⟨x, rfl⟩ := hf y
    exact ⟨x, hy, rfl⟩

end KernelCorrespondence

section QuotientKernel
variable {R : Type*} [AddCommGroup R] [MultiplicativeHyperring R]

/-- In a zero-absorbing multiplicative hyperring, the kernel of `QuotHyperring.mkHom I` is `I`. -/
lemma ker_quotHyperring_mkHom [HyperringZeroAbsorb R] (I : Hyperideal R) :
    ker (QuotHyperring.mkHom I) = I := by
  apply SetLike.ext
  intro x
  rw [mem_ker, QuotHyperring.coe_mkHom, QuotHyperring.of_eq_zero_iff]

end QuotientKernel

/-! ### Section 2: Maximal $\mathbf{C}$-Hyperideal and Jacobson Radical Transfer -/

section MaximalAndJacobsonTransfer
variable {R₁ R₂ : Type*} [AddCommGroup R₁] [MultiplicativeHyperring R₁] [AddCommGroup R₂]
    [MultiplicativeHyperring R₂]

/-- The pullback of a maximal $\mathbf{C}$-hyperideal along a surjective good homomorphism is a
maximal $\mathbf{C}$-hyperideal. -/
theorem isMaximalC_comap (f : HyperringGoodHom R₁ R₂) (hf : Function.Surjective f)
    {M₂ : Hyperideal R₂} (hM₂ : M₂.IsMaximalC) :
    (M₂.comap f).IsMaximalC := by
  refine ⟨IsProper.comap_of_surjective hf hM₂.1, hM₂.2.1.comap, fun J hJC hlt ↦ ?_⟩
  have hker : ker f ≤ J :=
    fun _ hx ↦ hlt.le ((bot_le : (⊥ : Hyperideal R₂) ≤ M₂) hx)
  have hlt₂ : M₂ < J.mapOfSurjective f hf := by
    refine lt_of_le_of_ne ?_ fun heq ↦ ne_of_lt hlt ?_
    · rw [← mapOfSurjective_comap_eq_self f hf M₂]
      rintro y hy
      rcases (mem_mapOfSurjective_iff hf).mp hy with ⟨x, hx, rfl⟩
      exact (mem_mapOfSurjective_iff hf).mpr ⟨x, hlt.le hx, rfl⟩
    · have hcomap : M₂.comap f = (J.mapOfSurjective f hf).comap f := by rw [heq]
      rwa [comap_mapOfSurjective_eq_self f hf hker] at hcomap
  have hIsC₂ : (J.mapOfSurjective f hf).IsCHyperideal :=
    hJC.mapOfSurjective hf fun _ hx ↦ mem_of_map_eq_zero_of_ker_le hker hx
  have htop₂ : J.mapOfSurjective f hf = ⊤ := hM₂.2.2 (J.mapOfSurjective f hf) hIsC₂ hlt₂
  rw [← comap_mapOfSurjective_eq_self f hf hker, htop₂, comap_top]

/-- The pushforward of a maximal $\mathbf{C}$-hyperideal containing `ker f` along a surjective good
homomorphism is a maximal $\mathbf{C}$-hyperideal. -/
theorem isMaximalC_mapOfSurjective (f : HyperringGoodHom R₁ R₂) (hf : Function.Surjective f)
    {M₁ : Hyperideal R₁} (hker : ker f ≤ M₁) (hM₁ : M₁.IsMaximalC) :
    (M₁.mapOfSurjective f hf).IsMaximalC := by
  have hker₀ : ∀ x : R₁, f x = 0 → x ∈ M₁ := fun _ hx ↦ mem_of_map_eq_zero_of_ker_le hker hx
  refine ⟨IsProper.mapOfSurjective hf hM₁.1 hker₀, hM₁.2.1.mapOfSurjective hf hker₀,
    fun J₂ hJ₂C hlt ↦ ?_⟩
  have hlt₁ : M₁ < J₂.comap f := by
    refine lt_of_le_of_ne (fun x hx ↦ hlt.le ((mem_mapOfSurjective_iff hf).mpr ⟨x, hx, rfl⟩))
      fun heq ↦ ne_of_lt hlt ?_
    rw [heq, mapOfSurjective_comap_eq_self f hf J₂]
  have htop₁ : J₂.comap f = ⊤ := hM₁.2.2 (J₂.comap f) hJ₂C.comap hlt₁
  rw [← mapOfSurjective_comap_eq_self f hf J₂, htop₁, mapOfSurjective_top]

/-- Along any surjective good homomorphism `f : R₁ → R₂`, `J(R₁) ≤ f⁻¹(J(R₂))`. -/
theorem jacobson_le_comap_jacobson (f : HyperringGoodHom R₁ R₂) (hf : Function.Surjective f) :
    jacobson R₁ ≤ (jacobson R₂).comap f := by
  intro x hx
  refine mem_sInf.mpr fun M₂ hM₂ ↦ ?_
  exact mem_sInf.mp hx (M₂.comap f) (isMaximalC_comap f hf hM₂)

/-- Along a surjective good homomorphism `f : R₁ → R₂` with `ker f ≤ J(R₁)`,
`f⁻¹(J(R₂)) = J(R₁)`. -/
theorem comap_jacobson_eq_jacobson_of_ker_le (f : HyperringGoodHom R₁ R₂)
    (hf : Function.Surjective f) (hker : ker f ≤ jacobson R₁) :
    (jacobson R₂).comap f = jacobson R₁ := by
  apply le_antisymm _ (jacobson_le_comap_jacobson f hf)
  intro x hx
  refine mem_sInf.mpr fun M₁ hM₁ ↦ ?_
  have hkerM : ker f ≤ M₁ := hker.trans (jacobson_le_of_isMaximalC hM₁)
  have hM₂ : (M₁.mapOfSurjective f hf).IsMaximalC := isMaximalC_mapOfSurjective f hf hkerM hM₁
  have hx' : x ∈ (M₁.mapOfSurjective f hf).comap f := mem_sInf.mp hx (M₁.mapOfSurjective f hf) hM₂
  rwa [comap_mapOfSurjective_eq_self f hf hkerM] at hx'

end MaximalAndJacobsonTransfer

/-! ### Section 3: Direct-Product Hyperideal Decomposition and Radical Formulas -/

section ProductBasic
variable {R₁ R₂ : Type*} [AddCommGroup R₁] [HyperMul R₁] [AddCommGroup R₂] [HyperMul R₂]

/-- The product of the top hyperideals is the top hyperideal of the product. -/
@[simp] lemma prod_top_top :
    prodHyperideal (⊤ : Hyperideal R₁) (⊤ : Hyperideal R₂) = (⊤ : Hyperideal (R₁ × R₂)) := by
  apply SetLike.ext
  intro ⟨x, y⟩
  simp

/-- First-coordinate projection `{x ∈ R₁ | (x, 0) ∈ K}` of a hyperideal `K` of `R₁ × R₂`. -/
@[expose] def fst [HyperringZeroAbsorb R₂] (K : Hyperideal (R₁ × R₂)) : Hyperideal R₁ where
  carrier := {x : R₁ | (x, (0 : R₂)) ∈ K}
  zero_mem' := K.zero_mem
  add_mem' ha hb := by simpa using K.add_mem ha hb
  neg_mem' ha := by simpa using K.neg_mem ha
  hmul_mem_left' := fun {r _} hx z hz ↦
    K.hmul_subset_left (r, (0 : R₂)) hx (show (z, (0 : R₂)) ∈ HyperMul.hmul (r, 0) (_, 0) from
      ⟨hz, by simp⟩)
  hmul_mem_right' := fun {r _} hx z hz ↦
    K.hmul_subset_right hx (r, (0 : R₂)) (show (z, (0 : R₂)) ∈ HyperMul.hmul (_, 0) (r, 0) from
      ⟨hz, by simp⟩)

/-- Membership characterization for `Hyperideal.fst`. -/
@[simp, grind =] lemma mem_fst [HyperringZeroAbsorb R₂] {K : Hyperideal (R₁ × R₂)} {x : R₁} :
    x ∈ K.fst ↔ (x, (0 : R₂)) ∈ K := Iff.rfl

/-- Second-coordinate projection `{y ∈ R₂ | (0, y) ∈ K}` of a hyperideal `K` of `R₁ × R₂`. -/
@[expose] def snd [HyperringZeroAbsorb R₁] (K : Hyperideal (R₁ × R₂)) : Hyperideal R₂ where
  carrier := {y : R₂ | ((0 : R₁), y) ∈ K}
  zero_mem' := K.zero_mem
  add_mem' ha hb := by simpa using K.add_mem ha hb
  neg_mem' ha := by simpa using K.neg_mem ha
  hmul_mem_left' := fun {r _} hy z hz ↦
    K.hmul_subset_left ((0 : R₁), r) hy (show ((0 : R₁), z) ∈ HyperMul.hmul (0, r) (0, _) from
      ⟨by simp, hz⟩)
  hmul_mem_right' := fun {r _} hy z hz ↦
    K.hmul_subset_right hy ((0 : R₁), r) (show ((0 : R₁), z) ∈ HyperMul.hmul (0, _) (0, r) from
      ⟨by simp, hz⟩)

/-- Membership characterization for `Hyperideal.snd`. -/
@[simp, grind =] lemma mem_snd [HyperringZeroAbsorb R₁] {K : Hyperideal (R₁ × R₂)} {y : R₂} :
    y ∈ K.snd ↔ ((0 : R₁), y) ∈ K := Iff.rfl

/-- In a direct product of zero-absorbing hyperrings with weak identities, every hyperideal `K`
splits as `K = prodHyperideal K.fst K.snd`. -/
theorem eq_prod_fst_snd [One R₁] [IsHyperringIdentity R₁] [HyperringZeroAbsorb R₁]
    [One R₂] [IsHyperringIdentity R₂] [HyperringZeroAbsorb R₂]
    (K : Hyperideal (R₁ × R₂)) : K = prodHyperideal K.fst K.snd := by
  apply SetLike.ext
  intro ⟨x, y⟩
  rw [mem_prod, mem_fst, mem_snd]
  constructor
  · intro hxy
    have hx0 : (x, (0 : R₂)) ∈ HyperMul.hmul (x, y) ((1 : R₁), (0 : R₂)) :=
      ⟨IsHyperringIdentity.mem_hmul_one x, by simp⟩
    have h0y : ((0 : R₁), y) ∈ HyperMul.hmul (x, y) ((0 : R₁), (1 : R₂)) :=
      ⟨by simp, IsHyperringIdentity.mem_hmul_one y⟩
    exact ⟨K.hmul_subset_right hxy ((1 : R₁), (0 : R₂)) hx0,
      K.hmul_subset_right hxy ((0 : R₁), (1 : R₂)) h0y⟩
  · rintro ⟨hx, hy⟩
    have hsum : (x, (0 : R₂)) + ((0 : R₁), y) = (x, y) := by ext <;> simp
    rw [← hsum]
    exact K.add_mem hx hy

end ProductBasic

section ProductCHyperideal
variable {R₁ R₂ : Type*} [AddCommGroup R₁] [MultiplicativeHyperring R₁] [AddCommGroup R₂]
    [MultiplicativeHyperring R₂]

private lemma prod_zero_right_mem_hmulList₁ [HyperringZeroAbsorb R₂]
    {r : R₁} {l : List R₁} {z : R₁} (hz : z ∈ hmulList₁ r l) :
    (z, (0 : R₂)) ∈ hmulList₁ (r, (0 : R₂)) (l.map fun a ↦ (a, (0 : R₂))) := by
  induction l generalizing r z with
  | nil => simpa [Prod.ext_iff] using hz
  | cons a as ih =>
    rw [hmulList₁_cons, mem_hmulLeft_iff] at hz
    rcases hz with ⟨u, hu, hzu⟩
    rw [List.map_cons, hmulList₁_cons, mem_hmulLeft_iff]
    exact ⟨(u, 0), ih hu, hzu, by simp⟩

private lemma prod_zero_left_mem_hmulList₁ [HyperringZeroAbsorb R₁]
    {r : R₂} {l : List R₂} {z : R₂} (hz : z ∈ hmulList₁ r l) :
    ((0 : R₁), z) ∈ hmulList₁ ((0 : R₁), r) (l.map fun b ↦ ((0 : R₁), b)) := by
  induction l generalizing r z with
  | nil => simpa [Prod.ext_iff] using hz
  | cons b bs ih =>
    rw [hmulList₁_cons, mem_hmulLeft_iff] at hz
    rcases hz with ⟨v, hv, hzv⟩
    rw [List.map_cons, hmulList₁_cons, mem_hmulLeft_iff]
    exact ⟨(0, v), ih hv, by simp, hzv⟩

/-- `prodHyperideal I₁ I₂` is a $\mathbf{C}$-hyperideal iff both `I₁` and `I₂` are
    $\mathbf{C}$-hyperideals.
-/
theorem isCHyperideal_prod_iff [HyperringZeroAbsorb R₁] [HyperringZeroAbsorb R₂]
    (I₁ : Hyperideal R₁) (I₂ : Hyperideal R₂) :
    (prodHyperideal I₁ I₂).IsCHyperideal ↔ I₁.IsCHyperideal ∧ I₂.IsCHyperideal := by
  constructor
  · intro hC
    refine ⟨?_, ?_⟩
    · rintro r l ⟨x, hxA, hxI⟩ w hw
      have hne : (hmulList₁ (r, (0 : R₂)) (l.map fun a ↦ (a, (0 : R₂))) ∩
          (prodHyperideal I₁ I₂ : Set (R₁ × R₂))).Nonempty :=
        ⟨(x, 0), prod_zero_right_mem_hmulList₁ hxA, hxI, I₂.zero_mem⟩
      exact (hC (r, 0) (l.map fun a ↦ (a, (0 : R₂))) hne (prod_zero_right_mem_hmulList₁ hw)).1
    · rintro r l ⟨y, hyA, hyI⟩ w hw
      have hne : (hmulList₁ ((0 : R₁), r) (l.map fun b ↦ ((0 : R₁), b)) ∩
          (prodHyperideal I₁ I₂ : Set (R₁ × R₂))).Nonempty :=
        ⟨(0, y), prod_zero_left_mem_hmulList₁ hyA, I₁.zero_mem, hyI⟩
      exact (hC (0, r) (l.map fun b ↦ ((0 : R₁), b)) hne (prod_zero_left_mem_hmulList₁ hw)).2
  · rintro ⟨hC₁, hC₂⟩
    exact hC₁.prod hC₂

end ProductCHyperideal

section ProductPrimesAndRadicals
variable {R₁ R₂ : Type*} [AddCommGroup R₁] [MultiplicativeHyperring R₁] [AddCommGroup R₂]
    [MultiplicativeHyperring R₂]
  [One R₁] [IsHyperringIdentity R₁] [HyperringZeroAbsorb R₁]
  [One R₂] [IsHyperringIdentity R₂] [HyperringZeroAbsorb R₂]

/-- Prime $\mathbf{C}$-hyperideals of `R₁ × R₂` are precisely `prodHyperideal P₁ ⊤` (`P₁` prime
$\mathbf{C}$-hyperideal) and `prodHyperideal ⊤ P₂` (`P₂` prime $\mathbf{C}$-hyperideal). -/
theorem isPrimeC_prod_iff (I₁ : Hyperideal R₁) (I₂ : Hyperideal R₂) :
    (prodHyperideal I₁ I₂).IsPrimeC ↔ (I₁.IsPrimeC ∧ I₂ = ⊤) ∨ (I₁ = ⊤ ∧ I₂.IsPrimeC) := by
  constructor
  · rintro ⟨hprop, hC, hmul⟩
    rcases (isCHyperideal_prod_iff I₁ I₂).mp hC with ⟨hC₁, hC₂⟩
    have h01 : HyperMul.hmul ((1 : R₁), (0 : R₂)) ((0 : R₁), (1 : R₂)) ⊆
        (prodHyperideal I₁ I₂ : Set (R₁ × R₂)) := by
      rintro ⟨u, v⟩ ⟨hu, hv⟩
      simp only [HyperringZeroAbsorb.hmul_zero, HyperringZeroAbsorb.zero_hmul,
        Set.mem_singleton_iff] at hu hv
      rw [hu, hv]
      exact (prodHyperideal I₁ I₂).zero_mem
    rcases hmul ((1 : R₁), (0 : R₂)) ((0 : R₁), (1 : R₂)) h01 with h10 | h01'
    · right
      have hI₁top : I₁ = ⊤ := by
        by_contra hne
        exact (isProper_iff_one_not_mem.mp hne) h10.1
      have hI₂prop : I₂.IsProper := by
        intro h2top
        apply hprop
        rw [hI₁top, h2top, prod_top_top]
      refine ⟨hI₁top, hI₂prop, hC₂, fun x₂ y₂ hxy₂ ↦ ?_⟩
      have hsub : HyperMul.hmul ((1 : R₁), x₂) ((1 : R₁), y₂) ⊆
          (prodHyperideal I₁ I₂ : Set (R₁ × R₂)) := by
        rintro ⟨u, v⟩ ⟨_, hv⟩
        rw [hI₁top]
        exact ⟨mem_top u, hxy₂ hv⟩
      exact (hmul ((1 : R₁), x₂) ((1 : R₁), y₂) hsub).imp (fun h ↦ h.2) (fun h ↦ h.2)
    · left
      have hI₂top : I₂ = ⊤ := by
        by_contra hne
        exact (isProper_iff_one_not_mem.mp hne) h01'.2
      have hI₁prop : I₁.IsProper := by
        intro h1top
        apply hprop
        rw [h1top, hI₂top, prod_top_top]
      refine ⟨⟨hI₁prop, hC₁, fun x₁ y₁ hxy₁ ↦ ?_⟩, hI₂top⟩
      have hsub : HyperMul.hmul (x₁, (1 : R₂)) (y₁, (1 : R₂)) ⊆
          (prodHyperideal I₁ I₂ : Set (R₁ × R₂)) := by
        rintro ⟨u, v⟩ ⟨hu, _⟩
        rw [hI₂top]
        exact ⟨hxy₁ hu, mem_top v⟩
      exact (hmul (x₁, (1 : R₂)) (y₁, (1 : R₂)) hsub).imp (fun h ↦ h.1) (fun h ↦ h.1)
  · rintro (⟨hP₁, rfl⟩ | ⟨rfl, hP₂⟩)
    · have hP := hP₁.isPrimeHyperideal.prod_top (R₂ := R₂)
      exact ⟨hP.1, hP₁.2.1.prod isCHyperideal_top, hP.2⟩
    · have hP := hP₂.isPrimeHyperideal.top_prod (R₁ := R₁)
      exact ⟨hP.1, isCHyperideal_top.prod hP₂.2.1, hP.2⟩

/-- Maximal $\mathbf{C}$-hyperideals of `R₁ × R₂` are precisely `prodHyperideal M₁ ⊤` (`M₁` maximal
$\mathbf{C}$-hyperideal) and `prodHyperideal ⊤ M₂` (`M₂` maximal $\mathbf{C}$-hyperideal). -/
theorem isMaximalC_prod_iff (I₁ : Hyperideal R₁) (I₂ : Hyperideal R₂) :
    (prodHyperideal I₁ I₂).IsMaximalC ↔ (I₁.IsMaximalC ∧ I₂ = ⊤) ∨ (I₁ = ⊤ ∧ I₂.IsMaximalC) := by
  constructor
  · rintro ⟨hprop, hC, hmax⟩
    rcases (isCHyperideal_prod_iff I₁ I₂).mp hC with ⟨hC₁, hC₂⟩
    rcases isProper_prod_iff.mp hprop with hI₁p | hI₂p
    · left
      have hI₂top : I₂ = ⊤ := by
        by_contra hI₂p
        have hlt : prodHyperideal I₁ I₂ < prodHyperideal I₁ (⊤ : Hyperideal R₂) := by
          refine lt_of_le_of_ne (fun _ hp ↦ ⟨hp.1, mem_top _⟩) fun heq ↦ ?_
          obtain ⟨y, hy⟩ := isProper_iff_exists_not_mem.mp hI₂p
          have hmem : ((0 : R₁), y) ∈ prodHyperideal I₁ (⊤ : Hyperideal R₂) := ⟨I₁.zero_mem, mem_top
          y⟩
          rw [← heq] at hmem
          exact hy hmem.2
        have htop := hmax (prodHyperideal I₁ ⊤) (hC₁.prod isCHyperideal_top) hlt
        exact isProper_prod_iff.mpr (Or.inl hI₁p) htop
      subst hI₂top
      refine ⟨⟨hI₁p, hC₁, fun J₁ hJ₁C hlt₁ ↦ ?_⟩, rfl⟩
      have hlt : prodHyperideal I₁ (⊤ : Hyperideal R₂) < prodHyperideal J₁ (⊤ : Hyperideal R₂) := by
        refine lt_of_le_of_ne (fun _ hp ↦ ⟨hlt₁.le hp.1, hp.2⟩) fun heq ↦ ne_of_lt hlt₁ ?_
        apply SetLike.ext
        intro x
        refine ⟨fun hx ↦ hlt₁.le hx, fun hx ↦ ?_⟩
        have hmem : (x, (0 : R₂)) ∈ prodHyperideal J₁ (⊤ : Hyperideal R₂) := ⟨hx, mem_top _⟩
        rw [← heq] at hmem
        exact hmem.1
      have htop := hmax (prodHyperideal J₁ ⊤) (hJ₁C.prod isCHyperideal_top) hlt
      refine eq_top_iff.mpr fun x _ ↦ ?_
      have hmem : (x, (0 : R₂)) ∈ (⊤ : Hyperideal (R₁ × R₂)) := mem_top _
      rw [← htop] at hmem
      exact hmem.1
    · right
      have hI₁top : I₁ = ⊤ := by
        by_contra hI₁p
        have hlt : prodHyperideal I₁ I₂ < prodHyperideal (⊤ : Hyperideal R₁) I₂ := by
          refine lt_of_le_of_ne (fun _ hp ↦ ⟨mem_top _, hp.2⟩) fun heq ↦ ?_
          obtain ⟨x, hx⟩ := isProper_iff_exists_not_mem.mp hI₁p
          have hmem : (x, (0 : R₂)) ∈ prodHyperideal (⊤ : Hyperideal R₁) I₂ := ⟨mem_top x,
          I₂.zero_mem⟩
          rw [← heq] at hmem
          exact hx hmem.1
        have htop := hmax (prodHyperideal ⊤ I₂) (isCHyperideal_top.prod hC₂) hlt
        exact isProper_prod_iff.mpr (Or.inr hI₂p) htop
      subst hI₁top
      refine ⟨rfl, ⟨hI₂p, hC₂, fun J₂ hJ₂C hlt₂ ↦ ?_⟩⟩
      have hlt : prodHyperideal (⊤ : Hyperideal R₁) I₂ < prodHyperideal (⊤ : Hyperideal R₁) J₂ := by
        refine lt_of_le_of_ne (fun _ hp ↦ ⟨hp.1, hlt₂.le hp.2⟩) fun heq ↦ ne_of_lt hlt₂ ?_
        apply SetLike.ext
        intro y
        refine ⟨fun hy ↦ hlt₂.le hy, fun hy ↦ ?_⟩
        have hmem : ((0 : R₁), y) ∈ prodHyperideal (⊤ : Hyperideal R₁) J₂ := ⟨mem_top _, hy⟩
        rw [← heq] at hmem
        exact hmem.2
      have htop := hmax (prodHyperideal ⊤ J₂) (isCHyperideal_top.prod hJ₂C) hlt
      refine eq_top_iff.mpr fun y _ ↦ ?_
      have hmem : ((0 : R₁), y) ∈ (⊤ : Hyperideal (R₁ × R₂)) := mem_top _
      rw [← htop] at hmem
      exact hmem.2
  · rintro (⟨hM₁, rfl⟩ | ⟨rfl, hM₂⟩)
    · refine ⟨isProper_prod_iff.mpr (Or.inl hM₁.1), hM₁.2.1.prod isCHyperideal_top,
        fun K hKC hlt ↦ ?_⟩
      rw [eq_prod_fst_snd K] at hKC hlt ⊢
      rcases (isCHyperideal_prod_iff K.fst K.snd).mp hKC with ⟨hC₁, _⟩
      have hle₁ : I₁ ≤ K.fst :=
        fun x hx ↦ (hlt.le (⟨hx, mem_top (0 : R₂)⟩ : (x, (0 : R₂)) ∈ prodHyperideal I₁ ⊤)).1
      have hle₂ : (⊤ : Hyperideal R₂) ≤ K.snd :=
        fun y hy ↦ (hlt.le (⟨I₁.zero_mem, hy⟩ : ((0 : R₁), y) ∈ prodHyperideal I₁ ⊤)).2
      have hK₂ : K.snd = ⊤ := le_antisymm le_top hle₂
      have hlt₁ : I₁ < K.fst :=
        lt_of_le_of_ne hle₁ fun heq ↦ ne_of_lt hlt (by rw [← heq, hK₂])
      rw [hM₁.2.2 K.fst hC₁ hlt₁, hK₂, prod_top_top]
    · refine ⟨isProper_prod_iff.mpr (Or.inr hM₂.1), isCHyperideal_top.prod hM₂.2.1,
        fun K hKC hlt ↦ ?_⟩
      rw [eq_prod_fst_snd K] at hKC hlt ⊢
      rcases (isCHyperideal_prod_iff K.fst K.snd).mp hKC with ⟨_, hC₂⟩
      have hle₁ : (⊤ : Hyperideal R₁) ≤ K.fst :=
        fun x hx ↦ (hlt.le (⟨hx, I₂.zero_mem⟩ : (x, (0 : R₂)) ∈ prodHyperideal ⊤ I₂)).1
      have hle₂ : I₂ ≤ K.snd :=
        fun y hy ↦ (hlt.le (⟨mem_top (0 : R₁), hy⟩ : ((0 : R₁), y) ∈ prodHyperideal ⊤ I₂)).2
      have hK₁ : K.fst = ⊤ := le_antisymm le_top hle₁
      have hlt₂ : I₂ < K.snd :=
        lt_of_le_of_ne hle₂ fun heq ↦ ne_of_lt hlt (by rw [hK₁, ← heq])
      rw [hK₁, hM₂.2.2 K.snd hC₂ hlt₂, prod_top_top]

/-- The Jacobson radical of a direct product splits coordinatewise:
`jacobson (R₁ × R₂) = prodHyperideal (jacobson R₁) (jacobson R₂)`. -/
theorem jacobson_prod :
    jacobson (R₁ × R₂) = prodHyperideal (jacobson R₁) (jacobson R₂) := by
  apply SetLike.ext
  intro ⟨x, y⟩
  rw [mem_prod]
  constructor
  · intro h
    refine ⟨mem_sInf.mpr fun M₁ hM₁ ↦ ?_, mem_sInf.mpr fun M₂ hM₂ ↦ ?_⟩
    · have hM := (isMaximalC_prod_iff M₁ (⊤ : Hyperideal R₂)).mpr (Or.inl ⟨hM₁, rfl⟩)
      exact (mem_sInf.mp h (prodHyperideal M₁ (⊤ : Hyperideal R₂)) hM).1
    · have hM := (isMaximalC_prod_iff (⊤ : Hyperideal R₁) M₂).mpr (Or.inr ⟨rfl, hM₂⟩)
      exact (mem_sInf.mp h (prodHyperideal (⊤ : Hyperideal R₁) M₂) hM).2
  · rintro ⟨hx, hy⟩
    refine mem_sInf.mpr fun K hK ↦ ?_
    rw [eq_prod_fst_snd K] at hK ⊢
    rcases (isMaximalC_prod_iff K.fst K.snd).mp hK with ⟨hM₁, hK₂⟩ | ⟨hK₁, hM₂⟩
    · exact ⟨mem_sInf.mp hx K.fst hM₁, by rw [hK₂]; exact mem_top y⟩
    · exact ⟨by rw [hK₁]; exact mem_top x, mem_sInf.mp hy K.snd hM₂⟩

/-- The $\mathbf{C}$-prime radical of a product hyperideal splits coordinatewise:
`cPrimeRadical (prodHyperideal I₁ I₂) = prodHyperideal (cPrimeRadical I₁) (cPrimeRadical I₂)`. -/
theorem cPrimeRadical_prod (I₁ : Hyperideal R₁) (I₂ : Hyperideal R₂) :
    cPrimeRadical (prodHyperideal I₁ I₂) = prodHyperideal (cPrimeRadical I₁) (cPrimeRadical I₂) :=
    by
  apply SetLike.ext
  intro ⟨x, y⟩
  rw [mem_prod]
  constructor
  · intro h
    refine ⟨mem_sInf.mpr fun P₁ ⟨hP₁, hIP₁⟩ ↦ ?_, mem_sInf.mpr fun P₂ ⟨hP₂, hIP₂⟩ ↦ ?_⟩
    · have hP := (isPrimeC_prod_iff P₁ (⊤ : Hyperideal R₂)).mpr (Or.inl ⟨hP₁, rfl⟩)
      have hle : prodHyperideal I₁ I₂ ≤ prodHyperideal P₁ (⊤ : Hyperideal R₂) :=
        fun ⟨_, b⟩ ⟨ha, _⟩ ↦ ⟨hIP₁ ha, mem_top b⟩
      exact (mem_sInf.mp h (prodHyperideal P₁ (⊤ : Hyperideal R₂)) ⟨hP, hle⟩).1
    · have hP := (isPrimeC_prod_iff (⊤ : Hyperideal R₁) P₂).mpr (Or.inr ⟨rfl, hP₂⟩)
      have hle : prodHyperideal I₁ I₂ ≤ prodHyperideal (⊤ : Hyperideal R₁) P₂ :=
        fun ⟨a, _⟩ ⟨_, hb⟩ ↦ ⟨mem_top a, hIP₂ hb⟩
      exact (mem_sInf.mp h (prodHyperideal (⊤ : Hyperideal R₁) P₂) ⟨hP, hle⟩).2
  · rintro ⟨hx, hy⟩
    refine mem_sInf.mpr fun K ⟨hK, hIK⟩ ↦ ?_
    rw [eq_prod_fst_snd K] at hK hIK ⊢
    rcases (isPrimeC_prod_iff K.fst K.snd).mp hK with ⟨hP₁, hK₂⟩ | ⟨hK₁, hP₂⟩
    · have hIP₁ : I₁ ≤ K.fst :=
        fun a ha ↦ (hIK (⟨ha, I₂.zero_mem⟩ : (a, (0 : R₂)) ∈ prodHyperideal I₁ I₂)).1
      exact ⟨mem_sInf.mp hx K.fst ⟨hP₁, hIP₁⟩, by rw [hK₂]; exact mem_top y⟩
    · have hIP₂ : I₂ ≤ K.snd :=
        fun b hb ↦ (hIK (⟨I₁.zero_mem, hb⟩ : ((0 : R₁), b) ∈ prodHyperideal I₁ I₂)).2
      exact ⟨by rw [hK₁]; exact mem_top x, mem_sInf.mp hy K.snd ⟨hP₂, hIP₂⟩⟩

end ProductPrimesAndRadicals

end PaperLib.Hyperring.Hyperideal

end
