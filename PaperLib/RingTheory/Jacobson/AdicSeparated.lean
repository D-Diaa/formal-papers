module

public import Mathlib.RingTheory.AdicCompletion.Noetherian
public import Mathlib.RingTheory.Flat.Basic

import TauCeti.RingTheory.AdicCompletion.Pow

/-!
# Adic Ideal and Module Separatedness and Krull's Intersection Theorem

This module develops $J$-adic ideal separatedness and $J$-adic module separatedness over a
commutative ring $R$ in terms of Mathlib's $I$-adic Hausdorff predicate `IsHausdorff`:

1. **Filtration characterizations, split descent, and directed covers for `IsHausdorff`**:
   - Equivalence between $\bigcap_{n \in \mathbb{N}} I^n M = \bot$, elementwise vanishing across
     all $I^n M$, and `IsHausdorff` (`Submodule.iInf_pow_smul_top_eq_bot_iff_isHausdorff`,
     `IsHausdorff.iff_forall_mem_pow_smul_top`, `IsHausdorff.eq_zero_of_forall_mem_pow_smul_top`).
   - Action of linear maps on $I^n M$ (`LinearMap.map_mem_pow_smul_top`), descent along injective
     and left-invertible linear maps (`IsHausdorff.of_injective`, `IsHausdorff.submodule`,
     `IsHausdorff.of_leftInverse`), invariance under linear equivalences and tensor-product
     symmetry (`IsHausdorff.congr_linearEquiv`, `IsHausdorff.tensorProduct_comm_iff`), and
     split-cover / directed-supremum criteria (`IsHausdorff.of_forall_mem_range_leftInverse`,
     `IsHausdorff.of_iSup_eq_top_of_directed_of_leftInverse`).
2. **$J$-Adic Ideal Separatedness and $J$-Adic Module Separatedness**:
   - `Module.IsAdicallyIdealSeparated` and `Module.IsAdicallyModuleSeparated`, definitional and
     `@[simp]` characterizations (`Module.isAdicallyIdealSeparated_def`,
     `Module.isAdicallyIdealSeparated_iff`, `Module.isAdicallyModuleSeparated_def`,
     `Module.isAdicallyModuleSeparated_iff`), and $\bot$-adic separatedness
     (`Module.isAdicallyIdealSeparated_bot`, `Module.isAdicallyModuleSeparated_bot`).
   - The implication hierarchy (`Module.IsAdicallyModuleSeparated.isAdicallyIdealSeparated`,
     `Module.IsAdicallyModuleSeparated.isHausdorff`, `Module.IsAdicallyIdealSeparated.isHausdorff`,
     `Module.isAdicallyIdealSeparated_iff_forall_ideal`,
     `Module.IsAdicallyIdealSeparated.isHausdorff_tensorProduct`), ideal-power monotonicity
     (`Module.IsAdicallyIdealSeparated.of_pow_le`, `Module.IsAdicallyIdealSeparated.of_le`,
     `Module.IsAdicallyModuleSeparated.of_pow_le`, `Module.IsAdicallyModuleSeparated.of_le`),
     split descent and linear-equivalence invariance
     (`Module.IsAdicallyIdealSeparated.of_leftInverse`,
     `LinearEquiv.isAdicallyIdealSeparated_iff`, `Module.IsAdicallyModuleSeparated.of_leftInverse`,
     `LinearEquiv.isAdicallyModuleSeparated_iff`), finite-subset split covers
     (`Module.IsAdicallyIdealSeparated.of_forall_finset_subset_range_leftInverse`,
     `Module.IsAdicallyModuleSeparated.of_forall_finset_subset_range_leftInverse`), flat ideal
     separatedness (`IsHausdorff.ideal_tensorProduct_of_flat`,
     `Module.IsAdicallyIdealSeparated.of_flat_of_isHausdorff`), and Krull's
     Intersection Theorem over Noetherian and Noetherian local rings
     (`Module.IsAdicallyIdealSeparated.of_isNoetherianRing_of_le_jacobson`,
     `Module.IsAdicallyIdealSeparated.of_isNoetherianRing_of_isLocalRing`,
     `Module.IsAdicallyModuleSeparated.of_isNoetherianRing_of_le_jacobson`,
     `Module.IsAdicallyModuleSeparated.of_isNoetherianRing_of_isLocalRing`).
3. **Arithmetic Separation Witnesses**:
   - Concrete positive and negative witnesses over $\mathbb{Z}$, $\mathbb{Z}/4\mathbb{Z}$, and
     $\mathbb{Z}/3\mathbb{Z}$, including separation of `Module.IsAdicallyIdealSeparated` from
     `Module.IsAdicallyModuleSeparated` on $\mathbb{Z}$ at $(2)$ (`IsHausdorff.int_span_two`,
     `IsHausdorff.not_zmod_three_span_two`, `Module.isAdicallyIdealSeparated_int_span_two`,
     `Module.not_isAdicallyModuleSeparated_int_span_two`,
     `Module.not_isAdicallyIdealSeparated_zmod_three_span_two`,
     `Module.isAdicallyModuleSeparated_zmod_four_span_two`,
     `Module.not_isAdicallyModuleSeparated_zmod_three_span_two`).

## Main declarations

- `IsHausdorff.iff_forall_mem_pow_smul_top`, `IsHausdorff.eq_zero_of_forall_mem_pow_smul_top`,
  `Submodule.iInf_pow_smul_top_eq_bot_iff_isHausdorff`: elementwise and infimum characterizations
  of `IsHausdorff`.
- `LinearMap.map_mem_pow_smul_top`, `IsHausdorff.of_injective`, `IsHausdorff.submodule`,
  `IsHausdorff.of_leftInverse`, `IsHausdorff.congr_linearEquiv`,
  `IsHausdorff.of_forall_mem_range_leftInverse`,
  `IsHausdorff.of_iSup_eq_top_of_directed_of_leftInverse`, `IsHausdorff.tensorProduct_comm_iff`:
  descent, invariance, and directed split covers for `IsHausdorff`.
- `Module.IsAdicallyIdealSeparated`, `Module.isAdicallyIdealSeparated_def`,
  `Module.isAdicallyIdealSeparated_iff`, `Module.isAdicallyIdealSeparated_bot`,
  `Module.isAdicallyIdealSeparated_iff_forall_ideal`,
  `Module.IsAdicallyIdealSeparated.isHausdorff_tensorProduct`,
  `Module.IsAdicallyIdealSeparated.isHausdorff`, `Module.IsAdicallyIdealSeparated.of_pow_le`,
  `Module.IsAdicallyIdealSeparated.of_le`, `Module.IsAdicallyIdealSeparated.of_leftInverse`,
  `LinearEquiv.isAdicallyIdealSeparated_iff`,
  `Module.IsAdicallyIdealSeparated.of_isNoetherianRing_of_le_jacobson`,
  `Module.IsAdicallyIdealSeparated.of_isNoetherianRing_of_isLocalRing`,
  `Module.IsAdicallyIdealSeparated.of_forall_finset_subset_range_leftInverse`,
  `IsHausdorff.ideal_tensorProduct_of_flat`,
  `Module.IsAdicallyIdealSeparated.of_flat_of_isHausdorff`: $J$-adic ideal separatedness API.
- `Module.IsAdicallyModuleSeparated`, `Module.isAdicallyModuleSeparated_def`,
  `Module.isAdicallyModuleSeparated_iff`, `Module.isAdicallyModuleSeparated_bot`,
  `Module.IsAdicallyModuleSeparated.isAdicallyIdealSeparated`,
  `Module.IsAdicallyModuleSeparated.isHausdorff`, `Module.IsAdicallyModuleSeparated.of_pow_le`,
  `Module.IsAdicallyModuleSeparated.of_le`, `Module.IsAdicallyModuleSeparated.of_leftInverse`,
  `LinearEquiv.isAdicallyModuleSeparated_iff`,
  `Module.IsAdicallyModuleSeparated.of_isNoetherianRing_of_le_jacobson`,
  `Module.IsAdicallyModuleSeparated.of_isNoetherianRing_of_isLocalRing`,
  `Module.IsAdicallyModuleSeparated.of_forall_finset_subset_range_leftInverse`: $J$-adic module
  separatedness API.
- `IsHausdorff.int_span_two`, `IsHausdorff.not_zmod_three_span_two`,
  `Module.isAdicallyIdealSeparated_int_span_two`,
  `Module.not_isAdicallyModuleSeparated_int_span_two`,
  `Module.not_isAdicallyIdealSeparated_zmod_three_span_two`,
  `Module.isAdicallyModuleSeparated_zmod_four_span_two`,
  `Module.not_isAdicallyModuleSeparated_zmod_three_span_two`: explicit arithmetic witnesses.
-/

@[expose] public section

section IsHausdorffDescent

open TensorProduct

variable {R : Type*} [CommRing R]

namespace IsHausdorff

/-- Over a commutative ring $R$, an $R$-module $M$ satisfies `IsHausdorff` with respect to an ideal
$I \le R$ if and only if every element $x \in M$ belonging to $I^n M$ for all $n \in \mathbb{N}$
is zero. -/
theorem iff_forall_mem_pow_smul_top (I : Ideal R) (M : Type*) [AddCommGroup M] [Module R M] :
    IsHausdorff I M ↔ ∀ x : M, (∀ n : ℕ, x ∈ (I ^ n • ⊤ : Submodule R M)) → x = 0 :=
  ⟨fun h x hx ↦ h.haus' x fun n ↦ SModEq.zero.mpr (hx n),
    fun h ↦ ⟨fun x hx ↦ h x fun n ↦ SModEq.zero.mp (hx n)⟩⟩

/-- Over a commutative ring $R$, if $M$ satisfies `IsHausdorff` for an ideal $I \le R$ and
$x \in I^n M$ for every $n \in \mathbb{N}$, then $x = 0$. -/
theorem eq_zero_of_forall_mem_pow_smul_top {I : Ideal R} {M : Type*}
    [AddCommGroup M] [Module R M] (hM : IsHausdorff I M) {x : M}
    (hx : ∀ n : ℕ, x ∈ (I ^ n • ⊤ : Submodule R M)) : x = 0 :=
  (iff_forall_mem_pow_smul_top I M).mp hM x hx

end IsHausdorff

namespace Submodule

/-- Over a commutative ring $R$, the intersection $\bigcap_{n \in \mathbb{N}} I^n M$ of the
$I$-adic filtration submodules of an $R$-module $M$ equals $\bot$ if and only if $M$ satisfies
`IsHausdorff` for $I$. -/
theorem iInf_pow_smul_top_eq_bot_iff_isHausdorff (I : Ideal R) (M : Type*)
    [AddCommGroup M] [Module R M] :
    (⨅ n : ℕ, (I ^ n • ⊤ : Submodule R M)) = ⊥ ↔ IsHausdorff I M := by
  rw [Submodule.eq_bot_iff, IsHausdorff.iff_forall_mem_pow_smul_top]
  simp only [Submodule.mem_iInf]

end Submodule

namespace LinearMap

/-- Over a commutative ring $R$, any $R$-linear map $f : N \to_R M$ carries $I^n N$ into $I^n M$
for every ideal $I \le R$ and $n \in \mathbb{N}$. -/
theorem map_mem_pow_smul_top {I : Ideal R} {N M : Type*}
    [AddCommGroup N] [Module R N] [AddCommGroup M] [Module R M]
    (f : N →ₗ[R] M) {x : N} {n : ℕ} (hx : x ∈ (I ^ n • ⊤ : Submodule R N)) :
    f x ∈ (I ^ n • ⊤ : Submodule R M) := by
  have hle : Submodule.map f (I ^ n • ⊤ : Submodule R N) ≤ (I ^ n • ⊤ : Submodule R M) := by
    rw [Submodule.map_smul'']
    exact Submodule.smul_mono le_rfl le_top
  exact hle (Submodule.mem_map_of_mem hx)

end LinearMap

namespace IsHausdorff

/-- Over a commutative ring $R$, the $I$-adic Hausdorff property `IsHausdorff` descends along any
injective $R$-linear map $f : N \to_R M$. -/
theorem of_injective {I : Ideal R} {N M : Type*}
    [AddCommGroup N] [Module R N] [AddCommGroup M] [Module R M]
    {f : N →ₗ[R] M} (hf : Function.Injective f) (hM : IsHausdorff I M) :
    IsHausdorff I N := by
  rw [iff_forall_mem_pow_smul_top]
  intro x hx
  apply hf
  rw [map_zero]
  exact hM.eq_zero_of_forall_mem_pow_smul_top fun n ↦ f.map_mem_pow_smul_top (hx n)

/-- Over a commutative ring $R$, every submodule $S \le M$ of an $I$-adically Hausdorff $R$-module
$M$ (`IsHausdorff`) is $I$-adically Hausdorff. -/
theorem submodule {I : Ideal R} {M : Type*}
    [AddCommGroup M] [Module R M] (hM : IsHausdorff I M) (S : Submodule R M) :
    IsHausdorff I S :=
  hM.of_injective S.subtype_injective

/-- Over a commutative ring $R$, the $I$-adic Hausdorff property `IsHausdorff` descends along any
$R$-linear map $f : N \to_R M$ admitting an $R$-linear left inverse $g : M \to_R N$. -/
theorem of_leftInverse {I : Ideal R} {N M : Type*}
    [AddCommGroup N] [Module R N] [AddCommGroup M] [Module R M]
    {f : N →ₗ[R] M} {g : M →ₗ[R] N} (hgf : Function.LeftInverse g f)
    (hM : IsHausdorff I M) : IsHausdorff I N :=
  hM.of_injective hgf.injective

/-- Over a commutative ring $R$, the $I$-adic Hausdorff property `IsHausdorff` is invariant under
any $R$-linear equivalence $e : N \simeq_R M$. -/
theorem congr_linearEquiv {I : Ideal R} {N M : Type*}
    [AddCommGroup N] [Module R N] [AddCommGroup M] [Module R M] (e : N ≃ₗ[R] M) :
    IsHausdorff I N ↔ IsHausdorff I M :=
  ⟨fun hN ↦ hN.of_injective e.symm.injective, fun hM ↦ hM.of_injective e.injective⟩

/-- Over a commutative ring $R$, if every element of an $R$-module $M$ lies in the range of a split
$R$-linear map $f_a : N_a \to_R M$ from an $I$-adically Hausdorff module $N_a$ (`IsHausdorff`),
then $M$ is $I$-adically Hausdorff. -/
theorem of_forall_mem_range_leftInverse {I : Ideal R} {M : Type*}
    [AddCommGroup M] [Module R M] {ι : Type*} {N : ι → Type*}
    [∀ a, AddCommGroup (N a)] [∀ a, Module R (N a)]
    (f : ∀ a, N a →ₗ[R] M) (g : ∀ a, M →ₗ[R] N a)
    (hgf : ∀ a, Function.LeftInverse (g a) (f a))
    (hsep : ∀ a, IsHausdorff I (N a))
    (hcov : ∀ x : M, ∃ a, x ∈ Set.range (f a)) :
    IsHausdorff I M := by
  rw [iff_forall_mem_pow_smul_top]
  intro x hx
  rcases hcov x with ⟨a, y, rfl⟩
  have hy : y = 0 := (hsep a).eq_zero_of_forall_mem_pow_smul_top fun n ↦ by
    have hgy := (g a).map_mem_pow_smul_top (hx n)
    rwa [hgf a y] at hgy
  rw [hy, map_zero]

/-- Over a commutative ring $R$, if $M$ is the directed supremum of a nonempty family of
$I$-adically Hausdorff submodules $S_a \le M$ (`IsHausdorff`) whose inclusions admit $R$-linear
left inverses, then $M$ is $I$-adically Hausdorff. -/
theorem of_iSup_eq_top_of_directed_of_leftInverse {I : Ideal R} {M : Type*}
    [AddCommGroup M] [Module R M] {ι : Type*} [Nonempty ι] (S : ι → Submodule R M)
    (hdir : Directed (· ≤ ·) S) (htop : ⨆ a, S a = ⊤)
    (g : ∀ a, M →ₗ[R] S a) (hg : ∀ a, Function.LeftInverse (g a) (S a).subtype)
    (hsep : ∀ a, IsHausdorff I (S a)) :
    IsHausdorff I M := by
  refine of_forall_mem_range_leftInverse
    (fun a ↦ (S a).subtype) g hg hsep (fun x ↦ ?_)
  have hx : x ∈ ⨆ a, S a := htop.symm ▸ Submodule.mem_top
  rw [Submodule.mem_iSup_of_directed S hdir] at hx
  rcases hx with ⟨a, ha⟩
  exact ⟨a, ⟨x, ha⟩, rfl⟩

/-- Over a commutative ring $R$, for any ideal $I \le R$ and $R$-modules $N, M$, $N \otimes_R M$
satisfies `IsHausdorff` for $I$ if and only if $M \otimes_R N$ satisfies `IsHausdorff` for $I$. -/
theorem tensorProduct_comm_iff (I : Ideal R) (N M : Type*)
    [AddCommGroup N] [Module R N] [AddCommGroup M] [Module R M] :
    IsHausdorff I (N ⊗[R] M) ↔ IsHausdorff I (M ⊗[R] N) :=
  congr_linearEquiv (TensorProduct.comm R N M)

end IsHausdorff

end IsHausdorffDescent

section TensorLeftInverseHelpers

open TensorProduct

private lemma leftInverse_lTensor {R : Type*} [CommRing R]
    (I : Type*) [AddCommGroup I] [Module R I]
    {N M : Type*} [AddCommGroup N] [Module R N] [AddCommGroup M] [Module R M]
    {f : N →ₗ[R] M} {g : M →ₗ[R] N} (hgf : Function.LeftInverse g f) :
    Function.LeftInverse (g.lTensor I) (f.lTensor I) := fun z ↦ by
  have hcomp : (g.lTensor I).comp (f.lTensor I) = LinearMap.id := by
    have hgf_id : g.comp f = LinearMap.id := LinearMap.ext hgf
    rw [← LinearMap.lTensor_comp, hgf_id, LinearMap.lTensor_id]
  exact DFunLike.congr_fun hcomp z

private lemma leftInverse_rTensor {R : Type*} [CommRing R]
    (M : Type*) [AddCommGroup M] [Module R M]
    {N S : Type*} [AddCommGroup N] [Module R N] [AddCommGroup S] [Module R S]
    {f : N →ₗ[R] S} {g : S →ₗ[R] N} (hgf : Function.LeftInverse g f) :
    Function.LeftInverse (g.rTensor M) (f.rTensor M) := fun z ↦ by
  have hcomp : (g.rTensor M).comp (f.rTensor M) = LinearMap.id := by
    have hgf_id : g.comp f = LinearMap.id := LinearMap.ext hgf
    rw [← LinearMap.rTensor_comp, hgf_id, LinearMap.rTensor_id]
  exact DFunLike.congr_fun hcomp z

end TensorLeftInverseHelpers

section AdicIdealSeparatedness

open TensorProduct

variable {R : Type*} [CommRing R]

namespace Module

/-- Over a commutative ring $R$, an $R$-module $M$ is *$J$-adically ideal separated* for an ideal
$J \le R$ if $I \otimes_R M$ satisfies `IsHausdorff` for $J$ for every finitely generated ideal
$I \le R$. -/
def IsAdicallyIdealSeparated (J : Ideal R) (M : Type*) [AddCommGroup M] [Module R M] : Prop :=
  ∀ ⦃I : Ideal R⦄, I.FG → IsHausdorff J (I ⊗[R] M)

/-- Definitional equality unfolding `Module.IsAdicallyIdealSeparated`. -/
theorem isAdicallyIdealSeparated_def (J : Ideal R) (M : Type*) [AddCommGroup M] [Module R M] :
    IsAdicallyIdealSeparated J M = ∀ ⦃I : Ideal R⦄, I.FG → IsHausdorff J (I ⊗[R] M) :=
  rfl

/-- Over a commutative ring $R$, an $R$-module $M$ satisfies `Module.IsAdicallyIdealSeparated` for
$J \le R$ if and only if $I \otimes_R M$ satisfies `IsHausdorff` for $J$ for every finitely
generated ideal $I \le R$. -/
@[simp, grind =]
theorem isAdicallyIdealSeparated_iff (J : Ideal R) (M : Type*) [AddCommGroup M] [Module R M] :
    IsAdicallyIdealSeparated J M ↔ ∀ ⦃I : Ideal R⦄, I.FG → IsHausdorff J (I ⊗[R] M) :=
  Iff.rfl

/-- Over a commutative ring $R$, every $R$-module $M$ is $\bot$-adically ideal separated
(`Module.IsAdicallyIdealSeparated`). -/
theorem isAdicallyIdealSeparated_bot (M : Type*) [AddCommGroup M] [Module R M] :
    IsAdicallyIdealSeparated (⊥ : Ideal R) M :=
  fun _ _ ↦ inferInstance

/-- Over a Noetherian commutative ring $R$, an $R$-module $M$ satisfies
`Module.IsAdicallyIdealSeparated` for $J \le R$ if and only if $I \otimes_R M$ satisfies
`IsHausdorff` for $J$ for every ideal $I \le R$. -/
theorem isAdicallyIdealSeparated_iff_forall_ideal [IsNoetherianRing R] (J : Ideal R) (M : Type*)
    [AddCommGroup M] [Module R M] :
    IsAdicallyIdealSeparated J M ↔ ∀ I : Ideal R, IsHausdorff J (I ⊗[R] M) :=
  ⟨fun h I ↦ h (IsNoetherian.noetherian I), fun h I _ ↦ h I⟩

/-- Over a Noetherian commutative ring $R$, if $M$ satisfies `Module.IsAdicallyIdealSeparated` for
$J \le R$, then $I \otimes_R M$ satisfies `IsHausdorff` for $J$ for every ideal $I \le R$. -/
theorem IsAdicallyIdealSeparated.isHausdorff_tensorProduct [IsNoetherianRing R]
    {J : Ideal R} {M : Type*} [AddCommGroup M] [Module R M]
    (hM : IsAdicallyIdealSeparated J M) (I : Ideal R) :
    IsHausdorff J (I ⊗[R] M) :=
  hM (IsNoetherian.noetherian I)

/-- Over a commutative ring $R$, every $J$-adically ideal separated $R$-module $M$
(`Module.IsAdicallyIdealSeparated`) satisfies `IsHausdorff` for $J$. -/
theorem IsAdicallyIdealSeparated.isHausdorff {J : Ideal R} {M : Type*}
    [AddCommGroup M] [Module R M] (hM : IsAdicallyIdealSeparated J M) :
    IsHausdorff J M := by
  have htop : (⊤ : Ideal R).FG := ⟨{1}, by simp⟩
  have e : (⊤ : Ideal R) ⊗[R] M ≃ₗ[R] M :=
    (LinearEquiv.rTensor M Submodule.topEquiv).trans (TensorProduct.lid R M)
  exact (IsHausdorff.congr_linearEquiv e).mp (hM htop)

/-- Over a commutative ring $R$, an $I$-adically ideal separated $R$-module $M$
(`Module.IsAdicallyIdealSeparated`) is $J$-adically ideal separated whenever $J^k \le I$ for some
$k \in \mathbb{N}$. -/
theorem IsAdicallyIdealSeparated.of_pow_le {I J : Ideal R} {M : Type*}
    [AddCommGroup M] [Module R M] (hM : IsAdicallyIdealSeparated I M) {k : ℕ}
    (hJI : J ^ k ≤ I) : IsAdicallyIdealSeparated J M := fun K hK ↦ by
  have : IsHausdorff I (K ⊗[R] M) := hM hK
  exact .of_pow_le hJI

/-- Over a commutative ring $R$, an $I$-adically ideal separated $R$-module $M$
(`Module.IsAdicallyIdealSeparated`) is $J$-adically ideal separated for every ideal $J \le I$. -/
theorem IsAdicallyIdealSeparated.of_le {I J : Ideal R} {M : Type*}
    [AddCommGroup M] [Module R M] (hM : IsAdicallyIdealSeparated I M) (hJI : J ≤ I) :
    IsAdicallyIdealSeparated J M := fun K hK ↦ by
  have : IsHausdorff I (K ⊗[R] M) := hM hK
  exact .of_le hJI

/-- Over a commutative ring $R$, $J$-adic ideal separatedness (`Module.IsAdicallyIdealSeparated`)
descends along any $R$-linear map $f : N \to_R M$ admitting an $R$-linear left inverse
$g : M \to_R N$. -/
theorem IsAdicallyIdealSeparated.of_leftInverse {J : Ideal R} {N M : Type*}
    [AddCommGroup N] [Module R N] [AddCommGroup M] [Module R M]
    {f : N →ₗ[R] M} {g : M →ₗ[R] N} (hgf : Function.LeftInverse g f)
    (hM : IsAdicallyIdealSeparated J M) : IsAdicallyIdealSeparated J N :=
  fun I hI ↦ (hM hI).of_leftInverse (leftInverse_lTensor I hgf)

/-- Over a commutative ring $R$, $J$-adic ideal separatedness (`Module.IsAdicallyIdealSeparated`)
is invariant under any $R$-linear equivalence $e : N \simeq_R M$. -/
theorem _root_.LinearEquiv.isAdicallyIdealSeparated_iff {J : Ideal R} {N M : Type*}
    [AddCommGroup N] [Module R N] [AddCommGroup M] [Module R M] (e : N ≃ₗ[R] M) :
    IsAdicallyIdealSeparated J N ↔ IsAdicallyIdealSeparated J M :=
  ⟨fun hN ↦ hN.of_leftInverse (f := e.symm.toLinearMap) (g := e.toLinearMap) e.apply_symm_apply,
   fun hM ↦ hM.of_leftInverse (f := e.toLinearMap) (g := e.symm.toLinearMap) e.symm_apply_apply⟩

/-- Over a Noetherian commutative ring $R$, every finitely generated $R$-module $M$ satisfies
`Module.IsAdicallyIdealSeparated` for any ideal $J \le J(R)$ contained in `Ring.jacobson`. -/
theorem IsAdicallyIdealSeparated.of_isNoetherianRing_of_le_jacobson [IsNoetherianRing R]
    {J : Ideal R} (M : Type*) [AddCommGroup M] [Module R M] [Module.Finite R M]
    (hJ : J ≤ Ring.jacobson R) : IsAdicallyIdealSeparated J M := fun I hI ↦ by
  have : Module.Finite R I := Module.Finite.iff_fg.mpr hI
  exact .of_le_jacobson J (I ⊗[R] M) hJ

/-- Over a Noetherian local ring $R$, every finitely generated $R$-module $M$ satisfies
`Module.IsAdicallyIdealSeparated` for every proper ideal $J \neq \top$. -/
theorem IsAdicallyIdealSeparated.of_isNoetherianRing_of_isLocalRing
    [IsNoetherianRing R] [IsLocalRing R]
    {J : Ideal R} (M : Type*) [AddCommGroup M] [Module R M] [Module.Finite R M]
    (hJ : J ≠ ⊤) : IsAdicallyIdealSeparated J M := fun I hI ↦ by
  have : Module.Finite R I := Module.Finite.iff_fg.mpr hI
  exact .of_isLocalRing J (I ⊗[R] M) hJ

/-- Over a commutative ring $R$, if every finite subset of an $R$-module $M$ is contained in the
range of a split $R$-linear map from a $J$-adically ideal separated module $N_a$
(`Module.IsAdicallyIdealSeparated`), then $M$ is $J$-adically ideal separated. -/
theorem IsAdicallyIdealSeparated.of_forall_finset_subset_range_leftInverse {J : Ideal R}
    {M : Type*} [AddCommGroup M] [Module R M] {ι : Type*} {N : ι → Type*}
    [∀ a, AddCommGroup (N a)] [∀ a, Module R (N a)]
    (f : ∀ a, N a →ₗ[R] M) (g : ∀ a, M →ₗ[R] N a)
    (hgf : ∀ a, Function.LeftInverse (g a) (f a))
    (hsep : ∀ a, IsAdicallyIdealSeparated J (N a))
    (hcov : ∀ s : Finset M, ∃ a, (s : Set M) ⊆ Set.range (f a)) :
    IsAdicallyIdealSeparated J M := by
  intro I hI
  refine IsHausdorff.of_forall_mem_range_leftInverse
    (fun a ↦ (f a).lTensor I) (fun a ↦ (g a).lTensor I)
    (fun a ↦ leftInverse_lTensor I (hgf a)) (fun a ↦ hsep a hI) (fun z ↦ ?_)
  rcases TensorProduct.exists_finset z with ⟨s, hs⟩
  classical
  rcases hcov (s.image Prod.snd) with ⟨a, ha⟩
  refine ⟨a, ?_⟩
  rw [← LinearMap.coe_range, SetLike.mem_coe, hs]
  refine Submodule.sum_mem _ fun p hp ↦ ?_
  have hp2 : p.2 ∈ Set.range (f a) := ha (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hp))
  rcases hp2 with ⟨y, hy⟩
  exact ⟨p.1 ⊗ₜ[R] y, by simp [hy]⟩

end Module

namespace IsHausdorff

/-- Over a commutative ring $R$, if an $R$-module $M$ is flat (`Module.Flat`) and satisfies
`IsHausdorff` for an ideal $J \le R$, then $I \otimes_R M$ satisfies `IsHausdorff` for $J$ for
every ideal $I \le R$. -/
theorem ideal_tensorProduct_of_flat {J : Ideal R} {M : Type*}
    [AddCommGroup M] [Module R M] [Module.Flat R M] (hM : IsHausdorff J M) (I : Ideal R) :
    IsHausdorff J (I ⊗[R] M) := by
  have hinj : Function.Injective (I.subtype.rTensor M) :=
    Module.Flat.rTensor_preserves_injective_linearMap I.subtype Subtype.val_injective
  have hR : IsHausdorff J (R ⊗[R] M) :=
    (congr_linearEquiv (TensorProduct.lid R M).symm).mp hM
  exact hR.of_injective hinj

end IsHausdorff

namespace Module

/-- Over a commutative ring $R$, every flat $R$-module $M$ (`Module.Flat`) satisfying `IsHausdorff`
for an ideal $J \le R$ is $J$-adically ideal separated (`Module.IsAdicallyIdealSeparated`). -/
theorem IsAdicallyIdealSeparated.of_flat_of_isHausdorff {J : Ideal R} {M : Type*}
    [AddCommGroup M] [Module R M] [Module.Flat R M] (hM : IsHausdorff J M) :
    IsAdicallyIdealSeparated J M :=
  fun I _ ↦ hM.ideal_tensorProduct_of_flat I

end Module

end AdicIdealSeparatedness

section AdicModuleSeparatedness

open TensorProduct

/- `R` and the test modules `M` are placed in the same universe `u` so that
`IsAdicallyModuleSeparated J S : Prop` does not carry a dangling universe parameter for `M`, while
`S : Type v` remains in an independent universe `v`. -/
universe u v

namespace Module

variable {R : Type u} [CommRing R]

/-- Over a commutative ring $R$, an $R$-module $S$ is *$J$-adically module-separated* for an ideal
$J \le R$ if $S \otimes_R M$ satisfies `IsHausdorff` for $J$ for every finitely generated
$R$-module $M$. -/
def IsAdicallyModuleSeparated (J : Ideal R) (S : Type v) [AddCommGroup S] [Module R S] : Prop :=
  ∀ (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M],
    IsHausdorff J (S ⊗[R] M)

/-- Definitional equality unfolding `Module.IsAdicallyModuleSeparated`. -/
theorem isAdicallyModuleSeparated_def (J : Ideal R) (S : Type v) [AddCommGroup S] [Module R S] :
    IsAdicallyModuleSeparated J S =
      ∀ (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M],
        IsHausdorff J (S ⊗[R] M) :=
  rfl

/-- Over a commutative ring $R$, an $R$-module $S$ satisfies `Module.IsAdicallyModuleSeparated` for
$J \le R$ if and only if $S \otimes_R M$ satisfies `IsHausdorff` for $J$ for every finitely
generated $R$-module $M$. -/
@[simp, grind =]
theorem isAdicallyModuleSeparated_iff (J : Ideal R) (S : Type v) [AddCommGroup S] [Module R S] :
    IsAdicallyModuleSeparated J S ↔
      ∀ (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M],
        IsHausdorff J (S ⊗[R] M) :=
  Iff.rfl

/-- Over a commutative ring $R$, every $R$-module $S$ is $\bot$-adically module-separated
(`Module.IsAdicallyModuleSeparated`). -/
theorem isAdicallyModuleSeparated_bot (S : Type v) [AddCommGroup S] [Module R S] :
    IsAdicallyModuleSeparated (⊥ : Ideal R) S :=
  fun _ _ _ _ ↦ inferInstance

/-- Over a commutative ring $R$, every $J$-adically module-separated $R$-module $S$
(`Module.IsAdicallyModuleSeparated`) is $J$-adically ideal separated
(`Module.IsAdicallyIdealSeparated`). -/
theorem IsAdicallyModuleSeparated.isAdicallyIdealSeparated {J : Ideal R}
    {S : Type v} [AddCommGroup S] [Module R S] (hS : IsAdicallyModuleSeparated J S) :
    IsAdicallyIdealSeparated J S := by
  intro I hI
  have : Module.Finite R I := Module.Finite.iff_fg.mpr hI
  exact (IsHausdorff.tensorProduct_comm_iff J S I).mp (hS I)

/-- Over a commutative ring $R$, every $J$-adically module-separated $R$-module $S$
(`Module.IsAdicallyModuleSeparated`) satisfies `IsHausdorff` for $J$. -/
theorem IsAdicallyModuleSeparated.isHausdorff {J : Ideal R}
    {S : Type v} [AddCommGroup S] [Module R S] (hS : IsAdicallyModuleSeparated J S) :
    IsHausdorff J S :=
  hS.isAdicallyIdealSeparated.isHausdorff

/-- Over a commutative ring $R$, an $I$-adically module-separated $R$-module $S$
(`Module.IsAdicallyModuleSeparated`) is $J$-adically module-separated whenever $J^k \le I$ for some
$k \in \mathbb{N}$. -/
theorem IsAdicallyModuleSeparated.of_pow_le {I J : Ideal R}
    {S : Type v} [AddCommGroup S] [Module R S] (hS : IsAdicallyModuleSeparated I S) {k : ℕ}
    (hJI : J ^ k ≤ I) : IsAdicallyModuleSeparated J S := fun M _ _ _ ↦ by
  have : IsHausdorff I (S ⊗[R] M) := hS M
  exact .of_pow_le hJI

/-- Over a commutative ring $R$, an $I$-adically module-separated $R$-module $S$
(`Module.IsAdicallyModuleSeparated`) is $J$-adically module-separated for every ideal $J \le I$. -/
theorem IsAdicallyModuleSeparated.of_le {I J : Ideal R}
    {S : Type v} [AddCommGroup S] [Module R S] (hS : IsAdicallyModuleSeparated I S) (hJI : J ≤ I) :
    IsAdicallyModuleSeparated J S := fun M _ _ _ ↦ by
  have : IsHausdorff I (S ⊗[R] M) := hS M
  exact .of_le hJI

/-- Over a commutative ring $R$, $J$-adic module separatedness (`Module.IsAdicallyModuleSeparated`)
descends along any $R$-linear map $f : N \to_R S$ admitting an $R$-linear left inverse
$g : S \to_R N$. -/
theorem IsAdicallyModuleSeparated.of_leftInverse {J : Ideal R} {N : Type*} {S : Type v}
    [AddCommGroup N] [Module R N] [AddCommGroup S] [Module R S]
    {f : N →ₗ[R] S} {g : S →ₗ[R] N} (hgf : Function.LeftInverse g f)
    (hS : IsAdicallyModuleSeparated J S) : IsAdicallyModuleSeparated J N :=
  fun M _ _ _ ↦ (hS M).of_leftInverse (leftInverse_rTensor M hgf)

/-- Over a commutative ring $R$, $J$-adic module separatedness (`Module.IsAdicallyModuleSeparated`)
is invariant under any $R$-linear equivalence $e : N \simeq_R S$. -/
theorem _root_.LinearEquiv.isAdicallyModuleSeparated_iff {J : Ideal R} {N : Type*} {S : Type v}
    [AddCommGroup N] [Module R N] [AddCommGroup S] [Module R S] (e : N ≃ₗ[R] S) :
    IsAdicallyModuleSeparated J N ↔ IsAdicallyModuleSeparated J S :=
  ⟨fun hN ↦ hN.of_leftInverse (f := e.symm.toLinearMap) (g := e.toLinearMap) e.apply_symm_apply,
   fun hS ↦ hS.of_leftInverse (f := e.toLinearMap) (g := e.symm.toLinearMap) e.symm_apply_apply⟩

/-- Over a Noetherian commutative ring $R$, every finitely generated $R$-module $S$ satisfies
`Module.IsAdicallyModuleSeparated` for any ideal $J \le J(R)$ contained in `Ring.jacobson`. -/
theorem IsAdicallyModuleSeparated.of_isNoetherianRing_of_le_jacobson [IsNoetherianRing R]
    {J : Ideal R} (S : Type v) [AddCommGroup S] [Module R S] [Module.Finite R S]
    (hJ : J ≤ Ring.jacobson R) : IsAdicallyModuleSeparated J S :=
  fun M _ _ _ ↦ .of_le_jacobson J (S ⊗[R] M) hJ

/-- Over a Noetherian local ring $R$, every finitely generated $R$-module $S$ satisfies
`Module.IsAdicallyModuleSeparated` for every proper ideal $J \neq \top$. -/
theorem IsAdicallyModuleSeparated.of_isNoetherianRing_of_isLocalRing
    [IsNoetherianRing R] [IsLocalRing R]
    {J : Ideal R} (S : Type v) [AddCommGroup S] [Module R S] [Module.Finite R S]
    (hJ : J ≠ ⊤) : IsAdicallyModuleSeparated J S :=
  fun M _ _ _ ↦ .of_isLocalRing J (S ⊗[R] M) hJ

/-- Over a commutative ring $R$, if every finite subset of an $R$-module $S$ is contained in the
range of a split $R$-linear map from a $J$-adically module-separated module $N_a$
(`Module.IsAdicallyModuleSeparated`), then $S$ is $J$-adically module-separated. -/
theorem IsAdicallyModuleSeparated.of_forall_finset_subset_range_leftInverse {J : Ideal R}
    {S : Type v} [AddCommGroup S] [Module R S] {ι : Type*} {N : ι → Type*}
    [∀ a, AddCommGroup (N a)] [∀ a, Module R (N a)]
    (f : ∀ a, N a →ₗ[R] S) (g : ∀ a, S →ₗ[R] N a)
    (hgf : ∀ a, Function.LeftInverse (g a) (f a))
    (hsep : ∀ a, IsAdicallyModuleSeparated J (N a))
    (hcov : ∀ s : Finset S, ∃ a, (s : Set S) ⊆ Set.range (f a)) :
    IsAdicallyModuleSeparated J S := by
  intro M _ _ _
  refine IsHausdorff.of_forall_mem_range_leftInverse
    (fun a ↦ (f a).rTensor M) (fun a ↦ (g a).rTensor M)
    (fun a ↦ leftInverse_rTensor M (hgf a)) (fun a ↦ hsep a M) (fun z ↦ ?_)
  rcases TensorProduct.exists_finset z with ⟨s, hs⟩
  classical
  rcases hcov (s.image Prod.fst) with ⟨a, ha⟩
  refine ⟨a, ?_⟩
  rw [← LinearMap.coe_range, SetLike.mem_coe, hs]
  refine Submodule.sum_mem _ fun p hp ↦ ?_
  have hp1 : p.1 ∈ Set.range (f a) := ha (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hp))
  rcases hp1 with ⟨y, hy⟩
  exact ⟨y ⊗ₜ[R] p.2, by simp [hy]⟩

end Module

namespace IsHausdorff

/-- As a $\mathbb{Z}$-module, $\mathbb{Z}$ satisfies `IsHausdorff` with respect to the principal
ideal $(2) \le \mathbb{Z}$. -/
theorem int_span_two : IsHausdorff (Ideal.span {(2 : ℤ)}) ℤ := by
  refine IsHausdorff.of_isDomain _ ?_
  rw [Ne, Ideal.eq_top_iff_one, Ideal.mem_span_singleton]
  decide

/-- As a $\mathbb{Z}$-module, $\mathbb{Z}/3\mathbb{Z}$ does not satisfy `IsHausdorff` with respect
to $(2) \le \mathbb{Z}$. -/
theorem not_zmod_three_span_two : ¬ IsHausdorff (Ideal.span {(2 : ℤ)}) (ZMod 3) := by
  rw [iff_forall_mem_pow_smul_top]
  push Not
  refine ⟨(1 : ZMod 3), fun n ↦ ?_, by decide⟩
  rw [Ideal.span_singleton_pow]
  have hmem : (2 : ℤ) ^ n ∈ Ideal.span {(2 : ℤ) ^ n} := Ideal.mem_span_singleton_self _
  have hunit : ((2 : ℤ) ^ n) • ((2 : ZMod 3) ^ n) = (1 : ZMod 3) := by
    rw [zsmul_eq_mul, Int.cast_pow, Int.cast_ofNat, ← mul_pow]
    have h4 : (2 : ZMod 3) * 2 = 1 := by decide
    rw [h4, one_pow]
  rw [← hunit]
  exact Submodule.smul_mem_smul hmem Submodule.mem_top

end IsHausdorff

namespace Module

/-- As a $\mathbb{Z}$-module, $\mathbb{Z}$ is $(2)$-adically ideal separated
(`Module.IsAdicallyIdealSeparated`). -/
theorem isAdicallyIdealSeparated_int_span_two :
    IsAdicallyIdealSeparated (Ideal.span {(2 : ℤ)}) ℤ :=
  IsAdicallyIdealSeparated.of_flat_of_isHausdorff IsHausdorff.int_span_two

/-- As a $\mathbb{Z}$-module, $\mathbb{Z}$ is not $(2)$-adically module-separated
(`Module.IsAdicallyModuleSeparated`), witnessed by the finitely generated $\mathbb{Z}$-module
$\mathbb{Z}/3\mathbb{Z}$. -/
theorem not_isAdicallyModuleSeparated_int_span_two :
    ¬ IsAdicallyModuleSeparated (Ideal.span {(2 : ℤ)}) ℤ := fun h ↦
  IsHausdorff.not_zmod_three_span_two
    ((IsHausdorff.congr_linearEquiv (TensorProduct.lid ℤ (ZMod 3))).mp (h (ZMod 3)))

/-- As a $\mathbb{Z}$-module, $\mathbb{Z}/3\mathbb{Z}$ is not $(2)$-adically ideal separated
(`Module.IsAdicallyIdealSeparated`). -/
theorem not_isAdicallyIdealSeparated_zmod_three_span_two :
    ¬ IsAdicallyIdealSeparated (Ideal.span {(2 : ℤ)}) (ZMod 3) :=
  fun h ↦ IsHausdorff.not_zmod_three_span_two h.isHausdorff

/-- Over $\mathbb{Z}/4\mathbb{Z}$, $\mathbb{Z}/4\mathbb{Z}$ is $(2)$-adically module-separated
(`Module.IsAdicallyModuleSeparated`) with respect to $(2) \le \mathbb{Z}/4\mathbb{Z}$. -/
theorem isAdicallyModuleSeparated_zmod_four_span_two :
    IsAdicallyModuleSeparated (Ideal.span {(2 : ZMod 4)}) (ZMod 4) := by
  intro M _ _ _
  rw [IsHausdorff.iff_forall_mem_pow_smul_top]
  intro x hx
  have h2 := hx 2
  have hpow : (Ideal.span {(2 : ZMod 4)}) ^ 2 = ⊥ := by
    rw [Ideal.span_singleton_pow]
    have h0 : (2 : ZMod 4) ^ 2 = 0 := by decide
    rw [h0, Ideal.span_singleton_eq_bot]
  rw [hpow] at h2
  simpa using h2

/-- As a $\mathbb{Z}$-module, $\mathbb{Z}/3\mathbb{Z}$ is not $(2)$-adically module-separated
(`Module.IsAdicallyModuleSeparated`). -/
theorem not_isAdicallyModuleSeparated_zmod_three_span_two :
    ¬ IsAdicallyModuleSeparated (Ideal.span {(2 : ℤ)}) (ZMod 3) :=
  fun h ↦ not_isAdicallyIdealSeparated_zmod_three_span_two h.isAdicallyIdealSeparated

end Module

end AdicModuleSeparatedness
