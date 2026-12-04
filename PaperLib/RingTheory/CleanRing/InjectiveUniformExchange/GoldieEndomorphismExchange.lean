module

public import PaperLib.RingTheory.Noncommutative.SingularIdealNonsingular.RightSingularClosure
public import Mathlib.RingTheory.LocalRing.Defs

import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.Submodule.LinearMap
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.Algebra.Group.Idempotent
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.Tactic.NoncommRing

/-!
# Finite Goldie Rank Monomorphisms, Uniform Endomorphism Rings, and Clean/Exchange Decompositions

This module develops Miyashita--Goldie's essential-image theorem for injective endomorphisms of
finite-Goldie-rank modules, the endomorphism ring structure of uniform, uniform nonsingular, and
injective uniform modules (Matlis's local-endomorphism theorem), the Matlis--Papp finite
decomposition of finite-rank injective modules into injective uniform summands, and the
Peirce--Schur complement theorem proving that the endomorphism ring of any finite direct sum of
local-endomorphism (in particular, injective uniform) summands is clean and exchange.

All results are proved unconditionally under standard Lean axioms.

## Main declarations

- `RingTheory.GoldieUniformSingular.isEssentialSubmodule_range_of_injective_of_hasFiniteUniformDim`:
  **Miyashita--Goldie essential-image theorem** -- every injective endomorphism of a module with
  finite Goldie uniform dimension has essential image.
- `RingTheory.GoldieUniformSingular.essentialMono_surj_criterion_finiteGoldie`: an injective
  endomorphism `f` of a finite-Goldie-rank module `M` is surjective iff `LinearMap.range f` is
  essentially closed (and automatically bijective whenever `M` is injective).
- `RingTheory.GoldieUniformSingular.eq_zero_of_isEssentialSubmodule_ker_of_isNonsingular`,
  `RingTheory.GoldieUniformSingular.noZeroDivisors_end_of_isUniform_isNonsingular`: any linear map
  with essential kernel into a nonsingular module vanishes, so `Module.End R U` has no nonzero
  zero-divisors for every uniform nonsingular module `U`.
- `RingTheory.GoldieUniformSingular.isLocalRing_end_of_isUniform_of_injective`: **Matlis's
  theorem** -- the endomorphism ring of every injective uniform module is a local ring.
- `RingTheory.GoldieUniformSingular.isClean_of_orthogonal_idempotent_corners`,
  `RingTheory.GoldieUniformSingular.isClean_end_pi_fin_of_isLocalRing`: **Peirce--Schur
  complement / Han--Nicholson theorem** -- any ring with complementary clean corners is clean (and
  exchange), so the endomorphism ring of a finite direct sum of local-endomorphism summands is
  clean and exchange.
- `RingTheory.GoldieUniformSingular.exists_fin_injective_uniform_decomp_of_hasFiniteUniformDim`,
  `end_isClean_and_isExchange_of_moduleInjective_of_hasFiniteUniformDim`:
  every injective module of finite Goldie rank decomposes into a finite direct sum of injective
  uniform summands, and its endomorphism ring is both clean and exchange.

## References

- T. Y. Lam, *Lectures on Modules and Rings*, Graduate Texts in Mathematics 189, Springer, 1999,
  Sections 3, 6, 7.
- K. R. Goodearl and R. B. Warfield, Jr., *An Introduction to Noncommutative Noetherian Rings*,
  2nd ed., Cambridge Univ. Press, 2004, Chapters 5 and 7.
- W. K. Nicholson, *Lifting idempotents and exchange rings*, Trans. Amer. Math. Soc. 229 (1977),
  269--278.
- J. Han and W. K. Nicholson, *Extensions of clean rings*, Comm. Algebra 29 (2001), 2589--2595.
-/

public section

namespace RingTheory.GoldieUniformSingular

/-! ### 1. Miyashita--Goldie Essential-Image Theorem and Surjectivity Criteria -/

section MiyashitaGoldie

variable {R : Type*} {M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- **Miyashita--Goldie essential-image theorem**: every injective `R`-module endomorphism
`f : M →ₗ[R] M` of a module with finite Goldie uniform dimension has essential image
`LinearMap.range f ≤_e M`. -/
theorem isEssentialSubmodule_range_of_injective_of_hasFiniteUniformDim
    (hM : HasFiniteUniformDim R M) {f : M →ₗ[R] M} (hf : Function.Injective f) :
    IsEssentialSubmodule (LinearMap.range f) := by
  rw [isEssentialSubmodule_iff]
  intro K hK
  by_contra hKne
  let U : ℕ → Submodule R M := fun n ↦ K.map ((f ^ n : Module.End R M))
  have hfpow_inj : ∀ n : ℕ, Function.Injective (f ^ n : Module.End R M) := by
    intro n
    induction n with
    | zero => exact Function.injective_id
    | succ n ih =>
      rw [pow_succ]
      exact ih.comp hf
  have hUne : ∀ n : ℕ, U n ≠ ⊥ := by
    intro n hbot
    apply hKne
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hmem : (f ^ n : Module.End R M) x ∈ U n := ⟨x, hx, rfl⟩
    rw [hbot] at hmem
    exact hfpow_inj n (by simpa using hmem)
  have hdisj : ∀ n : ℕ, Disjoint (⨆ k < n, U k) (LinearMap.range (f ^ n : Module.End R M)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hsplit : (⨆ k < n + 1, U k) = (⨆ k < n, U k) ⊔ U n := by
        apply le_antisymm
        · refine iSup₂_le fun k hk ↦ ?_
          rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
          · exact le_sup_of_le_left (le_iSup₂_of_le k hlt le_rfl)
          · exact le_sup_right
        · exact sup_le (iSup₂_le fun k hk ↦ le_iSup₂_of_le k (Nat.lt_succ_of_lt hk) le_rfl)
            (le_iSup₂_of_le n (Nat.lt_succ_self n) le_rfl)
      rw [hsplit, disjoint_iff, Submodule.eq_bot_iff]
      rintro x ⟨hxSup, ⟨w, rfl⟩⟩
      obtain ⟨y, hy, z, hzU, hyz⟩ := Submodule.mem_sup.mp hxSup
      obtain ⟨k, hkK, rfl⟩ := hzU
      have hpow_succ : (f ^ (n + 1) : Module.End R M) w =
          (f ^ n : Module.End R M) (f w) := by
        rw [pow_succ]; rfl
      have hy_eq : y = (f ^ n : Module.End R M) (f w - k) := by
        rw [map_sub, ← hpow_succ]
        exact eq_sub_of_add_eq hyz
      have hy_mem : y ∈ (⨆ j < n, U j) ⊓ LinearMap.range (f ^ n : Module.End R M) :=
        ⟨hy, ⟨f w - k, hy_eq.symm⟩⟩
      rw [ih.eq_bot] at hy_mem
      have hy0 : y = 0 := hy_mem
      have hfk : (f ^ n : Module.End R M) k = (f ^ n : Module.End R M) (f w) := by
        rw [← hpow_succ, ← hyz, hy0, zero_add]
      have hk_eq : k = f w := hfpow_inj n hfk
      have hk_mem : k ∈ LinearMap.range f ⊓ K := ⟨⟨w, hk_eq.symm⟩, hkK⟩
      rw [hK] at hk_mem
      have hk0 : k = 0 := hk_mem
      rw [hpow_succ, ← hk_eq, hk0, map_zero]
  apply Module.hasFiniteGoldieDim_iff_not_exists_inf_biSup_lt_eq_bot.mp hM
  refine ⟨U, hUne, fun n ↦ ?_⟩
  rw [eq_bot_iff]
  have hUn_le : U n ≤ LinearMap.range (f ^ n : Module.End R M) := by
    rintro _ ⟨k, -, rfl⟩; exact ⟨k, rfl⟩
  calc U n ⊓ (⨆ k < n, U k)
      ≤ LinearMap.range (f ^ n : Module.End R M) ⊓ (⨆ k < n, U k) := inf_le_inf_right _ hUn_le
    _ = (⨆ k < n, U k) ⊓ LinearMap.range (f ^ n : Module.End R M) := inf_comm _ _
    _ = ⊥ := (hdisj n).eq_bot

/-- A finite-Goldie-rank module cannot embed into a proper essentially closed submodule (in
particular, into a proper complement or proper direct summand). -/
theorem eq_top_of_range_le_isClosedSubmodule (hM : HasFiniteUniformDim R M)
    {f : M →ₗ[R] M} (hf : Function.Injective f) {C : Submodule R M}
    (hC : IsClosedSubmodule C) (hrange : LinearMap.range f ≤ C) :
    C = ⊤ := by
  have hC_ess : IsEssentialSubmodule C :=
    (isEssentialSubmodule_range_of_injective_of_hasFiniteUniformDim hM hf).mono hrange
  have hcomap : IsEssentialSubmodule (C.comap (⊤ : Submodule R M).subtype) := by
    rw [isEssentialSubmodule_def, TauCeti.isEssential_comap_subtype_iff]
    intro x _ hx0
    exact isEssentialSubmodule_iff_forall_exists_smul.mp hC_ess x hx0
  exact isClosedSubmodule_iff.mp hC ⊤ le_top hcomap

/-- **Finite-Goldie-rank monomorphism surjectivity criterion**: for a module `M` with finite Goldie
uniform dimension and an injective endomorphism `f : M →ₗ[R] M`, `f` is surjective if and only if
`LinearMap.range f` is essentially closed in `M`. -/
theorem essentialMono_surj_criterion_finiteGoldie (hM : HasFiniteUniformDim R M)
    {f : M →ₗ[R] M} (hf : Function.Injective f) :
    Function.Surjective f ↔ IsClosedSubmodule (LinearMap.range f) := by
  constructor
  · intro hsurj
    rw [LinearMap.range_eq_top.mpr hsurj]
    exact isClosedSubmodule_top
  · intro hclosed
    exact LinearMap.range_eq_top.mp
      (eq_top_of_range_le_isClosedSubmodule hM hf hclosed le_rfl)

/-- For a finite-Goldie-rank module `M` and an injective endomorphism `f : M →ₗ[R] M`, `f` is
surjective if and only if `LinearMap.range f` is a direct summand of `M`. -/
theorem essentialMono_surj_iff_isCompl_range (hM : HasFiniteUniformDim R M)
    {f : M →ₗ[R] M} (hf : Function.Injective f) :
    Function.Surjective f ↔ ∃ K : Submodule R M, IsCompl (LinearMap.range f) K := by
  constructor
  · intro hsurj
    refine ⟨⊥, ?_⟩
    rw [LinearMap.range_eq_top.mpr hsurj]
    exact isCompl_top_bot
  · rintro ⟨K, hK⟩
    exact (essentialMono_surj_criterion_finiteGoldie hM hf).mpr (isClosedSubmodule_of_isCompl hK)

/-- For a nonsingular finite-Goldie-rank module `M` and an injective endomorphism `f : M →ₗ[R] M`,
`f` is surjective if and only if the cokernel `M ⧸ LinearMap.range f` is nonsingular. -/
theorem essentialMono_surj_iff_isNonsingular_quotient (hM : HasFiniteUniformDim R M)
    (hns : IsNonsingularModule R M) {f : M →ₗ[R] M} (hf : Function.Injective f) :
    Function.Surjective f ↔ IsNonsingularModule R (M ⧸ LinearMap.range f) := by
  rw [essentialMono_surj_criterion_finiteGoldie hM hf,
    isClosedSubmodule_iff_isNonsingular_quotient hns]

/-- Every injective endomorphism of an injective module with finite Goldie uniform dimension is
bijective (an automorphism). -/
theorem bijective_of_injective_of_moduleInjective_of_hasFiniteUniformDim
    [Module.Injective R M] (hM : HasFiniteUniformDim R M)
    {f : M →ₗ[R] M} (hf : Function.Injective f) :
    Function.Bijective f := by
  refine ⟨hf, (essentialMono_surj_iff_isCompl_range hM hf).mpr ?_⟩
  obtain ⟨g, hg⟩ := Module.Injective.out f hf LinearMap.id
  have hg' : ∀ z : M, g (f z) = z := hg
  refine ⟨LinearMap.ker g, ?_, ?_⟩
  · rw [disjoint_iff, Submodule.eq_bot_iff]
    rintro _ ⟨⟨x, rfl⟩, hxker⟩
    have hx0 : x = 0 := (hg' x).symm.trans (LinearMap.mem_ker.mp hxker)
    simp [hx0]
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    have hsplit : x = f (g x) + (x - f (g x)) := (add_sub_cancel _ _).symm
    rw [hsplit]
    refine Submodule.add_mem_sup ⟨g x, rfl⟩ ?_
    rw [LinearMap.mem_ker, map_sub, hg' (g x), sub_self]

end MiyashitaGoldie

/-! ### 2. Endomorphism Rings of Uniform and Uniform Nonsingular Modules -/

section UniformEndomorphism

variable {R : Type*} {M : Type*} {N : Type*} {U : Type*}
variable [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
variable [AddCommGroup U] [Module R U]

/-- Any linear map with essential kernel into a nonsingular module is zero. -/
theorem eq_zero_of_isEssentialSubmodule_ker_of_isNonsingular
    (hN : IsNonsingularModule R N) {f : M →ₗ[R] N}
    (hker : IsEssentialSubmodule (LinearMap.ker f)) :
    f = 0 := by
  ext m
  have hle : (LinearMap.ker f).comap (LinearMap.toSpanSingleton R M m) ≤
      Ideal.torsionOf R N (f m) := by
    intro r hr
    rw [Submodule.mem_comap, LinearMap.toSpanSingleton_apply, LinearMap.mem_ker] at hr
    rw [Ideal.mem_torsionOf_iff, ← map_smul, hr]
  have hess : IsEssentialSubmodule (Ideal.torsionOf R N (f m)) :=
    (hker.comap (LinearMap.toSpanSingleton R M m)).mono hle
  exact (isNonsingularModule_iff_forall_eq_zero.mp hN) (f m) hess

/-- For a uniform module `U`, a linear map `f : U →ₗ[R] N` fails to be injective if and only if
its kernel is essential in `U`. -/
theorem not_injective_iff_isEssentialSubmodule_ker (hU : Module.IsUniform R U) (f : U →ₗ[R] N) :
    ¬ Function.Injective f ↔ IsEssentialSubmodule (LinearMap.ker f) := by
  rw [← LinearMap.ker_eq_bot]
  constructor
  · intro hne
    exact (Module.isUniform_iff.mp hU).2 hne
  · intro hess hbot
    rw [hbot, isEssentialSubmodule_bot_iff] at hess
    have : Nontrivial U := (Module.isUniform_iff.mp hU).1
    exact false_of_nontrivial_of_subsingleton U

/-- Every nonzero endomorphism of a uniform nonsingular module is injective. -/
theorem injective_of_ne_zero_of_isUniform_isNonsingular
    (hU : Module.IsUniform R U) (hns : IsNonsingularModule R U)
    {f : Module.End R U} (hf : f ≠ 0) :
    Function.Injective f := by
  by_contra hni
  have hker : IsEssentialSubmodule (LinearMap.ker f) :=
    (not_injective_iff_isEssentialSubmodule_ker hU f).mp hni
  exact hf (eq_zero_of_isEssentialSubmodule_ker_of_isNonsingular hns hker)

/-- The endomorphism ring of a uniform nonsingular module has no nonzero zero-divisors (neither
left nor right). -/
theorem noZeroDivisors_end_of_isUniform_isNonsingular
    (hU : Module.IsUniform R U) (hns : IsNonsingularModule R U) :
    NoZeroDivisors (Module.End R U) where
  eq_zero_or_eq_zero_of_mul_eq_zero {f g} hfg := by
    by_cases hf : f = 0
    · exact Or.inl hf
    · right
      have hfinj : Function.Injective f :=
        injective_of_ne_zero_of_isUniform_isNonsingular hU hns hf
      ext u
      have h0 : f (g u) = f 0 := by
        change (f * g) u = f 0
        rw [hfg, map_zero]; rfl
      exact hfinj h0

/-- For an injective uniform module `U`, an endomorphism is a unit if and only if it is
injective. -/
theorem isUnit_iff_injective_of_isUniform_of_injective
    (hU : Module.IsUniform R U) [Module.Injective R U] (f : Module.End R U) :
    IsUnit f ↔ Function.Injective f := by
  constructor
  · rintro ⟨u, rfl⟩ x y hxy
    have h1 := congrArg (fun z ↦ (u⁻¹ : (Module.End R U)ˣ).1 z) hxy
    have hinv : ∀ z : U,
        (u⁻¹ : (Module.End R U)ˣ).1 ((u : Module.End R U) z) = z := fun z ↦ by
      change ((u⁻¹ : (Module.End R U)ˣ).1 * (u : Module.End R U)) z = z
      rw [Units.inv_mul]; rfl
    simpa [hinv] using h1
  · intro hinj
    have hfin : HasFiniteUniformDim R U :=
      hasFiniteUniformDim_iff_goldieUniformRank_lt_top.mpr <| by
        rw [(goldieUniformRank_eq_one_iff R U).mpr hU]
        exact WithTop.coe_lt_top 1
    have hbij := bijective_of_injective_of_moduleInjective_of_hasFiniteUniformDim hfin hinj
    let e : U ≃ₗ[R] U := LinearEquiv.ofBijective f hbij
    refine ⟨⟨f, e.symm.toLinearMap, ?_, ?_⟩, rfl⟩
    · ext x; exact e.apply_symm_apply x
    · ext x; exact e.symm_apply_apply x

/-- **Matlis's theorem**: the endomorphism ring of every injective uniform module is a local ring,
with non-units precisely the endomorphisms having essential kernel. -/
theorem isLocalRing_end_of_isUniform_of_injective
    (hU : Module.IsUniform R U) [Module.Injective R U] :
    IsLocalRing (Module.End R U) := by
  have : Nontrivial U := (Module.isUniform_iff.mp hU).1
  have : Nontrivial (Module.End R U) := by
    obtain ⟨x, hx⟩ := exists_ne (0 : U)
    exact ⟨⟨1, 0, fun h ↦ hx (by simpa using congrArg (fun g : Module.End R U ↦ g x) h)⟩⟩
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun f ↦ ?_
  rw [isUnit_iff_injective_of_isUniform_of_injective hU,
    isUnit_iff_injective_of_isUniform_of_injective hU]
  by_contra hboth
  push Not at hboth
  have h1 : LinearMap.ker f ≠ ⊥ := fun h ↦ hboth.1 (LinearMap.ker_eq_bot.mp h)
  have h2 : LinearMap.ker (1 - f) ≠ ⊥ := fun h ↦ hboth.2 (LinearMap.ker_eq_bot.mp h)
  have hinf : LinearMap.ker f ⊓ LinearMap.ker (1 - f) ≠ ⊥ :=
    (Module.isUniform_iff_inf_ne_bot.mp hU).2 h1 h2
  have hex : ∃ u ∈ LinearMap.ker f ⊓ LinearMap.ker (1 - f), u ≠ 0 := by
    by_contra hall; push Not at hall; exact hinf ((Submodule.eq_bot_iff _).mpr hall)
  obtain ⟨u, ⟨hu1, hu2⟩, hu0⟩ := hex
  have hfu : f u = 0 := LinearMap.mem_ker.mp hu1
  have h1fu : u - f u = 0 := LinearMap.mem_ker.mp hu2
  exact hu0 (by simpa [hfu] using h1fu)

/-- For an injective uniform nonsingular module `U`, every nonzero endomorphism is a unit. -/
theorem isUnit_of_ne_zero_of_isUniform_isNonsingular_injective
    (hU : Module.IsUniform R U) (hns : IsNonsingularModule R U) [Module.Injective R U]
    {f : Module.End R U} (hf : f ≠ 0) :
    IsUnit f :=
  (isUnit_iff_injective_of_isUniform_of_injective hU f).mpr
    (injective_of_ne_zero_of_isUniform_isNonsingular hU hns hf)

end UniformEndomorphism

/-! ### 3. Clean and Exchange Decompositions for Direct Sums of Local-Endomorphism Summands -/

section CleanExchangeDecomposition

/-- Every element of a local ring is clean (`x = e + u` with `e^2 = e` and `u` a unit). -/
theorem isClean_of_isLocalRing {S : Type*} [Ring S] [IsLocalRing S] (x : S) :
    ∃ e u : S, IsIdempotentElem e ∧ IsUnit u ∧ x = e + u := by
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self x with hx | h1x
  · exact ⟨0, x, by simp [IsIdempotentElem], hx, (zero_add x).symm⟩
  · refine ⟨1, x - 1, by simp [IsIdempotentElem], ?_, by abel⟩
    have hneg : -(1 - x) = x - 1 := by abel
    rw [← hneg]
    exact h1x.neg

/-- **Nicholson's clean-to-exchange lemma**: every clean element `x = e + u` (`e^2 = e`, `u` unit)
satisfies Nicholson's left-ideal exchange property: there is an idempotent `f` with
`f ∈ Ideal.span {x}` and `1 - f ∈ Ideal.span {1 - x}`. -/
theorem isExchange_of_clean {S : Type*} [Ring S] {x : S}
    (hx : ∃ e u : S, IsIdempotentElem e ∧ IsUnit u ∧ x = e + u) :
    ∃ f : S, IsIdempotentElem f ∧
      f ∈ (Ideal.span {x} : Ideal S) ∧ 1 - f ∈ (Ideal.span {1 - x} : Ideal S) := by
  obtain ⟨e, u, he, ⟨u_unit, rfl⟩, rfl⟩ := hx
  let v : S := (u_unit⁻¹ : Sˣ)
  have huv : (u_unit : S) * v = 1 := u_unit.mul_inv
  have hvu : v * (u_unit : S) = 1 := u_unit.inv_mul
  have he2 : e * e = e := he
  let f : S := v * (1 - e) * (u_unit : S)
  refine ⟨f, ?_, ?_, ?_⟩
  · change f * f = f
    calc f * f
        = v * (1 - e) * ((u_unit : S) * v) * (1 - e) * (u_unit : S) := by simp [f, mul_assoc]
      _ = v * ((1 - e) * (1 - e)) * (u_unit : S) := by rw [huv, mul_one]; simp [mul_assoc]
      _ = f := by
          have h1e : (1 - e) * (1 - e) = 1 - e := by
            calc (1 - e) * (1 - e) = 1 - e - e + e * e := by noncomm_ring
              _ = 1 - e := by rw [he2]; abel
          rw [h1e]
  · have hfx : f = (v * (1 - e)) * (e + (u_unit : S)) := by
      calc f = v * (1 - e) * (u_unit : S) := rfl
        _ = v * ((1 - e) * e + (1 - e) * (u_unit : S)) := by
            have h0 : (1 - e) * e = 0 := by rw [sub_mul, one_mul, he2, sub_self]
            rw [h0, zero_add, mul_assoc]
        _ = (v * (1 - e)) * (e + (u_unit : S)) := by noncomm_ring
    rw [hfx]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
  · have h1fx : 1 - f = (-(v * e)) * (1 - (e + (u_unit : S))) := by
      have h1 : 1 - f = v * e * (u_unit : S) := by
        calc 1 - f = v * (u_unit : S) - v * (1 - e) * (u_unit : S) := by rw [hvu]
          _ = v * e * (u_unit : S) := by noncomm_ring
      rw [h1]
      calc v * e * (u_unit : S)
          = -(v * (e - e * e - e * (u_unit : S))) := by rw [he2]; noncomm_ring
        _ = (-(v * e)) * (1 - (e + (u_unit : S))) := by noncomm_ring
    rw [h1fx]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)

/-- **Peirce--Schur complement clean-ring theorem**: if `e : S` is an idempotent such that every
element in the corner `e S e` (with unit `e`) and every element in `(1 - e) S (1 - e)` (with unit
`1 - e`) decomposes as an idempotent plus a corner-invertible element, then every element of `S` is
clean. -/
theorem isClean_of_orthogonal_idempotent_corners {S : Type*} [Ring S] {e : S}
    (he : IsIdempotentElem e)
    (h1 : ∀ a : S, e * a = a → a * e = a →
      ∃ f u v : S, e * f = f ∧ f * e = f ∧ f * f = f ∧
        e * u = u ∧ u * e = u ∧ e * v = v ∧ v * e = v ∧
        u * v = e ∧ v * u = e ∧ a = f + u)
    (h2 : ∀ d : S, (1 - e) * d = d → d * (1 - e) = d →
      ∃ g w z : S, (1 - e) * g = g ∧ g * (1 - e) = g ∧ g * g = g ∧
        (1 - e) * w = w ∧ w * (1 - e) = w ∧ (1 - e) * z = z ∧ z * (1 - e) = z ∧
        w * z = 1 - e ∧ z * w = 1 - e ∧ d = g + w) :
    ∀ x : S, ∃ f u : S, IsIdempotentElem f ∧ IsUnit u ∧ x = f + u := by
  intro x
  have he2 : e * e = e := he
  have he1e : e * (1 - e) = 0 := by rw [mul_sub, mul_one, he2, sub_self]
  have h1ee : (1 - e) * e = 0 := by rw [sub_mul, one_mul, he2, sub_self]
  have h1e2 : (1 - e) * (1 - e) = 1 - e := by
    calc (1 - e) * (1 - e) = 1 - e - e + e * e := by noncomm_ring
      _ = 1 - e := by rw [he2]; abel
  let a := e * x * e
  let b := e * x * (1 - e)
  let c := (1 - e) * x * e
  let d := (1 - e) * x * (1 - e)
  have haL : e * a = a := by simp only [a, ← mul_assoc, he2]
  have haR : a * e = a := by simp only [a, mul_assoc, he2]
  obtain ⟨f, u, v, hfL, hfR, hf2, huL, huR, hvL, hvR, huv, hvu, ha_eq⟩ := h1 a haL haR
  let d' := d - c * v * b
  have hcL : (1 - e) * c = c := by simp only [c, ← mul_assoc, h1e2]
  have hcR : c * e = c := by simp only [c, mul_assoc, he2]
  have hbL : e * b = b := by simp only [b, ← mul_assoc, he2]
  have hbR : b * (1 - e) = b := by simp only [b, mul_assoc, h1e2]
  have hdL : (1 - e) * d = d := by simp only [d, ← mul_assoc, h1e2]
  have hdR : d * (1 - e) = d := by simp only [d, mul_assoc, h1e2]
  have hd'L : (1 - e) * d' = d' := by
    simp only [d', mul_sub, hdL, ← mul_assoc, hcL]
  have hd'R : d' * (1 - e) = d' := by
    simp only [d', sub_mul, hdR, mul_assoc, hbR]
  obtain ⟨g, w, z, hgL, hgR, hg2, hwL, hwR, hzL, hzR, hwz, hzw, hd'_eq⟩ := h2 d' hd'L hd'R
  have hfg : f * g = 0 := by
    calc f * g = (f * e) * ((1 - e) * g) := by rw [hfR, hgL]
      _ = f * (e * (1 - e)) * g := by simp [mul_assoc]
      _ = 0 := by rw [he1e, mul_zero, zero_mul]
  have hgf : g * f = 0 := by
    calc g * f = (g * (1 - e)) * (e * f) := by rw [hgR, hfL]
      _ = g * ((1 - e) * e) * f := by simp [mul_assoc]
      _ = 0 := by rw [h1ee, mul_zero, zero_mul]
  have hE_idem : IsIdempotentElem (f + g) := by
    change (f + g) * (f + g) = f + g
    calc (f + g) * (f + g) = f * f + f * g + g * f + g * g := by noncomm_ring
      _ = f + g := by rw [hf2, hfg, hgf, hg2, add_zero, add_zero]
  -- Block LDU factorization of U := x - (f + g) = (1 + c * v) * (u + w) * (1 + v * b)
  have hvc : v * c = 0 := by
    calc v * c = (v * e) * ((1 - e) * c) := by rw [hvR, hcL]
      _ = v * (e * (1 - e)) * c := by simp [mul_assoc]
      _ = 0 := by rw [he1e, mul_zero, zero_mul]
  have hbv : b * v = 0 := by
    calc b * v = (b * (1 - e)) * (e * v) := by rw [hbR, hvL]
      _ = b * ((1 - e) * e) * v := by simp [mul_assoc]
      _ = 0 := by rw [h1ee, mul_zero, zero_mul]
  have hvw : v * w = 0 := by
    calc v * w = (v * e) * ((1 - e) * w) := by rw [hvR, hwL]
      _ = v * (e * (1 - e)) * w := by simp [mul_assoc]
      _ = 0 := by rw [he1e, mul_zero, zero_mul]
  have hwv : w * v = 0 := by
    calc w * v = (w * (1 - e)) * (e * v) := by rw [hwR, hvL]
      _ = w * ((1 - e) * e) * v := by simp [mul_assoc]
      _ = 0 := by rw [h1ee, mul_zero, zero_mul]
  have huz : u * z = 0 := by
    calc u * z = (u * e) * ((1 - e) * z) := by rw [huR, hzL]
      _ = u * (e * (1 - e)) * z := by simp [mul_assoc]
      _ = 0 := by rw [he1e, mul_zero, zero_mul]
  have hzu : z * u = 0 := by
    calc z * u = (z * (1 - e)) * (e * u) := by rw [hzR, huL]
      _ = z * ((1 - e) * e) * u := by simp [mul_assoc]
      _ = 0 := by rw [h1ee, mul_zero, zero_mul]
  have hL_unit : IsUnit (1 + c * v) := by
    refine ⟨⟨1 + c * v, 1 - c * v, ?_, ?_⟩, rfl⟩
    · calc (1 + c * v) * (1 - c * v) = 1 - c * (v * c) * v := by noncomm_ring
        _ = 1 := by rw [hvc, mul_zero, zero_mul, sub_zero]
    · calc (1 - c * v) * (1 + c * v) = 1 - c * (v * c) * v := by noncomm_ring
        _ = 1 := by rw [hvc, mul_zero, zero_mul, sub_zero]
  have hD_unit : IsUnit (u + w) := by
    refine ⟨⟨u + w, v + z, ?_, ?_⟩, rfl⟩
    · calc (u + w) * (v + z) = u * v + u * z + w * v + w * z := by noncomm_ring
        _ = e + (1 - e) := by rw [huv, huz, hwv, hwz, add_zero, add_zero]
        _ = 1 := by abel
    · calc (v + z) * (u + w) = v * u + v * w + z * u + z * w := by noncomm_ring
        _ = e + (1 - e) := by rw [hvu, hvw, hzu, hzw, add_zero, add_zero]
        _ = 1 := by abel
  have hR_unit : IsUnit (1 + v * b) := by
    refine ⟨⟨1 + v * b, 1 - v * b, ?_, ?_⟩, rfl⟩
    · calc (1 + v * b) * (1 - v * b) = 1 - v * (b * v) * b := by noncomm_ring
        _ = 1 := by rw [hbv, mul_zero, zero_mul, sub_zero]
    · calc (1 - v * b) * (1 + v * b) = 1 - v * (b * v) * b := by noncomm_ring
        _ = 1 := by rw [hbv, mul_zero, zero_mul, sub_zero]
  have hU_unit : IsUnit ((1 + c * v) * (u + w) * (1 + v * b)) :=
    (hL_unit.mul hD_unit).mul hR_unit
  have hU_expand : (1 + c * v) * (u + w) * (1 + v * b) = u + b + c + (w + c * v * b) := by
    have h12 : (1 + c * v) * (u + w) = u + w + c := by
      calc (1 + c * v) * (u + w)
          = u + w + c * (v * u) + c * (v * w) := by noncomm_ring
        _ = u + w + c := by rw [hvu, hcR, hvw, mul_zero, add_zero]
    rw [h12]
    calc (u + w + c) * (1 + v * b)
        = u + w + c + (u * v) * b + (w * v) * b + c * v * b := by noncomm_ring
      _ = u + b + c + (w + c * v * b) := by rw [huv, hbL, hwv, zero_mul, add_zero]; abel
  have hx_peirce : x = a + b + c + d := by
    simp only [a, b, c, d]
    noncomm_ring
  refine ⟨f + g, (1 + c * v) * (u + w) * (1 + v * b), hE_idem, hU_unit, ?_⟩
  rw [hU_expand, hx_peirce, ha_eq]
  have hd_eq : d = g + (w + c * v * b) := by
    have : d' = g + w := hd'_eq
    simp only [d'] at this
    calc d = d - c * v * b + c * v * b := (sub_add_cancel _ _).symm
      _ = g + w + c * v * b := by rw [this]
      _ = g + (w + c * v * b) := add_assoc _ _ _
  rw [hd_eq]
  abel

/-- If `Module.End R M₁` and `Module.End R M₂` are both clean, then `Module.End R (M₁ × M₂)` is
clean. -/
theorem isClean_end_prod {R M₁ M₂ : Type*} [Ring R]
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    (h1 : ∀ f : Module.End R M₁, ∃ e u : Module.End R M₁,
      IsIdempotentElem e ∧ IsUnit u ∧ f = e + u)
    (h2 : ∀ g : Module.End R M₂, ∃ e u : Module.End R M₂,
      IsIdempotentElem e ∧ IsUnit u ∧ g = e + u) :
    ∀ φ : Module.End R (M₁ × M₂),
      ∃ e u : Module.End R (M₁ × M₂), IsIdempotentElem e ∧ IsUnit u ∧ φ = e + u := by
  let p₁ : Module.End R (M₁ × M₂) := (LinearMap.inl R M₁ M₂).comp (LinearMap.fst R M₁ M₂)
  have hp₁ : IsIdempotentElem p₁ := LinearMap.ext fun ⟨_, _⟩ ↦ rfl
  have h1p₁ : (1 - p₁ : Module.End R (M₁ × M₂)) =
      (LinearMap.inr R M₁ M₂).comp (LinearMap.snd R M₁ M₂) :=
    LinearMap.ext fun ⟨x, y⟩ ↦ Prod.ext (sub_self x) (sub_zero y)
  refine isClean_of_orthogonal_idempotent_corners hp₁ (fun a haL haR ↦ ?_) (fun d hdL hdR ↦ ?_)
  · let a₁ : Module.End R M₁ := (LinearMap.fst R M₁ M₂).comp (a.comp (LinearMap.inl R M₁ M₂))
    obtain ⟨f₁, u₁, hf₁, ⟨u₁_unit, rfl⟩, ha₁_eq⟩ := h1 a₁
    let lift₁ : Module.End R M₁ → Module.End R (M₁ × M₂) :=
      fun h ↦ (LinearMap.inl R M₁ M₂).comp (h.comp (LinearMap.fst R M₁ M₂))
    have hlift_mul : ∀ h₁ h₂, lift₁ h₁ * lift₁ h₂ = lift₁ (h₁ * h₂) :=
      fun _ _ ↦ LinearMap.ext fun ⟨_, _⟩ ↦ rfl
    have hlift_add : ∀ h₁ h₂, lift₁ h₁ + lift₁ h₂ = lift₁ (h₁ + h₂) :=
      fun _ _ ↦ LinearMap.ext fun ⟨_, _⟩ ↦ Prod.ext rfl (add_zero (0 : M₂))
    have hlift_one : lift₁ 1 = p₁ := LinearMap.ext fun ⟨_, _⟩ ↦ rfl
    have hlift_L : ∀ h, p₁ * lift₁ h = lift₁ h := fun _ ↦ LinearMap.ext fun ⟨_, _⟩ ↦ rfl
    have hlift_R : ∀ h, lift₁ h * p₁ = lift₁ h := fun _ ↦ LinearMap.ext fun ⟨_, _⟩ ↦ rfl
    have ha_lift : a = lift₁ a₁ := by
      calc a = p₁ * a * p₁ := by rw [haL, haR]
        _ = lift₁ a₁ := LinearMap.ext fun ⟨_, _⟩ ↦ rfl
    refine ⟨lift₁ f₁, lift₁ (u₁_unit : Module.End R M₁), lift₁ (u₁_unit⁻¹ : (Module.End R M₁)ˣ).1,
      hlift_L _, hlift_R _, ?_, hlift_L _, hlift_R _, hlift_L _, hlift_R _, ?_, ?_, ?_⟩
    · rw [hlift_mul, hf₁]
    · rw [hlift_mul, u₁_unit.mul_inv, hlift_one]
    · rw [hlift_mul, u₁_unit.inv_mul, hlift_one]
    · rw [ha_lift, ha₁_eq, hlift_add]
  · let d₂ : Module.End R M₂ := (LinearMap.snd R M₁ M₂).comp (d.comp (LinearMap.inr R M₁ M₂))
    obtain ⟨g₂, w₂, hg₂, ⟨w₂_unit, rfl⟩, hd₂_eq⟩ := h2 d₂
    let lift₂ : Module.End R M₂ → Module.End R (M₁ × M₂) :=
      fun h ↦ (LinearMap.inr R M₁ M₂).comp (h.comp (LinearMap.snd R M₁ M₂))
    have hlift_mul : ∀ h₁ h₂, lift₂ h₁ * lift₂ h₂ = lift₂ (h₁ * h₂) :=
      fun _ _ ↦ LinearMap.ext fun ⟨_, _⟩ ↦ rfl
    have hlift_add : ∀ h₁ h₂, lift₂ h₁ + lift₂ h₂ = lift₂ (h₁ + h₂) :=
      fun _ _ ↦ LinearMap.ext fun ⟨_, _⟩ ↦ Prod.ext (add_zero (0 : M₁)) rfl
    have hlift_one : lift₂ 1 = 1 - p₁ := by
      rw [h1p₁]; exact LinearMap.ext fun ⟨_, _⟩ ↦ rfl
    have hlift_L : ∀ h, (1 - p₁) * lift₂ h = lift₂ h := by
      rw [h1p₁]; exact fun _ ↦ LinearMap.ext fun ⟨_, _⟩ ↦ rfl
    have hlift_R : ∀ h, lift₂ h * (1 - p₁) = lift₂ h := by
      rw [h1p₁]; exact fun _ ↦ LinearMap.ext fun ⟨_, _⟩ ↦ rfl
    have hd_lift : d = lift₂ d₂ := by
      calc d = (1 - p₁) * d * (1 - p₁) := by rw [hdL, hdR]
        _ = lift₂ d₂ := by rw [h1p₁]; exact LinearMap.ext fun ⟨_, _⟩ ↦ rfl
    refine ⟨lift₂ g₂, lift₂ (w₂_unit : Module.End R M₂), lift₂ (w₂_unit⁻¹ : (Module.End R M₂)ˣ).1,
      hlift_L _, hlift_R _, ?_, hlift_L _, hlift_R _, hlift_L _, hlift_R _, ?_, ?_, ?_⟩
    · rw [hlift_mul, hg₂]
    · rw [hlift_mul, w₂_unit.mul_inv, hlift_one]
    · rw [hlift_mul, w₂_unit.inv_mul, hlift_one]
    · rw [hd_lift, hd₂_eq, hlift_add]

/-- Cleanliness of endomorphism rings transfers along linear equivalences. -/
theorem isClean_end_of_linearEquiv {R M N : Type*} [Ring R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N)
    (hM : ∀ f : Module.End R M, ∃ p u : Module.End R M,
      IsIdempotentElem p ∧ IsUnit u ∧ f = p + u) :
    ∀ g : Module.End R N, ∃ p u : Module.End R N,
      IsIdempotentElem p ∧ IsUnit u ∧ g = p + u := by
  intro g
  let conj : Module.End R M ≃+* Module.End R N :=
    { toFun := fun f ↦ (e.toLinearMap.comp f).comp e.symm.toLinearMap
      invFun := fun h ↦ (e.symm.toLinearMap.comp h).comp e.toLinearMap
      left_inv := fun f ↦ by ext x; simp
      right_inv := fun h ↦ by ext x; simp
      map_mul' := fun f₁ f₂ ↦ by ext x; simp
      map_add' := fun f₁ f₂ ↦ by ext x; simp }
  obtain ⟨p, u, hp, hu, hEq⟩ := hM (conj.symm g)
  refine ⟨conj p, conj u, ?_, hu.map conj.toRingHom, ?_⟩
  · change conj p * conj p = conj p
    rw [← map_mul, hp]
  · rw [← map_add, ← hEq, conj.apply_symm_apply]

/-- **Clean/exchange decomposition for finite direct sums of local-endomorphism summands**:
if `U : Fin n → Type*` is a finite family of `R`-modules with local endomorphism rings, then
every endomorphism of `∀ i : Fin n, U i` is clean and satisfies Nicholson's exchange property. -/
theorem isClean_end_pi_fin_of_isLocalRing.{u, v} {R : Type u} [Ring R] {n : ℕ}
    (U : Fin n → Type v) [∀ i, AddCommGroup (U i)] [∀ i, Module R (U i)]
    [∀ i, IsLocalRing (Module.End R (U i))] :
    (∀ φ : Module.End R (∀ i : Fin n, U i),
      ∃ e u : Module.End R (∀ i : Fin n, U i), IsIdempotentElem e ∧ IsUnit u ∧ φ = e + u) ∧
    (∀ φ : Module.End R (∀ i : Fin n, U i),
      ∃ e : Module.End R (∀ i : Fin n, U i), IsIdempotentElem e ∧
        e ∈ (Ideal.span {φ} : Ideal (Module.End R (∀ i : Fin n, U i))) ∧
        1 - e ∈ (Ideal.span {1 - φ} : Ideal (Module.End R (∀ i : Fin n, U i)))) := by
  have hclean : ∀ (m : ℕ) (V : Fin m → Type v) [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)]
      [∀ i, IsLocalRing (Module.End R (V i))] (φ : Module.End R (∀ i : Fin m, V i)),
      ∃ e u : Module.End R (∀ i : Fin m, V i), IsIdempotentElem e ∧ IsUnit u ∧ φ = e + u := by
    intro m
    induction m with
    | zero =>
      intro V _ _ _ φ
      refine ⟨0, 1, by simp [IsIdempotentElem], isUnit_one, ?_⟩
      exact LinearMap.ext fun _ ↦ funext fun i ↦ i.elim0
    | succ m ih =>
      intro V _ _ _
      let e : (V (Fin.last m) × (∀ i : Fin m, V i.castSucc)) ≃ₗ[R] (∀ i : Fin (m + 1), V i) :=
        { toFun := fun p ↦ Fin.snoc p.2 p.1
          invFun := fun f ↦ (f (Fin.last m), fun i ↦ f i.castSucc)
          left_inv := fun ⟨_, _⟩ ↦ Prod.ext (by simp) (funext fun _ ↦ by simp)
          right_inv := fun f ↦ funext fun i ↦ Fin.lastCases (by simp) (fun j ↦ by simp) i
          map_add' := fun p q ↦ funext fun i ↦ Fin.lastCases (by simp) (fun j ↦ by simp) i
          map_smul' := fun r p ↦ funext fun i ↦ Fin.lastCases (by simp) (fun j ↦ by simp) i }
      exact isClean_end_of_linearEquiv e
        (isClean_end_prod (fun f ↦ isClean_of_isLocalRing f)
          (fun g ↦ ih (fun i ↦ V i.castSucc) g))
  exact ⟨hclean n U, fun φ ↦ isExchange_of_clean (hclean n U φ)⟩

end CleanExchangeDecomposition

/-! ### 4. Matlis--Papp Decomposition of Finite-Rank Injective Modules -/

private lemma moduleInjective_of_retract.{u, v} {R : Type u} [Ring R]
    {A B : Type v} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] [Module.Injective R B]
    (i : A →ₗ[R] B) (p : B →ₗ[R] A) (hpi : ∀ a : A, p (i a) = a) :
    Module.Injective R A := by
  refine ⟨fun {X Y} _ _ _ _ f hf g ↦ ?_⟩
  obtain ⟨h, hh⟩ := Module.Injective.out f hf (i.comp g)
  refine ⟨p.comp h, fun x ↦ ?_⟩
  change p (h (f x)) = g x
  rw [hh x]
  exact hpi (g x)

section InjectiveDecomposition

variable {R : Type*} {M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- Every essentially closed submodule of an injective module is a direct summand. -/
theorem isCompl_of_isClosedSubmodule_of_moduleInjective [Module.Injective R M]
    {E : Submodule R M} (hE : IsClosedSubmodule E) :
    ∃ K : Submodule R M, IsCompl E K :=
  (Module.isExtending_iff_forall_isClosedSubmodule_exists_isCompl.mp
    Module.Injective.instIsExtending) E hE

/-- **Matlis--Papp finite-rank injective decomposition**: every injective module `M` with finite
Goldie uniform dimension `n` is isomorphic to a finite direct sum `∀ i : Fin n, U i` of `n`
injective uniform submodules of `M`. -/
theorem exists_fin_injective_uniform_decomp_of_hasFiniteUniformDim
    [Module.Injective R M] (hM : HasFiniteUniformDim R M) :
    ∃ (n : ℕ) (U : Fin n → Submodule R M),
      goldieUniformRank R M = (n : ℕ∞) ∧
      (∀ i, IsUniformSubmodule (U i)) ∧
      (∀ i, Module.Injective R (U i)) ∧
      Nonempty (M ≃ₗ[R] (∀ i : Fin n, U i)) := by
  have hmain : ∀ (n : ℕ) (N : Submodule R M),
      Module.Injective R N → goldieUniformRank R N = (n : ℕ∞) →
      ∃ (U : Fin n → Submodule R M),
        (∀ i, IsUniformSubmodule (U i)) ∧
        (∀ i, Module.Injective R (U i)) ∧
        Nonempty (N ≃ₗ[R] (∀ i : Fin n, U i)) := by
    intro n
    induction n with
    | zero =>
      intro N _ hrank
      have : Subsingleton N := (goldieUniformRank_eq_zero_iff R N).mp hrank
      refine ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, ⟨?_⟩⟩
      exact
        { toFun := fun _ i ↦ i.elim0
          invFun := fun _ ↦ 0
          left_inv := fun x ↦ Subsingleton.elim 0 x
          right_inv := fun f ↦ funext fun i ↦ i.elim0
          map_add' := fun _ _ ↦ funext fun i ↦ i.elim0
          map_smul' := fun _ _ ↦ funext fun i ↦ i.elim0 }
    | succ n ih =>
      intro N hNinj hrank
      have hNfin : HasFiniteUniformDim R N :=
        hasFiniteUniformDim_iff_goldieUniformRank_lt_top.mpr
          (by rw [hrank]; exact WithTop.coe_lt_top _)
      have hNne : (⊤ : Submodule R N) ≠ ⊥ := by
        intro hbot
        have : Subsingleton N := by
          refine ⟨fun x y ↦ ?_⟩
          have hx : x ∈ (⊥ : Submodule R N) := hbot ▸ trivial
          have hy : y ∈ (⊥ : Submodule R N) := hbot ▸ trivial
          exact hx.trans hy.symm
        have h0 : goldieUniformRank R N = 0 :=
          (goldieUniformRank_eq_zero_iff R N).mpr inferInstance
        rw [h0] at hrank
        exact Nat.succ_ne_zero n (Nat.cast_injective hrank.symm)
      obtain ⟨U₀, -, hU₀_unif⟩ := exists_isUniformSubmodule_of_hasFiniteUniformDim hNfin hNne
      obtain ⟨E, hU₀E, hU₀_ess, hE_closed⟩ := exists_maximalEssentialExtension U₀
      have hE_unif : IsUniformSubmodule E := hU₀_unif.of_essential_extension hU₀E hU₀_ess
      obtain ⟨K, hEK⟩ := isCompl_of_isClosedSubmodule_of_moduleInjective hE_closed
      have hE_inj : Module.Injective R E := Module.Injective.of_isCompl hEK
      have hK_inj : Module.Injective R K := Module.Injective.of_isCompl hEK.symm
      let E_M : Submodule R M := E.map N.subtype
      let K_M : Submodule R M := K.map N.subtype
      let eE : E ≃ₗ[R] E_M :=
        (LinearEquiv.ofInjective (N.subtype.comp E.subtype)
          (N.injective_subtype.comp E.injective_subtype)).trans
          (LinearEquiv.ofEq _ _ (by ext y; simp [E_M, Submodule.mem_map]))
      let eK : K ≃ₗ[R] K_M :=
        (LinearEquiv.ofInjective (N.subtype.comp K.subtype)
          (N.injective_subtype.comp K.injective_subtype)).trans
          (LinearEquiv.ofEq _ _ (by ext y; simp [K_M, Submodule.mem_map]))
      have hEM_unif : IsUniformSubmodule E_M := hE_unif.map_of_injective N.injective_subtype
      have hEM_inj : Module.Injective R E_M :=
        moduleInjective_of_retract eE.symm.toLinearMap eE.toLinearMap eE.apply_symm_apply
      have hKM_inj : Module.Injective R K_M :=
        moduleInjective_of_retract eK.symm.toLinearMap eK.toLinearMap eK.apply_symm_apply
      let f_prod : (E × K) →ₗ[R] N :=
        { toFun := fun p ↦ (p.1 : N) + (p.2 : N)
          map_add' := fun p q ↦ by simp [add_assoc, add_left_comm]
          map_smul' := fun r p ↦ by simp [smul_add] }
      let e_prod : (E × K) ≃ₗ[R] N := LinearEquiv.ofBijective f_prod
        ⟨fun p q hpq ↦ by
          have h : (p.1 : N) + (p.2 : N) = (q.1 : N) + (q.2 : N) := hpq
          have hsub : ((p.1 : N) - (q.1 : N)) + ((p.2 : N) - (q.2 : N)) = 0 := by
            rw [← add_sub_add_comm, sub_eq_zero.mpr h]
          have hmem : (p.1 : N) - (q.1 : N) ∈ E ⊓ K := by
            refine ⟨E.sub_mem p.1.2 q.1.2, ?_⟩
            exact (eq_neg_of_add_eq_zero_left hsub) ▸ K.neg_mem (K.sub_mem p.2.2 q.2.2)
          rw [hEK.disjoint.eq_bot] at hmem
          have h1 : (p.1 : N) = (q.1 : N) := sub_eq_zero.mp hmem
          have h2 : (p.2 : N) = (q.2 : N) := sub_eq_zero.mp (by simpa [h1] using hsub)
          exact Prod.ext (Subtype.ext h1) (Subtype.ext h2),
        fun x ↦ by
          have hx : x ∈ E ⊔ K := hEK.codisjoint.eq_top ▸ trivial
          obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
          exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩⟩
      have hrank_add : goldieUniformRank R N =
          goldieUniformRank R E_M + goldieUniformRank R K_M := by
        have hEeq : goldieUniformRank R E = goldieUniformRank R E_M := eE.uniformDim_eq
        have hKeq : goldieUniformRank R K = goldieUniformRank R K_M := eK.uniformDim_eq
        rw [← hEeq, ← hKeq, ← goldieRank_directSum_additive, goldieUniformRank_def,
          ← e_prod.uniformDim_eq, ← goldieUniformRank_def]
      have hrank_EM : goldieUniformRank R E_M = 1 :=
        (goldieUniformRank_eq_one_iff R E_M).mpr hEM_unif
      have hrank_KM : goldieUniformRank R K_M = (n : ℕ∞) := by
        rw [hrank, hrank_EM] at hrank_add
        have h1 : (1 : ℕ∞) + (n : ℕ∞) = (1 : ℕ∞) + goldieUniformRank R K_M := by
          rw [← hrank_add, Nat.cast_succ, add_comm]
        exact (WithTop.add_left_cancel (by simp : (1 : ℕ∞) ≠ ⊤) h1).symm
      obtain ⟨V, hV_unif, hV_inj, ⟨eV⟩⟩ := ih K_M hKM_inj hrank_KM
      let U : Fin (n + 1) → Submodule R M := Fin.snoc V E_M
      let e_last : E_M ≃ₗ[R] U (Fin.last n) :=
        LinearEquiv.ofEq E_M (U (Fin.last n))
          (Fin.snoc_last (α := fun _ ↦ Submodule R M) E_M V).symm
      let e_cast : ∀ j : Fin n, V j ≃ₗ[R] U j.castSucc := fun j ↦
        LinearEquiv.ofEq (V j) (U j.castSucc)
          (Fin.snoc_castSucc (α := fun _ ↦ Submodule R M) E_M V j).symm
      let e_snoc : (U (Fin.last n) × (∀ j : Fin n, U j.castSucc)) ≃ₗ[R]
          (∀ i : Fin (n + 1), U i) :=
        { toFun := fun p ↦ Fin.snoc p.2 p.1
          invFun := fun f ↦ (f (Fin.last n), fun j ↦ f j.castSucc)
          left_inv := fun ⟨_, _⟩ ↦ Prod.ext (by simp) (funext fun _ ↦ by simp)
          right_inv := fun f ↦ funext fun i ↦ Fin.lastCases (by simp) (fun j ↦ by simp) i
          map_add' := fun p q ↦ funext fun i ↦ Fin.lastCases (by simp) (fun j ↦ by simp) i
          map_smul' := fun r p ↦ funext fun i ↦ Fin.lastCases (by simp) (fun j ↦ by simp) i }
      refine ⟨U, fun i ↦ Fin.lastCases (by simpa [U] using hEM_unif)
        (fun j ↦ by simpa [U] using hV_unif j) i,
        fun i ↦ Fin.lastCases
          (moduleInjective_of_retract e_last.symm.toLinearMap e_last.toLinearMap
            e_last.apply_symm_apply)
          (fun j ↦ have : Module.Injective R (V j) := hV_inj j
            moduleInjective_of_retract (e_cast j).symm.toLinearMap (e_cast j).toLinearMap
              (e_cast j).apply_symm_apply) i,
        ⟨e_prod.symm.trans ((eE.prodCongr (eK.trans eV)).trans
          ((e_last.prodCongr (LinearEquiv.piCongrRight e_cast)).trans e_snoc))⟩⟩
  have hlt : goldieUniformRank R M < ⊤ :=
    hasFiniteUniformDim_iff_goldieUniformRank_lt_top.mp hM
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hlt.ne
  have htop_inj : Module.Injective R (⊤ : Submodule R M) :=
    moduleInjective_of_retract Submodule.topEquiv.toLinearMap Submodule.topEquiv.symm.toLinearMap
      Submodule.topEquiv.symm_apply_apply
  have htop_rank : goldieUniformRank R (⊤ : Submodule R M) = (n : ℕ∞) := by
    rw [goldieUniformRank_def, Submodule.topEquiv.uniformDim_eq, ← goldieUniformRank_def, ← hn]
    rfl
  obtain ⟨U, hU_unif, hU_inj, ⟨e⟩⟩ := hmain n ⊤ htop_inj htop_rank
  exact ⟨n, U, hn.symm, hU_unif, hU_inj, ⟨Submodule.topEquiv.symm.trans e⟩⟩

/-- **Clean and exchange endomorphism ring theorem for finite-Goldie-rank injective modules**:
for every injective module `M` with finite Goldie uniform dimension, every endomorphism of `M` is
clean (`f = e + u` with `e^2 = e` and `u` a unit) and satisfies Nicholson's exchange property. -/
theorem end_isClean_and_isExchange_of_moduleInjective_of_hasFiniteUniformDim
    [Module.Injective R M] (hM : HasFiniteUniformDim R M) :
    (∀ f : Module.End R M, ∃ e u : Module.End R M, IsIdempotentElem e ∧ IsUnit u ∧ f = e + u) ∧
    (∀ f : Module.End R M, ∃ e : Module.End R M, IsIdempotentElem e ∧
      e ∈ (Ideal.span {f} : Ideal (Module.End R M)) ∧
      1 - e ∈ (Ideal.span {1 - f} : Ideal (Module.End R M))) := by
  obtain ⟨n, U, -, hU_unif, hU_inj, ⟨e⟩⟩ :=
    exists_fin_injective_uniform_decomp_of_hasFiniteUniformDim hM
  have : ∀ i, Module.Injective R (U i) := hU_inj
  have : ∀ i, IsLocalRing (Module.End R (U i)) := fun i ↦
    isLocalRing_end_of_isUniform_of_injective (hU_unif i)
  have hclean_pi := (isClean_end_pi_fin_of_isLocalRing (R := R) (fun i ↦ ↥(U i))).1
  have hclean_M := isClean_end_of_linearEquiv e.symm hclean_pi
  exact ⟨hclean_M, fun f ↦ isExchange_of_clean (hclean_M f)⟩

end InjectiveDecomposition

end RingTheory.GoldieUniformSingular
