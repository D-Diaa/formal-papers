module

public import PaperLib.RepresentationTheory.Reductive.CartanDecomposition
public import PaperLib.RepresentationTheory.Reductive.SmoothAdmissible.Averaging
public import PaperLib.RepresentationTheory.Reductive.SmoothAdmissible.Basic
public import PaperLib.RepresentationTheory.Reductive.SmoothAdmissible.Contragredient
public import PaperLib.RepresentationTheory.SmoothAdmissible.MatrixCoefficient
public import PaperLib.RepresentationTheory.SmoothAdmissible.Schur
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.NumberTheory.Padics.LocalField
public import Mathlib.Topology.Algebra.Group.Matrix
public import TauCeti.NumberTheory.LocalField.Topology

import Mathlib.Analysis.Real.Cardinality
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.Topology.Algebra.Group.Pointwise
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Instances.Matrix
import TauCeti.RingTheory.Semisimple.CentralCharacter

/-!
# Supercuspidal Cartan Contraction and Bernstein--Schur Uniform Admissibility

This module establishes two unconditional admissibility mechanisms for smooth representations of
locally profinite and `p`-adic reductive groups under standard Lean axioms:

1. **Jacquet--Cartan uniform-support supercuspidal admissibility** (`PadicReductive`):
   - `PadicReductive.smoothDual_apply_eq_zero_of_smoothAverage_eq_zero`
   - `PadicReductive.exists_compact_openSubgroup_smoothAverage_eq_zero_of_supercuspidal`
   - `PadicReductive.isAdmissible_of_cartan_contraction_supercuspidal`
   - Principal congruence subgroups `PadicReductive.glCongruenceSubgroup`, opposite maximal
     parabolic unipotent radicals `PadicReductive.oppositeMaxParabolicUnipotent`, Cartan
     contraction `PadicReductive.exists_cartan_contraction_gl`, and unconditional supercuspidal
     admissibility `PadicReductive.isAdmissible_gl_of_cartan_supercuspidal`.
2. **Bernstein--Schur uniform admissibility for center-finite Hecke algebras** (`PadicReductive`):
   - `PadicReductive.finrank_le_of_isSimpleModule_center_fg`
   - `PadicReductive.finrank_invariants_le_of_center_fg_subalgebra`
   - `PadicReductive.isAdmissible_of_invariants_simple_center_fg`
   - Non-degenerate witnesses on `GL_2(ℚ_[3])` and `M_2(ℂ)`.
-/

public section

open ValuativeRel IsNonarchimedeanLocalField
open scoped Topology Pointwise Cardinal

private instance instUncountableComplex : Uncountable ℂ :=
  Function.Embedding.uncountable ⟨Complex.ofReal, Complex.ofReal_injective⟩

namespace PaperLib.PadicReductive

private lemma secondCountableTopology_units {R : Type*} [Monoid R] [TopologicalSpace R]
    [SecondCountableTopology R] : SecondCountableTopology Rˣ := by
  have _ : SecondCountableTopology Rᵐᵒᵖ :=
    Topology.IsInducing.secondCountableTopology (f := MulOpposite.unop) ⟨rfl⟩
  exact Units.isEmbedding_embedProduct.secondCountableTopology

private lemma secondCountableTopology_gl (F : Type*) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (n : ℕ) :
    SecondCountableTopology (GL (Fin n) F) := by
  have _ : SecondCountableTopology (Matrix (Fin n) (Fin n) F) :=
    inferInstanceAs (SecondCountableTopology (Fin n → Fin n → F))
  exact secondCountableTopology_units

/-! ### Section 2: Jacquet–Cartan Uniform-Support Supercuspidal Admissibility -/

section AbstractCartanContraction

variable {G V : Type*} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [AddCommGroup V] [Module ℂ V]

omit [LocallyCompactSpace G] [SecondCountableTopology G] in
/-- If `v : V` is fixed by a compact open subgroup `N` of `U ≤ G`, and the smooth average over `N`
of a smooth linear functional `φ : ρ.dual.smoothSubmodule` vanishes, then `φ v = 0`. -/
theorem smoothDual_apply_eq_zero_of_smoothAverage_eq_zero
    {ρ : Representation ℂ G V} {U : Subgroup G}
    (N : OpenSubgroup U) (hN : IsCompact (N : Set U))
    {φ : ρ.dual.smoothSubmodule}
    (havg : Representation.smoothAverage (ρ.smoothDual.comp U.subtype)
      (Representation.isSmooth_smoothDual ρ |>.comp_subtype U) N hN φ = 0)
    {v : V} (hv : ∀ u : U, u ∈ N → ρ (u : G) v = v) :
    (φ : Module.Dual ℂ V) v = 0 := by
  have hmem : φ ∈ Representation.Coinvariants.ker
      ((ρ.smoothDual.comp U.subtype).comp N.toSubgroup.subtype) := by
    rw [← Representation.ker_smoothAverage _ _ N hN]; exact havg
  let ev : ρ.dual.smoothSubmodule →ₗ[ℂ] ℂ :=
    (Module.Dual.eval ℂ V v).comp ρ.dual.smoothSubmodule.subtype
  have hker_le : Representation.Coinvariants.ker
      ((ρ.smoothDual.comp U.subtype).comp N.toSubgroup.subtype) ≤ LinearMap.ker ev := by
    rw [Representation.Coinvariants.ker, Submodule.span_le]
    rintro _ ⟨⟨u, ψ⟩, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub]
    change (ρ.smoothDual (u.1 : G) ψ : Module.Dual ℂ V) v - (ψ : Module.Dual ℂ V) v = 0
    rw [Representation.smoothDual_apply_apply, ← Subgroup.coe_inv, hv u.1⁻¹ (N.inv_mem u.2),
      sub_self]
  exact hker_le hmem

omit [LocallyCompactSpace G] [SecondCountableTopology G] in
/-- If `U ≤ G` is a directed union of compact open subgroups and `ρ.smoothDual` is supercuspidal
along `U`, then any finite family of smooth dual vectors is simultaneously killed by
`Representation.smoothAverage` over a single compact open subgroup `N : OpenSubgroup U`. -/
theorem exists_compact_openSubgroup_smoothAverage_eq_zero_of_supercuspidal
    {ρ : Representation ℂ G V} {U : Subgroup G}
    (hcover : ∀ u : U, ∃ N : OpenSubgroup U, IsCompact (N : Set U) ∧ u ∈ N)
    (hdir : ∀ (N₁ N₂ : OpenSubgroup U), IsCompact (N₁ : Set U) → IsCompact (N₂ : Set U) →
      ∃ N₃ : OpenSubgroup U, IsCompact (N₃ : Set U) ∧ N₁ ≤ N₃ ∧ N₂ ≤ N₃)
    (hsc : Subsingleton (Representation.Coinvariants (ρ.smoothDual.comp U.subtype)))
    (S : Finset ρ.dual.smoothSubmodule) :
    ∃ (N : OpenSubgroup U) (hN : IsCompact (N : Set U)),
      ∀ φ ∈ S, Representation.smoothAverage (ρ.smoothDual.comp U.subtype)
        (Representation.isSmooth_smoothDual ρ |>.comp_subtype U) N hN φ = 0 := by
  classical
  have hmono : ∀ {A B : OpenSubgroup U}, A ≤ B →
      Representation.Coinvariants.ker ((ρ.smoothDual.comp U.subtype).comp A.toSubgroup.subtype) ≤
      Representation.Coinvariants.ker ((ρ.smoothDual.comp U.subtype).comp B.toSubgroup.subtype)
        := by
    intro A B hAB
    rw [Representation.Coinvariants.ker, Submodule.span_le]
    rintro _ ⟨⟨u, ψ⟩, rfl⟩
    exact Representation.Coinvariants.sub_mem_ker
      (ρ := (ρ.smoothDual.comp U.subtype).comp B.toSubgroup.subtype) ⟨u.1, hAB u.2⟩ ψ
  have hsingle : ∀ φ : ρ.dual.smoothSubmodule, ∃ (N : OpenSubgroup U) (hN : IsCompact (N : Set U)),
      φ ∈ Representation.Coinvariants.ker
        ((ρ.smoothDual.comp U.subtype).comp N.toSubgroup.subtype) := by
    intro φ
    have hφ_mem : φ ∈ Representation.Coinvariants.ker (ρ.smoothDual.comp U.subtype) :=
      (Representation.Coinvariants.mk_eq_zero _).mp (Subsingleton.elim _ _)
    rw [Representation.Coinvariants.ker] at hφ_mem
    induction hφ_mem using Submodule.span_induction with
    | mem _ hx =>
      obtain ⟨⟨u, ψ⟩, rfl⟩ := hx; obtain ⟨N, hN, huN⟩ := hcover u
      exact ⟨N, hN, Representation.Coinvariants.sub_mem_ker
        (ρ := (ρ.smoothDual.comp U.subtype).comp N.toSubgroup.subtype) ⟨u, huN⟩ ψ⟩
    | zero => obtain ⟨N, hN, _⟩ := hcover 1; exact ⟨N, hN, Submodule.zero_mem _⟩
    | add _ _ _ _ ihx ihy =>
      obtain ⟨N₁, hN₁, hx⟩ := ihx; obtain ⟨N₂, hN₂, hy⟩ := ihy
      obtain ⟨N₃, hN₃, h13, h23⟩ := hdir N₁ N₂ hN₁ hN₂
      exact ⟨N₃, hN₃, Submodule.add_mem _ (hmono h13 hx) (hmono h23 hy)⟩
    | smul c _ _ ihx =>
      obtain ⟨N, hN, hx⟩ := ihx; exact ⟨N, hN, Submodule.smul_mem _ c hx⟩
  have hfin : ∃ (N : OpenSubgroup U) (hN : IsCompact (N : Set U)), ∀ φ ∈ S,
      φ ∈ Representation.Coinvariants.ker
        ((ρ.smoothDual.comp U.subtype).comp N.toSubgroup.subtype) := by
    induction S using Finset.induction_on with
    | empty => obtain ⟨N, hN, _⟩ := hcover 1
               exact ⟨N, hN, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
    | @insert a S' _ ih =>
      obtain ⟨N₁, hN₁, hS'⟩ := ih; obtain ⟨N₂, hN₂, ha⟩ := hsingle a
      obtain ⟨N₃, hN₃, h13, h23⟩ := hdir N₁ N₂ hN₁ hN₂
      refine ⟨N₃, hN₃, fun φ hφ ↦ ?_⟩
      rcases Finset.mem_insert.mp hφ with rfl | hφ'
      · exact hmono h23 ha
      · exact hmono h13 (hS' φ hφ')
  obtain ⟨N, hN, hS⟩ := hfin
  refine ⟨N, hN, fun φ hφ ↦ ?_⟩
  rw [← LinearMap.mem_ker, Representation.ker_smoothAverage _ _ N hN]
  exact hS φ hφ

/-- **Abstract Jacquet–Cartan Contraction Supercuspidal Admissibility Theorem**:
Let `G` be a locally compact, second-countable nonarchimedean group with a compact open subgroup
`K₀`, central subgroup `Z ≤ center G`, and Cartan set `Aplus` satisfying `G = K₀ * Aplus * K₀`.
Let `ρ` be an irreducible smooth `ℂ`-representation of `G` and `{U_i}_{i ∈ I}` a family of
subgroups satisfying Cartan contraction into compact open normal subgroups `K ≤ K₀` and finite
simultaneous averaging annihilation on `ρ.smoothDual`. Then `ρ` is admissible under standard Lean
axioms. -/
theorem isAdmissible_of_cartan_contraction_supercuspidal
    (K₀ : OpenSubgroup G) (hK₀ : IsCompact (K₀ : Set G))
    (Z : Subgroup G) (hZ : Z ≤ Subgroup.center G)
    (Aplus : Set G) (hCartan : ∀ g : G, ∃ k₁ ∈ K₀, ∃ a ∈ Aplus, ∃ k₂ ∈ K₀, g = k₁ * a * k₂)
    {I : Type*} (U : I → Subgroup G)
    {ρ : Representation ℂ G V} (hρ : ρ.IsSmooth) [hIrr : ρ.IsIrreducible]
    (hContract : ∀ (K : OpenSubgroup G), K ≤ K₀ →
      (∀ k ∈ K₀, ∀ x ∈ K, k * x * k⁻¹ ∈ K) →
      ∀ (N : ∀ i : I, OpenSubgroup (U i)), (∀ i, IsCompact (N i : Set (U i))) →
        ∃ Ω : Set G, IsCompact Ω ∧
          ∀ a ∈ Aplus, a ∉ (Z : Set G) * Ω →
            ∃ i : I, ∀ u : U i, u ∈ N i → a⁻¹ * (u : G) * a ∈ K)
    (hKill : ∀ (i : I) (S : Finset ρ.dual.smoothSubmodule),
      ∃ (N : OpenSubgroup (U i)) (hN : IsCompact (N : Set (U i))),
        ∀ φ ∈ S, Representation.smoothAverage (ρ.smoothDual.comp (U i).subtype)
          (Representation.isSmooth_smoothDual ρ |>.comp_subtype (U i)) N hN φ = 0) :
    ρ.IsAdmissible := by
  classical
  have hbij := Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_uncountable hρ
  obtain ⟨l₀, _, hl₀_inj⟩ :=
    Representation.IsIrreducible.exists_injective_smoothMatrixCoeff (k := ℂ) hρ
  obtain ⟨L, hL⟩ := Representation.isSmooth_iff.mp (Representation.isSmooth_smoothDual ρ) l₀
  obtain ⟨tL, htL⟩ := hK₀.elim_finite_subcover (fun y : G ↦ (fun l : G ↦ l * y) '' (L : Set G))
    (fun y ↦ (Homeomorph.mulRight y).isOpenMap _ L.isOpen)
    (fun y _ ↦ Set.mem_iUnion.mpr ⟨y, 1, L.one_mem, one_mul y⟩)
  let S_l : Finset ρ.dual.smoothSubmodule := tL.image fun y ↦ ρ.smoothDual y⁻¹ l₀
  have hS_l_cov : ∀ k₁ ∈ K₀, ρ.smoothDual k₁⁻¹ l₀ ∈ S_l := fun k₁ hk₁ ↦ by
    obtain ⟨y, hy, hyl⟩ := Set.mem_iUnion₂.mp (htL hk₁)
    obtain ⟨l, hl, rfl⟩ := hyl
    have heq : ρ.smoothDual (l * y)⁻¹ l₀ = ρ.smoothDual y⁻¹ l₀ := by
      rw [mul_inv_rev, map_mul, mul_apply_eq_comp, hL l⁻¹ (L.inv_mem hl)]
    dsimp only
    rw [heq]; exact Finset.mem_image.mpr ⟨y, hy, rfl⟩
  choose N hN_comp hN_kill using fun i ↦ hKill i S_l
  rw [Representation.isAdmissible_iff]
  refine ⟨hρ, fun K' _ ↦ ?_⟩
  let K₁ : Subgroup K₀.toSubgroup := (K' ⊓ K₀).toSubgroup.subgroupOf K₀.toSubgroup
  have hcore_open : IsOpen (K₁.normalCore : Set K₀.toSubgroup) :=
    Representation.isOpen_normalCore_of_isOpen_subgroup hK₀ K₁
      ((K' ⊓ K₀).isOpen.preimage continuous_subtype_val)
  let K : OpenSubgroup G := ⟨K₁.normalCore.map K₀.toSubgroup.subtype,
    K₀.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ hcore_open⟩
  have hK_le_K₀ : K ≤ K₀ := by rintro _ ⟨⟨_, hyK₀⟩, _, rfl⟩; exact hyK₀
  have hK_le_K' : K ≤ K' := by rintro _ ⟨_, hy, rfl⟩; exact (Subgroup.normalCore_le K₁ hy).1
  have hK_norm : ∀ k ∈ K₀, ∀ x ∈ K, k * x * k⁻¹ ∈ K := by
    rintro k hk _ ⟨y, hy, rfl⟩
    exact ⟨⟨k, hk⟩ * y * ⟨k, hk⟩⁻¹, (Subgroup.normalCore_normal K₁).conj_mem y hy ⟨k, hk⟩, rfl⟩
  obtain ⟨Ω, hΩ_comp, hΩ_contract⟩ := hContract K hK_le_K₀ hK_norm N hN_comp
  let Ω' : Set G := (K₀ : Set G) * Ω * (K₀ : Set G)
  obtain ⟨F_rep, hF_rep⟩ := ((hK₀.mul hΩ_comp).mul hK₀).elim_finite_subcover
    (fun x : G ↦ (fun y : G ↦ x * y) '' (K : Set G))
    (fun x ↦ (Homeomorph.mulLeft x).isOpenMap _ K.isOpen)
    (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, 1, K.one_mem, mul_one x⟩)
  let ev : Representation.invariants (ρ.comp K.toSubgroup.subtype) →ₗ[ℂ] (F_rep → ℂ) :=
    { toFun v x := Representation.smoothMatrixCoeff ρ v.1 l₀ x.1
      map_add' _ _ := by ext x; simp
      map_smul' _ _ := by ext x; simp }
  have hev_inj : Function.Injective ev := by
    rw [injective_iff_map_eq_zero]
    intro v hv_ev
    apply Subtype.ext
    refine hl₀_inj ((funext fun g ↦ ?_).trans (map_zero _).symm)
    rw [Representation.smoothMatrixCoeffIntertwiningMap_apply, Pi.zero_apply]
    by_cases hg : g ∈ (Z : Set G) * Ω'
    · obtain ⟨z, hzZ, w, hwΩ', rfl⟩ := Set.mem_mul.mp hg
      obtain ⟨x, hxF, hxy⟩ := Set.mem_iUnion₂.mp (hF_rep hwΩ')
      obtain ⟨y, hyK, rfl⟩ := hxy
      dsimp only
      rw [Representation.smoothMatrixCoeff_apply, map_mul,
        mul_apply_eq_comp, map_mul, mul_apply_eq_comp,
        show ρ y v.1 = v.1 from v.2 ⟨y, hyK⟩,
        Representation.apply_center_eq_centralChar_smul ρ hbij ⟨z, hZ hzZ⟩,
        map_smul]
      have hx0 : (l₀ : Module.Dual ℂ V) (ρ x v.1) = 0 := congrFun hv_ev ⟨x, hxF⟩
      rw [hx0, smul_zero]
    · obtain ⟨k₁, hk₁, a, haA, k₂, hk₂, rfl⟩ := hCartan g
      have ha_not : a ∉ (Z : Set G) * Ω := by
        rintro ⟨z, hzZ, ω, hωΩ, rfl⟩
        apply hg
        refine Set.mem_mul.mpr ⟨z, hzZ, k₁ * ω * k₂,
          Set.mem_mul.mpr ⟨k₁ * ω, Set.mem_mul.mpr ⟨k₁, hk₁, ω, hωΩ, rfl⟩, k₂, hk₂, rfl⟩, ?_⟩
        have hcomm : k₁ * z = z * k₁ := Subgroup.mem_center_iff.mp (hZ hzZ) k₁
        calc
          z * (k₁ * ω * k₂) = (z * k₁) * ω * k₂ := by group
          _ = (k₁ * z) * ω * k₂ := by rw [hcomm]
          _ = k₁ * (z * ω) * k₂ := by group
      obtain ⟨i, hi_contract⟩ := hΩ_contract a haA ha_not
      have hinv_ak2 : ∀ u : U i, u ∈ N i → ρ (u : G) (ρ (a * k₂) v.1) = ρ (a * k₂) v.1 := by
        intro u hu
        have hconj2_K : k₂⁻¹ * (a⁻¹ * (u : G) * a) * k₂ ∈ K := by
          simpa only [inv_inv] using hK_norm k₂⁻¹ (K₀.inv_mem hk₂) _ (hi_contract u hu)
        have hmul_eq : (u : G) * (a * k₂) = (a * k₂) * (k₂⁻¹ * (a⁻¹ * (u : G) * a) * k₂) := by
          group
        rw [← mul_apply_eq_comp, ← map_mul, hmul_eq, map_mul,
          mul_apply_eq_comp, show ρ (k₂⁻¹ * (a⁻¹ * (u : G) * a) * k₂) v.1 = v.1 from
            v.2 ⟨_, hconj2_K⟩]
      rw [Representation.smoothMatrixCoeff_apply, mul_assoc, map_mul,
        mul_apply_eq_comp,
        show (l₀ : Module.Dual ℂ V) (ρ k₁ (ρ (a * k₂) v.1)) =
            (ρ.smoothDual k₁⁻¹ l₀ : Module.Dual ℂ V) (ρ (a * k₂) v.1) by
          rw [Representation.smoothDual_apply_apply, inv_inv]]
      exact smoothDual_apply_eq_zero_of_smoothAverage_eq_zero (N i) (hN_comp i)
        (hN_kill i _ (hS_l_cov k₁ hk₁)) hinv_ak2
  have _ : Module.Finite ℂ (Representation.invariants (ρ.comp K.toSubgroup.subtype)) :=
    FiniteDimensional.of_injective ev hev_inj
  let incl : Representation.invariants (ρ.comp K'.toSubgroup.subtype) →ₗ[ℂ]
      Representation.invariants (ρ.comp K.toSubgroup.subtype) :=
    { toFun v := ⟨v.1, fun x ↦ v.2 ⟨x.1, hK_le_K' x.2⟩⟩, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  exact FiniteDimensional.of_injective incl fun x y h ↦
    Subtype.ext (congrArg
      (Subtype.val : Representation.invariants (ρ.comp K.toSubgroup.subtype) → V) h)

end AbstractCartanContraction

/-! ### Concrete `GL_n(F)` Congruence Subgroups and Supercuspidal Cartan Contraction -/

section GLCongruenceAndCartan

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

private lemma exists_pow_pi_mul_mem_integer {π : Fˣ} (hπ : TauCeti.IsUniformizer (K := F) π)
    (x : F) : ∃ k : ℕ, ((π : F) ^ k) * x ∈ 𝒪[F] := by
  by_cases h0 : x = 0
  · exact ⟨0, by simp [h0]⟩
  · let ux := Units.mk0 x h0
    let k0 := Multiplicative.toAdd (TauCeti.normalizedValuation F ux)
    refine ⟨(-k0).toNat, ?_⟩
    have hne : ((π : F) ^ (-k0).toNat) * (ux : F) ≠ 0 := mul_ne_zero (pow_ne_zero _ π.ne_zero) h0
    change (Units.mk0 (((π : F) ^ (-k0).toNat) * (ux : F)) hne : F) ∈ 𝒪[F]
    rw [TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg,
      show Units.mk0 (((π : F) ^ (-k0).toNat) * (ux : F)) hne = π ^ (-k0).toNat * ux from
        Units.ext rfl,
      map_mul, toAdd_mul, map_pow, toAdd_pow, (TauCeti.isUniformizer_def π).mp hπ, toAdd_ofAdd,
      nsmul_eq_mul, mul_one]
    change 0 ≤ ((-k0).toNat : ℤ) + k0; omega

private lemma pow_pi_mul_mem_integer_of_le {π : Fˣ} (hπ : TauCeti.IsUniformizer (K := F) π)
    {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) {x : F} (hx : ((π : F) ^ k₁) * x ∈ 𝒪[F]) :
    ((π : F) ^ k₂) * x ∈ 𝒪[F] := by
  have hπ_int : (π : F) ∈ 𝒪[F] := by
    rw [TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg,
      (TauCeti.isUniformizer_def π).mp hπ, toAdd_ofAdd]; omega
  rw [show (π : F) ^ k₂ * x = (π : F) ^ (k₂ - k₁) * ((π : F) ^ k₁ * x) by
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]]
  exact (𝒪[F]).mul_mem ((𝒪[F]).pow_mem hπ_int _) hx

private lemma exists_pow_pi_mul_mat_mem_integer {n : ℕ} {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) (M : Matrix (Fin n) (Fin n) F) :
    ∃ k : ℕ, ∀ i j : Fin n, ((π : F) ^ k) * M i j ∈ 𝒪[F] := by
  classical
  choose k hk using fun i j ↦ exists_pow_pi_mul_mem_integer hπ (M i j)
  let Ksup := Finset.univ.sup fun p : Fin n × Fin n ↦ k p.1 p.2
  exact ⟨Ksup, fun i j ↦ pow_pi_mul_mem_integer_of_le hπ
    (Finset.le_sup (f := fun p : Fin n × Fin n ↦ k p.1 p.2) (Finset.mem_univ (i, j))) (hk i j)⟩

private lemma image_maximalIdeal_pow_eq_smul {ϖ : 𝒪[F]} (hϖ : Irreducible ϖ) (m : ℕ) :
    ((↑) : 𝒪[F] → F) '' (↑(𝓂[F] ^ m) : Set 𝒪[F]) = ((ϖ : F) ^ m) • (𝒪[F] : Set F) := by
  have hmax : 𝓂[F] = Ideal.span {ϖ} := hϖ.maximalIdeal_eq
  rw [hmax, Ideal.span_singleton_pow]
  ext x
  simp only [Set.mem_image, SetLike.mem_coe, Ideal.mem_span_singleton, Set.mem_smul_set,
    smul_eq_mul]
  constructor
  · rintro ⟨a, ⟨b, rfl⟩, rfl⟩
    exact ⟨b, b.2, by push_cast; rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨ϖ ^ m * ⟨y, hy⟩, ⟨⟨y, hy⟩, rfl⟩, by push_cast; rfl⟩

private lemma isOpen_maximalIdeal_pow_image (m : ℕ) :
    IsOpen (((↑) : 𝒪[F] → F) '' (↑(𝓂[F] ^ m) : Set 𝒪[F])) := by
  obtain ⟨π, hπ⟩ := TauCeti.exists_isUniformizer (K := F)
  obtain ⟨ϖ, hϖ_irr, hϖ_eq⟩ := (TauCeti.isUniformizer_iff_exists_irreducible (K := F) π).mp hπ
  rw [image_maximalIdeal_pow_eq_smul hϖ_irr m]
  exact (Homeomorph.mulLeft₀ ((ϖ : F) ^ m) (pow_ne_zero m (hϖ_eq ▸ π.ne_zero))).isOpenMap _
    (Valuation.isOpen_integer (v := valuation F))

private lemma glCongruence_subgroup_carrier (n m : ℕ) :
    let q := Ideal.Quotient.mk (𝓂[F] ^ m)
    (((Matrix.GeneralLinearGroup.map q).ker).map
      (Matrix.GeneralLinearGroup.equivIntegralSubgroup (Fin n) 𝒪[F]).toMonoidHom
      |>.map (Matrix.GeneralLinearGroup.integralSubgroup (Fin n) 𝒪[F]).subtype :
        Set (GL (Fin n) F)) =
      {g : GL (Fin n) F | g ∈ Matrix.GeneralLinearGroup.integralSubgroup (Fin n) 𝒪[F] ∧
        ∀ i j : Fin n, (g : Matrix (Fin n) (Fin n) F) i j -
          (1 : Matrix (Fin n) (Fin n) F) i j ∈
            ((↑) : 𝒪[F] → F) '' (↑(𝓂[F] ^ m) : Set 𝒪[F])} := by
  intro q; ext g
  simp only [SetLike.mem_coe, Subgroup.mem_map, MonoidHom.mem_ker, Subgroup.coe_subtype,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨g₁, hg₁⟩, ⟨k, hk, heq⟩, rfl⟩
    have hgk : (Matrix.GeneralLinearGroup.equivIntegralSubgroup (Fin n) 𝒪[F] k).1 = g₁ :=
      congrArg Subtype.val heq
    refine ⟨hg₁, fun i j ↦ ?_⟩
    have hentry : (g₁ : Matrix (Fin n) (Fin n) F) i j =
        ((k : Matrix (Fin n) (Fin n) 𝒪[F]) i j : F) := by
      rw [← hgk]; exact Matrix.GeneralLinearGroup.equivIntegralSubgroup_apply_val (Fin n) 𝒪[F] k i j
    have hmod : q ((k : Matrix (Fin n) (Fin n) 𝒪[F]) i j) =
        q ((1 : Matrix (Fin n) (Fin n) 𝒪[F]) i j) := by
      have h1 := congrArg (fun X : GL (Fin n) (𝒪[F] ⧸ (𝓂[F] ^ m)) ↦
        (X : Matrix (Fin n) (Fin n) (𝒪[F] ⧸ (𝓂[F] ^ m))) i j) hk
      simpa only [Matrix.GeneralLinearGroup.map_apply, Units.val_one, Matrix.one_apply, map_one,
        map_zero, apply_ite] using h1
    refine ⟨(k : Matrix (Fin n) (Fin n) 𝒪[F]) i j - (1 : Matrix (Fin n) (Fin n) 𝒪[F]) i j,
      (Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, sub_eq_zero]; exact hmod)), ?_⟩
    rw [AddSubgroupClass.coe_sub, hentry]; congr 1
    rw [Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp
  · rintro ⟨hg, hdiff⟩
    let k : GL (Fin n) 𝒪[F] :=
      (Matrix.GeneralLinearGroup.equivIntegralSubgroup (Fin n) 𝒪[F]).symm ⟨g, hg⟩
    refine ⟨⟨g, hg⟩, ⟨k, ?_,
      (Matrix.GeneralLinearGroup.equivIntegralSubgroup (Fin n) 𝒪[F]).apply_symm_apply _⟩, rfl⟩
    apply Units.ext; ext i j
    change q ((k : Matrix (Fin n) (Fin n) 𝒪[F]) i j) =
      ((1 : GL (Fin n) (𝒪[F] ⧸ (𝓂[F] ^ m))) : Matrix (Fin n) (Fin n) (𝒪[F] ⧸ (𝓂[F] ^ m))) i j
    have h1 : ((1 : GL (Fin n) (𝒪[F] ⧸ (𝓂[F] ^ m))) :
        Matrix (Fin n) (Fin n) (𝒪[F] ⧸ (𝓂[F] ^ m))) i j =
        q ((1 : Matrix (Fin n) (Fin n) 𝒪[F]) i j) := by simp [Matrix.one_apply]
    rw [h1, Ideal.Quotient.eq]
    obtain ⟨x, hx, hxeq⟩ := hdiff i j
    have hsub : ((k : Matrix (Fin n) (Fin n) 𝒪[F]) i j -
        (1 : Matrix (Fin n) (Fin n) 𝒪[F]) i j : 𝒪[F]) = x := by
      apply Subtype.ext
      rw [AddSubgroupClass.coe_sub,
        Matrix.GeneralLinearGroup.equivIntegralSubgroup_symm_apply_val (Fin n) 𝒪[F] ⟨g, hg⟩ i j,
        hxeq]
      congr 1; rw [Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp
    rwa [hsub]

variable (F) in
/-- The `m`-th principal congruence subgroup `K_m = {g ∈ GL_n(𝒪[F]) | g ≡ 1 (mod 𝓂[F]^m)}` of
`GL (Fin n) F`, packaged as an `OpenSubgroup`. -/
noncomputable def glCongruenceSubgroup (n m : ℕ) : OpenSubgroup (GL (Fin n) F) where
  toSubgroup :=
    (((Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk (𝓂[F] ^ m))).ker).map
      (Matrix.GeneralLinearGroup.equivIntegralSubgroup (Fin n) 𝒪[F]).toMonoidHom).map
      (Matrix.GeneralLinearGroup.integralSubgroup (Fin n) 𝒪[F]).subtype
  isOpen' := by
    change IsOpen (((((Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk (𝓂[F] ^ m))).ker).map
      (Matrix.GeneralLinearGroup.equivIntegralSubgroup (Fin n) 𝒪[F]).toMonoidHom).map
      (Matrix.GeneralLinearGroup.integralSubgroup (Fin n) 𝒪[F]).subtype : Subgroup (GL (Fin n) F)) :
        Set (GL (Fin n) F))
    rw [glCongruence_subgroup_carrier n m]
    have hopen_diff : IsOpen {g : GL (Fin n) F | ∀ i j : Fin n,
        (g : Matrix (Fin n) (Fin n) F) i j - (1 : Matrix (Fin n) (Fin n) F) i j ∈
          ((↑) : 𝒪[F] → F) '' (↑(𝓂[F] ^ m) : Set 𝒪[F])} := by
      simp only [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦
        (isOpen_maximalIdeal_pow_image (F := F) m).preimage
          ((Units.continuous_val.matrix_elem i j).sub continuous_const)
    exact (Matrix.GeneralLinearGroup.isOpen_integralSubgroup n).inter hopen_diff

/-- Membership characterization for `PaperLib.PadicReductive.glCongruenceSubgroup`. -/
@[grind =]
theorem mem_glCongruenceSubgroup_iff {n m : ℕ} {g : GL (Fin n) F} :
    g ∈ glCongruenceSubgroup F n m ↔
      g ∈ Matrix.GeneralLinearGroup.integralSubgroup (Fin n) 𝒪[F] ∧
        ∀ i j : Fin n, (g : Matrix (Fin n) (Fin n) F) i j -
          (1 : Matrix (Fin n) (Fin n) F) i j ∈
            ((↑) : 𝒪[F] → F) '' (↑(𝓂[F] ^ m) : Set 𝒪[F]) :=
  Set.ext_iff.mp (glCongruence_subgroup_carrier (F := F) n m) g

/-- Every principal congruence subgroup `glCongruenceSubgroup F n m` is contained in
`GL_n(𝒪[F])`. -/
theorem glCongruenceSubgroup_le_integralOpenSubgroup (n m : ℕ) :
    glCongruenceSubgroup F n m ≤ Matrix.GeneralLinearGroup.integralOpenSubgroup F n :=
  fun _ hg ↦ (Matrix.GeneralLinearGroup.mem_integralOpenSubgroup_iff n _).mpr
    (mem_glCongruenceSubgroup_iff.mp hg).1

/-- Every principal congruence subgroup `glCongruenceSubgroup F n m` is compact. -/
theorem isCompact_glCongruenceSubgroup (n m : ℕ) :
    IsCompact (glCongruenceSubgroup F n m : Set (GL (Fin n) F)) :=
  (Matrix.GeneralLinearGroup.isCompact_integralSubgroup n).of_isClosed_subset
    (OpenSubgroup.isClosed _) fun _ hg ↦ (mem_glCongruenceSubgroup_iff.mp hg).1

/-- Every principal congruence subgroup `glCongruenceSubgroup F n m` is normal in `GL_n(𝒪[F])`. -/
theorem glCongruenceSubgroup_normal_in_integralOpenSubgroup (n m : ℕ)
    {k g : GL (Fin n) F} (hk : k ∈ Matrix.GeneralLinearGroup.integralOpenSubgroup F n)
    (hg : g ∈ glCongruenceSubgroup F n m) :
    k * g * k⁻¹ ∈ glCongruenceSubgroup F n m := by
  have hk' : k ∈ Matrix.GeneralLinearGroup.integralSubgroup (Fin n) 𝒪[F] :=
    (Matrix.GeneralLinearGroup.mem_integralOpenSubgroup_iff n k).mp hk
  obtain ⟨⟨g₁, hg₁⟩, ⟨x, hx, hx_eq⟩, rfl⟩ := hg
  let k₀ : GL (Fin n) 𝒪[F] :=
    (Matrix.GeneralLinearGroup.equivIntegralSubgroup (Fin n) 𝒪[F]).symm ⟨k, hk'⟩
  have hk₀_eq :
      ((Matrix.GeneralLinearGroup.equivIntegralSubgroup (Fin n) 𝒪[F]).toMonoidHom k₀).1 = k :=
    congrArg Subtype.val
      ((Matrix.GeneralLinearGroup.equivIntegralSubgroup (Fin n) 𝒪[F]).apply_symm_apply ⟨k, hk'⟩)
  refine ⟨⟨k * g₁ * k⁻¹,
    (Matrix.GeneralLinearGroup.integralSubgroup (Fin n) 𝒪[F]).mul_mem
      ((Matrix.GeneralLinearGroup.integralSubgroup (Fin n) 𝒪[F]).mul_mem hk' hg₁)
      ((Matrix.GeneralLinearGroup.integralSubgroup (Fin n) 𝒪[F]).inv_mem hk')⟩,
    ⟨k₀ * x * k₀⁻¹, (MonoidHom.normal_ker _).conj_mem x hx k₀, ?_⟩, rfl⟩
  apply Subtype.ext
  simp only [map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_inv, hk₀_eq,
    congrArg Subtype.val hx_eq]

/-- The principal congruence subgroups `glCongruenceSubgroup F n m` form a neighborhood basis of
`1` in `GL (Fin n) F`. -/
theorem exists_glCongruenceSubgroup_subset (n : ℕ) {Ω : Set (GL (Fin n) F)}
    (hΩ : Ω ∈ 𝓝 (1 : GL (Fin n) F)) :
    ∃ m : ℕ, (glCongruenceSubgroup F n m : Set (GL (Fin n) F)) ⊆ Ω := by
  rw [Units.isEmbedding_embedProduct.nhds_eq_comap, Filter.mem_comap] at hΩ
  obtain ⟨W, hW_nhds, hW_sub⟩ := hΩ
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hW_nhds
  obtain ⟨W₁, hW₁, W₂, hW₂, hW₁₂⟩ := hW_nhds
  have hW_inter : W₁ ∩ (MulOpposite.op ⁻¹' W₂) ∈ 𝓝 (1 : Matrix (Fin n) (Fin n) F) :=
    Filter.inter_mem hW₁ (MulOpposite.continuous_op.continuousAt.preimage_mem_nhds hW₂)
  let W' : Set (Fin n → Fin n → F) := W₁ ∩ (MulOpposite.op ⁻¹' W₂)
  have hW_pi : W' ∈ Filter.pi fun i : Fin n ↦ 𝓝 ((1 : Matrix (Fin n) (Fin n) F) i) :=
    nhds_pi (a := ((1 : Matrix (Fin n) (Fin n) F) : Fin n → Fin n → F)) ▸ hW_inter
  rw [Filter.mem_pi'] at hW_pi
  obtain ⟨_, t, ht_nhds, ht_sub⟩ := hW_pi
  have hcoord : ∀ i : Fin n, ∃ s : Fin n → Set F,
      (∀ j, s j ∈ 𝓝 ((1 : Matrix (Fin n) (Fin n) F) i j)) ∧ Set.univ.pi s ⊆ t i := fun i ↦ by
    have hti := ht_nhds i; rw [nhds_pi, Filter.mem_pi'] at hti
    obtain ⟨_, s, hs_nhds, hs_sub⟩ := hti
    exact ⟨s, hs_nhds, fun r hr ↦ hs_sub fun j _ ↦ hr j (Set.mem_univ j)⟩
  choose s hs_nhds hs_sub using hcoord
  let U₀ : Set F := ⋂ (i : Fin n) (j : Fin n),
    (fun x : F ↦ (1 : Matrix (Fin n) (Fin n) F) i j + x) ⁻¹' s i j
  have hU₀_nhds : U₀ ∈ 𝓝 (0 : F) := Filter.iInter_mem.mpr fun i ↦ Filter.iInter_mem.mpr fun j ↦
    (continuous_const_add ((1 : Matrix (Fin n) (Fin n) F) i j)).continuousAt.preimage_mem_nhds
      (by simpa only [add_zero] using hs_nhds i j)
  obtain ⟨π, hπ⟩ := TauCeti.exists_isUniformizer (K := F)
  obtain ⟨ϖ, hϖ_irr, hϖ_eq⟩ := (TauCeti.isUniformizer_iff_exists_irreducible (K := F) π).mp hπ
  obtain ⟨γ, _, hγ_sub⟩ := (IsValuativeTopology.hasBasis_nhds_zero (R := F)).mem_iff.mp hU₀_nhds
  obtain ⟨x, hx_eq⟩ := ValuativeRel.valuation_surjective (K := F) (γ : ValueGroupWithZero F)
  have hx_ne : x ≠ 0 := fun h0 ↦ γ.ne_zero (hx_eq.symm.trans (h0 ▸ map_zero _))
  let ux : Fˣ := Units.mk0 x hx_ne
  let k : ℤ := Multiplicative.toAdd (TauCeti.normalizedValuation F ux)
  let m : ℕ := (max k 0).toNat + 1
  have hm : (valuation F (ϖ : F)) ^ m < (γ : ValueGroupWithZero F) := by
    let u_pow : Fˣ := π ^ m
    have hpos : 0 < Multiplicative.toAdd (TauCeti.normalizedValuation F (u_pow * ux⁻¹)) := by
      rw [map_mul, map_inv, toAdd_mul, toAdd_inv]
      have hu_val : Multiplicative.toAdd (TauCeti.normalizedValuation F u_pow) = (m : ℤ) := by
        simp only [u_pow, map_pow, toAdd_pow, (TauCeti.isUniformizer_def π).mp hπ, toAdd_ofAdd,
          nsmul_eq_mul, mul_one]
      rw [hu_val]; change 0 < (m : ℤ) + -k; omega
    have hint : ((u_pow * ux⁻¹ : Fˣ) : F) ∈ 𝒪[F] :=
      (TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg _).mpr hpos.le
    have hnot_inv : (↑(u_pow * ux⁻¹)⁻¹ : F) ∉ 𝒪[F] := by
      rw [TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg, map_inv, toAdd_inv]; omega
    have hnu : ¬ IsUnit (⟨((u_pow * ux⁻¹ : Fˣ) : F), hint⟩ : 𝒪[F]) := fun ⟨uO, huO⟩ ↦
      hnot_inv <| by
        have hinv_eq : (↑(u_pow * ux⁻¹)⁻¹ : F) = ((↑uO⁻¹ : 𝒪[F]) : F) :=
          mul_left_cancel₀ (u_pow * ux⁻¹).ne_zero <| by
            rw [Units.mul_inv]
            have hmul : ((uO : 𝒪[F]) : F) * ((↑uO⁻¹ : 𝒪[F]) : F) = 1 := by
              exact_mod_cast Units.mul_inv uO
            rw [show ((uO : 𝒪[F]) : F) = ((u_pow * ux⁻¹ : Fˣ) : F) from congrArg Subtype.val huO]
              at hmul
            exact hmul.symm
        rw [hinv_eq]; exact (↑uO⁻¹ : 𝒪[F]).2
    have hlt_val : valuation F ((u_pow * ux⁻¹ : Fˣ) : F) < 1 :=
      (Valuation.mem_maximalIdeal_iff (v := valuation F)).mp
        ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
    have hval_u_pow : valuation F (u_pow : F) = (valuation F (ϖ : F)) ^ m := by
      simp only [u_pow, Units.val_pow_eq_pow_val, map_pow, hϖ_eq]
    rw [← hval_u_pow, ← hx_eq]
    have hmul_lt := mul_lt_mul_of_pos_right hlt_val (hx_eq.symm ▸ Units.zero_lt γ)
    rw [one_mul, ← map_mul] at hmul_lt
    rwa [show ((u_pow * ux⁻¹ : Fˣ) : F) * x = (u_pow : F) by
      rw [Units.val_mul, Units.val_inv_eq_inv_val]; exact inv_mul_cancel_right₀ hx_ne _] at hmul_lt
  refine ⟨m, fun g hg ↦ hW_sub ?_⟩
  have hmem_mat : ∀ h : GL (Fin n) F, h ∈ glCongruenceSubgroup F n m →
      (h : Matrix (Fin n) (Fin n) F) ∈ W₁ ∩ (MulOpposite.op ⁻¹' W₂) := fun h hh ↦
    ht_sub fun i _ ↦ hs_sub i fun j _ ↦ by
      have hd := (mem_glCongruenceSubgroup_iff.mp hh).2 i j
      rw [image_maximalIdeal_pow_eq_smul hϖ_irr m] at hd
      obtain ⟨y, hyO, hy_eq⟩ := hd
      have hval_lt : valuation F ((h : Matrix (Fin n) (Fin n) F) i j -
          (1 : Matrix (Fin n) (Fin n) F) i j) < (γ : ValueGroupWithZero F) := by
        rw [← hy_eq]; dsimp only
        rw [smul_eq_mul, map_mul, map_pow]
        calc
          valuation F (ϖ : F) ^ m * valuation F y
            ≤ valuation F (ϖ : F) ^ m * 1 :=
              mul_le_mul_right ((Valuation.mem_integer_iff _ _).mp hyO) _
          _ = valuation F (ϖ : F) ^ m := mul_one _
          _ < (γ : ValueGroupWithZero F) := hm
      have hmem_ij := Set.mem_iInter.mp (Set.mem_iInter.mp (hγ_sub hval_lt) i) j
      simpa only [Set.mem_preimage, add_sub_cancel] using hmem_ij
  exact hW₁₂ ⟨(hmem_mat g hg).1, (hmem_mat g⁻¹ ((glCongruenceSubgroup F n m).inv_mem hg)).2⟩

/-- `GL (Fin n) F` over a non-archimedean local field `F` is a nonarchimedean topological group. -/
theorem nonarchimedeanGroup_gl (n : ℕ) : NonarchimedeanGroup (GL (Fin n) F) :=
  { toIsTopologicalGroup := inferInstance
    is_nonarchimedean := fun _ hU ↦ by
      obtain ⟨m, hm⟩ := exists_glCongruenceSubgroup_subset (F := F) n hU
      exact ⟨glCongruenceSubgroup F n m, hm⟩ }

/-- `GL (Fin n) F` over a non-archimedean local field `F` is locally compact. -/
theorem locallyCompactSpace_gl (n : ℕ) : LocallyCompactSpace (GL (Fin n) F) := by
  refine ⟨fun g U hU ↦ ?_⟩
  have h1 : (fun x : GL (Fin n) F ↦ g * x) ⁻¹' U ∈ 𝓝 (1 : GL (Fin n) F) :=
    (continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds
      (by change U ∈ 𝓝 (g * 1); rwa [mul_one])
  obtain ⟨m, hm⟩ := exists_glCongruenceSubgroup_subset (F := F) n h1
  refine ⟨(fun x : GL (Fin n) F ↦ g * x) '' (glCongruenceSubgroup F n m : Set (GL (Fin n) F)),
    ((Homeomorph.mulLeft g).isOpenMap _ (glCongruenceSubgroup F n m).isOpen).mem_nhds
      ⟨1, (glCongruenceSubgroup F n m).one_mem, mul_one g⟩,
    by rintro _ ⟨x, hx, rfl⟩; exact hm hx,
    (isCompact_glCongruenceSubgroup n m).image (continuous_const.mul continuous_id)⟩

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private lemma oppositeUnip_mat_mul_entry {n : ℕ} {r : Fin (n - 1)}
    {A B : Matrix (Fin n) (Fin n) F}
    (hA1 : ∀ i, A i i = 1) (hA0 : ∀ i j, i ≠ j → ¬ (j.1 ≤ r.1 ∧ r.1 < i.1) → A i j = 0)
    (hB1 : ∀ i, B i i = 1) (hB0 : ∀ i j, i ≠ j → ¬ (j.1 ≤ r.1 ∧ r.1 < i.1) → B i j = 0)
    (i j : Fin n) :
    (A * B) i j = if i = j then 1 else A i j + B i j := by
  rw [Matrix.mul_apply]
  have hterm : ∀ k : Fin n, A i k * B k j =
      if k = i then B i j else if k = j then A i j else 0 := fun k ↦ by
    by_cases hki : k = i
    · subst hki; simp [hA1]
    · by_cases hkj : k = j
      · subst hkj; simp [hki, hB1]
      · simp only [hki, hkj, ↓reduceIte]
        by_cases hk : k.1 ≤ r.1
        · rw [hB0 k j hkj (fun h ↦ by omega), mul_zero]
        · rw [hA0 i k (Ne.symm hki) (fun h ↦ by omega), zero_mul]
  simp_rw [hterm]
  by_cases hij : i = j
  · subst hij
    rw [Finset.sum_eq_single i (fun k _ hki ↦ by simp [hki]) (fun h ↦ (h (Finset.mem_univ _)).elim)]
    simp [hB1]
  · simp only [hij, ↓reduceIte]
    rw [Finset.sum_eq_add i j hij (fun k _ ⟨hki, hkj⟩ ↦ by simp [hki, hkj])
      (fun h ↦ (h (Finset.mem_univ _)).elim) (fun h ↦ (h (Finset.mem_univ _)).elim)]
    simp [Ne.symm hij, add_comm]

variable (F) in
/-- The opposite unipotent radical `Ū_r` of the `r`-th maximal standard parabolic subgroup of
`GL (Fin n) F` (`r : Fin (n - 1)`), consisting of lower block-unitriangular matrices with `1` on
the diagonal and arbitrary entries in the lower-left `(n - r - 1) × (r + 1)` block. -/
def oppositeMaxParabolicUnipotent (n : ℕ) (r : Fin (n - 1)) : Subgroup (GL (Fin n) F) where
  carrier := {u : GL (Fin n) F |
    (∀ i : Fin n, (u : Matrix (Fin n) (Fin n) F) i i = 1) ∧
    (∀ i j : Fin n, i ≠ j → ¬ (j.1 ≤ r.1 ∧ r.1 < i.1) →
      (u : Matrix (Fin n) (Fin n) F) i j = 0)}
  one_mem' := ⟨fun _ ↦ by simp, fun _ _ hij _ ↦ by simp [hij]⟩
  mul_mem' {u v} hu hv := by
    refine ⟨fun i ↦ ?_, fun i j hij hnot ↦ ?_⟩
    · rw [Units.val_mul, oppositeUnip_mat_mul_entry hu.1 hu.2 hv.1 hv.2,
      ite_eq_left_iff.mpr (by simp)]
    · rw [Units.val_mul, oppositeUnip_mat_mul_entry hu.1 hu.2 hv.1 hv.2,
        ite_eq_right_iff.mpr fun h ↦ (hij h).elim, hu.2 i j hij hnot, hv.2 i j hij hnot, add_zero]
  inv_mem' {u} hu := by
    let B : Matrix (Fin n) (Fin n) F := Matrix.of fun i j ↦
      if i = j then 1 else -(u : Matrix (Fin n) (Fin n) F) i j
    have hB1 : ∀ i, B i i = 1 := fun i ↦ by simp [B]
    have hB0 : ∀ i j, i ≠ j → ¬ (j.1 ≤ r.1 ∧ r.1 < i.1) → B i j = 0 := fun i j hij hnot ↦ by
      simp [B, hij, hu.2 i j hij hnot]
    have hmul : (u : Matrix (Fin n) (Fin n) F) * B = 1 := by
      ext i j
      rw [oppositeUnip_mat_mul_entry hu.1 hu.2 hB1 hB0, Matrix.one_apply]
      split_ifs with hij <;> simp [B, hij]
    have hinv_eq : (↑u⁻¹ : Matrix (Fin n) (Fin n) F) = B := by
      have h1 := congrArg ((↑u⁻¹ : Matrix (Fin n) (Fin n) F) * ·) hmul
      rw [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul,
        Matrix.mul_one] at h1
      exact h1.symm
    change (∀ i : Fin n, (↑u⁻¹ : Matrix (Fin n) (Fin n) F) i i = 1) ∧
      (∀ i j : Fin n, i ≠ j → ¬ (j.1 ≤ r.1 ∧ r.1 < i.1) →
        (↑u⁻¹ : Matrix (Fin n) (Fin n) F) i j = 0)
    rw [hinv_eq]
    exact ⟨hB1, hB0⟩

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- Membership characterization for `PaperLib.PadicReductive.oppositeMaxParabolicUnipotent`. -/
@[grind =]
theorem mem_oppositeMaxParabolicUnipotent_iff {n : ℕ} {r : Fin (n - 1)} {u : GL (Fin n) F} :
    u ∈ oppositeMaxParabolicUnipotent F n r ↔
      (∀ i : Fin n, (u : Matrix (Fin n) (Fin n) F) i i = 1) ∧
      (∀ i j : Fin n, i ≠ j → ¬ (j.1 ≤ r.1 ∧ r.1 < i.1) →
        (u : Matrix (Fin n) (Fin n) F) i j = 0) :=
  Iff.rfl

/-- **Concrete Cartan Contraction for `GL_n(F)`**: given a uniformizer `π`, any congruence level
`m : ℕ`, and compact open subgroups `N_r` of each maximal opposite unipotent radical `Ū_r`
(`r : Fin (n - 1)`), there exists a finite (hence compact) set `Ω ⊆ GL (Fin n) F` such that every
dominant Cartan element `cartanDiag π lam` outside `Z(GL_n(F)) * Ω` contracts some `N_r` into
`glCongruenceSubgroup F n m`. -/
theorem exists_cartan_contraction_gl {n : ℕ} {π : Fˣ} (hπ : TauCeti.IsUniformizer (K := F) π)
    (m : ℕ) (N : ∀ r : Fin (n - 1), OpenSubgroup (oppositeMaxParabolicUnipotent F n r))
    (hN : ∀ r, IsCompact (N r : Set (oppositeMaxParabolicUnipotent F n r))) :
    ∃ Ω : Set (GL (Fin n) F), IsCompact Ω ∧
      ∀ lam : HeckeCosetModule.DominantCoweight n,
        Matrix.GeneralLinearGroup.cartanDiag π lam.val ∉
          (Subgroup.center (GL (Fin n) F) : Set (GL (Fin n) F)) * Ω →
        ∃ r : Fin (n - 1), ∀ u : oppositeMaxParabolicUnipotent F n r, u ∈ N r →
          (Matrix.GeneralLinearGroup.cartanDiag π lam.val)⁻¹ * (u : GL (Fin n) F) *
            Matrix.GeneralLinearGroup.cartanDiag π lam.val ∈ glCongruenceSubgroup F n m := by
  classical
  obtain ⟨ϖ, hϖ_irr, hϖ_eq⟩ := (TauCeti.isUniformizer_iff_exists_irreducible (K := F) π).mp hπ
  have hπ_int : (π : F) ∈ 𝒪[F] := by
    rw [TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg,
      (TauCeti.isUniformizer_def π).mp hπ, toAdd_ofAdd]; omega
  have hbound : ∀ r : Fin (n - 1), ∃ B : ℕ, ∀ u : oppositeMaxParabolicUnipotent F n r, u ∈ N r →
      ∀ i j : Fin n,
        ((π : F) ^ B) * ((u : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i j ∈ 𝒪[F] := by
    intro r
    have hopen : ∀ k : ℕ, IsOpen {u : oppositeMaxParabolicUnipotent F n r |
        ∀ i j : Fin n,
          ((π : F) ^ k) * ((u : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i j ∈ 𝒪[F]} :=
      fun k ↦ by
        simp only [Set.ofPred_forall]
        exact isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦
          (Valuation.isOpen_integer (v := valuation F)).preimage
            (continuous_const.mul
              ((Units.continuous_val.comp continuous_subtype_val).matrix_elem i j))
    have hcov : (N r : Set (oppositeMaxParabolicUnipotent F n r)) ⊆
        ⋃ k : ℕ, {u : oppositeMaxParabolicUnipotent F n r |
          ∀ i j : Fin n,
            ((π : F) ^ k) * ((u : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i j ∈ 𝒪[F]} :=
      fun u _ ↦ let ⟨k, hk⟩ :=
        exists_pow_pi_mul_mat_mem_integer hπ u.1.1; Set.mem_iUnion.mpr ⟨k, hk⟩
    obtain ⟨t, ht⟩ := (hN r).elim_finite_subcover _ hopen hcov
    refine ⟨t.sup id, fun u hu i j ↦ ?_⟩
    obtain ⟨k, hkt, hku⟩ := Set.mem_iUnion₂.mp (ht hu)
    exact pow_pi_mul_mem_integer_of_le hπ (Finset.le_sup (f := id) hkt) (hku i j)
  choose B hB using hbound
  let C : Fin (n - 1) → ℕ := fun r ↦ B r + m
  let M_gap : ℕ := ∑ r : Fin (n - 1), C r
  let Ω : Set (GL (Fin n) F) :=
    Set.range fun f : Fin n → Fin (M_gap + 1) ↦
      Matrix.GeneralLinearGroup.cartanDiag π (Multiplicative.ofAdd fun i ↦ (f i : ℤ))
  refine ⟨Ω, (Set.finite_range _).isCompact, fun lam hlam_not ↦ ?_⟩
  by_contra hno; push Not at hno
  have hgap : ∀ r : Fin (n - 1),
      Multiplicative.toAdd lam.val ⟨r.1, by omega⟩ -
        Multiplicative.toAdd lam.val ⟨r.1 + 1, by omega⟩ < (C r : ℤ) := by
    intro r; by_contra hge; push Not at hge
    obtain ⟨u, huN, hu_not⟩ := hno r; apply hu_not
    have hconj_entry : ∀ (w : GL (Fin n) F), w ∈ oppositeMaxParabolicUnipotent F n r →
        (∀ i j : Fin n, ((π : F) ^ B r) * (w : Matrix (Fin n) (Fin n) F) i j ∈ 𝒪[F]) →
        ∀ i j : Fin n,
          (((Matrix.GeneralLinearGroup.cartanDiag π lam.val)⁻¹ * w *
              Matrix.GeneralLinearGroup.cartanDiag π lam.val : GL (Fin n) F) :
            Matrix (Fin n) (Fin n) F) i j - (1 : Matrix (Fin n) (Fin n) F) i j ∈
            ((↑) : 𝒪[F] → F) '' (↑(𝓂[F] ^ m) : Set 𝒪[F]) := by
      intro w hw hwB i j
      rw [image_maximalIdeal_pow_eq_smul hϖ_irr m]
      have hentry :
          (((Matrix.GeneralLinearGroup.cartanDiag π lam.val)⁻¹ * w *
              Matrix.GeneralLinearGroup.cartanDiag π lam.val : GL (Fin n) F) :
            Matrix (Fin n) (Fin n) F) i j =
            (π : F) ^ (Multiplicative.toAdd lam.val j - Multiplicative.toAdd lam.val i) *
              (w : Matrix (Fin n) (Fin n) F) i j := by
        rw [Units.val_mul, Units.val_mul, Matrix.GeneralLinearGroup.cartanDiag_inv,
          Matrix.GeneralLinearGroup.coe_cartanDiag, Matrix.GeneralLinearGroup.coe_cartanDiag,
          Matrix.mul_diagonal, Matrix.diagonal_mul, toAdd_inv, Pi.neg_apply,
          mul_right_comm, ← zpow_add₀ π.ne_zero, neg_add_eq_sub]
      rw [hentry]
      by_cases hij : i = j
      · subst hij; simp only [sub_self, zpow_zero, one_mul, hw.1 i, Matrix.one_apply_eq]
        exact ⟨0, zero_mem _, by simp⟩
      · rw [Matrix.one_apply_ne hij, sub_zero]
        by_cases hblk : j.1 ≤ r.1 ∧ r.1 < i.1
        · have hlam_j := lam.antitone (show j ≤ ⟨r.1, by omega⟩ from hblk.1)
          have hlam_i := lam.antitone (show ⟨r.1 + 1, by omega⟩ ≤ i from hblk.2)
          have hdiff_ge : (B r + m : ℤ) ≤
              Multiplicative.toAdd lam.val j - Multiplicative.toAdd lam.val i := by
            have hCr : (C r : ℤ) = (B r : ℤ) + (m : ℤ) := by simp [C]
            omega
          let d : ℕ := (Multiplicative.toAdd lam.val j - Multiplicative.toAdd lam.val i -
            (B r + m : ℤ)).toNat
          have hexp : Multiplicative.toAdd lam.val j - Multiplicative.toAdd lam.val i =
              (m : ℤ) + (d : ℤ) + (B r : ℤ) := by omega
          rw [hexp, zpow_add₀ π.ne_zero, zpow_add₀ π.ne_zero, zpow_natCast, zpow_natCast,
            zpow_natCast, mul_assoc, mul_assoc]
          refine ⟨(π : F) ^ d * ((π : F) ^ B r * (w : Matrix (Fin n) (Fin n) F) i j),
            (𝒪[F]).mul_mem ((𝒪[F]).pow_mem hπ_int d) (hwB i j), by simp [hϖ_eq]⟩
        · rw [hw.2 i j hij hblk, mul_zero]; exact ⟨0, zero_mem _, by simp⟩
    have hdiff_u := hconj_entry u.1 u.2 (hB r u huN)
    have hdiff_uinv := hconj_entry (u⁻¹ : oppositeMaxParabolicUnipotent F n r).1
      (u⁻¹ : oppositeMaxParabolicUnipotent F n r).2 (hB r u⁻¹ ((N r).inv_mem huN))
    have hmem_int : ∀ g : GL (Fin n) F,
        (∀ i j : Fin n, (g : Matrix (Fin n) (Fin n) F) i j -
          (1 : Matrix (Fin n) (Fin n) F) i j ∈ ((↑) : 𝒪[F] → F) '' (↑(𝓂[F] ^ m) : Set 𝒪[F])) →
        ∀ i j : Fin n, (g : Matrix (Fin n) (Fin n) F) i j ∈ 𝒪[F] := fun g hg i j ↦ by
      obtain ⟨x, _, hx⟩ := hg i j
      have h1 : (1 : Matrix (Fin n) (Fin n) F) i j ∈ 𝒪[F] := by
        rw [Matrix.one_apply]; split_ifs <;> [exact one_mem _; exact zero_mem _]
      rw [show (g : Matrix (Fin n) (Fin n) F) i j = (x : F) + (1 : Matrix (Fin n) (Fin n) F) i j
        by rw [hx, sub_add_cancel]]
      exact add_mem x.2 h1
    rw [mem_glCongruenceSubgroup_iff, Matrix.GeneralLinearGroup.mem_integralSubgroup_iff]
    refine ⟨⟨hmem_int _ hdiff_u, ?_⟩, hdiff_u⟩
    have hinv_conj : ((Matrix.GeneralLinearGroup.cartanDiag π lam.val)⁻¹ * (u : GL (Fin n) F) *
        Matrix.GeneralLinearGroup.cartanDiag π lam.val)⁻¹ =
        (Matrix.GeneralLinearGroup.cartanDiag π lam.val)⁻¹ *
          ((u⁻¹ : oppositeMaxParabolicUnipotent F n r) : GL (Fin n) F) *
          Matrix.GeneralLinearGroup.cartanDiag π lam.val := by
      rw [Subgroup.coe_inv]; group
    rw [hinv_conj]; exact hmem_int _ hdiff_uinv
  apply hlam_not
  cases n with
  | zero =>
    refine Set.mem_mul.mpr ⟨1, one_mem _, 1, ⟨fun i ↦ Fin.elim0 i, ?_⟩, ?_⟩
    · apply Units.ext; ext i; exact Fin.elim0 i
    · apply Units.ext; ext i; exact Fin.elim0 i
  | succ n' =>
    let last : Fin (n' + 1) := ⟨n', Nat.lt_succ_self n'⟩
    let c₀ : ℤ := Multiplicative.toAdd lam.val last
    let z : GL (Fin (n' + 1)) F := Matrix.GeneralLinearGroup.scalar (Fin (n' + 1)) (π ^ c₀)
    have hzZ : z ∈ Subgroup.center (GL (Fin (n' + 1)) F) :=
      Subgroup.mem_center_iff.mpr fun g ↦ (Matrix.GeneralLinearGroup.scalar_commute _ g).symm
    have hdiff_le : ∀ i : Fin (n' + 1),
        0 ≤ Multiplicative.toAdd lam.val i - c₀ ∧
          Multiplicative.toAdd lam.val i - c₀ ≤ (M_gap : ℤ) := fun i ↦ by
      refine ⟨sub_nonneg.mpr (lam.antitone (Fin.le_last i)), ?_⟩
      have hteles : ∀ k : ℕ, (hk : k ≤ n') →
          Multiplicative.toAdd lam.val ⟨k, by omega⟩ - c₀ ≤
            ∑ r ∈ Finset.univ.filter (fun r : Fin n' ↦ k ≤ r.1), (C r : ℤ) := by
        intro k
        induction hrem : n' - k generalizing k with
        | zero =>
          intro hk
          have hk_eq : k = n' := by omega
          subst hk_eq
          have hsub0 : Multiplicative.toAdd lam.val ⟨k, by omega⟩ - c₀ = 0 := sub_self _
          rw [hsub0]
          exact Finset.sum_nonneg fun _ _ ↦ Int.natCast_nonneg _
        | succ d ih =>
          intro hk
          let r₀ : Fin n' := ⟨k, by omega⟩
          have hfilt : Finset.univ.filter (fun r : Fin n' ↦ k ≤ r.1) =
              insert r₀ (Finset.univ.filter (fun r : Fin n' ↦ k + 1 ≤ r.1)) := by
            ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff, r₀]; omega
          rw [hfilt, Finset.sum_insert (by simp [r₀]),
            show Multiplicative.toAdd lam.val ⟨k, by omega⟩ - c₀ =
              (Multiplicative.toAdd lam.val ⟨k, by omega⟩ -
                Multiplicative.toAdd lam.val ⟨k + 1, by omega⟩) +
              (Multiplicative.toAdd lam.val ⟨k + 1, by omega⟩ - c₀) by ring]
          exact add_le_add (hgap r₀).le (ih (k + 1) (by omega) (by omega))
      calc
        Multiplicative.toAdd lam.val i - c₀
          ≤ ∑ r ∈ Finset.univ.filter (fun r : Fin n' ↦ i.1 ≤ r.1), (C r : ℤ) :=
            hteles i.1 (Nat.lt_succ_iff.mp i.2)
        _ ≤ ∑ r : Fin n', (C r : ℤ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ ↦ Int.natCast_nonneg _)
        _ = (M_gap : ℤ) := by simp [M_gap]
    let f : Fin (n' + 1) → Fin (M_gap + 1) := fun i ↦
      ⟨(Multiplicative.toAdd lam.val i - c₀).toNat, by have := hdiff_le i; omega⟩
    refine Set.mem_mul.mpr ⟨z, hzZ,
      Matrix.GeneralLinearGroup.cartanDiag π (Multiplicative.ofAdd fun i ↦ (f i : ℤ)),
      ⟨f, rfl⟩, ?_⟩
    apply Units.ext; ext i j
    dsimp only [z]
    rw [Units.val_mul, Matrix.GeneralLinearGroup.coe_scalar,
      Matrix.GeneralLinearGroup.coe_cartanDiag, Matrix.GeneralLinearGroup.coe_cartanDiag]
    simp only [Matrix.scalar_apply, Matrix.diagonal_mul, Matrix.diagonal_apply,
      Units.val_zpow_eq_zpow_val]
    split_ifs with hij
    · subst hij; rw [← zpow_add₀ π.ne_zero]; congr 1
      have := hdiff_le i; simp only [f, toAdd_ofAdd]; omega
    · simp

private lemma exists_compact_open_exhaustion_oppositeUnip {n : ℕ} {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) (r : Fin (n - 1)) :
    (∀ u : oppositeMaxParabolicUnipotent F n r,
      ∃ N : OpenSubgroup (oppositeMaxParabolicUnipotent F n r),
        IsCompact (N : Set (oppositeMaxParabolicUnipotent F n r)) ∧ u ∈ N) ∧
    (∀ (N₁ N₂ : OpenSubgroup (oppositeMaxParabolicUnipotent F n r)),
      IsCompact (N₁ : Set (oppositeMaxParabolicUnipotent F n r)) →
      IsCompact (N₂ : Set (oppositeMaxParabolicUnipotent F n r)) →
      ∃ N₃ : OpenSubgroup (oppositeMaxParabolicUnipotent F n r),
        IsCompact (N₃ : Set (oppositeMaxParabolicUnipotent F n r)) ∧ N₁ ≤ N₃ ∧ N₂ ≤ N₃) := by
  classical
  have hUk : ∀ k : ℕ, ∃ N : OpenSubgroup (oppositeMaxParabolicUnipotent F n r),
      IsCompact (N : Set (oppositeMaxParabolicUnipotent F n r)) ∧
      ∀ u : oppositeMaxParabolicUnipotent F n r, u ∈ N ↔
        ∀ i j : Fin n, i ≠ j →
          ((π : F) ^ k) * ((u : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i j ∈ 𝒪[F] := by
    intro k
    let S : Subgroup (oppositeMaxParabolicUnipotent F n r) :=
      { carrier := {u | ∀ i j : Fin n, i ≠ j →
          ((π : F) ^ k) * ((u : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i j ∈ 𝒪[F]}
        one_mem' i j hij := by simp [Matrix.one_apply_ne hij]
        mul_mem' {u v} hu hv i j hij := by
          have hmul : ((u * v : oppositeMaxParabolicUnipotent F n r) : GL (Fin n) F).1 i j =
              (u : GL (Fin n) F).1 i j + (v : GL (Fin n) F).1 i j := by
            change (u.1.1 * v.1.1) i j = _
            rw [oppositeUnip_mat_mul_entry u.2.1 u.2.2 v.2.1 v.2.2,
              ite_eq_right_iff.mpr fun h ↦ (hij h).elim]
          rw [hmul, mul_add]; exact add_mem (hu i j hij) (hv i j hij)
        inv_mem' {u} hu i j hij := by
          have hadd : (u.1.1 * (u⁻¹ : oppositeMaxParabolicUnipotent F n r).1.1) i j =
              u.1.1 i j + (u⁻¹ : oppositeMaxParabolicUnipotent F n r).1.1 i j := by
            rw [oppositeUnip_mat_mul_entry u.2.1 u.2.2 (u⁻¹).2.1 (u⁻¹).2.2,
              ite_eq_right_iff.mpr fun h ↦ (hij h).elim]
          have hzero : (u.1.1 * (u⁻¹ : oppositeMaxParabolicUnipotent F n r).1.1) i j = 0 := by
            change ((u.1 * u.1⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i j = 0
            rw [mul_inv_cancel, Units.val_one, Matrix.one_apply_ne hij]
          rw [eq_neg_of_add_eq_zero_right (hadd.symm.trans hzero), mul_neg]
          exact neg_mem (hu i j hij) }
    have hS_open : IsOpen (S : Set (oppositeMaxParabolicUnipotent F n r)) := by
      rw [show (S : Set (oppositeMaxParabolicUnipotent F n r)) =
          ⋂ (i : Fin n) (j : Fin n) (_ : i ≠ j),
            {u : oppositeMaxParabolicUnipotent F n r |
              ((π : F) ^ k) * ((u : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i j ∈ 𝒪[F]} by
        ext u; simp [S]]
      exact isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦
        isOpen_iInter_of_finite fun _ ↦
          (Valuation.isOpen_integer (v := valuation F)).preimage
            (continuous_const.mul
              ((Units.continuous_val.comp continuous_subtype_val).matrix_elem i j))
    have hS_comp : IsCompact (S : Set (oppositeMaxParabolicUnipotent F n r)) := by
      have hO : IsCompact (𝒪[F] : Set F) :=
        (Set.ext fun _ ↦ Valuation.mem_integer_iff _ _ : (𝒪[F] : Set F) =
          {x : F | valuation F x ≤ 1}) ▸
          IsNonarchimedeanLocalField.isCompact_closedBall F 1
      let B' : Set F := (((π : F) ^ k)⁻¹ • (𝒪[F] : Set F)) ∪ {1}
      have hB' : IsCompact B' :=
        (hO.image (continuous_const.mul continuous_id)).union isCompact_singleton
      let Mset : Set (Matrix (Fin n) (Fin n) F) := Set.univ.pi fun _ ↦ Set.univ.pi fun _ ↦ B'
      have hMset : IsCompact Mset := isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ hB'
      have hG_comp := Units.isClosedEmbedding_embedProduct.isProperMap.isCompact_preimage
        (hMset.prod (hMset.image MulOpposite.continuous_op))
      have hU_closed : IsClosed (oppositeMaxParabolicUnipotent F n r : Set (GL (Fin n) F)) := by
        rw [show (oppositeMaxParabolicUnipotent F n r : Set (GL (Fin n) F)) =
            (⋂ i : Fin n, {u : GL (Fin n) F | (u : Matrix (Fin n) (Fin n) F) i i = 1}) ∩
            (⋂ (i : Fin n) (j : Fin n) (_ : i ≠ j) (_ : ¬ (j.1 ≤ r.1 ∧ r.1 < i.1)),
              {u : GL (Fin n) F | (u : Matrix (Fin n) (Fin n) F) i j = 0}) by
          ext u; simp [mem_oppositeMaxParabolicUnipotent_iff]]
        exact (isClosed_iInter fun i ↦ isClosed_eq (Units.continuous_val.matrix_elem i i)
          continuous_const).inter
          (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
            isClosed_iInter fun _ ↦ isClosed_eq (Units.continuous_val.matrix_elem i j)
              continuous_const)
      rw [Topology.IsEmbedding.subtypeVal.isCompact_iff]
      refine hG_comp.of_isClosed_subset
        (hU_closed.isClosedEmbedding_subtypeVal.isClosedMap _ (OpenSubgroup.isClosed ⟨S,
          hS_open⟩)) ?_
      rintro _ ⟨u, huS, rfl⟩
      have hmat : ∀ w : oppositeMaxParabolicUnipotent F n r, w ∈ S →
          (w.1 : Matrix (Fin n) (Fin n) F) ∈ Mset := fun w hw i _ j _ ↦ by
        by_cases hij : i = j
        · subst hij; exact Or.inr (w.2.1 i)
        · exact Or.inl ⟨(π : F) ^ k * w.1.1 i j, hw i j hij, by simp [pow_ne_zero k π.ne_zero]⟩
      exact ⟨hmat u huS, ⟨(u⁻¹ : oppositeMaxParabolicUnipotent F n r).1.1,
        hmat u⁻¹ (S.inv_mem huS), rfl⟩⟩
    exact ⟨⟨S, hS_open⟩, hS_comp, fun _ ↦ Iff.rfl⟩
  choose Uk hUk_comp hUk_mem using hUk
  have hmono : ∀ {a b : ℕ}, a ≤ b → Uk a ≤ Uk b := fun hab u hu ↦
    (hUk_mem _ u).mpr fun i j hij ↦
      pow_pi_mul_mem_integer_of_le hπ hab ((hUk_mem _ u).mp hu i j hij)
  have hcov_u : ∀ u : oppositeMaxParabolicUnipotent F n r, ∃ k : ℕ, u ∈ Uk k := fun u ↦
    let ⟨k, hk⟩ := exists_pow_pi_mul_mat_mem_integer hπ u.1.1
    ⟨k, (hUk_mem k u).mpr fun i j _ ↦ hk i j⟩
  refine ⟨fun u ↦ let ⟨k, hk⟩ := hcov_u u; ⟨Uk k, hUk_comp k, hk⟩, fun N₁ N₂ hN₁ hN₂ ↦ ?_⟩
  have hsub : ∀ (N : OpenSubgroup (oppositeMaxParabolicUnipotent F n r)),
      IsCompact (N : Set (oppositeMaxParabolicUnipotent F n r)) → ∃ k : ℕ, N ≤ Uk k := fun N hN ↦ by
    obtain ⟨t, ht⟩ := hN.elim_finite_subcover
      (fun k : ℕ ↦ (Uk k : Set (oppositeMaxParabolicUnipotent F n r)))
      (fun k ↦ (Uk k).isOpen)
      (fun u _ ↦ let ⟨k, hk⟩ := hcov_u u; Set.mem_iUnion.mpr ⟨k, hk⟩)
    refine ⟨t.sup id, fun u hu ↦ ?_⟩
    obtain ⟨k, hkt, hku⟩ := Set.mem_iUnion₂.mp (ht hu)
    exact hmono (Finset.le_sup (f := id) hkt) hku
  obtain ⟨k₁, hk₁⟩ := hsub N₁ hN₁; obtain ⟨k₂, hk₂⟩ := hsub N₂ hN₂
  exact ⟨Uk (max k₁ k₂), hUk_comp _, hk₁.trans (hmono (le_max_left _ _)),
    hk₂.trans (hmono (le_max_right _ _))⟩

/-- **Unconditional Supercuspidal Admissibility for `GL_n(F)` via Cartan Contraction**:
for any non-archimedean local field `F`, any `n : ℕ`, and any irreducible smooth `ℂ`-representation
`ρ` of `GL (Fin n) F` whose smooth contragredient is supercuspidal along every maximal opposite
unipotent radical `Ū_r` (`r : Fin (n - 1)`), `ρ` is admissible under standard Lean axioms. -/
theorem isAdmissible_gl_of_cartan_supercuspidal (n : ℕ)
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (GL (Fin n) F) V} (hρ : ρ.IsSmooth) [ρ.IsIrreducible]
    (hsc : ∀ r : Fin (n - 1),
      Subsingleton (Representation.Coinvariants
        (ρ.smoothDual.comp (oppositeMaxParabolicUnipotent F n r).subtype))) :
    ρ.IsAdmissible := by
  have _ : NonarchimedeanGroup (GL (Fin n) F) := nonarchimedeanGroup_gl n
  have _ : LocallyCompactSpace (GL (Fin n) F) := locallyCompactSpace_gl n
  have _ : SecondCountableTopology (GL (Fin n) F) := secondCountableTopology_gl F n
  obtain ⟨π, hπ⟩ := TauCeti.exists_isUniformizer (K := F)
  have hK_comp : IsCompact
      (Matrix.GeneralLinearGroup.integralOpenSubgroup F n : Set (GL (Fin n) F)) := by
    have heq : (Matrix.GeneralLinearGroup.integralOpenSubgroup F n : Set (GL (Fin n) F)) =
        (Matrix.GeneralLinearGroup.integralSubgroup (Fin n) 𝒪[F] : Set (GL (Fin n) F)) :=
      Set.ext fun g ↦ Matrix.GeneralLinearGroup.mem_integralOpenSubgroup_iff n g
    rw [heq]; exact Matrix.GeneralLinearGroup.isCompact_integralSubgroup n
  refine isAdmissible_of_cartan_contraction_supercuspidal
    (Matrix.GeneralLinearGroup.integralOpenSubgroup F n)
    hK_comp
    (Subgroup.center (GL (Fin n) F))
    le_rfl
    (Set.range fun lam : HeckeCosetModule.DominantCoweight n ↦
      Matrix.GeneralLinearGroup.cartanDiag π lam.val)
    (fun g ↦ by
      obtain ⟨lam, hlam⟩ := Matrix.GeneralLinearGroup.exists_cartan_decomp hπ g
      obtain ⟨k₁, hk₁, k₂, hk₂, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hlam
      exact ⟨k₁, (Matrix.GeneralLinearGroup.mem_integralOpenSubgroup_iff n k₁).mpr hk₁,
        Matrix.GeneralLinearGroup.cartanDiag π lam.val, ⟨lam, rfl⟩,
        k₂, (Matrix.GeneralLinearGroup.mem_integralOpenSubgroup_iff n k₂).mpr hk₂, rfl⟩)
    (oppositeMaxParabolicUnipotent F n) hρ
    (fun K _ _ N hN ↦ by
      obtain ⟨m, hm⟩ := exists_glCongruenceSubgroup_subset (F := F) n (K.isOpen.mem_nhds K.one_mem)
      obtain ⟨Ω, hΩ_comp, hΩ_contr⟩ := exists_cartan_contraction_gl hπ m N hN
      refine ⟨Ω, hΩ_comp, ?_⟩
      rintro _ ⟨lam, rfl⟩ hnot
      obtain ⟨r, hr⟩ := hΩ_contr lam hnot
      exact ⟨r, fun u hu ↦ hm (hr u hu)⟩)
    (fun r S ↦
      let ⟨hcov, hdir⟩ := exists_compact_open_exhaustion_oppositeUnip hπ r
      exists_compact_openSubgroup_smoothAverage_eq_zero_of_supercuspidal hcov hdir (hsc r) S)

end GLCongruenceAndCartan

/-! ### Section 3: Bernstein–Schur Uniform Admissibility for Center-Finite Hecke Algebras -/

section BernsteinSchurCenterFinite

universe u v w

/-- **Bernstein–Schur Uniform Dimension Bound**: over an uncountable algebraically closed field `k`,
if a `k`-algebra `A` has countable `k`-dimension (`Module.rank k A ≤ ℵ₀`) and is generated as a
module over `Subalgebra.center k A` by `r` elements, then every simple `A`-module `M` is
finite-dimensional over `k` with `Module.finrank k M ≤ r`. -/
theorem finrank_le_of_isSimpleModule_center_fg
    {k : Type u} [Field k] [IsAlgClosed k] [Uncountable k]
    {A : Type v} [Ring A] [Algebra k A]
    (hcnt : Module.rank k A ≤ ℵ₀)
    {r : ℕ} (hgen : ∃ s : Fin r → A, Submodule.span (Subalgebra.center k A) (Set.range s) = ⊤)
    {M : Type w} [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
    [hSimple : IsSimpleModule A M] :
    Module.Finite k M ∧ Module.finrank k M ≤ r := by
  classical
  have _ : Nontrivial M := hSimple.nontrivial
  obtain ⟨m₀, hm₀⟩ := exists_ne (0 : M)
  let act : A →ₗ[A] M :=
    { toFun a := a • m₀, map_add' a b := add_smul a b m₀, map_smul' a b := mul_smul a b m₀ }
  have hact_surj : Function.Surjective act := LinearMap.range_eq_top.mp <|
    (IsSimpleOrder.eq_bot_or_eq_top (LinearMap.range act)).resolve_left fun hbot ↦ hm₀ <| by
      have hm₀_mem : m₀ ∈ LinearMap.range act := ⟨1, one_smul A m₀⟩
      rwa [hbot, Submodule.mem_bot] at hm₀_mem
  have hrank_M_aleph : Module.rank k M ≤ ℵ₀ := by
    have h1 : Cardinal.lift.{v} (Module.rank k M) ≤ Cardinal.lift.{w} (ℵ₀ : Cardinal.{v}) :=
      ((act.restrictScalars k).lift_rank_le_of_surjective hact_surj).trans
        (Cardinal.lift_le.mpr hcnt)
    rw [Cardinal.lift_aleph0, ← Cardinal.lift_aleph0.{v, w}] at h1
    exact Cardinal.lift_le.mp h1
  let evEnd : Module.End A M →ₗ[k] M :=
    { toFun f := f m₀, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  have hevEnd_inj : Function.Injective evEnd := by
    rw [injective_iff_map_eq_zero]
    intro f hf; by_contra hf0
    have hker_ne : LinearMap.ker f ≠ ⊤ := fun htop ↦ hf0 <| LinearMap.ext fun m ↦
      LinearMap.mem_ker.mp (htop.symm ▸ Submodule.mem_top)
    have hfinj : Function.Injective f := LinearMap.ker_eq_bot.mp
      ((IsSimpleOrder.eq_bot_or_eq_top (LinearMap.ker f)).resolve_right hker_ne)
    exact hm₀ (hfinj (hf.trans (map_zero f).symm))
  have hrank_End_lt : Cardinal.lift.{u} (Module.rank k (Module.End A M)) <
      Cardinal.lift.{w} #k := by
    have h1 : Cardinal.lift.{u} (Module.rank k (Module.End A M)) ≤ ℵ₀ := by
      simpa only [Cardinal.lift_aleph0] using
        Cardinal.lift_le.{u}.mpr ((evEnd.rank_le_of_injective hevEnd_inj).trans hrank_M_aleph)
    have h2 : (ℵ₀ : Cardinal.{max w u}) < Cardinal.lift.{w} #k := by
      rw [← Cardinal.lift_aleph0.{w, u}, Cardinal.lift_lt]; exact Cardinal.aleph0_lt_mk (α := k)
    exact h1.trans_lt h2
  have hbij_end := DivisionRing.bijective_algebraMap_of_lift_rank_lt_card hrank_End_lt
  have hcentral : ∀ z : Subalgebra.center k A, ∃ c : k, ∀ m : M, (z : A) • m = c • m := fun z ↦ by
    obtain ⟨c, hc⟩ := hbij_end.2 (TauCeti.centerToEnd k A M z)
    refine ⟨c, fun m ↦ ?_⟩
    have hm := congrArg (fun f : Module.End A M ↦ f m) hc
    rw [TauCeti.centerToEnd_apply] at hm
    exact hm.symm
  obtain ⟨s, hs⟩ := hgen
  have hspan_M : Submodule.span k (Set.range fun i : Fin r ↦ s i • m₀) = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro m
    obtain ⟨a, rfl⟩ := hact_surj m
    have ha : a ∈ Submodule.span (Subalgebra.center k A) (Set.range s) :=
      hs.symm ▸ Submodule.mem_top
    change a • m₀ ∈ Submodule.span k (Set.range fun i : Fin r ↦ s i • m₀)
    induction ha using Submodule.span_induction with
    | mem _ hx => obtain ⟨i, rfl⟩ := hx; exact Submodule.subset_span ⟨i, rfl⟩
    | zero => rw [zero_smul]; exact Submodule.zero_mem _
    | add _ _ _ _ ihx ihy => rw [add_smul]; exact Submodule.add_mem _ ihx ihy
    | smul z _ _ ihx =>
      change ((z : A) * _) • m₀ ∈ _
      rw [mul_smul]; obtain ⟨c, hc⟩ := hcentral z; rw [hc]
      exact Submodule.smul_mem _ c ihx
  refine ⟨Module.Finite.of_fg_top (hspan_M ▸ Submodule.fg_span (Set.finite_range _)), ?_⟩
  calc
    Module.finrank k M = Module.finrank k (⊤ : Submodule k M) := (finrank_top k M).symm
    _ = Module.finrank k (Submodule.span k (Set.range fun i : Fin r ↦ s i • m₀)) := by rw [hspan_M]
    _ ≤ (Set.range fun i : Fin r ↦ s i • m₀).toFinset.card := finrank_span_le_card _
    _ ≤ Fintype.card (Fin r) := by
      rw [Set.toFinset_range]; exact Finset.card_image_le
    _ = r := Fintype.card_fin r

private lemma finrank_le_of_subalgebra_end_simple
    {W : Type*} [AddCommGroup W] [Module ℂ W]
    (A : Subalgebra ℂ (Module.End ℂ W))
    (hcnt : Module.rank ℂ A ≤ ℵ₀)
    {r : ℕ} (hgen : ∃ s : Fin r → A, Submodule.span (Subalgebra.center ℂ A) (Set.range s) = ⊤)
    [IsSimpleModule A W] :
    Module.Finite ℂ W ∧ Module.finrank ℂ W ≤ r :=
  have _ : IsScalarTower ℂ A W := ⟨fun _ _ _ ↦ rfl⟩
  finrank_le_of_isSimpleModule_center_fg hcnt hgen

/-- Application of Bernstein–Schur uniform dimension bound to the `K`-invariant space of a
`ℂ`-representation `ρ` when `V^K` is simple over a countable-dimensional center-finite
`ℂ`-subalgebra `A ⊆ End_ℂ(V^K)` (such as the `K`-biinvariant Hecke algebra). -/
theorem finrank_invariants_le_of_center_fg_subalgebra
    {G V : Type*} [Group G] [TopologicalSpace G] [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ G V} (K : OpenSubgroup G)
    (A : Subalgebra ℂ (Module.End ℂ (Representation.invariants (ρ.comp K.toSubgroup.subtype))))
    (hcnt : Module.rank ℂ A ≤ ℵ₀)
    {r : ℕ} (hgen : ∃ s : Fin r → A, Submodule.span (Subalgebra.center ℂ A) (Set.range s) = ⊤)
    [IsSimpleModule A (Representation.invariants (ρ.comp K.toSubgroup.subtype))] :
    Module.Finite ℂ (Representation.invariants (ρ.comp K.toSubgroup.subtype)) ∧
      Module.finrank ℂ (Representation.invariants (ρ.comp K.toSubgroup.subtype)) ≤ r :=
  finrank_le_of_subalgebra_end_simple A hcnt hgen

/-- If a smooth `ℂ`-representation `ρ` of a topological group `G` has the property that every
compact open `K`-invariant space `V^K` is either trivial or simple over a countable-dimensional
center-finite `ℂ`-subalgebra of `End_ℂ(V^K)`, then `ρ` is admissible. -/
theorem isAdmissible_of_invariants_simple_center_fg
    {G V : Type*} [Group G] [TopologicalSpace G] [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ G V} (hρ : ρ.IsSmooth)
    (hK_simple : ∀ K : OpenSubgroup G, IsCompact (K : Set G) →
      Subsingleton (Representation.invariants (ρ.comp K.toSubgroup.subtype)) ∨
      ∃ (A : Subalgebra ℂ (Module.End ℂ (Representation.invariants (ρ.comp K.toSubgroup.subtype))))
        (r : ℕ),
        Module.rank ℂ A ≤ ℵ₀ ∧
        (∃ s : Fin r → A, Submodule.span (Subalgebra.center ℂ A) (Set.range s) = ⊤) ∧
        IsSimpleModule A (Representation.invariants (ρ.comp K.toSubgroup.subtype))) :
    ρ.IsAdmissible := by
  rw [Representation.isAdmissible_iff]
  refine ⟨hρ, fun K hK ↦ ?_⟩
  rcases hK_simple K hK with _ | ⟨A, r, hcnt, hgen, _⟩
  · exact Module.Finite.of_finite
  · exact (finrank_invariants_le_of_center_fg_subalgebra K A hcnt hgen).1

end BernsteinSchurCenterFinite

/-! ### Non-Degenerate Witnesses -/

section Witnesses

/-- Non-degenerate witness for principal congruence subgroups on `GL_2(ℚ_[3])`: `K_1` is compact,
open, normal in `GL_2(ℤ_3)`, and strictly contained in `GL_2(ℤ_3)`. -/
private theorem glCongruenceSubgroup_padicThree_witness :
    IsCompact (glCongruenceSubgroup ℚ_[3] 2 1 : Set (GL (Fin 2) ℚ_[3])) ∧
    glCongruenceSubgroup ℚ_[3] 2 1 < Matrix.GeneralLinearGroup.integralOpenSubgroup ℚ_[3] 2 := by
  refine ⟨isCompact_glCongruenceSubgroup 2 1,
    lt_of_le_of_ne (glCongruenceSubgroup_le_integralOpenSubgroup 2 1) fun heq ↦ ?_⟩
  let g : GL (Fin 2) ℚ_[3] := Matrix.GeneralLinearGroup.scalar (Fin 2) (-1 : ℚ_[3]ˣ)
  have hg_val : (g : Matrix (Fin 2) (Fin 2) ℚ_[3]) = Matrix.diagonal fun _ ↦ (-1 : ℚ_[3]) := by
    dsimp only [g]
    rw [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply]
    rfl
  have hg_int : g ∈ Matrix.GeneralLinearGroup.integralOpenSubgroup ℚ_[3] 2 := by
    rw [Matrix.GeneralLinearGroup.mem_integralOpenSubgroup_iff,
      Matrix.GeneralLinearGroup.mem_integralSubgroup_iff]
    have hginv : g⁻¹ = g := by
      dsimp only [g]
      rw [← map_inv, inv_neg, inv_one]
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
    · rw [hg_val, Matrix.diagonal_apply]
      split_ifs <;> [exact neg_mem (one_mem _); exact zero_mem _]
    · rw [hginv, hg_val, Matrix.diagonal_apply]
      split_ifs <;> [exact neg_mem (one_mem _); exact zero_mem _]
  rw [← heq] at hg_int
  obtain ⟨x, hx, hxeq⟩ := (mem_glCongruenceSubgroup_iff.mp hg_int).2 0 0
  have hval : (x : ℚ_[3]) = -2 := by rw [hxeq, hg_val]; norm_num
  rw [pow_one] at hx
  have hx_eq : x = (-2 : 𝒪[ℚ_[3]]) := Subtype.ext (by push_cast; exact hval)
  have h2m : (2 : 𝒪[ℚ_[3]]) ∈ 𝓂[ℚ_[3]] := by
    rw [← neg_neg (2 : 𝒪[ℚ_[3]])]
    exact (𝓂[ℚ_[3]]).neg_mem (hx_eq ▸ hx)
  have h3m : (3 : 𝒪[ℚ_[3]]) ∈ 𝓂[ℚ_[3]] :=
    (Valuation.mem_maximalIdeal_iff (v := valuation ℚ_[3])).mpr
      (Padic.valuation_p_lt_one (p := 3) (v := valuation ℚ_[3]))
  have h1m : (1 : 𝒪[ℚ_[3]]) ∈ 𝓂[ℚ_[3]] := by
    simpa only [show (3 : 𝒪[ℚ_[3]]) - (2 : 𝒪[ℚ_[3]]) = 1 by norm_num] using
      (𝓂[ℚ_[3]]).sub_mem h3m h2m
  exact Ideal.IsMaximal.ne_top inferInstance (Ideal.eq_top_of_isUnit_mem _ h1m isUnit_one)


/-- Non-degenerate witness for the Bernstein–Schur uniform dimension bound: the matrix algebra
`M_2(ℂ)` has countable `ℂ`-dimension, is generated by 4 elements over its center, and acts simply
on `ℂ²`, giving `Module.Finite ℂ (Fin 2 → ℂ)` and `Module.finrank ℂ (Fin 2 → ℂ) ≤ 4`. -/
private theorem matrix_two_complex_center_fg_witness :
    Module.rank ℂ (Matrix (Fin 2) (Fin 2) ℂ) ≤ ℵ₀ ∧
    (∃ s : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ,
      Submodule.span (Subalgebra.center ℂ (Matrix (Fin 2) (Fin 2) ℂ)) (Set.range s) = ⊤) ∧
    IsSimpleModule (Matrix (Fin 2) (Fin 2) ℂ) (Fin 2 → ℂ) ∧
    Module.Finite ℂ (Fin 2 → ℂ) ∧ Module.finrank ℂ (Fin 2 → ℂ) ≤ 4 := by
  have hcnt : Module.rank ℂ (Matrix (Fin 2) (Fin 2) ℂ) ≤ ℵ₀ :=
    (Module.rank_lt_aleph0 ℂ (Matrix (Fin 2) (Fin 2) ℂ)).le
  let e : Fin 4 ≃ Fin 2 × Fin 2 := (finProdFinEquiv (m := 2) (n := 2)).symm
  let s : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ := fun k ↦ Matrix.single (e k).1 (e k).2 1
  have hgen : Submodule.span (Subalgebra.center ℂ (Matrix (Fin 2) (Fin 2) ℂ)) (Set.range s) =
    ⊤ := by
    rw [Submodule.eq_top_iff']
    intro M
    have hmem_center : ∀ c : ℂ, Matrix.scalar (Fin 2) c ∈
        Subalgebra.center ℂ (Matrix (Fin 2) (Fin 2) ℂ) := fun c ↦
      Subalgebra.mem_center_iff.mpr fun B ↦ by
        ext i j
        simp [Matrix.scalar_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]
    have hdecomp : M = ∑ p : Fin 2 × Fin 2,
        (⟨Matrix.scalar (Fin 2) (M p.1 p.2), hmem_center (M p.1 p.2)⟩ :
            Subalgebra.center ℂ (Matrix (Fin 2) (Fin 2) ℂ)) • s (e.symm p) := by
      ext i j
      simp only [Matrix.sum_apply, Subalgebra.smul_def, s, Equiv.apply_symm_apply]
      rw [Finset.sum_eq_single (i, j)]
      · simp [Matrix.scalar_apply, Matrix.diagonal_mul, Matrix.single]
      · intro p _ hp
        have : ¬ (p.1 = i ∧ p.2 = j) := fun ⟨h1, h2⟩ ↦ hp (Prod.ext h1 h2)
        simp [Matrix.scalar_apply, Matrix.diagonal_mul, Matrix.single, this]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hdecomp]
    exact Submodule.sum_mem _ fun p _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨e.symm p,
      rfl⟩)
  have hSimple : IsSimpleModule (Matrix (Fin 2) (Fin 2) ℂ) (Fin 2 → ℂ) := by
    have _ : Nontrivial (Submodule (Matrix (Fin 2) (Fin 2) ℂ) (Fin 2 → ℂ)) :=
      ⟨⟨⊥, ⊤, bot_ne_top⟩⟩
    have _ : IsSimpleOrder (Submodule (Matrix (Fin 2) (Fin 2) ℂ) (Fin 2 → ℂ)) := ⟨fun S ↦ by
      by_cases h0 : S = ⊥
      · left; exact h0
      · right
        rw [Submodule.eq_top_iff']
        obtain ⟨v, hvS, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
        obtain ⟨j, hj⟩ : ∃ j : Fin 2, v j ≠ 0 := Function.ne_iff.mp hv0
        intro w
        let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i k ↦ if k = j then w i / v j else 0
        have hAv : A • v = w := by
          ext i; change (Matrix.mulVec A v) i = w i
          simp only [Matrix.mulVec, dotProduct, A, Matrix.of_apply]
          rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [hkj])
            (fun h ↦ (h (Finset.mem_univ j)).elim)]
          simp [div_mul_cancel₀ _ hj]
        rw [← hAv]; exact S.smul_mem A hvS⟩
    exact ⟨⟩
  have hres := finrank_le_of_isSimpleModule_center_fg hcnt ⟨s, hgen⟩ (M := Fin 2 → ℂ)
  exact ⟨hcnt, ⟨s, hgen⟩, hSimple, hres.1, hres.2⟩

end Witnesses

end PaperLib.PadicReductive
