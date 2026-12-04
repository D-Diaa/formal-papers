/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.Solvable
public import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import PaperLib.NumberTheory.EllipticCurve.KodairaNeronReduction.KodairaFiberType
public import PaperLib.NumberTheory.GaloisRepresentation.WeilDeligneRep.WeilDeligneFactor
public import PaperLib.NumberTheory.ModularityLifting.FilteredPhiModule.WeakAdmissibility
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.FiniteExtension
public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Transfer
public import TauCeti.NumberTheory.LocalField.FiniteExtension.IntermediateField
public import TauCeti.NumberTheory.LocalField.Padic
public import TauCeti.NumberTheory.LocalField.Solvable
public import TauCeti.NumberTheory.LocalField.Unramified.Inertia.Finite
public import TauCeti.NumberTheory.LocalField.WorkedExamples.TriadicSqrtThree

import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.KrullTopology
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.LocalField.InertiaDegree

/-!
# Supercuspidal Potentially Good Base Change and Carayol–Saito Local–Global Compatibility

Formalization of Deligne–Mumford / Carayol–Saito potentially good finite Galois base change and
Weil–Deligne local–global compatibility for twist-minimal supercuspidal newforms
`f ∈ S_k^{new}(Γ₁(N))` (`k ≥ 2`, `v_p(N) ≥ 2`, Li Regime 3: irreducible 2-dimensional local
Weil–Deligne parameter), proved unconditionally under standard Lean axioms:

1. **Irreducible Weil–Deligne representations and `N = 0`**: automatic monodromy vanishing,
   pure weight `0` filtration collapse, `V^I = ⊥`, `P_V(X) = 1`, `a(V) = 2 + sw(V) ≥ 2`,
   contrasted with Steinberg `Sp(2)`.
2. **Finite inertia image and inertial-type classification**: open inertia kernel implies finite
   inertia image; local solvability excludes `A₅`; local inertia structure `1 ⊴ P ⊴ H` admits
   `A₄` at `p = 2`, excludes `A₄` at odd `p`, and excludes `S₄` as pure inertia at every `p`.
3. **Explicit finite Galois base-change field `K_b / F` and Kodaira–Néron reduction**: norm
   compatibility under `weilTransfer`, Krull-topology finite Galois `K_b / F` trivializing
   `I_{K_b}` (`N = 0`, `a = 0`, `deg P_{K_b} = dim V`), and Kodaira–Néron tame good reduction.
4. **Potentially crystalline admissibility**: weight-`k` Hodge filtration (`t_H = k - 1`), weak
   admissibility from zero `φ`-invariant line, and a sharp `ℚ_[3]` counterexample.
5. **Carayol–Saito compatibility and `0`-binder realizations**: full transfer across `WDIso` and
   closed `0`-binder realizations on `WeilGroup ℚ_[3]`, dihedral `D₈`/`D₆`, and crystalline
   `ℚ_[p]` models at `p ∈ {3, 5}`, `k ∈ {2, 3}`.

## References
Carayol (1986), Saito (1997), Deligne (1973), Deligne–Mumford (1969), Fontaine (1994),
Kato (2004), Li (1975), Serre–Tate (1968), Bushnell–Henniart (2006).
-/

public noncomputable section

open Polynomial ValuativeRel IntermediateField
open PaperLib.NumberTheory.GaloisRepresentation.WeilDeligneRep
open PaperLib.NumberTheory.EllipticCurve.KodairaNeronReduction
open TauCeti TauCeti.ClassFieldTheory TauCeti.LocalFieldsRamification
open scoped TensorProduct Topology commutatorElement

namespace PaperLib.NumberTheory.EulerSystems.Kato.BadPrimeCurves

/-! ### 1. Irreducible Weil–Deligne Representations and Automatic Monodromy Vanishing -/

section IrreducibleWD

variable {E : Type*} [Field E] {W : Type*} [Group W] {ν : W →* Eˣ}
variable {V : Type*} [AddCommGroup V] [Module E V]
variable {V₂ : Type*} [AddCommGroup V₂] [Module E V₂]
/-- A Weil–Deligne representation `(ρ, N)` is irreducible if `V` is nontrivial and every
Weil–Deligne subrepresentation is either `⊥` or `⊤`. -/
def WDRep.IsIrreducible (R : WDRep E ν V) : Prop :=
  Nontrivial V ∧ ∀ S : WDSubrep R, S.toSubmodule = ⊥ ∨ S.toSubmodule = ⊤
/-- A Weil–Deligne representation `(ρ, N)` is Weil-irreducible if `V` is nontrivial and `ρ` has
no proper nonzero invariant subspace. -/
def WDRep.IsWeilIrreducible (R : WDRep E ν V) : Prop :=
  Nontrivial V ∧
    ∀ U : Submodule E V, (∀ (w : W) {v : V}, v ∈ U → R.rho w v ∈ U) →
      U = ⊥ ∨ U = ⊤
/-- Every Weil-irreducible Weil–Deligne representation is irreducible. -/
theorem WDRep.IsWeilIrreducible.isIrreducible {R : WDRep E ν V} (h : WDRep.IsWeilIrreducible R) :
    WDRep.IsIrreducible R :=
  ⟨h.1, fun S ↦ h.2 S.toSubmodule S.rho_mem⟩
private theorem wdIso_isIrreducible_mp {R₁ : WDRep E ν V} {R₂ : WDRep E ν V₂}
    (iso : WDIso R₁ R₂) (h₁ : WDRep.IsIrreducible R₁) : WDRep.IsIrreducible R₂ := by
  refine ⟨iso.toLinearEquiv.toEquiv.nontrivial_congr.mp h₁.1, fun S₂ ↦ ?_⟩
  let S₁ : WDSubrep R₁ :=
    ⟨S₂.toSubmodule.comap iso.toLinearEquiv.toLinearMap,
      fun w {v} hv ↦ by
        change iso.toLinearEquiv (R₁.rho w v) ∈ S₂.toSubmodule
        rw [iso.map_rho]; exact S₂.rho_mem w hv,
      fun {v} hv ↦ by
        change iso.toLinearEquiv (R₁.monodromy v) ∈ S₂.toSubmodule
        rw [iso.map_monodromy]; exact S₂.monodromy_mem hv⟩
  rcases h₁.2 S₁ with hbot | htop
  · left; rw [Submodule.eq_bot_iff]; intro y hy
    have hmem : iso.toLinearEquiv.symm y ∈ S₁.toSubmodule := by
      change iso.toLinearEquiv (iso.toLinearEquiv.symm y) ∈ S₂.toSubmodule; simpa using hy
    rw [hbot, Submodule.mem_bot] at hmem
    exact (Submodule.mem_bot E).mpr (by simpa using congrArg iso.toLinearEquiv hmem)
  · right; rw [Submodule.eq_top_iff']; intro y
    have hmem : iso.toLinearEquiv.symm y ∈ S₁.toSubmodule := by rw [htop]; trivial
    change iso.toLinearEquiv (iso.toLinearEquiv.symm y) ∈ S₂.toSubmodule at hmem
    simpa using hmem
/-- Irreducibility is preserved across Weil–Deligne isomorphisms. -/
theorem WDIso.isIrreducible_iff {R₁ : WDRep E ν V} {R₂ : WDRep E ν V₂}
    (e : WDIso R₁ R₂) : WDRep.IsIrreducible R₁ ↔ WDRep.IsIrreducible R₂ :=
  ⟨wdIso_isIrreducible_mp e, wdIso_isIrreducible_mp e.symm⟩
private theorem ker_ne_bot_of_isNilpotent {A : Module.End E V} [Nontrivial V]
    (hA : IsNilpotent A) : LinearMap.ker A ≠ ⊥ := by
  classical
  let m := Nat.find (hA : ∃ n : ℕ, A ^ n = 0)
  have hm0 : A ^ m = 0 := Nat.find_spec (hA : ∃ n : ℕ, A ^ n = 0)
  have hm_pos : 0 < m := by
    by_contra h0; rw [show m = 0 by omega, pow_zero] at hm0
    obtain ⟨v, hv⟩ := exists_ne (0 : V); exact hv (by simpa using LinearMap.congr_fun hm0 v)
  have hv_ex : ∃ v : V, (A ^ (m - 1)) v ≠ 0 := by
    by_contra hall; push Not at hall
    exact Nat.find_min (hA : ∃ n : ℕ, A ^ n = 0) (by omega) (LinearMap.ext hall)
  obtain ⟨v, hv⟩ := hv_ex
  intro hbot
  have hker : (A ^ (m - 1)) v ∈ LinearMap.ker A := by
    rw [LinearMap.mem_ker]; change (A * A ^ (m - 1)) v = 0
    rw [← pow_succ', Nat.sub_add_cancel hm_pos, hm0, LinearMap.zero_apply]
  rw [hbot, Submodule.mem_bot] at hker; exact hv hker
/-- **Automatic vanishing of monodromy**: every irreducible Weil–Deligne representation has
`N = 0`. -/
theorem WDRep.monodromy_eq_zero_of_isIrreducible {R : WDRep E ν V}
    (hirr : WDRep.IsIrreducible R) : R.monodromy = 0 := by
  have _ : Nontrivial V := hirr.1
  have hker_ne : R.monodromyFixedSubrep.toSubmodule ≠ ⊥ :=
    ker_ne_bot_of_isNilpotent R.nilpotent_monodromy
  have htop : R.monodromyFixed = ⊤ := (hirr.2 R.monodromyFixedSubrep).resolve_left hker_ne
  ext v; exact R.mem_monodromyFixed.mp (htop ▸ Submodule.mem_top)
/-- For an irreducible Weil–Deligne representation, `V^{I, N=0} = V^I`. -/
theorem WDRep.inertiaMonodromyFixed_eq_inertiaFixed_of_isIrreducible {R : WDRep E ν V}
    (hirr : WDRep.IsIrreducible R) (I : Subgroup W) :
    R.inertiaMonodromyFixed I = R.inertiaFixed I := by
  ext v; simp [WDRep.monodromy_eq_zero_of_isIrreducible hirr]
/-- For an irreducible Weil–Deligne representation, the monodromy conductor term vanishes. -/
theorem WDRep.monodromyConductor_eq_zero_of_isIrreducible [FiniteDimensional E V]
    {R : WDRep E ν V} (hirr : WDRep.IsIrreducible R) (I : Subgroup W) :
    R.monodromyConductor I = 0 :=
  (R.monodromyConductor_eq_zero_iff I).mpr fun _ _ ↦ by
    simp [WDRep.monodromy_eq_zero_of_isIrreducible hirr]
/-- For an irreducible Weil–Deligne representation, Deligne's monodromy filtration collapses to
pure weight `0`. -/
theorem WDRep.monodromyFiltration_of_isIrreducible {R : WDRep E ν V}
    (hirr : WDRep.IsIrreducible R) (k : ℤ) :
    monodromyFiltration R.monodromy k = if 0 ≤ k then ⊤ else ⊥ := by
  have hN1 : R.monodromy ^ 1 = 0 := by
    rw [pow_one, WDRep.monodromy_eq_zero_of_isIrreducible hirr]
  split_ifs with hk
  · exact monodromyFiltration_eq_top R.monodromy hN1 (by omega)
  · exact monodromyFiltration_eq_bot R.monodromy hN1 (by omega)
/-- **Vanishing of inertia invariants in the ramified irreducible regime**: if `R` is irreducible,
`I ◁ W`, `I ≤ ker ν`, and `I` acts nontrivially, then `V^I = ⊥`. -/
theorem WDRep.inertiaFixed_eq_bot_of_isIrreducible_ramified {R : WDRep E ν V}
    (hirr : WDRep.IsIrreducible R) (I : Subgroup W) [I.Normal] (hI : I ≤ ν.ker)
    (hram : ∃ i ∈ I, R.rho i ≠ 1) : R.inertiaFixed I = ⊥ := by
  have hne_top : R.inertiaFixed I ≠ ⊤ := fun htop ↦ by
    obtain ⟨i, hi, hne⟩ := hram; exact hne ((R.inertiaFixed_eq_top_iff I).mp htop i hi)
  exact (hirr.2 (R.inertiaFixedSubrep I hI)).resolve_right hne_top
/-- **Li Regime 3 local Euler factor collapse**: every ramified irreducible finite-dimensional
Weil–Deligne representation has `P_V(X) = 1`. -/
theorem WDRep.localEulerPoly_eq_one_of_isIrreducible_ramified [FiniteDimensional E V]
    {R : WDRep E ν V} (hirr : WDRep.IsIrreducible R) (I : Subgroup W) [I.Normal]
    (hI : I ≤ ν.ker) (hram : ∃ i ∈ I, R.rho i ≠ 1) (frob : W) :
    R.localEulerPoly I frob = 1 := by
  rw [R.localEulerPoly_eq_one_iff I frob,
    WDRep.inertiaMonodromyFixed_eq_inertiaFixed_of_isIrreducible hirr I,
    WDRep.inertiaFixed_eq_bot_of_isIrreducible_ramified hirr I hI hram]
/-- **Artin conductor formula for irreducible 2-dimensional ramified representations**:
`a(V) = 2 + sw(V)`. -/
theorem WDRep.wdArtinConductor_eq_two_add_swan_of_isIrreducible_ramified [FiniteDimensional E V]
    {R : WDRep E ν V} (hirr : WDRep.IsIrreducible R) (hdim : Module.finrank E V = 2)
    (I : Subgroup W) [I.Normal] (hI : I ≤ ν.ker) (hram : ∃ i ∈ I, R.rho i ≠ 1)
    (F : RamificationFiltration I) : R.wdArtinConductor F = 2 + R.swanConductor F := by
  have hbot := WDRep.inertiaFixed_eq_bot_of_isIrreducible_ramified hirr I hI hram
  have hcod : R.inertiaCodim I = 2 := by
    rw [R.inertiaCodim_eq_finrank_quotient I]
    have hq := Submodule.finrank_quotient_add_finrank (R.inertiaFixed I)
    have hb0 : Module.finrank E (R.inertiaFixed I) = 0 := by rw [hbot, finrank_bot]
    omega
  have hmon := WDRep.monodromyConductor_eq_zero_of_isIrreducible hirr I
  change (R.inertiaCodim I : ℚ) + R.swanConductor F + (R.monodromyConductor I : ℚ) =
    2 + R.swanConductor F
  rw [hcod, hmon]; norm_num
/-- Every ramified irreducible 2-dimensional Weil–Deligne representation has Artin conductor
`a(V) ≥ 2`. -/
theorem WDRep.two_le_wdArtinConductor_of_isIrreducible_ramified [FiniteDimensional E V]
    {R : WDRep E ν V} (hirr : WDRep.IsIrreducible R) (hdim : Module.finrank E V = 2)
    (I : Subgroup W) [I.Normal] (hI : I ≤ ν.ker) (hram : ∃ i ∈ I, R.rho i ≠ 1)
    (F : RamificationFiltration I) : (2 : ℚ) ≤ R.wdArtinConductor F := by
  rw [WDRep.wdArtinConductor_eq_two_add_swan_of_isIrreducible_ramified hirr hdim I hI hram F]
  linarith [R.swanConductor_nonneg F]
/-- **Sharpness counterexample (Steinberg vs Supercuspidal)**: `Sp(2)` has `N ≠ 0` and is NOT
irreducible. -/
theorem not_isIrreducible_specialRep_two : ¬ WDRep.IsIrreducible (specialRep E ν 2) := by
  intro hirr
  have hN0 := WDRep.monodromy_eq_zero_of_isIrreducible hirr
  have h1 : (specialRep E ν 2).monodromy (Pi.single (M := fun _ : Fin (2 : ℕ+) ↦ E)
      ⟨0, by decide⟩ (1 : E)) ⟨1, by decide⟩ = 1 := by
    rw [specialRep_monodromy, specialMonodromy_apply]
    exact Pi.single_eq_same (M := fun _ : Fin (2 : ℕ+) ↦ E) ⟨0, by decide⟩ (1 : E)
  rw [hN0, LinearMap.zero_apply, Pi.zero_apply] at h1; exact zero_ne_one h1

end IrreducibleWD

/-! ### 2. Local Weil Group, Finite Inertia Image, and Inertial-Type Classification -/

section LocalWeilAndInertialTypes

universe u
variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
/-- The inertia subgroup `I_F` inside `WeilGroup F` as `ker (weilDegree F)`. -/
@[expose] def localWeilInertiaSubgroup : Subgroup (WeilGroup F) := (weilDegree F).ker
/-- `localWeilInertiaSubgroup F` is normal in `WeilGroup F`. -/
instance instNormalLocalWeilInertiaSubgroup : (localWeilInertiaSubgroup F).Normal := by
  dsimp [localWeilInertiaSubgroup]; infer_instance
/-- The range of `inertiaToWeil F` equals `localWeilInertiaSubgroup F`. -/
theorem range_inertiaToWeil_eq_localWeilInertia :
    (inertiaToWeil F).range = localWeilInertiaSubgroup F :=
  (range_inertiaToWeil F).trans (ker_weilDegree F).symm
/-- Canonical local Weil norm character `ν_F : W_F →* Eˣ`, `w ↦ q_F^{deg_F(w)}`. -/
@[expose] def localWeilNormChar (E : Type*) [Field E] [CharZero E] : WeilGroup F →* Eˣ where
  toFun w :=
    (Units.mk0 (Nat.card 𝓀[F] : E) (Nat.cast_ne_zero.mpr (Nat.card_pos (α := 𝓀[F])).ne')) ^
      (weilDegree F w).toAdd
  map_one' := by simp
  map_mul' w₁ w₂ := by simp [zpow_add]
/-- Explicit coercion value of `localWeilNormChar F E w`. -/
theorem coe_localWeilNormChar (E : Type*) [Field E] [CharZero E] (w : WeilGroup F) :
    (localWeilNormChar F E w : E) = (Nat.card 𝓀[F] : E) ^ (weilDegree F w).toAdd := by
  simp [localWeilNormChar]
/-- Inertia lies inside the kernel of `localWeilNormChar F E`. -/
theorem localWeilInertiaSubgroup_le_ker_localWeilNormChar (E : Type*) [Field E] [CharZero E] :
    localWeilInertiaSubgroup F ≤ (localWeilNormChar F E).ker := by
  intro w hw; change localWeilNormChar F E w = 1
  have hdeg : weilDegree F w = 1 := hw; simp [localWeilNormChar, hdeg]
/-- On a geometric Frobenius lift (`deg = -1`), `localWeilNormChar` evaluates to `q_F⁻¹`. -/
theorem coe_localWeilNormChar_of_deg_neg_one (E : Type*) [Field E] [CharZero E]
    {Φ : WeilGroup F} (hΦ : (weilDegree F Φ).toAdd = -1) :
    (localWeilNormChar F E Φ : E) = (Nat.card 𝓀[F] : E)⁻¹ := by
  rw [coe_localWeilNormChar, hΦ, zpow_neg_one]
/-- Smoothness predicate on inertia: `ker (ρ ∘ inertiaToWeil F)` contains an open subgroup `J` of
profinite `I_F`. -/
def WDRep.HasOpenInertiaKernel {E : Type*} [Field E] {ν : WeilGroup F →* Eˣ}
    {V : Type*} [AddCommGroup V] [Module E V] (R : WDRep E ν V) : Prop :=
  ∃ J : Subgroup (inertiaSubgroup F), IsOpen (J : Set (inertiaSubgroup F)) ∧
    ∀ u ∈ J, R.rho (inertiaToWeil F u) = 1
/-- Every open subgroup of a compact topological group has finite index. -/
theorem finiteIndex_of_isOpen_of_compact {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] {H : Subgroup G} (hH : IsOpen (H : Set G)) :
    H.FiniteIndex := by
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun g : G ↦ (fun x ↦ g * x) '' (H : Set G))
    (fun g ↦ (Homeomorph.mulLeft g).isOpenMap _ hH)
    (fun g _ ↦ Set.mem_iUnion.mpr ⟨g, 1, H.one_mem, mul_one g⟩)
  have _ : Finite (G ⧸ H) := Finite.of_surjective (fun g : s ↦ (g.1 : G ⧸ H)) fun q ↦ by
    induction q using QuotientGroup.induction_on with | H g =>
      have hg := hs (Set.mem_univ g)
      simp only [Set.mem_iUnion, Set.mem_image, SetLike.mem_coe] at hg
      obtain ⟨x, hx, h, hh, hxg⟩ := hg
      refine ⟨⟨x, hx⟩, ?_⟩
      change (x : G ⧸ H) = (g : G ⧸ H)
      rw [QuotientGroup.eq, show x⁻¹ * g = h by rw [← hxg, inv_mul_cancel_left]]; exact hh
  exact Subgroup.finiteIndex_of_finite_quotient
/-- The inertia subgroup `I_F` of a nonarchimedean local field is compact. -/
theorem compactSpace_inertiaSubgroup : CompactSpace (inertiaSubgroup F) :=
  isCompact_iff_compactSpace.mp (isClosed_inertiaSubgroup F).isCompact
/-- **Grothendieck finite inertia image theorem**: every Weil–Deligne representation of `W_F`
with open inertia kernel has **finite** inertia image `ρ(I_F) ≤ GL_E(V)`. -/
theorem WDRep.finite_inertiaImage_of_open_ker {E : Type*} [Field E] {ν : WeilGroup F →* Eˣ}
    {V : Type*} [AddCommGroup V] [Module E V] {R : WDRep E ν V}
    (hopen : WDRep.HasOpenInertiaKernel F R) :
    Finite ((R.rho.comp (inertiaToWeil F)).range) := by
  obtain ⟨J, hJopen, hJker⟩ := hopen
  have _ : CompactSpace (inertiaSubgroup F) := compactSpace_inertiaSubgroup F
  have _ : J.FiniteIndex := finiteIndex_of_isOpen_of_compact hJopen
  have hquot_fin : Finite (inertiaSubgroup F ⧸ J) := Subgroup.finite_quotient_of_finiteIndex
  let φ : (inertiaSubgroup F ⧸ J) → (R.rho.comp (inertiaToWeil F)).range :=
    Quotient.lift (fun u ↦ ⟨R.rho (inertiaToWeil F u), ⟨u, rfl⟩⟩) fun u₁ u₂ hrel ↦
      Subtype.ext (eq_of_inv_mul_eq_one (by
        simpa [map_mul, map_inv] using hJker _ (QuotientGroup.leftRel_apply.mp hrel)))
  exact Finite.of_surjective φ fun ⟨_, u, hu⟩ ↦ ⟨QuotientGroup.mk u, Subtype.ext hu⟩
/-- Every Weil–Deligne representation of `W_F` continuous for the discrete topology on `GL_E(V)`
has an open inertia kernel, hence finite inertia image. -/
theorem WDRep.hasOpenInertiaKernel_of_continuous_discrete {E : Type*} [Field E]
    {ν : WeilGroup F →* Eˣ} {V : Type*} [AddCommGroup V] [Module E V] (R : WDRep E ν V)
    (hcont : @Continuous (WeilGroup F) (V ≃ₗ[E] V) _ ⊥ R.rho) :
    WDRep.HasOpenInertiaKernel F R := by
  let _ : TopologicalSpace (V ≃ₗ[E] V) := ⊥
  have _ : DiscreteTopology (V ≃ₗ[E] V) := ⟨rfl⟩
  have hcomp := hcont.comp (isOpenEmbedding_inertiaToWeil F).continuous
  refine ⟨(R.rho.comp (inertiaToWeil F)).ker, ?_, fun u hu ↦ hu⟩
  change IsOpen ((R.rho.comp (inertiaToWeil F)) ⁻¹' {1})
  exact hcomp.isOpen_preimage _ (isOpen_discrete _)
/-- Classification of finite projective 2-dimensional Artin–Weil inertial types
(`PGL₂` finite subgroups: cyclic, dihedral, tetrahedral `A₄`, octahedral `S₄`, `A₅`). -/
inductive InertialType : Type
  | cyclic (n : ℕ+) | dihedral (n : ℕ+) | tetrahedral | octahedral | icosahedral
  deriving DecidableEq
/-- Projective group order `|H|` of each finite `PGL₂` subgroup type. -/
@[expose] def InertialType.projOrder : InertialType → ℕ
  | .cyclic n => n.val | .dihedral n => 2 * n.val
  | .tetrahedral => 12 | .octahedral => 24 | .icosahedral => 60
/-- Whether the finite `PGL₂` subgroup type is solvable (admissible locally). -/
@[expose] def InertialType.isRealizableLocally : InertialType → Prop
  | .icosahedral => False | _ => True
/-- Every non-icosahedral inertial type is locally realizable, while `A₅` is not. -/
theorem InertialType.isRealizableLocally_iff_ne_icosahedral (T : InertialType) :
    T.isRealizableLocally ↔ T ≠ .icosahedral := by
  cases T <;> simp [InertialType.isRealizableLocally]
/-- Abstract characterization of finite local inertia groups at residue characteristic `p`:
`H` has a normal `p`-subgroup `P` (wild inertia) with cyclic quotient `H ⧸ P` (tame inertia). -/
def HasLocalInertiaStructure (p : ℕ) (H : Type*) [Group H] : Prop :=
  ∃ (P : Subgroup H) (_ : P.Normal), IsPGroup p P ∧ IsCyclic (H ⧸ P)
private theorem isMulCommutative_of_isCyclic {G : Type*} [Group G] (h : IsCyclic G) :
    IsMulCommutative G :=
  ⟨⟨fun a b ↦ by
    obtain ⟨g, hg⟩ := h; obtain ⟨m, rfl⟩ := hg a; obtain ⟨n, rfl⟩ := hg b
    exact (Commute.zpow_zpow_self g m n).eq⟩⟩
/-- Every finite group with a local inertia structure at a prime `p` is solvable. -/
theorem isSolvable_of_hasLocalInertiaStructure {p : ℕ} [Fact p.Prime] {H : Type*} [Group H]
    [Finite H] (h : HasLocalInertiaStructure p H) : Group.IsSolvable H := by
  obtain ⟨P, _, hPp, hcyc⟩ := h
  have _ : Group.IsNilpotent P := hPp.isNilpotent
  have _ : IsMulCommutative (H ⧸ P) := isMulCommutative_of_isCyclic hcyc
  exact Group.isSolvable_of_subgroup_quotient P
/-- The alternating group `A₅` is not solvable (it is simple and non-abelian). -/
theorem not_isSolvable_alternatingFive : ¬ Group.IsSolvable (alternatingGroup (Fin 5)) := by
  intro hsolv
  have _ : IsSimpleGroup (alternatingGroup (Fin 5)) := alternatingGroup.isSimpleGroup (by simp)
  have hcomm := IsSimpleGroup.comm_iff_isSolvable.mpr hsolv
  let a : alternatingGroup (Fin 5) :=
    ⟨Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
  let b : alternatingGroup (Fin 5) :=
    ⟨Equiv.swap 1 2 * Equiv.swap 2 3, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
  have hab := congrArg (fun g : alternatingGroup (Fin 5) ↦ (g : Equiv.Perm (Fin 5)) 0) (hcomm a b)
  revert hab; decide
/-- **Local solvability exclusion of `A₅`**: no finite Galois extension `L / F` of a
nonarchimedean local field admits a surjection `Gal(L / F) →* A₅`. -/
theorem not_surjective_localGalois_alternatingFive {L : Type*} [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra F L] [ValuativeExtension F L]
    [Module.Finite F L] (φ : (L ≃ₐ[F] L) →* alternatingGroup (Fin 5)) :
    ¬ Function.Surjective φ := fun hsurj ↦ by
  have _ : Group.IsSolvable (L ≃ₐ[F] L) := isSolvable_algEquiv F L
  exact not_isSolvable_alternatingFive (Group.isSolvable_of_surjective hsurj)
/-- The icosahedral group `A₅` never admits a local inertia structure at any prime `p`. -/
theorem not_hasLocalInertiaStructure_alternatingFive (p : ℕ) [Fact p.Prime] :
    ¬ HasLocalInertiaStructure p (alternatingGroup (Fin 5)) := fun h ↦
  not_isSolvable_alternatingFive (isSolvable_of_hasLocalInertiaStructure h)
/-- Both exceptional groups `A₄` and `S₄` are solvable. -/
theorem isSolvable_alternatingFour_and_permFour :
    Group.IsSolvable (alternatingGroup (Fin 4)) ∧ Group.IsSolvable (Equiv.Perm (Fin 4)) :=
  ⟨alternatingGroup.isSolvable (by simp), Equiv.Perm.isSolvable (by simp)⟩
/-- **Realizability of `A₄` at `p = 2`**: `V₄ ⊴ A₄` is a normal `2`-group with quotient `C₃`. -/
theorem exists_twoGroup_cyclicQuot_alternatingFour :
    HasLocalInertiaStructure 2 (alternatingGroup (Fin 4)) := by
  classical
  let P : Subgroup (alternatingGroup (Fin 4)) := commutator (alternatingGroup (Fin 4))
  have hcardP : Nat.card P = 4 := by
    rw [show P = alternatingGroup.kleinFour (Fin 4) from
      (alternatingGroup.kleinFour_eq_commutator (α := Fin 4) (by simp)).symm,
      Nat.card_eq_fintype_card]
    have _ := alternatingGroup.kleinFour_isKleinFour (α := Fin 4) (by simp)
    exact IsKleinFour.card_four'
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hcardA4 : Nat.card (alternatingGroup (Fin 4)) = 12 := by
    have h2 := two_mul_nat_card_alternatingGroup (α := Fin 4)
    have hS4 : Nat.card (Equiv.Perm (Fin 4)) = 24 := by rw [Nat.card_eq_fintype_card]; decide
    omega
  have hcardQ : Nat.card (alternatingGroup (Fin 4) ⧸ P) = 3 := by
    have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup P
    rw [hcardA4, hcardP] at hmul; omega
  exact ⟨P, inferInstance, IsPGroup.of_card (n := 2) (by simpa using hcardP),
    isCyclic_of_prime_card (p := 3) hcardQ⟩
private theorem commutator_le_of_isCyclic_quotient {G : Type*} [Group G]
    (P : Subgroup G) [P.Normal] (hcyc : IsCyclic (G ⧸ P)) : commutator G ≤ P := by
  have _ : IsMulCommutative (G ⧸ P) := isMulCommutative_of_isCyclic hcyc
  exact (Subgroup.Normal.quotient_commutative_iff_commutator_le (N := P)).mp inferInstance
/-- **Odd-prime exclusion of `A₄` inertial type**: for every odd prime `p`, `A₄` has NO normal
`p`-subgroup with cyclic quotient. -/
theorem not_hasLocalInertiaStructure_alternatingFour_of_odd {p : ℕ} [hp : Fact p.Prime]
    (hodd : p ≠ 2) : ¬ HasLocalInertiaStructure p (alternatingGroup (Fin 4)) := by
  rintro ⟨P, _, hPp, hcyc⟩
  have hcomm := commutator_le_of_isCyclic_quotient P hcyc
  let a : alternatingGroup (Fin 4) :=
    ⟨Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
  let b : alternatingGroup (Fin 4) :=
    ⟨Equiv.swap 1 2 * Equiv.swap 2 3, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
  let c : alternatingGroup (Fin 4) := ⁅a, b⁆
  have hcP : c ∈ P := hcomm (Subgroup.commutator_mem_commutator (Subgroup.mem_top a)
    (Subgroup.mem_top b))
  have hc_ne : c ≠ 1 := fun h1 ↦ by
    have h0 := congrArg (fun g : alternatingGroup (Fin 4) ↦ (g : Equiv.Perm (Fin 4)) 0) h1
    revert h0; decide
  have hc_sq : c ^ 2 = 1 := by apply Subtype.ext; ext x; fin_cases x <;> decide
  have hord : orderOf (⟨c, hcP⟩ : P) = 2 := by
    rw [Subgroup.orderOf_mk]; exact orderOf_eq_prime hc_sq hc_ne
  have hdvd : p ∣ 2 := hord ▸ hPp.dvd_orderOf (fun h1 ↦ hc_ne (congrArg Subtype.val h1))
  exact hodd (((Nat.dvd_prime Nat.prime_two).mp hdvd).resolve_left hp.out.ne_one)
/-- **Pure-inertia exclusion of `S₄`**: for EVERY prime `p`, `S₄` admits NO normal `p`-subgroup
with cyclic quotient (`[S₄, S₄] = A₄` has elements of orders `2` and `3`). -/
theorem not_hasLocalInertiaStructure_permFour (p : ℕ) [hp : Fact p.Prime] :
    ¬ HasLocalInertiaStructure p (Equiv.Perm (Fin 4)) := by
  rintro ⟨P, _, hPp, hcyc⟩
  have hcomm := commutator_le_of_isCyclic_quotient P hcyc
  let c₂ : Equiv.Perm (Fin 4) :=
    ⁅Equiv.swap (0 : Fin 4) 1 * Equiv.swap 1 2, Equiv.swap 1 2 * Equiv.swap 2 3⁆
  let c₃ : Equiv.Perm (Fin 4) := ⁅Equiv.swap (0 : Fin 4) 1, Equiv.swap 1 2⁆
  have hc₂P : c₂ ∈ P :=
    hcomm (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _))
  have hc₃P : c₃ ∈ P :=
    hcomm (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _))
  have hc₂_ne : c₂ ≠ 1 := by decide
  have hc₃_ne : c₃ ≠ 1 := by decide
  have hd₂ : p ∣ 2 := (show orderOf (⟨c₂, hc₂P⟩ : P) = 2 by
    rw [Subgroup.orderOf_mk]; exact orderOf_eq_prime (by decide : c₂ ^ 2 = 1) hc₂_ne) ▸
      hPp.dvd_orderOf (fun h1 ↦ hc₂_ne (congrArg Subtype.val h1))
  have hd₃ : p ∣ 3 := (show orderOf (⟨c₃, hc₃P⟩ : P) = 3 by
    rw [Subgroup.orderOf_mk]; exact orderOf_eq_prime (by decide : c₃ ^ 3 = 1) hc₃_ne) ▸
      hPp.dvd_orderOf (fun h1 ↦ hc₃_ne (congrArg Subtype.val h1))
  have hp2 := ((Nat.dvd_prime Nat.prime_two).mp hd₂).resolve_left hp.out.ne_one
  have hp3 := ((Nat.dvd_prime Nat.prime_three).mp hd₃).resolve_left hp.out.ne_one
  omega
/-- Every finite Galois extension `L / F` of nonarchimedean local fields has inertia group
`G₀(L / F)` satisfying `HasLocalInertiaStructure (ringChar 𝓀[L])`. -/
theorem hasLocalInertiaStructure_lowerRamificationGroup_zero {L : Type*} [Field L]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra F L]
    [ValuativeExtension F L] [Module.Finite F L] :
    HasLocalInertiaStructure (ringChar 𝓀[L]) (lowerRamificationGroup F L 0) := by
  rw [lowerRamificationGroup_def]
  let G₀ := TauCeti.IsLocalRing.ramificationGroup (L ≃ₐ[F] L) 𝒪[L] 0
  let R₁ := TauCeti.IsLocalRing.ramificationGroup (L ≃ₐ[F] L) 𝒪[L] (0 + 1)
  have hle : R₁ ≤ G₀ := TauCeti.IsLocalRing.ramificationGroup_antitone _ 𝒪[L] (by omega)
  have _ : R₁.Normal := inferInstance
  let e := Subgroup.subgroupOfEquivOfLe hle
  exact ⟨R₁.subgroupOf G₀, Subgroup.normal_subgroupOf,
    (TauCeti.isPGroup_ramificationGroup (L ≃ₐ[F] L) (ringChar 𝓀[L])
      (i := 0 + 1) (by omega)).of_injective e.toMonoidHom e.injective,
    TauCeti.isCyclic_ramificationGroupGraded_zero L (L ≃ₐ[F] L)⟩

end LocalWeilAndInertialTypes

/-! ### 3. Explicit Finite Galois Base-Change Field `K_b / F` Trivializing Inertia -/

section FiniteGaloisBaseChange

universe u v
variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
/-- **Functorial norm-character compatibility under Weil transfer**:
`ν_F ∘ weilTransfer F L ι = ν_L`. -/
theorem localWeilNormChar_comp_weilTransfer (L : Type v) [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra F L] [ValuativeExtension F L]
    [FiniteDimensional F L] (ι : L →ₐ[F] SeparableClosure F)
    (E : Type*) [Field E] [CharZero E] :
    (localWeilNormChar F E).comp (weilTransfer F L ι) = localWeilNormChar L E := by
  ext w
  rw [MonoidHom.comp_apply, coe_localWeilNormChar, coe_localWeilNormChar,
    weilDegree_weilTransfer, toAdd_pow, nsmul_eq_mul,
    TauCeti.natCard_residueField (K := F) (L := L), Nat.cast_pow, ← zpow_natCast, ← zpow_mul]
/-- Pullback (base change) of a Weil–Deligne representation of `W_F` along `weilTransfer`. -/
@[expose] def WDRep.baseChange (L : Type v) [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [Algebra F L] [ValuativeExtension F L]
    [FiniteDimensional F L] (ι : L →ₐ[F] SeparableClosure F)
    {E : Type*} [Field E] [CharZero E] {V : Type*} [AddCommGroup V] [Module E V]
    (R : WDRep E (localWeilNormChar F E) V) : WDRep E (localWeilNormChar L E) V where
  rho := R.rho.comp (weilTransfer F L ι)
  monodromy := R.monodromy
  comm_monodromy w := by
    have h := R.comm_monodromy (weilTransfer F L ι w)
    have hν : (localWeilNormChar F E (weilTransfer F L ι w) : E) =
        (localWeilNormChar L E w : E) :=
      congrArg Units.val (DFunLike.congr_fun (localWeilNormChar_comp_weilTransfer F L ι E) w)
    simpa only [MonoidHom.comp_apply, hν] using h
  nilpotent_monodromy := R.nilpotent_monodromy
/-- Base change along `weilTransfer` preserves Weil–Deligne isomorphisms. -/
@[expose] def WDIso.baseChange (L : Type v) [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [Algebra F L] [ValuativeExtension F L]
    [FiniteDimensional F L] (ι : L →ₐ[F] SeparableClosure F)
    {E : Type*} [Field E] [CharZero E]
    {V₁ V₂ : Type*} [AddCommGroup V₁] [Module E V₁] [AddCommGroup V₂] [Module E V₂]
    {R₁ : WDRep E (localWeilNormChar F E) V₁} {R₂ : WDRep E (localWeilNormChar F E) V₂}
    (e : WDIso R₁ R₂) :
    WDIso (WDRep.baseChange F L ι R₁) (WDRep.baseChange F L ι R₂) where
  toLinearEquiv := e.toLinearEquiv
  map_rho w v := e.map_rho (weilTransfer F L ι w) v
  map_monodromy v := e.map_monodromy v
/-- **Deligne–Mumford / Serre–Tate explicit finite Galois base-change theorem**: given any
`R` on `W_F` with open inertia kernel, constructs an explicit finite Galois extension `K_b / F`
inside `SeparableClosure F` trivializing `I_{K_b}`; if `R` is irreducible then `R|_{W_{K_b}}` has
`N = 0`, `a = 0`, `V^{I_{K_b}, N=0} = ⊤`, and `deg P_{K_b}(X) = dim_E V`. -/
theorem exists_finiteGalois_trivializing_inertia {E : Type*} [Field E] [CharZero E]
    {V : Type*} [AddCommGroup V] [Module E V] [FiniteDimensional E V]
    (R : WDRep E (localWeilNormChar F E) V) (hopen : WDRep.HasOpenInertiaKernel F R) :
    ∃ (K_b : IntermediateField F (SeparableClosure F))
      (_ : FiniteDimensional F K_b) (_ : IsGalois F K_b),
      let _ := finiteIntermediateFieldValuativeRel F (SeparableClosure F) K_b
      let _ := finiteIntermediateFieldTopology F (SeparableClosure F) K_b
      have _ := finiteIntermediateField_valuativeExtension F (SeparableClosure F) K_b
      have _ := finiteIntermediateField_isNonarchimedeanLocalField F (SeparableClosure F) K_b
      let R_b := WDRep.baseChange F K_b K_b.val R
      (∀ u ∈ localWeilInertiaSubgroup K_b, R_b.rho u = 1) ∧
      (WDRep.IsIrreducible R →
        R_b.monodromy = 0 ∧
        (∀ F_fil : RamificationFiltration (localWeilInertiaSubgroup K_b),
          R_b.wdArtinConductor F_fil = 0) ∧
        R_b.inertiaMonodromyFixed (localWeilInertiaSubgroup K_b) = ⊤ ∧
        (∀ Φ : WeilGroup K_b,
          (R_b.localEulerPoly (localWeilInertiaSubgroup K_b) Φ).natDegree =
            Module.finrank E V)) := by
  obtain ⟨J, hJopen, hJker⟩ := hopen
  rw [isOpen_induced_iff] at hJopen
  obtain ⟨U, hUopen, hUJ⟩ := hJopen
  have h1U : (1 : Field.absoluteGaloisGroup F) ∈ U := by
    have h1J : (1 : inertiaSubgroup F) ∈ (J : Set (inertiaSubgroup F)) := J.one_mem
    rwa [← hUJ] at h1J
  let e := absoluteGaloisGroupRestrictEquiv F
  obtain ⟨K_b, hfin, hnorm, hfix⟩ :=
    (krullTopology_mem_nhds_one_iff_of_normal F (SeparableClosure F) (e.symm ⁻¹' U)).mp
      (IsOpen.mem_nhds (hUopen.preimage e.symm.continuous)
        (by simpa [Set.mem_preimage, map_one] using h1U))
  have _ : FiniteDimensional F K_b := hfin
  have _ : Normal F K_b := hnorm
  have _ : Algebra.IsSeparable F K_b := Algebra.IsSeparable.of_algHom (f := K_b.val)
  have _ : IsGalois F K_b := IsGalois.mk
  let _ := finiteIntermediateFieldValuativeRel F (SeparableClosure F) K_b
  let _ := finiteIntermediateFieldTopology F (SeparableClosure F) K_b
  have _ := finiteIntermediateField_valuativeExtension F (SeparableClosure F) K_b
  have _ := finiteIntermediateField_isNonarchimedeanLocalField F (SeparableClosure F) K_b
  have htriv : ∀ w ∈ localWeilInertiaSubgroup K_b,
      (WDRep.baseChange F K_b K_b.val R).rho w = 1 := fun w hw ↦ by
    obtain ⟨u, rfl⟩ : w ∈ (inertiaToWeil K_b).range := by
      rwa [range_inertiaToWeil_eq_localWeilInertia]
    change R.rho (weilTransfer F K_b K_b.val (inertiaToWeil K_b u)) = 1
    rw [weilTransfer_inertiaToWeil]
    refine hJker _ ?_
    rw [← SetLike.mem_coe, ← hUJ, Set.mem_preimage]
    have hm := (TauCeti.mem_range_absoluteGaloisGroupExtend_iff F K_b K_b.val).mp ⟨u, rfl⟩
    rw [← OpenSubgroup.mem_toSubgroup, galoisSubgroup_toSubgroup,
      IntermediateField.fieldRange_val] at hm
    have hmem_pre : e (absoluteGaloisGroupExtend F K_b K_b.val u) ∈ e.symm ⁻¹' U := hfix hm
    rwa [Set.mem_preimage, ContinuousMulEquiv.symm_apply_apply] at hmem_pre
  refine ⟨K_b, hfin, inferInstance, htriv, fun hirr ↦ ?_⟩
  have hN0 : (WDRep.baseChange F K_b K_b.val R).monodromy = 0 := by
    change R.monodromy = 0; exact WDRep.monodromy_eq_zero_of_isIrreducible hirr
  have htopIM : (WDRep.baseChange F K_b K_b.val R).inertiaMonodromyFixed
      (localWeilInertiaSubgroup K_b) = ⊤ := by
    ext v; simp only [WDRep.mem_inertiaMonodromyFixed, Submodule.mem_top, iff_true]
    exact ⟨fun i hi ↦ by rw [htriv i hi]; rfl, by simp [hN0]⟩
  refine ⟨hN0, fun F_fil ↦
    ((WDRep.baseChange F K_b K_b.val R).wdArtinConductor_eq_zero_iff F_fil).mpr ⟨htriv, hN0⟩,
    htopIM, fun Φ ↦ ?_⟩
  rw [(WDRep.baseChange F K_b K_b.val R).localEulerPoly_natDegree_eq, htopIM, finrank_top]
/-- **Kodaira–Néron potentially good base-change bridge**: every potentially good Kodaira type
`T` achieves good reduction `I₀` (conductor `0`) when `T.minSemistableRamDeg ∣ e`. -/
theorem kodairaPotentiallyGood_baseChange_good {T : KodairaType} (hpg : T.isPotentiallyGood)
    (e : ℕ+) (hdvd : T.minSemistableRamDeg ∣ e.val) :
    T.baseChangeTame e = .I0 ∧ tameConductorExp (T.baseChangeTame e) = 0 := by
  have hmod : e.val * tameDiscVal T % 12 = 0 :=
    Nat.dvd_iff_mod_eq_zero.mp ((twelve_dvd_mul_tameDiscVal_iff hpg e.val).mpr hdvd)
  have hI0 : T.baseChangeTame e = .I0 := by
    cases T with
    | In _ | InStar _ => exact False.elim hpg
    | I0 => rfl
    | II | III | IV | I0Star | IVStar | IIIStar | IIStar =>
      change potGoodOfModTwelve (e.val * tameDiscVal _ % 12) = .I0; rw [hmod]; rfl
  exact ⟨hI0, by rw [hI0]; rfl⟩
/-- Universal degree-`12` tame good reduction for every potentially good Kodaira fiber type. -/
theorem kodairaPotentiallyGood_baseChange_twelve {T : KodairaType} (hpg : T.isPotentiallyGood) :
    T.baseChangeTame 12 = .I0 ∧ tameConductorExp (T.baseChangeTame 12) = 0 :=
  kodairaPotentiallyGood_baseChange_good hpg 12 (minSemistableRamDeg_dvd_twelve T)

end FiniteGaloisBaseChange

/-! ### 4. Potentially Crystalline Admissibility and Zero `φ`-Invariant Line -/

section ModularWeightHodge

variable {K : Type*} [Field K] {W : Type*} [AddCommGroup W] [Module K W]
/-- Canonical weight-`k` (`k ≥ 2`) decreasing Hodge filtration on a 2-dimensional `K`-vector space
adapted to `b : Fin 2 → W` with weights `(0, k - 1)`. -/
@[expose] def modularWeightHodgeFil (b : Module.Basis (Fin 2) K W) (k : ℕ) :
    ℤ → Submodule K W :=
  fun i ↦ Submodule.span K (b '' {s : Fin 2 | i ≤ (![(0 : ℤ), (k : ℤ) - 1] s)})
/-- The basis `b` with weights `(0, k - 1)` is adapted to `modularWeightHodgeFil b k`. -/
theorem isAdaptedZBasis_modularWeightHodgeFil (b : Module.Basis (Fin 2) K W) (k : ℕ) :
    Submodule.IsAdaptedZBasis (modularWeightHodgeFil b k) b ![(0 : ℤ), (k : ℤ) - 1] :=
  fun _ ↦ rfl
/-- `modularWeightHodgeFil b k` is exhaustive, separated, and decreasing. -/
theorem isExhaustiveSeparatedDecreasing_modularWeightHodgeFil
    (b : Module.Basis (Fin 2) K W) (k : ℕ) :
    Submodule.IsExhaustiveSeparatedDecreasing (modularWeightHodgeFil b k) :=
  (isAdaptedZBasis_modularWeightHodgeFil b k).isExhaustiveSeparatedDecreasing
/-- Exact Hodge endpoint of `modularWeightHodgeFil b k`: `t_H = k - 1`. -/
theorem hodgeEndpoint_modularWeightHodgeFil (b : Module.Basis (Fin 2) K W) (k : ℕ) :
    Submodule.hodgeEndpoint (modularWeightHodgeFil b k) = (k : ℤ) - 1 := by
  rw [(isAdaptedZBasis_modularWeightHodgeFil b k).hodgeEndpoint_eq_sum, Fin.sum_univ_two]; simp

end ModularWeightHodge

section PotentiallyCrystallineAdmissibility

/-- Predicate asserting that a filtered `(φ, N)`-module `M` has NO 1-dimensional `φ`-invariant
`K₀`-subspace. -/
def HasNoPhiInvariantLine {p : ℕ} {K₀ : Type*} [Field K₀] {σ : K₀ ≃+* K₀}
    {K : Type*} [Field K] [Algebra K₀ K] {D : Type*} [AddCommGroup D] [Module K₀ D]
    (M : FilteredPhiNModule p K₀ σ K D) : Prop :=
  ∀ L : Submodule K₀ D, Module.finrank K₀ L = 1 → ¬ (∀ x ∈ L, M.frobenius x ∈ L)
private theorem hodgeEndpoint_of_subsingleton {F : Type*} [Field F] {U : Type*} [AddCommGroup U]
    [Module F U] [Subsingleton U] (fil : ℤ → Submodule F U) :
    Submodule.hodgeEndpoint fil = 0 := by
  rw [Submodule.hodgeEndpoint_def]
  have hzero : ∀ i : ℤ, i * (Submodule.zGradedDim fil i : ℤ) = 0 := fun i ↦ by
    have _ : Subsingleton (Submodule.zGradedPiece fil i) := ⟨fun a b ↦ by
      induction a using Submodule.Quotient.induction_on with | H x =>
      induction b using Submodule.Quotient.induction_on with | H y =>
      exact congrArg Submodule.Quotient.mk (Subsingleton.elim x y)⟩
    rw [Submodule.zGradedDim_def, Module.finrank_zero_of_subsingleton, Nat.cast_zero, mul_zero]
  simp [hzero]
private theorem newtonEndpoint_of_subsingleton {K₀ : Type*} [Field K₀] {σ : K₀ ≃+* K₀}
    {U : Type*} [AddCommGroup U] [Module K₀ U] [FiniteDimensional K₀ U] [Subsingleton U]
    (v : AddValuation K₀ (WithTop ℤ)) (φ : U ≃ₛₗ[σ.toRingHom] U) :
    φ.newtonEndpoint v = 0 := by
  rw [LinearEquiv.newtonEndpoint_def, Module.Basis.newtonEndpoint_def]
  have h0 : Module.finrank K₀ U = 0 := Module.finrank_zero_of_subsingleton
  have _ : IsEmpty (Fin (Module.finrank K₀ U)) := by rw [h0]; infer_instance
  rw [Matrix.det_isEmpty, v.intVal_one]
private theorem hodgeEndpoint_subobject_top {p : ℕ} {K₀ : Type*} [Field K₀]
    {σ : K₀ ≃+* K₀} {K : Type*} [Field K] [Algebra K₀ K] {D : Type*} [AddCommGroup D]
    [Module K₀ D] [FiniteDimensional K₀ D] (M : FilteredPhiNModule p K₀ σ K D)
    (hD' : M.IsPhiNStable ⊤) : (M.subobject ⊤ hD').hodgeEndpoint = M.hodgeEndpoint := by
  let e : (K ⊗[K₀] (⊤ : Submodule K₀ D)) ≃ₗ[K] (K ⊗[K₀] D) :=
    (Submodule.topEquiv (R := K₀) (M := D)).baseChange K₀ K (⊤ : Submodule K₀ D) D
  have he_map : e.toLinearMap = (⊤ : Submodule K₀ D).subtype.baseChange K :=
    LinearMap.restrictScalars_injective K₀ (TensorProduct.ext' fun _ _ ↦ rfl)
  rw [FilteredPhiNModule.hodgeEndpoint_def, FilteredPhiNModule.subobject_filtration, ← he_map,
    Submodule.hodgeEndpoint_pullback_linearEquiv e M.filtration,
    FilteredPhiNModule.hodgeEndpoint_def]
private theorem newtonEndpoint_subobject_top {p : ℕ} {K₀ : Type*} [Field K₀]
    {σ : K₀ ≃+* K₀} {K : Type*} [Field K] [Algebra K₀ K] {D : Type*} [AddCommGroup D]
    [Module K₀ D] [FiniteDimensional K₀ D] (M : FilteredPhiNModule p K₀ σ K D)
    {v : AddValuation K₀ (WithTop ℤ)} (hv : v.IsSigmaInvariant σ.toRingHom)
    (hD' : M.IsPhiNStable ⊤) : (M.subobject ⊤ hD').newtonEndpoint v = M.newtonEndpoint v := by
  let eTop : (⊤ : Submodule K₀ D) ≃ₗ[K₀] D := Submodule.topEquiv
  let b := Module.finBasis K₀ D
  let bTop : Module.Basis (Fin (Module.finrank K₀ D)) K₀ (⊤ : Submodule K₀ D) :=
    b.map eTop.symm
  rw [FilteredPhiNModule.newtonEndpoint_def, FilteredPhiNModule.newtonEndpoint_def,
    FilteredPhiNModule.subobject_frobenius,
    (M.restrictFrobenius ⊤ hD').newtonEndpoint_eq_basis hv bTop,
    M.frobenius.newtonEndpoint_eq_basis hv b,
    Module.Basis.newtonEndpoint_def, Module.Basis.newtonEndpoint_def]
  congr 2
/-- **Potentially crystalline admissibility from zero `φ`-invariant line**: any 2-dimensional
filtered `(φ, N)`-module `M` with `t_{N, v}(M) = t_H(M)` (`v` `σ`-invariant) and zero
`φ`-invariant line is unconditionally **weakly admissible**. -/
theorem isWeaklyAdmissible_of_no_phi_invariant_line {p : ℕ} {K₀ : Type*} [Field K₀]
    {σ : K₀ ≃+* K₀} {K : Type*} [Field K] [Algebra K₀ K] {D : Type*} [AddCommGroup D]
    [Module K₀ D] [FiniteDimensional K₀ D] (M : FilteredPhiNModule p K₀ σ K D)
    (hdim : Module.finrank K₀ D = 2) {v : AddValuation K₀ (WithTop ℤ)}
    (hv : v.IsSigmaInvariant σ.toRingHom) (heq : M.newtonEndpoint v = M.hodgeEndpoint)
    (hno : HasNoPhiInvariantLine M) : M.IsWeaklyAdmissible v := by
  refine ⟨heq, fun D' hD' ↦ ?_⟩
  have hle : Module.finrank K₀ D' ≤ 2 := hdim ▸ Submodule.finrank_le D'
  rcases (by omega : Module.finrank K₀ D' = 0 ∨ Module.finrank K₀ D' = 1 ∨
      Module.finrank K₀ D' = 2) with h0 | h1 | h2
  · rcases Submodule.finrank_eq_zero.mp h0 with rfl
    have _ : Subsingleton (K ⊗[K₀] (⊥ : Submodule K₀ D)) := ⟨fun x y ↦ by
      have h0' : ∀ z : K ⊗[K₀] (⊥ : Submodule K₀ D), z = 0 := fun z ↦
        TensorProduct.inductionOn (motive := fun z ↦ z = 0) z
          (fun _ u ↦ by rw [Subsingleton.elim u 0, TensorProduct.tmul_zero])
          (fun _ _ ha hb ↦ by rw [ha, hb, add_zero])
      exact (h0' x).trans (h0' y).symm⟩
    rw [FilteredPhiNModule.hodgeEndpoint_def, FilteredPhiNModule.newtonEndpoint_def,
      hodgeEndpoint_of_subsingleton, newtonEndpoint_of_subsingleton]
  · exact False.elim (hno D' h1 hD'.1)
  · rcases Submodule.eq_top_of_finrank_eq (h2.trans hdim.symm) with rfl
    rw [hodgeEndpoint_subobject_top M hD', newtonEndpoint_subobject_top M hv hD', heq]
/-- **Zero-invariant-line criterion**: for `K₀`-linear `φ`, having no eigenvector in `D` implies
`HasNoPhiInvariantLine M`. -/
theorem hasNoPhiInvariantLine_of_no_eigenvalue {p : ℕ} {K₀ : Type*} [Field K₀]
    {K : Type*} [Field K] [Algebra K₀ K] {D : Type*} [AddCommGroup D] [Module K₀ D]
    (M : FilteredPhiNModule p K₀ (RingEquiv.refl K₀) K D)
    (hno_eig : ∀ (lam : K₀) (x : D), x ≠ 0 → M.frobenius x ≠ lam • x) :
    HasNoPhiInvariantLine M := by
  intro L hL1 hstab
  have _ : FiniteDimensional K₀ L := Module.finite_of_finrank_pos (by omega)
  have hne : L ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hL1; omega
  obtain ⟨x, hxL, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hspan : Submodule.span K₀ ({x} : Set D) = L := by
    refine Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hxL)) ?_
    rw [finrank_span_singleton hx0, hL1]
  obtain ⟨lam, hlam⟩ := Submodule.mem_span_singleton.mp (hspan ▸ hstab x hxL)
  exact hno_eig lam x hx0 hlam.symm
/-- **Quadratic characteristic-polynomial criterion**: `[[0, -d], [1, t]]` has no eigenvalue in
`K₀` whenever `λ² - t λ + d ≠ 0` for all `λ ∈ K₀`. -/
theorem companionMat2_no_eigenvalue {K₀ : Type*} [Field K₀] (t d : K₀)
    (hirr : ∀ lam : K₀, lam ^ 2 - t * lam + d ≠ 0) (lam : K₀) (v : Fin 2 → K₀)
    (hv : v ≠ 0) : Matrix.mulVec (Matrix.of ![![0, -d], ![1, t]]) v ≠ lam • v := by
  intro h
  have h0 : -d * v 1 = lam * v 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congr_fun h 0
  have h1 : v 0 + t * v 1 = lam * v 1 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congr_fun h 1
  have hv1 : v 1 ≠ 0 := fun h10 ↦ by
    apply hv; ext i; fin_cases i
    · simpa [h10] using h1
    · exact h10
  have hpoly : (lam ^ 2 - t * lam + d) * v 1 = 0 := by
    calc (lam ^ 2 - t * lam + d) * v 1
        = lam * (lam * v 1 - t * v 1) + d * v 1 := by ring
      _ = lam * v 0 + d * v 1 := by rw [show lam * v 1 - t * v 1 = v 0 by linear_combination -h1]
      _ = 0 := by linear_combination -h0
  exact hirr lam ((mul_eq_zero.mp hpoly).resolve_right hv1)
/-- Invertible companion-matrix linear equivalence `[[0, -d], [1, t]]` on `Fin 2 → K₀`. -/
@[expose] def companionFrobEquiv {K₀ : Type*} [Field K₀] (t d : K₀) (hd : d ≠ 0) :
    (Fin 2 → K₀) ≃ₗ[K₀] (Fin 2 → K₀) where
  toFun v := ![(-d) * v 1, v 0 + t * v 1]
  invFun v := ![v 1 + t * d⁻¹ * v 0, (-d⁻¹) * v 0]
  left_inv v := by
    ext i; fin_cases i
    · dsimp; field_simp [hd]; ring
    · dsimp; field_simp [hd]
  right_inv v := by
    ext i; fin_cases i
    · dsimp; field_simp [hd]
    · dsimp; field_simp [hd]; ring
  map_add' u v := by ext i; fin_cases i <;> simp <;> ring
  map_smul' a v := by ext i; fin_cases i <;> simp <;> ring
/-- Companion-matrix crystalline `FilteredPhiNModule` over `(p, K₀, id, K₀)` on `Fin 2 → K₀`
with Frobenius `[[0, -d], [1, t]]` (`d ≠ 0`), `N = 0`, and weight-`k` Hodge filtration. -/
@[expose] def companionCrystallineModule (p : ℕ) (K₀ : Type*) [Field K₀]
    (t d : K₀) (hd : d ≠ 0) (k : ℕ) :
    FilteredPhiNModule p K₀ (RingEquiv.refl K₀) K₀ (Fin 2 → K₀) where
  frobenius := companionFrobEquiv t d hd
  monodromy := 0
  filtration :=
    modularWeightHodgeFil
      ((Pi.basisFun K₀ (Fin 2)).map (TensorProduct.lid K₀ (Fin 2 → K₀)).symm) k
  monodromy_nilpotent := ⟨1, by simp⟩
  monodromy_frobenius _ := by
    change (0 : Fin 2 → K₀) = (p : K₀) • (companionFrobEquiv t d hd) 0
    rw [(companionFrobEquiv t d hd).map_zero, smul_zero]
  filtration_exhaustiveSeparatedDecreasing :=
    isExhaustiveSeparatedDecreasing_modularWeightHodgeFil _ k
/-- The Newton endpoint of `companionCrystallineModule p K₀ t d hd k` equals `v.intVal d`. -/
theorem newtonEndpoint_companionCrystallineModule (p : ℕ) (K₀ : Type*) [Field K₀]
    (t d : K₀) (hd : d ≠ 0) (k : ℕ) (v : AddValuation K₀ (WithTop ℤ)) :
    (companionCrystallineModule p K₀ t d hd k).newtonEndpoint v = v.intVal d := by
  let b := Pi.basisFun K₀ (Fin 2)
  rw [FilteredPhiNModule.newtonEndpoint_def,
    (companionCrystallineModule p K₀ t d hd k).frobenius.newtonEndpoint_eq_basis
      (AddValuation.isSigmaInvariant_id v) b,
    Module.Basis.newtonEndpoint_def]
  have hmat :
      b.semilinearToMatrix (companionCrystallineModule p K₀ t d hd k).frobenius.toLinearMap =
        Matrix.of ![![0, -d], ![1, t]] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [b, Module.Basis.semilinearToMatrix_apply, companionCrystallineModule,
        companionFrobEquiv]
  rw [hmat, Matrix.det_fin_two]; simp
/-- The Hodge endpoint of `companionCrystallineModule p K₀ t d hd k` equals `k - 1`. -/
theorem hodgeEndpoint_companionCrystallineModule (p : ℕ) (K₀ : Type*) [Field K₀]
    (t d : K₀) (hd : d ≠ 0) (k : ℕ) :
    (companionCrystallineModule p K₀ t d hd k).hodgeEndpoint = (k : ℤ) - 1 :=
  hodgeEndpoint_modularWeightHodgeFil _ k
/-- **Master companion crystalline admissibility theorem**: if `v.intVal d = k - 1` and
`λ² - t λ + d` has no root in `K₀`, then `companionCrystallineModule p K₀ t d hd k` is
crystalline (`N = 0`), has zero `φ`-invariant line, and is weakly admissible for `v`. -/
theorem isWeaklyAdmissible_companionCrystallineModule (p : ℕ) (K₀ : Type*) [Field K₀]
    (t d : K₀) (hd : d ≠ 0) (k : ℕ) (v : AddValuation K₀ (WithTop ℤ))
    (hval : v.intVal d = (k : ℤ) - 1) (hirr : ∀ lam : K₀, lam ^ 2 - t * lam + d ≠ 0) :
    (companionCrystallineModule p K₀ t d hd k).monodromy = 0 ∧
    HasNoPhiInvariantLine (companionCrystallineModule p K₀ t d hd k) ∧
    (companionCrystallineModule p K₀ t d hd k).IsWeaklyAdmissible v := by
  have hno : HasNoPhiInvariantLine (companionCrystallineModule p K₀ t d hd k) := by
    refine hasNoPhiInvariantLine_of_no_eigenvalue _ fun lam x hx hfx ↦ ?_
    change ![-d * x 1, x 0 + t * x 1] = lam • x at hfx
    refine companionMat2_no_eigenvalue t d hirr lam x hx ?_
    ext i; fin_cases i
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congr_fun hfx 0
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congr_fun hfx 1
  have heq : (companionCrystallineModule p K₀ t d hd k).newtonEndpoint v =
      (companionCrystallineModule p K₀ t d hd k).hodgeEndpoint := by
    rw [newtonEndpoint_companionCrystallineModule, hodgeEndpoint_companionCrystallineModule, hval]
  exact ⟨rfl, hno, isWeaklyAdmissible_of_no_phi_invariant_line _ (Module.finrank_fin_fun K₀)
    (AddValuation.isSigmaInvariant_id v) heq hno⟩

end PotentiallyCrystallineAdmissibility

/-! ### 5. Carayol–Saito Local–Global Compatibility for Twist-Minimal Supercuspidal Newforms -/

section CarayolSaitoCompatibility

/-- Arithmetic invariants at a prime `p` of a twist-minimal supercuspidal newform
`f ∈ S_k^{new}(Γ₁(N))` (Li Regime 3: `k ≥ 2`, `v_p(N) ≥ 2`, `a_p(f) = 0`). -/
@[ext]
structure SupercuspidalNewformAtP (E : Type*) [Field E] where
  /-- Local prime `p`. -/
  prime : ℕ
  /-- Primality of `p`. -/
  prime_isPrime : prime.Prime
  /-- Global level `N`. -/
  level : ℕ
  /-- Weight `k ≥ 2`. -/
  weight : ℕ
  /-- Weight lower bound `2 ≤ k`. -/
  two_le_weight : 2 ≤ weight
  /-- Supercuspidal level condition `2 ≤ v_p(N)`. -/
  two_le_conductorExp : 2 ≤ multiplicity prime level
  /-- Nebentypus unit value at `p`. -/
  nebentypusAtP : Eˣ
  /-- Local Hecke eigenvalue `a_p(f)`. -/
  heckeAp : E
  /-- Li Regime 3 vanishing `a_p(f) = 0`. -/
  heckeAp_eq_zero : heckeAp = 0
/-- Scoped `Fact` instance for the prime of a `SupercuspidalNewformAtP`. -/
scoped instance instFactPrimeSupercuspidal {E : Type*} [Field E]
    (f : SupercuspidalNewformAtP E) : Fact f.prime.Prime :=
  ⟨f.prime_isPrime⟩
/-- **Carayol–Saito local–global compatibility**: pairs the local Galois Weil–Deligne
representation `R_gal` of `W_{ℚ_p}` with the irreducible 2-dimensional automorphic local
Langlands Weil–Deligne parameter `R_aut`, matching `WDIso` and `a(R_aut) = v_p(N)`. -/
structure CarayolSaitoCompat {E : Type*} [Field E] [CharZero E]
    (f : SupercuspidalNewformAtP E)
    {V_gal V_aut : Type*} [AddCommGroup V_gal] [Module E V_gal]
    [AddCommGroup V_aut] [Module E V_aut]
    (R_gal : WDRep E (localWeilNormChar ℚ_[f.prime] E) V_gal)
    (R_aut : WDRep E (localWeilNormChar ℚ_[f.prime] E) V_aut) where
  /-- Automorphic parameter is 2-dimensional. -/
  dim_aut : Module.finrank E V_aut = 2
  /-- Automorphic parameter is irreducible (supercuspidal, Li Regime 3). -/
  aut_irreducible : WDRep.IsIrreducible R_aut
  /-- Automorphic parameter has open inertia kernel. -/
  aut_open_inertia : WDRep.HasOpenInertiaKernel ℚ_[f.prime] R_aut
  /-- Automorphic parameter is ramified on inertia. -/
  aut_ramified : ∃ i ∈ localWeilInertiaSubgroup ℚ_[f.prime], R_aut.rho i ≠ 1
  /-- Local–global Weil–Deligne isomorphism `WD_p(ρ_f) ≃ rec(π_p)`. -/
  wdIso : WDIso R_gal R_aut
  /-- Ramification filtration matching `a(R_aut) = v_p(N)`. -/
  ramFil : RamificationFiltration (localWeilInertiaSubgroup ℚ_[f.prime])
  /-- Conductor matching `a(R_aut) = v_p(N)`. -/
  conductor_eq : R_aut.wdArtinConductor ramFil = (multiplicity f.prime f.level : ℚ)
/-- **Carayol–Saito Supercuspidal Local–Global Compatibility and Base-Change Synthesis**:
transfers irreducibility, `N = 0`, `V^{I_p} = ⊥`, `P_p(X) = 1`, Artin conductor `v_p(N) ≥ 2`,
finite inertia image, and explicit finite Galois base-change trivialization across `WDIso`. -/
theorem carayolSaito_localGlobal_compatibility {E : Type*} [Field E] [CharZero E]
    (f : SupercuspidalNewformAtP E)
    {V_gal V_aut : Type*} [AddCommGroup V_gal] [Module E V_gal] [FiniteDimensional E V_gal]
    [AddCommGroup V_aut] [Module E V_aut] [FiniteDimensional E V_aut]
    {R_gal : WDRep E (localWeilNormChar ℚ_[f.prime] E) V_gal}
    {R_aut : WDRep E (localWeilNormChar ℚ_[f.prime] E) V_aut}
    (C : CarayolSaitoCompat f R_gal R_aut) :
    Module.finrank E V_gal = 2 ∧
    WDRep.IsIrreducible R_gal ∧
    R_gal.monodromy = 0 ∧ R_aut.monodromy = 0 ∧
    R_gal.inertiaFixed (localWeilInertiaSubgroup ℚ_[f.prime]) = ⊥ ∧
    (∀ Φ : WeilGroup ℚ_[f.prime],
      R_gal.localEulerPoly (localWeilInertiaSubgroup ℚ_[f.prime]) Φ = 1 ∧
      R_aut.localEulerPoly (localWeilInertiaSubgroup ℚ_[f.prime]) Φ = 1) ∧
    R_gal.wdArtinConductor C.ramFil = (multiplicity f.prime f.level : ℚ) ∧
    (2 : ℚ) ≤ R_gal.wdArtinConductor C.ramFil ∧
    Finite ((R_gal.rho.comp (inertiaToWeil ℚ_[f.prime])).range) ∧
    ∃ (K_b : IntermediateField ℚ_[f.prime] (SeparableClosure ℚ_[f.prime]))
      (_ : FiniteDimensional ℚ_[f.prime] K_b) (_ : IsGalois ℚ_[f.prime] K_b),
      let _ := finiteIntermediateFieldValuativeRel ℚ_[f.prime]
        (SeparableClosure ℚ_[f.prime]) K_b
      let _ := finiteIntermediateFieldTopology ℚ_[f.prime] (SeparableClosure ℚ_[f.prime]) K_b
      have _ := finiteIntermediateField_valuativeExtension ℚ_[f.prime]
        (SeparableClosure ℚ_[f.prime]) K_b
      have _ := finiteIntermediateField_isNonarchimedeanLocalField ℚ_[f.prime]
        (SeparableClosure ℚ_[f.prime]) K_b
      let R_gal_b := WDRep.baseChange ℚ_[f.prime] K_b K_b.val R_gal
      let R_aut_b := WDRep.baseChange ℚ_[f.prime] K_b K_b.val R_aut
      Nonempty (WDIso R_gal_b R_aut_b) ∧
      (∀ u ∈ localWeilInertiaSubgroup K_b, R_gal_b.rho u = 1 ∧ R_aut_b.rho u = 1) ∧
      R_gal_b.monodromy = 0 ∧
      (∀ F_fil : RamificationFiltration (localWeilInertiaSubgroup K_b),
        R_gal_b.wdArtinConductor F_fil = 0 ∧ R_aut_b.wdArtinConductor F_fil = 0) ∧
      (∀ Φ : WeilGroup K_b,
        (R_gal_b.localEulerPoly (localWeilInertiaSubgroup K_b) Φ).natDegree = 2 ∧
        (R_aut_b.localEulerPoly (localWeilInertiaSubgroup K_b) Φ).natDegree = 2) := by
  have hdim_gal : Module.finrank E V_gal = 2 :=
    C.wdIso.toLinearEquiv.finrank_eq.trans C.dim_aut
  have hirr_gal := (WDIso.isIrreducible_iff C.wdIso).mpr C.aut_irreducible
  have hN_gal := WDRep.monodromy_eq_zero_of_isIrreducible hirr_gal
  have hN_aut := WDRep.monodromy_eq_zero_of_isIrreducible C.aut_irreducible
  have hgal_open : WDRep.HasOpenInertiaKernel ℚ_[f.prime] R_gal := by
    obtain ⟨J, hJo, hJk⟩ := C.aut_open_inertia
    refine ⟨J, hJo, fun u hu ↦ ?_⟩
    ext v; apply C.wdIso.toLinearEquiv.injective; rw [C.wdIso.map_rho, hJk u hu]; rfl
  have hgal_ram : ∃ i ∈ localWeilInertiaSubgroup ℚ_[f.prime], R_gal.rho i ≠ 1 := by
    obtain ⟨i, hi, hne⟩ := C.aut_ramified
    refine ⟨i, hi, fun h1 ↦ hne ?_⟩
    ext v; have h0 := C.wdIso.map_rho i (C.wdIso.toLinearEquiv.symm v)
    rw [h1] at h0; simpa using h0.symm
  have hI_le := localWeilInertiaSubgroup_le_ker_localWeilNormChar ℚ_[f.prime] E
  have hbot_gal := WDRep.inertiaFixed_eq_bot_of_isIrreducible_ramified hirr_gal _ hI_le hgal_ram
  have heuler : ∀ Φ : WeilGroup ℚ_[f.prime],
      R_gal.localEulerPoly (localWeilInertiaSubgroup ℚ_[f.prime]) Φ = 1 ∧
      R_aut.localEulerPoly (localWeilInertiaSubgroup ℚ_[f.prime]) Φ = 1 := fun Φ ↦
    ⟨WDRep.localEulerPoly_eq_one_of_isIrreducible_ramified hirr_gal _ hI_le hgal_ram Φ,
     WDRep.localEulerPoly_eq_one_of_isIrreducible_ramified C.aut_irreducible _ hI_le
       C.aut_ramified Φ⟩
  have hcond_gal := (C.wdIso.wdArtinConductor_eq C.ramFil).trans C.conductor_eq
  have hcond_ge2 : (2 : ℚ) ≤ R_gal.wdArtinConductor C.ramFil := by
    rw [hcond_gal]; exact_mod_cast f.two_le_conductorExp
  have hfin_gal := WDRep.finite_inertiaImage_of_open_ker ℚ_[f.prime] hgal_open
  obtain ⟨K_b, hfinKb, hgalKb, htriv_aut, hbase_aut⟩ :=
    exists_finiteGalois_trivializing_inertia ℚ_[f.prime] R_aut C.aut_open_inertia
  have _ : FiniteDimensional ℚ_[f.prime] K_b := hfinKb
  have _ : IsGalois ℚ_[f.prime] K_b := hgalKb
  let _ := finiteIntermediateFieldValuativeRel ℚ_[f.prime] (SeparableClosure ℚ_[f.prime]) K_b
  let _ := finiteIntermediateFieldTopology ℚ_[f.prime] (SeparableClosure ℚ_[f.prime]) K_b
  have _ := finiteIntermediateField_valuativeExtension ℚ_[f.prime]
    (SeparableClosure ℚ_[f.prime]) K_b
  have _ := finiteIntermediateField_isNonarchimedeanLocalField ℚ_[f.prime]
    (SeparableClosure ℚ_[f.prime]) K_b
  let iso_b := WDIso.baseChange ℚ_[f.prime] K_b K_b.val C.wdIso
  have htriv_gal : ∀ u ∈ localWeilInertiaSubgroup K_b,
      (WDRep.baseChange ℚ_[f.prime] K_b K_b.val R_gal).rho u = 1 := fun u hu ↦ by
    ext v; apply iso_b.toLinearEquiv.injective; rw [iso_b.map_rho, htriv_aut u hu]; rfl
  obtain ⟨_, hcond_aut_b, _, hdeg_aut_b⟩ := hbase_aut C.aut_irreducible
  refine ⟨hdim_gal, hirr_gal, hN_gal, hN_aut, hbot_gal, heuler, hcond_gal, hcond_ge2, hfin_gal,
    K_b, hfinKb, hgalKb, ⟨iso_b⟩, fun u hu ↦ ⟨htriv_gal u hu, htriv_aut u hu⟩, hN_gal,
    fun F_fil ↦
      ⟨(iso_b.wdArtinConductor_eq F_fil).trans (hcond_aut_b F_fil), hcond_aut_b F_fil⟩,
    fun Φ ↦ ⟨by rw [iso_b.localEulerPoly_eq, hdeg_aut_b Φ, C.dim_aut],
      by rw [hdeg_aut_b Φ, C.dim_aut]⟩⟩

end CarayolSaitoCompatibility

/-! ### 6. Closed `0`-Binder Realizations at `p = 3, 5` and `k = 2, 3` and Sharp Counterexample -/

section ConcreteRealizations

private local instance instFactPrimeThree : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
private local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
private def diagThreeFrob : (Fin 2 → ℚ_[3]) ≃ₗ[ℚ_[3]] (Fin 2 → ℚ_[3]) where
  toFun v := ![(3 : ℚ_[3]) * v 0, v 1]
  invFun v := ![(3 : ℚ_[3])⁻¹ * v 0, v 1]
  left_inv v := by ext i; fin_cases i <;> simp [show (3 : ℚ_[3]) ≠ 0 by norm_num]
  right_inv v := by ext i; fin_cases i <;> simp [show (3 : ℚ_[3]) ≠ 0 by norm_num]
  map_add' u v := by ext i; fin_cases i <;> simp; ring
  map_smul' a v := by ext i; fin_cases i <;> simp; ring
/-- **Sharpness counterexample**: when the Hodge line `K₀ · e₁` is `φ`-invariant of slope
`0 < 1` (`φ = diag(3, 1)` on `ℚ_[3]²`, `k = 2`), `t_N = t_H = 1` on `ℚ_[3]²`, yet weak
admissibility fails since `t_H(K₀ · e₁) = 1 > 0 = t_N(K₀ · e₁)`. -/
theorem counterexample_phiInvariant_hodgeLine_not_weaklyAdmissible :
    ∃ M : FilteredPhiNModule 3 ℚ_[3] (RingEquiv.refl ℚ_[3]) ℚ_[3] (Fin 2 → ℚ_[3]),
      M.monodromy = 0 ∧ M.newtonEndpoint (Padic.addValuation (p := 3)) = M.hodgeEndpoint ∧
      ¬ M.IsWeaklyAdmissible (Padic.addValuation (p := 3)) := by
  let M : FilteredPhiNModule 3 ℚ_[3] (RingEquiv.refl ℚ_[3]) ℚ_[3] (Fin 2 → ℚ_[3]) :=
    { frobenius := diagThreeFrob, monodromy := 0
      filtration := modularWeightHodgeFil
        ((Pi.basisFun ℚ_[3] (Fin 2)).map (TensorProduct.lid ℚ_[3] (Fin 2 → ℚ_[3])).symm) 2
      monodromy_nilpotent := ⟨1, by simp⟩
      monodromy_frobenius _ := by
        change (0 : Fin 2 → ℚ_[3]) = (3 : ℚ_[3]) • diagThreeFrob 0
        rw [diagThreeFrob.map_zero, smul_zero]
      filtration_exhaustiveSeparatedDecreasing :=
        isExhaustiveSeparatedDecreasing_modularWeightHodgeFil _ 2 }
  have hv3 : (Padic.addValuation (p := 3)).intVal (3 : ℚ_[3]) = 1 := by
    simpa using (AddValuation.isUnramifiedPadicValuation_padic 3).intVal_natCast
  have hN_M : M.newtonEndpoint (Padic.addValuation (p := 3)) = 1 := by
    let b := Pi.basisFun ℚ_[3] (Fin 2)
    rw [FilteredPhiNModule.newtonEndpoint_def,
      M.frobenius.newtonEndpoint_eq_basis (AddValuation.isSigmaInvariant_id _) b,
      Module.Basis.newtonEndpoint_def]
    have hmat : b.semilinearToMatrix M.frobenius.toLinearMap =
        Matrix.of ![![(3 : ℚ_[3]), 0], ![0, 1]] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [b, M, diagThreeFrob, Module.Basis.semilinearToMatrix_apply]
    rw [hmat, Matrix.det_fin_two]; simpa using hv3
  have hH_M : M.hodgeEndpoint = 1 := by
    change Submodule.hodgeEndpoint (modularWeightHodgeFil _ 2) = 1
    rw [hodgeEndpoint_modularWeightHodgeFil]; norm_num
  refine ⟨M, rfl, by rw [hN_M, hH_M], fun hwa ↦ ?_⟩
  let L : Submodule ℚ_[3] (Fin 2 → ℚ_[3]) := Submodule.span ℚ_[3] {![(0 : ℚ_[3]), 1]}
  have hLstab : M.IsPhiNStable L := by
    refine ⟨fun x hx ↦ ?_, fun x _ ↦ by simp [M]⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    refine Submodule.mem_span_singleton.mpr ⟨c, ?_⟩
    change c • (![0, 1] : Fin 2 → ℚ_[3]) = diagThreeFrob (c • ![0, 1])
    ext i; fin_cases i <;> simp [diagThreeFrob]
  have hineq := hwa.2 L hLstab
  let e1 : L := ⟨![0, 1], Submodule.subset_span (Set.mem_singleton _)⟩
  have he1_ne : e1 ≠ 0 := fun h0 ↦ by
    have := congr_fun (congrArg Subtype.val h0) 1; norm_num [e1] at this
  let bL : Module.Basis (Fin 1) ℚ_[3] L :=
    Module.Basis.mk (v := fun _ : Fin 1 ↦ e1) (linearIndependent_unique_iff.mpr he1_ne)
      fun ⟨x, hx⟩ _ ↦ by
        rw [Set.range_const]; obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
        exact Submodule.mem_span_singleton.mpr ⟨c, Subtype.ext rfl⟩
  have hNL : (M.subobject L hLstab).newtonEndpoint (Padic.addValuation (p := 3)) = 0 := by
    rw [FilteredPhiNModule.newtonEndpoint_def, FilteredPhiNModule.subobject_frobenius,
      (M.restrictFrobenius L hLstab).newtonEndpoint_eq_basis
        (AddValuation.isSigmaInvariant_id _) bL, Module.Basis.newtonEndpoint_def]
    have hfix : M.restrictFrobenius L hLstab e1 = e1 := by
      apply Subtype.ext; change diagThreeFrob ![0, 1] = ![0, 1]
      ext i; fin_cases i <;> simp [diagThreeFrob]
    have hmat : bL.semilinearToMatrix (M.restrictFrobenius L hLstab).toLinearMap = 1 := by
      ext i j; obtain rfl := Subsingleton.elim i 0; obtain rfl := Subsingleton.elim j 0
      simp only [Module.Basis.semilinearToMatrix_apply, LinearEquiv.coe_coe, Matrix.one_apply_eq]
      have hb : bL 0 = e1 := by simp [bL]
      rw [hb, hfix, ← hb, bL.repr_self, Finsupp.single_eq_same]
    rw [hmat, Matrix.det_one, AddValuation.intVal_one]
  let bLK : Module.Basis (Fin 1) ℚ_[3] (ℚ_[3] ⊗[ℚ_[3]] L) :=
    bL.map (TensorProduct.lid ℚ_[3] L).symm
  have hAdaptL : Submodule.IsAdaptedZBasis (M.subobject L hLstab).filtration bLK
      (fun _ : Fin 1 ↦ (1 : ℤ)) := by
    rw [Submodule.isAdaptedZBasis_iff_repr]; intro i z
    have hb : bLK 0 = (1 : ℚ_[3]) ⊗ₜ[ℚ_[3]] e1 := by simp [bLK, bL, TensorProduct.lid_symm_apply]
    obtain ⟨c, rfl⟩ : ∃ c : ℚ_[3], c ⊗ₜ[ℚ_[3]] e1 = z := by
      refine ⟨(bLK.repr z) 0, ?_⟩
      have hs := bLK.sum_repr z
      rwa [Fin.sum_univ_one, hb, TensorProduct.smul_tmul', smul_eq_mul, mul_one] at hs
    have hrepr : bLK.repr (c ⊗ₜ[ℚ_[3]] e1) 0 = c := by
      rw [show c ⊗ₜ[ℚ_[3]] e1 = c • bLK 0 by
        rw [hb, TensorProduct.smul_tmul', smul_eq_mul, mul_one],
        map_smul, bLK.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]
    simp only [FilteredPhiNModule.subobject_filtration, Submodule.pullbackZFiltration_apply,
      Submodule.mem_comap, LinearMap.baseChange_tmul, Submodule.coe_subtype]
    change (c ⊗ₜ[ℚ_[3]] (![0, 1] : Fin 2 → ℚ_[3])) ∈ modularWeightHodgeFil _ 2 i ↔ _
    rw [(Submodule.isAdaptedZBasis_iff_repr _ _).mp
      (isAdaptedZBasis_modularWeightHodgeFil _ 2) i _]
    constructor
    · intro hall s hs; obtain rfl : s = 0 := Subsingleton.elim s 0; rw [hrepr]
      simpa [Module.Basis.map_repr, Pi.basisFun_repr] using hall 1 (by simp; omega)
    · intro hall s hs; fin_cases s
      · simp [Module.Basis.map_repr, Pi.basisFun_repr]
      · have h0 := hall 0 (by simp at hs; omega); rw [hrepr] at h0
        simpa [Module.Basis.map_repr, Pi.basisFun_repr] using h0
  have hHL : (M.subobject L hLstab).hodgeEndpoint = 1 := by
    rw [FilteredPhiNModule.hodgeEndpoint_def, hAdaptL.hodgeEndpoint_eq_sum]; simp
  rw [hHL, hNL] at hineq; omega
/-- Normal inertia subgroup `{1} × D_{2n}` inside `Multiplicative ℤ × DihedralGroup n`. -/
@[expose] def dihedralInertiaSubgroup (n : ℕ) :
    Subgroup (Multiplicative ℤ × DihedralGroup n) := Subgroup.prod ⊥ ⊤
/-- Normality of `dihedralInertiaSubgroup n`. -/
instance instNormalDihedralInertia (n : ℕ) : (dihedralInertiaSubgroup n).Normal where
  conj_mem _ hn _ := ⟨by simp [Subgroup.mem_bot.mp hn.1], trivial⟩
/-- Norm character `ν_q` on `Multiplicative ℤ × DihedralGroup n`. -/
@[expose] def dihedralNormChar (q : ℕ+) (n : ℕ) :
    (Multiplicative ℤ × DihedralGroup n) →* ℚˣ :=
  (ratNormNat q).comp (MonoidHom.fst _ _)
/-- Concrete Frobenius element `(ofAdd 1, 1)` in `Multiplicative ℤ × DihedralGroup n`. -/
@[expose] def dihedralFrob (n : ℕ) : Multiplicative ℤ × DihedralGroup n := (ratFrob, 1)
private def mkEquiv2 (a b c d a' b' c' d' : ℚ)
    (hl0 : a' * a + b' * c = 1 := by norm_num) (hl1 : a' * b + b' * d = 0 := by norm_num)
    (hl2 : c' * a + d' * c = 0 := by norm_num) (hl3 : c' * b + d' * d = 1 := by norm_num)
    (hr0 : a * a' + b * c' = 1 := by norm_num) (hr1 : a * b' + b * d' = 0 := by norm_num)
    (hr2 : c * a' + d * c' = 0 := by norm_num) (hr3 : c * b' + d * d' = 1 := by norm_num) :
    (Fin 2 → ℚ) ≃ₗ[ℚ] (Fin 2 → ℚ) where
  toFun v := ![a * v 0 + b * v 1, c * v 0 + d * v 1]
  invFun v := ![a' * v 0 + b' * v 1, c' * v 0 + d' * v 1]
  left_inv v := by
    ext i; fin_cases i
    · dsimp; linear_combination v 0 * hl0 + v 1 * hl1
    · dsimp; linear_combination v 0 * hl2 + v 1 * hl3
  right_inv v := by
    ext i; fin_cases i
    · dsimp; linear_combination v 0 * hr0 + v 1 * hr1
    · dsimp; linear_combination v 0 * hr2 + v 1 * hr3
  map_add' u v := by ext i; fin_cases i <;> (dsimp; ring)
  map_smul' r v := by ext i; fin_cases i <;> (dsimp; ring)
private def rotFourLin : (Fin 2 → ℚ) ≃ₗ[ℚ] (Fin 2 → ℚ) := mkEquiv2 0 (-1) 1 0 0 1 (-1) 0
private def reflFourLin : (Fin 2 → ℚ) ≃ₗ[ℚ] (Fin 2 → ℚ) := mkEquiv2 1 0 0 (-1) 1 0 0 (-1)
private def rotThreeLin : (Fin 2 → ℚ) ≃ₗ[ℚ] (Fin 2 → ℚ) := mkEquiv2 0 (-1) 1 (-1) (-1) 1 (-1) 0
private def reflThreeLin : (Fin 2 → ℚ) ≃ₗ[ℚ] (Fin 2 → ℚ) := mkEquiv2 0 1 1 0 0 1 1 0
private def mkDihedralHom {n : ℕ} [NeZero n] {G : Type*} [Group G] (r s : G)
    (hr : r ^ n = 1) (hs : s * s = 1) (hconj : r * s = s * r⁻¹) : DihedralGroup n →* G where
  toFun | .r i => r ^ i.val | .sr i => s * r ^ i.val
  map_one' := by change r ^ (0 : ZMod n).val = 1; simp
  map_mul' g₁ g₂ := by
    have hpow : ∀ a : ℕ, r ^ (a % n) = r ^ a := fun a ↦ by
      rw [← mul_one (r ^ (a % n)), ← one_pow (a / n), ← hr, ← pow_mul, ← pow_add,
        Nat.mod_add_div]
    have hadd : ∀ a b : ZMod n, r ^ (a + b).val = r ^ a.val * r ^ b.val := fun a b ↦ by
      rw [ZMod.val_add, hpow, pow_add]
    have hinv : ∀ k : ℕ, r ^ k * s = s * (r ^ k)⁻¹ := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, mul_assoc, hconj, ← mul_assoc, ih, mul_assoc, ← mul_inv_rev,
          (Commute.self_pow r k).eq]
    have hsub : ∀ a b : ZMod n, r ^ (b - a).val = r ^ b.val * (r ^ a.val)⁻¹ := fun a b ↦
      eq_mul_inv_of_mul_eq (by rw [← hadd, sub_add_cancel])
    cases g₁ with
    | r a => cases g₂ with
      | r b => exact hadd a b
      | sr b =>
        change s * r ^ (b - a).val = r ^ a.val * (s * r ^ b.val)
        rw [← mul_assoc, hinv, mul_assoc, hsub, (Commute.pow_pow_self r a.val b.val).inv_left.eq]
    | sr a => cases g₂ with
      | r b => change s * r ^ (a + b).val = (s * r ^ a.val) * r ^ b.val; rw [hadd, mul_assoc]
      | sr b =>
        change r ^ (b - a).val = (s * r ^ a.val) * (s * r ^ b.val)
        rw [mul_assoc, ← mul_assoc (r ^ a.val), hinv, ← mul_assoc, ← mul_assoc, hs, one_mul,
          hsub]
        exact (Commute.pow_pow_self r a.val b.val).inv_left.eq.symm
/-- Concrete supercuspidal tame dihedral `D₈` Weil–Deligne representation at `p = 3`. -/
def dihedralThreeWDRep : WDRep ℚ (dihedralNormChar 3 4) (Fin 2 → ℚ) :=
  ⟨(mkDihedralHom rotFourLin reflFourLin
      (by ext v i; fin_cases i <;> simp [pow_succ, rotFourLin, mkEquiv2])
      (by ext v i; fin_cases i <;> simp [reflFourLin, mkEquiv2])
      (by ext v i; fin_cases i <;> simp [rotFourLin, reflFourLin, mkEquiv2])).comp
        (MonoidHom.snd _ _), 0, fun _ ↦ by simp, IsNilpotent.zero⟩
/-- Concrete supercuspidal tame dihedral `D₆` Weil–Deligne representation at `p = 5`. -/
def dihedralFiveWDRep : WDRep ℚ (dihedralNormChar 5 3) (Fin 2 → ℚ) :=
  ⟨(mkDihedralHom rotThreeLin reflThreeLin
      (by ext v i; fin_cases i <;> simp [pow_succ, rotThreeLin, mkEquiv2])
      (by ext v i; fin_cases i <;> simp [reflThreeLin, mkEquiv2])
      (by ext v i; fin_cases i; · simp [rotThreeLin, reflThreeLin, mkEquiv2]
          · simp [rotThreeLin, reflThreeLin, mkEquiv2]; ring)).comp
        (MonoidHom.snd _ _), 0, fun _ ↦ by simp, IsNilpotent.zero⟩
private theorem isIrreducible_of_no_rat_eigenvec {W : Type*} [Group W] {ν : W →* ℚˣ}
    (R : WDRep ℚ ν (Fin 2 → ℚ)) (w₀ : W)
    (hno : ∀ (lam : ℚ) (v : Fin 2 → ℚ), v ≠ 0 → R.rho w₀ v ≠ lam • v) :
    WDRep.IsIrreducible R := by
  refine ⟨inferInstance, fun S ↦ ?_⟩
  have hle : Module.finrank ℚ S.toSubmodule ≤ 2 := by
    simpa [Module.finrank_fin_fun] using Submodule.finrank_le S.toSubmodule
  rcases (by omega : Module.finrank ℚ S.toSubmodule = 0 ∨
      Module.finrank ℚ S.toSubmodule = 1 ∨ Module.finrank ℚ S.toSubmodule = 2) with
    h0 | h1 | h2
  · exact Or.inl (Submodule.finrank_eq_zero.mp h0)
  · exfalso
    obtain ⟨v, hvS, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (fun (hbot : S.toSubmodule = ⊥) ↦ by rw [hbot, finrank_bot] at h1; omega)
    have hspan : Submodule.span ℚ ({v} : Set (Fin 2 → ℚ)) = S.toSubmodule :=
      Submodule.eq_of_le_of_finrank_eq
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvS))
        (by rw [finrank_span_singleton hv0, h1])
    obtain ⟨lam, hlam⟩ := Submodule.mem_span_singleton.mp (hspan ▸ S.rho_mem w₀ hvS)
    exact hno lam v hv0 hlam.symm
  · exact Or.inr (Submodule.eq_top_of_finrank_eq (h2.trans (Module.finrank_fin_fun ℚ).symm))
private theorem dihedral_realization_aux (q : ℕ+) (n : ℕ)
    (R : WDRep ℚ (dihedralNormChar q n) (Fin 2 → ℚ))
    (hirr : WDRep.IsIrreducible R)
    (hram : ∃ i ∈ dihedralInertiaSubgroup n, R.rho i ≠ 1) :
    WDRep.IsIrreducible R ∧ R.monodromy = 0 ∧
    R.inertiaFixed (dihedralInertiaSubgroup n) = ⊥ ∧
    R.localEulerPoly (dihedralInertiaSubgroup n) (dihedralFrob n) = 1 ∧
    R.wdArtinConductor (RamificationFiltration.tame (dihedralInertiaSubgroup n)) = 2 := by
  have hI : dihedralInertiaSubgroup n ≤ (dihedralNormChar q n).ker := fun g hg ↦ by
    change dihedralNormChar q n g = 1; simp [dihedralNormChar, Subgroup.mem_bot.mp hg.1]
  refine ⟨hirr, WDRep.monodromy_eq_zero_of_isIrreducible hirr,
    WDRep.inertiaFixed_eq_bot_of_isIrreducible_ramified hirr _ hI hram,
    WDRep.localEulerPoly_eq_one_of_isIrreducible_ramified hirr _ hI hram _, by
      rw [WDRep.wdArtinConductor_eq_two_add_swan_of_isIrreducible_ramified hirr
        (Module.finrank_fin_fun ℚ) _ hI hram _, WDRep.swanConductor_tame, add_zero]⟩
private theorem rotFourLin_no_eigenvec (lam : ℚ) (v : Fin 2 → ℚ) (hv : v ≠ 0) :
    rotFourLin v ≠ lam • v := fun h ↦
  companionMat2_no_eigenvalue (0 : ℚ) 1 (fun r ↦ by nlinarith [sq_nonneg r]) lam v hv (by
    ext i; have hi := congr_fun h i; fin_cases i <;>
      simpa [rotFourLin, mkEquiv2, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hi)
/-- **Closed `0`-binder supercuspidal dihedral realization at `p = 3`** (`D₈`, Kodaira `III`). -/
theorem dihedral_p3_realization :
    WDRep.IsIrreducible dihedralThreeWDRep ∧ dihedralThreeWDRep.monodromy = 0 ∧
    dihedralThreeWDRep.inertiaFixed (dihedralInertiaSubgroup 4) = ⊥ ∧
    dihedralThreeWDRep.localEulerPoly (dihedralInertiaSubgroup 4) (dihedralFrob 4) = 1 ∧
    dihedralThreeWDRep.wdArtinConductor
      (RamificationFiltration.tame (dihedralInertiaSubgroup 4)) = 2 ∧
    KodairaType.III.baseChangeTame 4 = .I0 := by
  have hact : dihedralThreeWDRep.rho (1, DihedralGroup.r 1) = rotFourLin := by
    change rotFourLin ^ (1 : ZMod 4).val = rotFourLin
    rw [show (1 : ZMod 4).val = 1 by decide, pow_one]
  have hirr : WDRep.IsIrreducible dihedralThreeWDRep :=
    isIrreducible_of_no_rat_eigenvec dihedralThreeWDRep (1, DihedralGroup.r 1)
      fun lam v hv h ↦ rotFourLin_no_eigenvec lam v hv (by rwa [hact] at h)
  have hram : ∃ i ∈ dihedralInertiaSubgroup 4, dihedralThreeWDRep.rho i ≠ 1 :=
    ⟨(1, DihedralGroup.r 1), ⟨Subgroup.mem_bot.mpr rfl, trivial⟩, fun h1 ↦ by
      have h0 := congr_fun (LinearEquiv.congr_fun (hact.symm.trans h1) ![1, 0]) 0
      norm_num [rotFourLin, mkEquiv2] at h0⟩
  obtain ⟨a, b, c, d, e⟩ := dihedral_realization_aux 3 4 dihedralThreeWDRep hirr hram
  exact ⟨a, b, c, d, e,
    (kodairaPotentiallyGood_baseChange_good (T := .III) trivial 4 dvd_rfl).1⟩
/-- **Closed `0`-binder supercuspidal dihedral realization at `p = 5`** (`D₆`, Kodaira `IV`). -/
theorem dihedral_p5_realization :
    WDRep.IsIrreducible dihedralFiveWDRep ∧ dihedralFiveWDRep.monodromy = 0 ∧
    dihedralFiveWDRep.inertiaFixed (dihedralInertiaSubgroup 3) = ⊥ ∧
    dihedralFiveWDRep.localEulerPoly (dihedralInertiaSubgroup 3) (dihedralFrob 3) = 1 ∧
    dihedralFiveWDRep.wdArtinConductor
      (RamificationFiltration.tame (dihedralInertiaSubgroup 3)) = 2 ∧
    KodairaType.IV.baseChangeTame 3 = .I0 := by
  have hact : dihedralFiveWDRep.rho (1, DihedralGroup.r 1) = rotThreeLin := by
    change rotThreeLin ^ (1 : ZMod 3).val = rotThreeLin
    rw [show (1 : ZMod 3).val = 1 by decide, pow_one]
  have hirr : WDRep.IsIrreducible dihedralFiveWDRep :=
    isIrreducible_of_no_rat_eigenvec dihedralFiveWDRep (1, DihedralGroup.r 1)
      fun lam v hv h ↦ companionMat2_no_eigenvalue (-1 : ℚ) 1
        (fun r ↦ by nlinarith [sq_nonneg (2 * r + 1)]) lam v hv (by
          rw [hact] at h; ext i; have hi := congr_fun h i; fin_cases i <;>
            simpa [rotThreeLin, mkEquiv2, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hi)
  have hram : ∃ i ∈ dihedralInertiaSubgroup 3, dihedralFiveWDRep.rho i ≠ 1 :=
    ⟨(1, DihedralGroup.r 1), ⟨Subgroup.mem_bot.mpr rfl, trivial⟩, fun h1 ↦ by
      have h0 := congr_fun (LinearEquiv.congr_fun (hact.symm.trans h1) ![1, 0]) 0
      norm_num [rotThreeLin, mkEquiv2] at h0⟩
  obtain ⟨a, b, c, d, e⟩ := dihedral_realization_aux 5 3 dihedralFiveWDRep hirr hram
  exact ⟨a, b, c, d, e, (kodairaPotentiallyGood_baseChange_good (T := .IV) trivial 3 dvd_rfl).1⟩
private def negLinearEquiv : (Fin 2 → ℚ) ≃ₗ[ℚ] (Fin 2 → ℚ) :=
  LinearEquiv.neg (R := ℚ) (M := Fin 2 → ℚ)
private def triadicSqrtThreeEmb : TriadicSqrtThree →ₐ[ℚ_[3]] SeparableClosure ℚ_[3] :=
  let f : TriadicSqrtThree →ₐ[ℚ_[3]] AlgebraicClosure ℚ_[3] := IsAlgClosed.lift
  f.codRestrict (separableClosure ℚ_[3] (AlgebraicClosure ℚ_[3])).toSubalgebra fun x ↦
    (Algebra.IsSeparable.isSeparable ℚ_[3] x).map f f.injective
private def wr3 : WeilGroup ℚ_[3] →* (TriadicSqrtThree ≃ₐ[ℚ_[3]] TriadicSqrtThree) :=
  weilRestrict ℚ_[3] TriadicSqrtThree triadicSqrtThreeEmb
private def triadicSignHom :
    (TriadicSqrtThree ≃ₐ[ℚ_[3]] TriadicSqrtThree) →*
      ((Fin 2 → ℚ) ≃ₗ[ℚ] (Fin 2 → ℚ)) := by
  classical
  have hneg_ne : -TriadicSqrtThree.sqrtThree ≠ TriadicSqrtThree.sqrtThree := fun h ↦ by
    have h0 : TriadicSqrtThree.sqrtThree = 0 :=
      (mul_eq_zero.mp (show (2 : TriadicSqrtThree) * TriadicSqrtThree.sqrtThree = 0 by
        linear_combination -h)).resolve_left (by norm_num)
    exact (by norm_num : (0 : TriadicSqrtThree) ≠ 3)
      (by simpa [h0] using TriadicSqrtThree.sqrtThree_sq)
  have hmul_ne : ∀ σ₁ σ₂ : TriadicSqrtThree ≃ₐ[ℚ_[3]] TriadicSqrtThree,
      σ₁ ≠ 1 → σ₂ ≠ 1 → σ₁ * σ₂ = 1 := fun σ₁ σ₂ h₁ h₂ ↦ by
    by_contra h12
    have hR : (σ₁ * σ₂) TriadicSqrtThree.sqrtThree = TriadicSqrtThree.sqrtThree := by
      change σ₁ (σ₂ TriadicSqrtThree.sqrtThree) = _
      rw [TriadicSqrtThree.apply_sqrtThree_of_ne_one h₂, map_neg,
        TriadicSqrtThree.apply_sqrtThree_of_ne_one h₁, neg_neg]
    exact hneg_ne ((TriadicSqrtThree.apply_sqrtThree_of_ne_one h12).symm.trans hR)
  exact
    { toFun := fun σ ↦ if σ = 1 then 1 else negLinearEquiv
      map_one' := by simp
      map_mul' := fun σ₁ σ₂ ↦ by
        by_cases h₁ : σ₁ = 1 <;> by_cases h₂ : σ₂ = 1
        · simp [h₁, h₂]
        · simp [h₁, h₂]
        · simp [h₁, h₂]
        · simp only [h₁, h₂, hmul_ne σ₁ σ₂ h₁ h₂, ↓reduceIte]
          ext v i; simp [negLinearEquiv] }
private theorem triadicSignHom_comm_rotFour
    (σ : TriadicSqrtThree ≃ₐ[ℚ_[3]] TriadicSqrtThree) :
    Commute (triadicSignHom σ) rotFourLin := by
  classical
  change (if σ = 1 then 1 else negLinearEquiv) * rotFourLin =
    rotFourLin * (if σ = 1 then 1 else negLinearEquiv)
  split_ifs
  · simp
  · ext v i; fin_cases i <;> simp [negLinearEquiv, rotFourLin, mkEquiv2]
/-- Genuine ramified irreducible 2-dimensional Weil–Deligne representation of `W_{ℚ_3}` over
`ℚ`, twisting an unramified order-4 rotation by the totally ramified quadratic character of
`ℚ₃(√3) / ℚ₃`. -/
def triadicWeilRep : WDRep ℚ (localWeilNormChar ℚ_[3] ℚ) (Fin 2 → ℚ) where
  rho :=
    { toFun := fun w ↦ triadicSignHom (wr3 w) * rotFourLin ^ (weilDegree ℚ_[3] w).toAdd
      map_one' := by simp
      map_mul' := fun w₁ w₂ ↦ by
        simp only [map_mul, toAdd_mul, zpow_add]
        have hcomm := (triadicSignHom_comm_rotFour (wr3 w₂)).symm.zpow_left
          (weilDegree ℚ_[3] w₁).toAdd
        rw [mul_assoc (triadicSignHom (wr3 w₁)), ← mul_assoc (triadicSignHom (wr3 w₂)),
          ← hcomm.eq]; group }
  monodromy := 0
  comm_monodromy _ := by simp
  nilpotent_monodromy := IsNilpotent.zero
private theorem multiplicity_three_nine : multiplicity 3 9 = 2 := by
  simpa [show (9 : ℕ) = 3 ^ 2 by rfl] using Nat.multiplicity_prime_pow (p := 3) 2
/-- **Closed `0`-binder `CarayolSaitoCompat` ground realization on `WeilGroup ℚ_[3]`**: inhabits
`CarayolSaitoCompat` on `W_{ℚ_3}` via `triadicWeilRep` (`p = 3, N = 9, k = 2`) and certifies full
local–global transfer and finite Galois base-change trivialization. -/
theorem carayolSaito_p3_realization :
    let f : SupercuspidalNewformAtP ℚ :=
      ⟨3, Nat.prime_three, 9, 2, le_rfl, by rw [multiplicity_three_nine], 1, 0, rfl⟩
    Nonempty (CarayolSaitoCompat f triadicWeilRep triadicWeilRep) ∧
    WDRep.IsIrreducible triadicWeilRep ∧ triadicWeilRep.monodromy = 0 ∧
    (∀ Φ : WeilGroup ℚ_[3],
      triadicWeilRep.localEulerPoly (localWeilInertiaSubgroup ℚ_[3]) Φ = 1) ∧
    Finite ((triadicWeilRep.rho.comp (inertiaToWeil ℚ_[3])).range) := by
  let f : SupercuspidalNewformAtP ℚ :=
    ⟨3, Nat.prime_three, 9, 2, le_rfl, by rw [multiplicity_three_nine], 1, 0, rfl⟩
  have hirr : WDRep.IsIrreducible triadicWeilRep := by
    obtain ⟨w₀, hw₀⟩ := surjective_weilDegree ℚ_[3] (Multiplicative.ofAdd 1)
    refine isIrreducible_of_no_rat_eigenvec triadicWeilRep w₀ fun lam v hv h ↦ ?_
    have hrho : triadicWeilRep.rho w₀ = triadicSignHom (wr3 w₀) * rotFourLin := by
      change triadicSignHom (wr3 w₀) * rotFourLin ^ (weilDegree ℚ_[3] w₀).toAdd = _
      rw [hw₀, toAdd_ofAdd, zpow_one]
    rw [hrho] at h
    by_cases hw1 : wr3 w₀ = 1
    · rw [hw1, map_one, one_mul] at h; exact rotFourLin_no_eigenvec lam v hv h
    · have hsign : triadicSignHom (wr3 w₀) = negLinearEquiv := by
        classical change (if wr3 w₀ = 1 then 1 else negLinearEquiv) = _; simp [hw1]
      rw [hsign] at h
      exact rotFourLin_no_eigenvec (-lam) v hv (by
        ext i; have hi := congr_fun h i
        simp only [mul_apply_eq_comp, negLinearEquiv, LinearEquiv.neg_apply, Pi.neg_apply,
          Pi.smul_apply, smul_eq_mul] at hi ⊢; linarith)
  have hopen : WDRep.HasOpenInertiaKernel ℚ_[3] triadicWeilRep := by
    refine ⟨(absoluteGaloisGroupExtend ℚ_[3] TriadicSqrtThree
      triadicSqrtThreeEmb).range.subgroupOf (inertiaSubgroup ℚ_[3]),
      (isOpen_range_absoluteGaloisGroupExtend ℚ_[3] TriadicSqrtThree
        triadicSqrtThreeEmb).preimage continuous_subtype_val, fun u hu ↦ ?_⟩
    have hdeg : weilDegree ℚ_[3] (inertiaToWeil ℚ_[3] u) = 1 := by
      change inertiaToWeil ℚ_[3] u ∈ (weilDegree ℚ_[3]).ker
      rw [ker_weilDegree, ← range_inertiaToWeil]; exact ⟨u, rfl⟩
    have hwr : wr3 (inertiaToWeil ℚ_[3] u) = 1 := by
      have hmem : inertiaToWeil ℚ_[3] u ∈
          (weilTransfer ℚ_[3] TriadicSqrtThree triadicSqrtThreeEmb).range := by
        rw [range_weilTransfer, Subgroup.mem_comap, weilToAbsolute_inertiaToWeil]; exact hu
      rwa [range_weilTransfer_eq_ker_weilRestrict] at hmem
    change triadicSignHom (wr3 (inertiaToWeil ℚ_[3] u)) *
      rotFourLin ^ (weilDegree ℚ_[3] (inertiaToWeil ℚ_[3] u)).toAdd = 1
    rw [hwr, hdeg, map_one, toAdd_one, zpow_zero, mul_one]
  have hram : ∃ i ∈ localWeilInertiaSubgroup ℚ_[3], triadicWeilRep.rho i ≠ 1 := by
    have _ : Nontrivial (TriadicSqrtThree ≃ₐ[ℚ_[3]] TriadicSqrtThree) :=
      Finite.one_lt_card_iff_nontrivial.mp (by
        rw [IsGalois.card_aut_eq_finrank ℚ_[3] TriadicSqrtThree,
          TriadicSqrtThree.finrank_eq_two]; norm_num)
    obtain ⟨σ₀, hσ₀_ne⟩ :=
      exists_ne (1 : TriadicSqrtThree ≃ₐ[ℚ_[3]] TriadicSqrtThree)
    obtain ⟨w, hw⟩ := surjective_weilRestrict ℚ_[3] TriadicSqrtThree triadicSqrtThreeEmb σ₀
    obtain ⟨w', hw'⟩ := surjective_weilDegree TriadicSqrtThree (weilDegree ℚ_[3] w)
    let i := w * (weilTransfer ℚ_[3] TriadicSqrtThree triadicSqrtThreeEmb w')⁻¹
    have hi_deg : weilDegree ℚ_[3] i = 1 := by
      simp [i, weilDegree_weilTransfer, TriadicSqrtThree.inertiaDegree_eq_one, hw']
    have hi_wr : wr3 i = σ₀ := by
      have htr : wr3 (weilTransfer ℚ_[3] TriadicSqrtThree triadicSqrtThreeEmb w') = 1 := by
        change weilRestrict _ _ _ _ = 1
        rw [← MonoidHom.mem_ker, ← range_weilTransfer_eq_ker_weilRestrict]; exact ⟨w', rfl⟩
      change wr3 (w * (weilTransfer ℚ_[3] TriadicSqrtThree triadicSqrtThreeEmb w')⁻¹) = σ₀
      rw [map_mul, map_inv, htr, inv_one, mul_one]; exact hw
    refine ⟨i, hi_deg, fun h1 ↦ ?_⟩
    have hneg : triadicWeilRep.rho i = negLinearEquiv := by
      classical
      change triadicSignHom (wr3 i) * rotFourLin ^ (weilDegree ℚ_[3] i).toAdd = negLinearEquiv
      rw [hi_wr, hi_deg, toAdd_one, zpow_zero, mul_one]
      change (if σ₀ = 1 then 1 else negLinearEquiv) = _; simp [hσ₀_ne]
    have h0 := congr_fun (LinearEquiv.congr_fun (hneg.symm.trans h1) ![1, 0]) 0
    norm_num [negLinearEquiv] at h0
  have hcond : triadicWeilRep.wdArtinConductor
      (RamificationFiltration.tame (localWeilInertiaSubgroup ℚ_[3])) =
      (multiplicity f.prime f.level : ℚ) := by
    rw [WDRep.wdArtinConductor_eq_two_add_swan_of_isIrreducible_ramified hirr
      (Module.finrank_fin_fun ℚ) _ (localWeilInertiaSubgroup_le_ker_localWeilNormChar ℚ_[3] ℚ)
      hram _, WDRep.swanConductor_tame, add_zero]
    change (2 : ℚ) = (multiplicity 3 9 : ℚ); rw [multiplicity_three_nine]; norm_num
  let C : CarayolSaitoCompat f triadicWeilRep triadicWeilRep :=
    ⟨Module.finrank_fin_fun ℚ, hirr, hopen, hram, WDIso.refl _,
      RamificationFiltration.tame _, hcond⟩
  have hsyn := carayolSaito_localGlobal_compatibility f C
  exact ⟨⟨C⟩, hsyn.2.1, hsyn.2.2.1, fun Φ ↦ (hsyn.2.2.2.2.2.1 Φ).1,
    hsyn.2.2.2.2.2.2.2.2.1⟩
private theorem padic_no_root_X_sq_add_p (p : ℕ) [hp : Fact p.Prime] (lam : ℚ_[p]) :
    lam ^ 2 - 0 * lam + (p : ℚ_[p]) ≠ 0 := fun h ↦ by
  have hsq : lam ^ 2 = -(p : ℚ_[p]) := by linear_combination h
  have hlamne : lam ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow two_ne_zero] at hsq
    exact Nat.cast_ne_zero.mpr hp.out.ne_zero (neg_eq_zero.mp hsq.symm)
  let v := Padic.addValuation (p := p)
  have hL : v.intVal (lam ^ 2) = 2 * v.intVal lam := by
    simpa using v.intVal_pow_of_ne_zero hlamne 2
  have hR : v.intVal (-(p : ℚ_[p])) = 1 := by
    rw [AddValuation.intVal_def, v.map_neg, ← AddValuation.intVal_def]
    simpa [v] using (AddValuation.isUnramifiedPadicValuation_padic p).intVal_natCast
  have : (2 : ℤ) * v.intVal lam = 1 := by rw [← hL, hsq, hR]
  omega
private theorem crystalline_companion_padic_aux (p : ℕ) [Fact p.Prime] (t d : ℚ_[p])
    (hd : d ≠ 0) (k : ℕ) (hval : (Padic.addValuation (p := p)).intVal d = (k : ℤ) - 1)
    (hirr : ∀ lam : ℚ_[p], lam ^ 2 - t * lam + d ≠ 0) :
    let M := companionCrystallineModule p ℚ_[p] t d hd k
    M.monodromy = 0 ∧ M.newtonEndpoint (Padic.addValuation (p := p)) = (k : ℤ) - 1 ∧
    M.hodgeEndpoint = (k : ℤ) - 1 ∧ HasNoPhiInvariantLine M ∧
    M.IsWeaklyAdmissible (Padic.addValuation (p := p)) := by
  obtain ⟨hN, hno, hwa⟩ := isWeaklyAdmissible_companionCrystallineModule p ℚ_[p] t d hd k
    (Padic.addValuation (p := p)) hval hirr
  exact ⟨hN, by rw [newtonEndpoint_companionCrystallineModule, hval],
    hodgeEndpoint_companionCrystallineModule p ℚ_[p] t d hd k, hno, hwa⟩
/-- **Closed `0`-binder crystalline weak-admissibility realization at `p = 3, k = 2`**. -/
theorem crystalline_p3_wt2_weaklyAdmissible :
    let M := companionCrystallineModule 3 ℚ_[3] 0 3 (by norm_num) 2
    M.monodromy = 0 ∧ M.newtonEndpoint (Padic.addValuation (p := 3)) = 1 ∧
    M.hodgeEndpoint = 1 ∧ HasNoPhiInvariantLine M ∧
    M.IsWeaklyAdmissible (Padic.addValuation (p := 3)) := by
  simpa using crystalline_companion_padic_aux 3 0 3 (by norm_num) 2
    (by simpa using (AddValuation.isUnramifiedPadicValuation_padic 3).intVal_natCast)
    (padic_no_root_X_sq_add_p 3)
/-- **Closed `0`-binder crystalline weak-admissibility realization at `p = 3, k = 3`**. -/
theorem crystalline_p3_wt3_weaklyAdmissible :
    let M := companionCrystallineModule 3 ℚ_[3] 0 9 (by norm_num) 3
    M.monodromy = 0 ∧ M.newtonEndpoint (Padic.addValuation (p := 3)) = 2 ∧
    M.hodgeEndpoint = 2 ∧ HasNoPhiInvariantLine M ∧
    M.IsWeaklyAdmissible (Padic.addValuation (p := 3)) := by
  have hv9 : (Padic.addValuation (p := 3)).intVal (9 : ℚ_[3]) = 2 := by
    rw [show (9 : ℚ_[3]) = (3 : ℚ_[3]) ^ 2 by norm_num,
      (Padic.addValuation (p := 3)).intVal_pow_of_ne_zero (by norm_num)]
    simpa using (AddValuation.isUnramifiedPadicValuation_padic 3).intVal_natCast
  have hirr : ∀ lam : ℚ_[3], lam ^ 2 - 0 * lam + 9 ≠ 0 := fun lam h ↦
    Padic.not_isSquare_neg_one_of_mod_four_ne_one 3 (by decide) ⟨lam / 3, by
      have h3 : (3 : ℚ_[3]) ≠ 0 := by norm_num
      field_simp [h3]; linear_combination -h⟩
  simpa using crystalline_companion_padic_aux 3 0 9 (by norm_num) 3 (by simpa using hv9) hirr
/-- **Closed `0`-binder crystalline weak-admissibility realization at `p = 5, k = 2`**. -/
theorem crystalline_p5_wt2_weaklyAdmissible :
    let M := companionCrystallineModule 5 ℚ_[5] 0 5 (by norm_num) 2
    M.monodromy = 0 ∧ M.newtonEndpoint (Padic.addValuation (p := 5)) = 1 ∧
    M.hodgeEndpoint = 1 ∧ HasNoPhiInvariantLine M ∧
    M.IsWeaklyAdmissible (Padic.addValuation (p := 5)) := by
  simpa using crystalline_companion_padic_aux 5 0 5 (by norm_num) 2
    (by simpa using (AddValuation.isUnramifiedPadicValuation_padic 5).intVal_natCast)
    (padic_no_root_X_sq_add_p 5)
/-- **Closed `0`-binder crystalline weak-admissibility realization at `p = 5, k = 3`**. -/
theorem crystalline_p5_wt3_weaklyAdmissible :
    let M := companionCrystallineModule 5 ℚ_[5] (-5) 25 (by norm_num) 3
    M.monodromy = 0 ∧ M.newtonEndpoint (Padic.addValuation (p := 5)) = 2 ∧
    M.hodgeEndpoint = 2 ∧ HasNoPhiInvariantLine M ∧
    M.IsWeaklyAdmissible (Padic.addValuation (p := 5)) := by
  have hv25 : (Padic.addValuation (p := 5)).intVal (25 : ℚ_[5]) = 2 := by
    rw [show (25 : ℚ_[5]) = (5 : ℚ_[5]) ^ 2 by norm_num,
      (Padic.addValuation (p := 5)).intVal_pow_of_ne_zero (by norm_num)]
    simpa using (AddValuation.isUnramifiedPadicValuation_padic 5).intVal_natCast
  have hirr : ∀ lam : ℚ_[5], lam ^ 2 - (-5 : ℚ_[5]) * lam + 25 ≠ 0 := fun lam h ↦
    Padic.not_isSquare_neg_three ⟨(2 * lam + 5) / 5, by
      have h5 : (5 : ℚ_[5]) ≠ 0 := by norm_num
      field_simp [h5]; linear_combination -4 * h⟩
  simpa using crystalline_companion_padic_aux 5 (-5) 25 (by norm_num) 3 (by simpa using hv25) hirr
/-- **Concrete `p = 3` ramified local base-change field**: `ℚ₃(√3) / ℚ₃` is totally tamely
ramified of degree `2` (`e = 2`, `f = 1`) with solvable Galois group and no surjection to `A₅`. -/
theorem triadicSqrtThree_localBaseChange_realization :
    Module.finrank ℚ_[3] TriadicSqrtThree = 2 ∧
    ramificationIndex ℚ_[3] TriadicSqrtThree = 2 ∧
    inertiaDegree ℚ_[3] TriadicSqrtThree = 1 ∧
    Group.IsSolvable (TriadicSqrtThree ≃ₐ[ℚ_[3]] TriadicSqrtThree) ∧
    (∀ φ : (TriadicSqrtThree ≃ₐ[ℚ_[3]] TriadicSqrtThree) →* alternatingGroup (Fin 5),
      ¬ Function.Surjective φ) :=
  ⟨TriadicSqrtThree.finrank_eq_two, TriadicSqrtThree.ramificationIndex_eq_two,
   TriadicSqrtThree.inertiaDegree_eq_one, isSolvable_algEquiv ℚ_[3] TriadicSqrtThree,
   fun φ ↦ not_surjective_localGalois_alternatingFive ℚ_[3] φ⟩
/-- **Combined closed `0`-binder ground realization suite at `p = 3, 5` and `k = 2, 3`**:
jointly certifies the `W_{ℚ_3}` Carayol–Saito realization, tame dihedral `D₈` (`p = 3`) and
`D₆` (`p = 5`) models, local inertial-type obstructions (`A₄`, `S₄`), and all four `ℚ_[p]`
crystalline weak-admissibility models at `p = 3, 5`, `k = 2, 3`. -/
theorem supercuspidal_ground_realizations_p3_p5_k2_k3 :
    WDRep.IsIrreducible triadicWeilRep ∧ WDRep.IsIrreducible dihedralThreeWDRep ∧
    WDRep.IsIrreducible dihedralFiveWDRep ∧
    dihedralThreeWDRep.localEulerPoly (dihedralInertiaSubgroup 4) (dihedralFrob 4) = 1 ∧
    dihedralFiveWDRep.localEulerPoly (dihedralInertiaSubgroup 3) (dihedralFrob 3) = 1 ∧
    HasLocalInertiaStructure 2 (alternatingGroup (Fin 4)) ∧
    ¬ HasLocalInertiaStructure 3 (alternatingGroup (Fin 4)) ∧
    ¬ HasLocalInertiaStructure 5 (alternatingGroup (Fin 4)) ∧
    ¬ HasLocalInertiaStructure 3 (Equiv.Perm (Fin 4)) ∧
    ¬ HasLocalInertiaStructure 5 (Equiv.Perm (Fin 4)) ∧
    (companionCrystallineModule 3 ℚ_[3] 0 3 (by norm_num) 2).IsWeaklyAdmissible
      (Padic.addValuation (p := 3)) ∧
    (companionCrystallineModule 3 ℚ_[3] 0 9 (by norm_num) 3).IsWeaklyAdmissible
      (Padic.addValuation (p := 3)) ∧
    (companionCrystallineModule 5 ℚ_[5] 0 5 (by norm_num) 2).IsWeaklyAdmissible
      (Padic.addValuation (p := 5)) ∧
    (companionCrystallineModule 5 ℚ_[5] (-5) 25 (by norm_num) 3).IsWeaklyAdmissible
      (Padic.addValuation (p := 5)) :=
  ⟨carayolSaito_p3_realization.2.1, dihedral_p3_realization.1, dihedral_p5_realization.1,
   dihedral_p3_realization.2.2.2.1, dihedral_p5_realization.2.2.2.1,
   exists_twoGroup_cyclicQuot_alternatingFour,
   not_hasLocalInertiaStructure_alternatingFour_of_odd (p := 3) (by decide),
   not_hasLocalInertiaStructure_alternatingFour_of_odd (p := 5) (by decide),
   not_hasLocalInertiaStructure_permFour 3, not_hasLocalInertiaStructure_permFour 5,
   crystalline_p3_wt2_weaklyAdmissible.2.2.2.2, crystalline_p3_wt3_weaklyAdmissible.2.2.2.2,
   crystalline_p5_wt2_weaklyAdmissible.2.2.2.2, crystalline_p5_wt3_weaklyAdmissible.2.2.2.2⟩

end ConcreteRealizations

end PaperLib.NumberTheory.EulerSystems.Kato.BadPrimeCurves
