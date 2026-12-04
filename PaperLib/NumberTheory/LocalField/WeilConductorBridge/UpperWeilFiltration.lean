/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.EulerSystems.Kato.BadPrimeCurves.RamifiedPrincipalSeriesModel
public import PaperLib.NumberTheory.EulerSystems.Kato.BadPrimeCurves.SupercuspidalBaseChangeModel
public import PaperLib.NumberTheory.LocalField.ArtinConductor
public import PaperLib.NumberTheory.LocalField.CyclotomicRamification
public import TauCeti.NumberTheory.ClassFieldTheory.Local.UnitFiltration
public import TauCeti.NumberTheory.LocalField.Different.Hilbert
public import TauCeti.NumberTheory.LocalField.Herbrand.AbsoluteFiltration
public import TauCeti.NumberTheory.LocalField.Herbrand.Tower
public import TauCeti.NumberTheory.LocalField.Herbrand.Unramified
public import TauCeti.NumberTheory.LocalField.Herbrand.UpperQuotient

import all PaperLib.NumberTheory.EulerSystems.Kato.BadPrimeCurves.SupercuspidalBaseChangeModel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.ClassFieldTheory.Local.Conductor.UpperNumbering
import TauCeti.NumberTheory.LocalField.Different.Tower
import TauCeti.NumberTheory.LocalField.Discriminant.Conductor
import TauCeti.NumberTheory.LocalField.Discriminant.Tower
import TauCeti.NumberTheory.LocalField.TamelyRamified.Basic

/-!
# Canonical Upper-Numbering Ramification Filtration & Artin–Swan Conductor on the Local Weil Group

Under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`, zero custom axioms or
megatheorems), this module bridges `PaperLib.NumberTheory.LocalField.ArtinConductor`,
`TauCeti.NumberTheory.LocalField.Herbrand.*`, and local class field theory onto `WeilGroup K` and
smooth Weil–Deligne representations `WDRep E ν V`:

1. **Canonical Upper-Numbering Ramification Filtration & Tower Compatibility**:
   `weilUpperRamificationGroup K v` ($W_K^v := G_K^v \cap W_K$), `weilWildInertia K` ($P_K$),
   `weilRestrictNormal K L`, finite-level surjectivity
   (`map_weilRestrictNormal_weilUpperRamificationGroup`), Herbrand tower transitivity
   (`herbrand_tower_compat`, `upperRamification_tower_quotient`), unramified triviality,
   Hilbert's different formula, and local CFT upper-filtration reciprocity
   (`map_localWeilArtinEquiv_unitFiltration`, `unitCharConductorExp_eq_sInf_weilUpper`).
2. **Canonical `ℕ`-Valued Artin & Swan Conductors on `WDRep`**:
   `canonicalWeilRamificationFiltration K L`, `canonicalSwanConductor`,
   `canonicalInertiaArtinConductor`, `canonicalWDArtinConductor` with splitting-field independence
   (`swanConductor_canonicalFiltration_indep`), Galois compatibility, `WDIso` invariance,
   direct-sum and short-exact additivity, and exact unramified / tame criteria.
3. **Exact Conductor Formulas**:
   smooth characters ($a = c(\chi)$, $\mathrm{sw} = \max(c(\chi) - 1, 0)$), principal series
   ($a = c(\chi_1) + c(\chi_2)$), Steinberg `Sp(2) ⊗ χ` ($a = 1$ unramified, $2c(\chi)$ ramified),
   tower induction (`artinConductor_indFDRep_discriminant_tower`), and prime-level cyclotomic
   ramification (`cyclotomic_prime_tame_char_conductor`).
-/

public section
noncomputable section

open CategoryTheory IntermediateField LocalFieldsRamification Module Submodule
open TauCeti TauCeti.ClassFieldTheory TauCeti.LocalFieldsRamification ValuativeRel
open PaperLib.NumberTheory.GaloisRepresentation.WeilDeligneRep
open PaperLib.NumberTheory.EulerSystems.Kato.BadPrimeCurves
  hiding localWeilNormChar coe_localWeilNormChar localWeilInertiaSubgroup
open scoped Topology

namespace PaperLib.NumberTheory.LocalField.WeilConductorBridge

/-! ### 1. Canonical Upper-Numbering Ramification Filtration on `WeilGroup K` -/

section WeilUpperFiltration

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- Canonical upper-numbering ramification subgroup $W_K^v := G_K^v \cap W_K$ of `WeilGroup K`. -/
def weilUpperRamificationGroup (v : RamificationIndexDomain) : Subgroup (WeilGroup K) :=
  (localAbsoluteUpperRamificationGroup K v).comap (weilToAbsolute K)
/-- Membership in `weilUpperRamificationGroup K v`. -/
@[simp, grind =] theorem mem_weilUpperRamificationGroup_iff {v : RamificationIndexDomain}
    {w : WeilGroup K} :
    w ∈ weilUpperRamificationGroup K v ↔
      weilToAbsolute K w ∈ localAbsoluteUpperRamificationGroup K v := Iff.rfl
/-- Every upper ramification subgroup $W_K^v$ is normal in `WeilGroup K`. -/
instance instNormalWeilUpperRamificationGroup (v : RamificationIndexDomain) :
    (weilUpperRamificationGroup K v).Normal :=
  (localAbsoluteUpperRamificationGroup_normal K v).comap (weilToAbsolute K)
/-- Antitonicity of the canonical upper-numbering filtration on `WeilGroup K`. -/
theorem weilUpperRamificationGroup_antitone : Antitone (weilUpperRamificationGroup K) :=
  fun _ _ hvw _ hw ↦ localAbsoluteUpperRamificationGroup_antitone K hvw hw
/-- The wild inertia subgroup $P_K := G_K^+ \cap W_K$ inside `WeilGroup K`. -/
def weilWildInertia : Subgroup (WeilGroup K) :=
  (wildInertiaSubgroup K).comap (weilToAbsolute K)
/-- Membership characterization for `weilWildInertia K`. -/
@[simp, grind =] theorem mem_weilWildInertia_iff {w : WeilGroup K} :
    w ∈ weilWildInertia K ↔ weilToAbsolute K w ∈ wildInertiaSubgroup K := Iff.rfl
/-- `weilWildInertia K` is normal in `WeilGroup K`. -/
instance instNormalWeilWildInertia : (weilWildInertia K).Normal :=
  (inferInstance : (wildInertiaSubgroup K).Normal).comap (weilToAbsolute K)
/-- Restriction from `WeilGroup K` to a normal intermediate field `L` of `AlgebraicClosure K / K`.
-/
def weilRestrictNormal (L : IntermediateField K (AlgebraicClosure K)) [Normal K L] :
    WeilGroup K →* (L ≃ₐ[K] L) :=
  (AlgEquiv.restrictNormalHom L).comp (weilToAbsolute K)
/-- Evaluation of `weilRestrictNormal`. -/
@[simp, grind =] theorem weilRestrictNormal_apply (L : IntermediateField K (AlgebraicClosure K))
    [Normal K L] (w : WeilGroup K) :
    weilRestrictNormal K L w = AlgEquiv.restrictNormal (weilToAbsolute K w) L := (rfl)
/-- At $v = -1$, $W_K^{-1} = \top$. -/
@[simp] theorem weilUpperRamificationGroup_neg_one :
    weilUpperRamificationGroup K ⟨-1, le_rfl⟩ = ⊤ := by
  ext w; simp [localAbsoluteUpperRamificationGroup_neg_one]
/-- At $v = 0$, $W_K^0 = I_K$. -/
@[simp] theorem weilUpperRamificationGroup_zero :
    weilUpperRamificationGroup K ⟨0, by norm_num⟩ = weilInertia K := by
  rw [weilUpperRamificationGroup, localAbsoluteUpperRamificationGroup_zero,
    weilInertia_eq_comap_inertiaSubgroup]
/-- For every $v \ge 0$, $W_K^v \le I_K$. -/
theorem weilUpperRamificationGroup_le_weilInertia {v : RamificationIndexDomain} (hv : 0 ≤ (v : ℝ)) :
    weilUpperRamificationGroup K v ≤ weilInertia K :=
  (weilUpperRamificationGroup_zero K) ▸
    weilUpperRamificationGroup_antitone K (Subtype.mk_le_mk.2 hv)
/-- For every $v > 0$, $W_K^v \le P_K$. -/
theorem weilUpperRamificationGroup_le_weilWildInertia {v : RamificationIndexDomain}
    (hv : 0 < (v : ℝ)) : weilUpperRamificationGroup K v ≤ weilWildInertia K :=
  fun _ hw ↦ localAbsoluteUpperRamificationGroup_le_wildInertiaSubgroup K hv hw
/-- Wild inertia lies inside inertia: $P_K \le I_K$. -/
theorem weilWildInertia_le_weilInertia : weilWildInertia K ≤ weilInertia K := by
  rw [weilWildInertia, weilInertia_eq_comap_inertiaSubgroup]
  exact Subgroup.comap_mono (wildInertiaSubgroup_le_inertiaSubgroup K)
/-- For every $v \ge 0$, `weilToAbsolute K` maps $W_K^v$ onto $G_K^v$. -/
@[simp] theorem map_weilToAbsolute_weilUpperRamificationGroup {v : RamificationIndexDomain}
    (hv : 0 ≤ (v : ℝ)) :
    (weilUpperRamificationGroup K v).map (weilToAbsolute K) =
      localAbsoluteUpperRamificationGroup K v := by
  rw [weilUpperRamificationGroup, Subgroup.map_comap_eq, range_weilToAbsolute]
  exact inf_eq_right.mpr <| (localAbsoluteUpperRamificationGroup_le_inertiaSubgroup K hv).trans
    (inertiaSubgroup_le_localWeilGroup K)
/-- `weilToAbsolute K` maps `weilWildInertia K` onto `wildInertiaSubgroup K`. -/
@[simp] theorem map_weilToAbsolute_weilWildInertia :
    (weilWildInertia K).map (weilToAbsolute K) = wildInertiaSubgroup K := by
  rw [weilWildInertia, Subgroup.map_comap_eq, range_weilToAbsolute]
  exact inf_eq_right.mpr <| (wildInertiaSubgroup_le_inertiaSubgroup K).trans
    (inertiaSubgroup_le_localWeilGroup K)

private lemma map_weilRestrictNormal_eq (L : IntermediateField K (AlgebraicClosure K)) [Normal K L]
    (H : Subgroup (WeilGroup K)) :
    H.map (weilRestrictNormal K L) = (H.map (weilToAbsolute K)).map
      (AlgEquiv.restrictNormalHom L : Field.absoluteGaloisGroup K →* (L ≃ₐ[K] L)) := by
  ext τ; simp only [Subgroup.mem_map, weilRestrictNormal_apply]
  exact ⟨fun ⟨w, hw, h⟩ ↦ ⟨weilToAbsolute K w, ⟨w, hw, rfl⟩, h⟩,
    fun ⟨_, ⟨w, hw, rfl⟩, h⟩ ↦ ⟨w, hw, h⟩⟩
/-- **Surjectivity onto finite Galois upper ramification groups**: for every finite Galois `L / K`
and every $v \ge 0$, `weilRestrictNormal K L` maps $W_K^v$ onto `upperRamificationGroup K L v`. -/
@[simp] theorem map_weilRestrictNormal_weilUpperRamificationGroup
    (L : IntermediateField K (AlgebraicClosure K)) [Module.Finite K L] [IsGalois K L]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [ValuativeExtension K L]
    {v : RamificationIndexDomain} (hv : 0 ≤ (v : ℝ)) :
    (weilUpperRamificationGroup K v).map (weilRestrictNormal K L) =
      upperRamificationGroup K L v := by
  rw [map_weilRestrictNormal_eq, map_weilToAbsolute_weilUpperRamificationGroup K hv,
    map_restrictNormalHom_localAbsoluteUpperRamificationGroup L v]
/-- Surjectivity of `weilRestrictNormal K L` on `weilInertia K` onto `G_0(L/K)`. -/
@[simp] theorem map_weilRestrictNormal_weilInertia
    (L : IntermediateField K (AlgebraicClosure K)) [Module.Finite K L] [IsGalois K L]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [ValuativeExtension K L] :
    (weilInertia K).map (weilRestrictNormal K L) = lowerRamificationGroup K L 0 := by
  rw [← weilUpperRamificationGroup_zero K,
    map_weilRestrictNormal_weilUpperRamificationGroup K L le_rfl]
  simpa [psiNat_zero] using upperRamificationGroup_natCast K L 0
/-- Surjectivity of `weilRestrictNormal K L` on `weilWildInertia K` onto `G_1(L/K)`. -/
@[simp] theorem map_weilRestrictNormal_weilWildInertia
    (L : IntermediateField K (AlgebraicClosure K)) [Module.Finite K L] [IsGalois K L]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [ValuativeExtension K L] :
    (weilWildInertia K).map (weilRestrictNormal K L) = lowerRamificationGroup K L 1 := by
  rw [map_weilRestrictNormal_eq, map_weilToAbsolute_weilWildInertia K]
  refine le_antisymm (fun _ ⟨_, hσ, h⟩ ↦ h ▸ restrictNormal_mem_lowerRamificationGroup_one L hσ) ?_
  intro τ hτ; set vL : RamificationIndexDomain := herbrand K L ⟨1, by norm_num⟩
  have hvL : 0 < (vL : ℝ) := by
    have h0 := herbrand_of_coe_le_zero K L (u := ⟨0, by norm_num⟩) le_rfl
    have hlt := herbrand_strictMono K L (a := ⟨0, by norm_num⟩) (b := ⟨1, by norm_num⟩)
      (by norm_num : (0 : ℝ) < 1)
    rwa [h0] at hlt
  have hτ' : τ ∈ upperRamificationGroup K L vL := by
    rw [upperRamificationGroup_herbrand]
    have h1' : (⟨1, by norm_num⟩ : RamificationIndexDomain) = ⟨((1 : ℤ) : ℝ), by norm_num⟩ :=
      Subtype.ext Int.cast_one.symm
    rwa [h1', lowerRamificationGroupReal_intCast]
  obtain ⟨σ, hσ, rfl⟩ := exists_mem_localAbsoluteUpperRamificationGroup_restrictNormal_eq L hτ'
  exact ⟨σ, localAbsoluteUpperRamificationGroup_le_wildInertiaSubgroup K hvL hσ, rfl⟩
/-- The intersection of `W_K^n` over all $n \in \mathbb{N}$ is trivial. -/
@[simp] theorem iInf_natCast_weilUpperRamificationGroup :
    (⨅ n : ℕ, weilUpperRamificationGroup K ⟨n, Nat.cast_mem_ramificationIndexDomain n⟩) = ⊥ := by
  rw [eq_bot_iff]; intro w hw; rw [Subgroup.mem_bot]; apply injective_weilToAbsolute K; rw [map_one]
  have hmem : weilToAbsolute K w ∈
      ⨅ n : ℕ, localAbsoluteUpperRamificationGroup K ⟨n, Nat.cast_mem_ramificationIndexDomain n⟩ :=
    Subgroup.mem_iInf.2 fun n ↦ Subgroup.mem_iInf.1 hw n
  rwa [iInf_natCast_localAbsoluteUpperRamificationGroup K, Subgroup.mem_bot] at hmem
/-- The intersection of `W_K^v` over all $v \in [-1, \infty)$ is trivial. -/
@[simp] theorem iInf_weilUpperRamificationGroup :
    (⨅ v : RamificationIndexDomain, weilUpperRamificationGroup K v) = ⊥ := by
  rw [eq_bot_iff]; intro w hw
  rw [← iInf_natCast_weilUpperRamificationGroup K, Subgroup.mem_iInf]
  exact fun n ↦ Subgroup.mem_iInf.1 hw ⟨n, Nat.cast_mem_ramificationIndexDomain n⟩
end WeilUpperFiltration
/-! ### 2. Tower Compatibility of Upper Ramification, Herbrand Functions & Hilbert's Different -/
section TowerCompatibility

variable (K L M : Type*)
  [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Field M] [ValuativeRel M] [TopologicalSpace M] [IsNonarchimedeanLocalField M]
  [Algebra K L] [ValuativeExtension K L] [Module.Finite K L]
  [Algebra L M] [ValuativeExtension L M] [Module.Finite L M]
  [Algebra K M] [ValuativeExtension K M] [IsScalarTower K L M]

/-- **Herbrand & Inverse-Herbrand Tower Transitivity** ($\varphi_{M/K} = \varphi_{L/K} \circ
\varphi_{M/L}$, $\psi_{M/K} = \psi_{M/L} \circ \psi_{L/K}$, and $\psi_{\mathbb{N}}$). -/
theorem herbrand_tower_compat [IsGalois K L] [IsGalois K M] :
    let _ : Module.Finite K M := Module.Finite.trans L M
    have _ : IsGalois L M := IsGalois.tower_top_of_isGalois K L M
    herbrandOrderIso K M = (herbrandOrderIso L M).trans (herbrandOrderIso K L) ∧
    (herbrandOrderIso K M).symm =
      (herbrandOrderIso K L).symm.trans (herbrandOrderIso L M).symm ∧
    psiNat K M = psiNat L M ∘ psiNat K L :=
  ⟨herbrand_tower K L M, inverseHerbrand_tower K L M, psiNat_tower K L M⟩
/-- **Tower quotient compatibility of the upper-numbering filtration**. -/
theorem upperRamification_tower_quotient [IsGalois K L] [IsGalois K M]
    (v : RamificationIndexDomain) :
    let _ : Module.Finite K M := Module.Finite.trans L M
    have _ : IsGalois L M := IsGalois.tower_top_of_isGalois K L M
    (upperRamificationGroup K M v).map (AlgEquiv.restrictNormalHom L) =
        upperRamificationGroup K L v ∧
    (upperRamificationGroup K M v).comap (AlgEquiv.restrictScalarsHom (S := L) K) =
        upperRamificationGroup L M (inverseHerbrand K L v) :=
  ⟨map_restrictNormalHom_upperRamificationGroup K L M v,
    comap_restrictScalarsHom_upperRamificationGroup K L M v⟩
/-- **Unramified triviality**: if $L/K$ is unramified, then $\mathrm{Gal}(L/K)^v = \bot$ ($v \ge 0$)
and $\varphi_{L/K} = \psi_{L/K} = \mathrm{id}$. -/
theorem upperRamification_unramified_eq_bot [IsGalois K L] [IsUnramified K L]
    (v : RamificationIndexDomain) (hv : 0 ≤ (v : ℝ)) :
    upperRamificationGroup K L v = ⊥ ∧ herbrand K L v = v ∧ inverseHerbrand K L v = v :=
  ⟨upperRamificationGroup_eq_bot_of_isUnramified K L hv,
    herbrand_of_isUnramified K L v, inverseHerbrand_of_isUnramified K L v⟩
/-- **Hilbert's different formula**: $d(L/K) = \sum_{i < N} (\#G_i(L/K) - 1)$ when $G_N = \bot$,
and $v_K(\mathfrak{d}_{L/K}) = f(L/K) \cdot d(L/K)$. -/
theorem differentExponent_hilbert_sum [IsGalois K L] {N : ℕ}
    (hN : lowerRamificationGroup K L N = ⊥) :
    differentExponent K L =
      ∑ i ∈ Finset.range N, (Nat.card (lowerRamificationGroup K L i) - 1) ∧
    discriminantExponent K L = inertiaDegree K L * differentExponent K L :=
  ⟨differentExponent_eq_sum_range_lowerRamificationGroup K L hN,
    discriminantExponent_eq_inertiaDegree_mul_differentExponent K L⟩
end TowerCompatibility
/-! ### 3. Local CFT Upper-Filtration Reciprocity on `WeilGroup K` -/
section WeilReciprocityUpper
variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [CharZero K]
/-- **Exact Local CFT Upper-Filtration Reciprocity on `WeilGroup K`**: `localWeilArtinEquiv K`
carries $U(K, n)$ onto the image of $W_K^n$ in $W_K^{\mathrm{ab}}$. -/
theorem map_localWeilArtinEquiv_unitFiltration (n : ℕ) :
    (unitFiltration K n).map (localWeilArtinEquiv K).toMonoidHom =
      (weilUpperRamificationGroup K ⟨n, Nat.cast_mem_ramificationIndexDomain n⟩).map
        (QuotientGroup.mk' (commutator (WeilGroup K)).topologicalClosure) := by
  apply Subgroup.map_injective (f := (weilToAbsoluteAbelianization K).toMonoidHom)
    (injective_weilToAbsoluteAbelianization K)
  rw [Subgroup.map_map, Subgroup.map_map]
  have hL : (weilToAbsoluteAbelianization K).toMonoidHom.comp
      (localWeilArtinEquiv K).toMonoidHom = artinMap K := by
    ext x; change weilToAbsoluteAbelianization K (localWeilArtinEquiv K x) = artinMap K x
    rw [localWeilArtinEquiv_apply, weilToAbsoluteAbelianization_weilArtinMap]
  have hR : (weilToAbsoluteAbelianization K).toMonoidHom.comp
      (QuotientGroup.mk' (commutator (WeilGroup K)).topologicalClosure) =
      (QuotientGroup.mk' (commutator (Field.absoluteGaloisGroup K)).topologicalClosure).comp
        (weilToAbsolute K) := by ext w; exact weilToAbsoluteAbelianization_mk K w
  rw [hL, hR, ← Subgroup.map_map,
    map_weilToAbsolute_weilUpperRamificationGroup K (Nat.cast_nonneg n),
    map_artinMap_unitFiltration_eq_upper K n]
/-- **Exact Character Ramification Dictionary**: `weilCharOfUnitChar K χ` kills $W_K^n$ iff $\chi$
kills $U(K, n)$. -/
theorem weilUpperRamificationGroup_le_ker_weilCharOfUnitChar_iff {E : Type*} [Field E]
    (χ : Kˣ →* Eˣ) (n : ℕ) :
    weilUpperRamificationGroup K ⟨n, Nat.cast_mem_ramificationIndexDomain n⟩ ≤
        (weilCharOfUnitChar K χ).ker ↔ unitFiltration K n ≤ χ.ker := by
  have hmap := map_localWeilArtinEquiv_unitFiltration K n
  constructor
  · intro hW x hx
    have hx_mem : localWeilArtinEquiv K x ∈
        (weilUpperRamificationGroup K ⟨n, Nat.cast_mem_ramificationIndexDomain n⟩).map
          (QuotientGroup.mk' (commutator (WeilGroup K)).topologicalClosure) :=
      hmap ▸ ⟨x, hx, rfl⟩
    obtain ⟨w, hw, hwx⟩ := hx_mem
    have h1 : weilCharOfUnitChar K χ w = 1 := hW hw
    rwa [weilCharOfUnitChar_apply_of_mk_eq K χ hwx] at h1
  · intro hU w hw
    have hw_mem : (QuotientGroup.mk w : TopologicalAbelianization (WeilGroup K)) ∈
        (unitFiltration K n).map (localWeilArtinEquiv K).toMonoidHom := hmap.symm ▸ ⟨w, hw, rfl⟩
    obtain ⟨x, hx, hxw⟩ := hw_mem
    rw [MonoidHom.mem_ker, weilCharOfUnitChar_apply_of_mk_eq K χ hxw.symm]; exact hU hx
/-- **Exact Upper-Filtration Conductor Formula for Rank-1 Smooth Characters**:
$c(\chi) = \inf \{n \in \mathbb{N} \mid W_K^n \le \ker(\mathrm{weilCharOfUnitChar}\, K\, \chi)\}$.
-/
theorem unitCharConductorExp_eq_sInf_weilUpper {E : Type*} [Field E] {χ : Kˣ →* Eˣ}
    (hχ : IsSmoothUnitChar K χ) :
    unitCharConductorExp K χ =
      sInf {n : ℕ | weilUpperRamificationGroup K ⟨n, Nat.cast_mem_ramificationIndexDomain n⟩ ≤
        (weilCharOfUnitChar K χ).ker} := by
  have hne : {n : ℕ | weilUpperRamificationGroup K ⟨n, Nat.cast_mem_ramificationIndexDomain n⟩ ≤
      (weilCharOfUnitChar K χ).ker}.Nonempty := by
    obtain ⟨n, hn⟩ := hχ
    exact ⟨n, (weilUpperRamificationGroup_le_ker_weilCharOfUnitChar_iff K χ n).mpr hn⟩
  refine eq_of_forall_ge_iff fun n ↦ ?_
  rw [unitCharConductorExp_le_iff K hχ,
    ← weilUpperRamificationGroup_le_ker_weilCharOfUnitChar_iff K χ n]
  exact ⟨fun h ↦ Nat.sInf_le h, fun h ↦ (weilUpperRamificationGroup_antitone K
    (Subtype.mk_le_mk.2 (Nat.cast_le.mpr h))).trans (Nat.sInf_mem hne)⟩
end WeilReciprocityUpper
/-! ### 4. Canonical `RamificationFiltration` & `ℕ`-Valued Artin–Swan Conductors on `WDRep` -/
section CanonicalConductors
variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
/-- Predicate that a finite Galois intermediate field `L` splits the inertia action of `R`. -/
@[expose] def IsInertiaSplittingField {E : Type*} [Field E] {ν : WeilGroup K →* Eˣ}
    {V : Type*} [AddCommGroup V] [Module E V] (R : WDRep E ν V)
    (L : IntermediateField K (AlgebraicClosure K)) [Normal K L] : Prop :=
  ∀ w ∈ weilInertia K, weilRestrictNormal K L w = 1 → R.rho w = 1
/-- Unfolding lemma for `IsInertiaSplittingField`. -/
theorem isInertiaSplittingField_iff {E : Type*} [Field E] {ν : WeilGroup K →* Eˣ}
    {V : Type*} [AddCommGroup V] [Module E V] (R : WDRep E ν V)
    (L : IntermediateField K (AlgebraicClosure K)) [Normal K L] :
    IsInertiaSplittingField K R L ↔
      ∀ w ∈ weilInertia K, weilRestrictNormal K L w = 1 → R.rho w = 1 := Iff.rfl
/-- Every Weil–Deligne representation with an open inertia kernel admits a finite Galois
inertia-splitting field `L` inside `AlgebraicClosure K`. -/
theorem exists_isInertiaSplittingField_of_hasOpenInertiaKernel {E : Type*} [Field E]
    {ν : WeilGroup K →* Eˣ} {V : Type*} [AddCommGroup V] [Module E V]
    {R : WDRep E ν V} (hopen : WDRep.HasOpenInertiaKernel K R) :
    ∃ (L : IntermediateField K (AlgebraicClosure K)) (_ : Module.Finite K L) (_ : IsGalois K L),
      IsInertiaSplittingField K R L := by
  obtain ⟨J, hJopen, hJker⟩ := hopen
  rw [isOpen_induced_iff] at hJopen; obtain ⟨U, hUopen, hUJ⟩ := hJopen
  have h1U : (1 : Field.absoluteGaloisGroup K) ∈ U := by
    have h1J : (1 : inertiaSubgroup K) ∈ (J : Set (inertiaSubgroup K)) := J.one_mem
    rwa [← hUJ] at h1J
  obtain ⟨E_f, hfinE, hnormE, hEU⟩ :=
    (krullTopology_mem_nhds_one_iff_of_normal K (AlgebraicClosure K) U).mp (hUopen.mem_nhds h1U)
  let L : IntermediateField K (AlgebraicClosure K) :=
    E_f ⊓ separableClosure K (AlgebraicClosure K)
  have _ : Module.Finite K E_f := hfinE; have _ : Normal K E_f := hnormE
  have hfinL : Module.Finite K L := Module.Finite.of_injective
    (IntermediateField.inclusion (inf_le_left : L ≤ E_f)).toLinearMap
    (IntermediateField.inclusion (inf_le_left : L ≤ E_f)).injective
  have _ : Algebra.IsSeparable K L := (le_separableClosure_iff K _ L).1 inf_le_right
  have _ : Normal K L := inferInstance
  refine ⟨L, hfinL, ⟨⟩, fun w hw hres ↦ ?_⟩
  have hwI : weilToAbsolute K w ∈ inertiaSubgroup K := by
    rwa [weilInertia_eq_comap_inertiaSubgroup] at hw
  have hfixL : weilToAbsolute K w ∈ L.fixingSubgroup := by
    rw [← L.restrictNormalHom_ker]; exact hres
  rw [IntermediateField.fixingSubgroup_inf_separableClosure] at hfixL
  let u : inertiaSubgroup K := ⟨weilToAbsolute K w, hwI⟩
  have huJ : u ∈ J := by rw [← SetLike.mem_coe, ← hUJ]; exact hEU hfixL
  rw [← injective_weilToAbsolute K (weilToAbsolute_inertiaToWeil u)]; exact hJker u huJ
/-- Monotonicity of `IsInertiaSplittingField`: any larger normal extension `M ≥ L` splits `R`. -/
theorem IsInertiaSplittingField.mono {E : Type*} [Field E] {ν : WeilGroup K →* Eˣ}
    {V : Type*} [AddCommGroup V] [Module E V] {R : WDRep E ν V}
    {L M : IntermediateField K (AlgebraicClosure K)} [Normal K L] [Normal K M]
    (hLM : L ≤ M) (hL : IsInertiaSplittingField K R L) : IsInertiaSplittingField K R M := by
  intro w hw hM; refine hL w hw (AlgEquiv.ext fun x ↦ Subtype.ext ?_)
  let σ : Gal(AlgebraicClosure K/K) := weilToAbsolute K w
  have h1 : (weilRestrictNormal K L w x : AlgebraicClosure K) = σ (x : AlgebraicClosure K) :=
    AlgEquiv.restrictNormal_commutes σ L x
  have h2 : (weilRestrictNormal K M w ⟨x.1, hLM x.2⟩ : AlgebraicClosure K) =
      σ (x : AlgebraicClosure K) := AlgEquiv.restrictNormal_commutes σ M ⟨x.1, hLM x.2⟩
  rw [hM, AlgEquiv.one_apply] at h2; exact h1.trans h2.symm
-- Local canonical local-field instances on finite intermediate fields of `AlgebraicClosure K / K`
-- scoped strictly to this section so zero orphan instances are exported.
section LocalIntermediateHelpers
/-- Local canonical valuation on a finite intermediate field of `AlgebraicClosure K / K`. -/
local instance instValuativeRelFinInter (L : IntermediateField K (AlgebraicClosure K))
    [Module.Finite K L] : ValuativeRel L :=
  finiteIntermediateFieldValuativeRel K (AlgebraicClosure K) L
/-- Local canonical topology on a finite intermediate field of `AlgebraicClosure K / K`. -/
local instance instTopFinInter (L : IntermediateField K (AlgebraicClosure K))
    [Module.Finite K L] : TopologicalSpace L :=
  finiteIntermediateFieldTopology K (AlgebraicClosure K) L
local instance instLocalFieldFinInter (L : IntermediateField K (AlgebraicClosure K))
    [Module.Finite K L] : IsNonarchimedeanLocalField L :=
  finiteIntermediateField_isNonarchimedeanLocalField K (AlgebraicClosure K) L
local instance instValExtFinInter (L : IntermediateField K (AlgebraicClosure K))
    [Module.Finite K L] : ValuativeExtension K L :=
  finiteIntermediateField_valuativeExtension K (AlgebraicClosure K) L
/-- Truncation depth $N_L \in \mathbb{N}$ at which `lowerRamificationGroup K L N_L = ⊥`. -/
@[expose] def lowerRamificationVanishingIndex (L : IntermediateField K (AlgebraicClosure K))
    [Module.Finite K L] : ℕ :=
  (exists_forall_lowerRamificationGroup_natCast_eq_bot K L).choose
private lemma lowerRamificationGroup_eq_bot_of_ge_vanishingIndex
    (L : IntermediateField K (AlgebraicClosure K)) [Module.Finite K L]
    {i : ℕ} (hi : lowerRamificationVanishingIndex K L ≤ i) : lowerRamificationGroup K L i = ⊥ :=
  (exists_forall_lowerRamificationGroup_natCast_eq_bot K L).choose_spec i hi
/-- The **canonical Serre–Herbrand ramification filtration** of a finite Galois `L / K` pulled back
to `weilInertia K`. -/
@[expose] def canonicalWeilRamificationFiltration (L : IntermediateField K (AlgebraicClosure K))
    [Module.Finite K L] [IsGalois K L] : RamificationFiltration (weilInertia K) where
  steps := (List.range (lowerRamificationVanishingIndex K L)).map fun i ↦
    ((lowerRamificationGroup K L (i + 1 : ℕ)).comap (weilRestrictNormal K L) ⊓ weilInertia K,
      (Nat.card (lowerRamificationGroup K L (i + 1 : ℕ)) : ℚ) /
        (Nat.card (lowerRamificationGroup K L 0) : ℚ))
  le_inertia := fun _ hp ↦ by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp; exact inf_le_right
  weight_nonneg := fun _ hp ↦ by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
private lemma list_range_map_sum_eq_finset_sum (n : ℕ) (f : ℕ → ℚ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with | zero => simp | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]
/-- Finite-sum expansion of `R.swanConductor (canonicalWeilRamificationFiltration K L)`. -/
theorem wdRep_swanConductor_canonicalFiltration_eq_sum {E : Type*} [Field E]
    {ν : WeilGroup K →* Eˣ} {V : Type*} [AddCommGroup V] [Module E V]
    (R : WDRep E ν V) (L : IntermediateField K (AlgebraicClosure K)) [Module.Finite K L]
    [IsGalois K L] :
    R.swanConductor (canonicalWeilRamificationFiltration K L) =
      ∑ i ∈ Finset.range (lowerRamificationVanishingIndex K L),
        ((Nat.card (lowerRamificationGroup K L (i + 1 : ℕ)) : ℚ) /
          (Nat.card (lowerRamificationGroup K L 0) : ℚ)) *
          (R.inertiaCodim ((lowerRamificationGroup K L (i + 1 : ℕ)).comap
            (weilRestrictNormal K L) ⊓ weilInertia K) : ℚ) := by
  change ((canonicalWeilRamificationFiltration K L).steps.map fun p ↦
    p.2 * (R.inertiaCodim p.1 : ℚ)).sum = _
  rw [canonicalWeilRamificationFiltration, List.map_map]
  exact list_range_map_sum_eq_finset_sum _ _
/-- The **maximal unramified subextension** $E_0(L/K) = L^{G_0(L/K)}$ of a finite Galois `L / K`. -/
@[expose] def maxUnramifiedSubfield (L : IntermediateField K (AlgebraicClosure K))
    [Module.Finite K L] : IntermediateField K (AlgebraicClosure K) :=
  IntermediateField.lift (IntermediateField.fixedField (lowerRamificationGroup K L 0))
/-- Inclusion $E_0(L/K) \le L$. -/
@[simp] theorem maxUnramifiedSubfield_le (L : IntermediateField K (AlgebraicClosure K))
    [Module.Finite K L] : maxUnramifiedSubfield K L ≤ L :=
  IntermediateField.lift_le _
local instance instFiniteMaxUnramified (L : IntermediateField K (AlgebraicClosure K))
    [Module.Finite K L] : Module.Finite K (maxUnramifiedSubfield K L) :=
  Module.Finite.equiv (IntermediateField.liftAlgEquiv (IntermediateField.fixedField
    (lowerRamificationGroup K L 0))).toLinearEquiv
local instance instGaloisMaxUnramified (L : IntermediateField K (AlgebraicClosure K))
    [Module.Finite K L] [IsGalois K L] : IsGalois K (maxUnramifiedSubfield K L) := by
  let E := IntermediateField.fixedField (lowerRamificationGroup K L 0)
  have _ : IsGalois K E := IsGalois.of_fixedField_normal_subgroup (lowerRamificationGroup K L 0)
  exact IsGalois.of_algEquiv (IntermediateField.liftAlgEquiv E)
/-- Local algebra structure of `L` over its maximal unramified subextension `E₀(L/K)`. -/
local instance instAlgebraMaxUnramified (L : IntermediateField K (AlgebraicClosure K))
    [Module.Finite K L] : Algebra (maxUnramifiedSubfield K L) L :=
  (IntermediateField.inclusion (maxUnramifiedSubfield_le K L)).toAlgebra
local instance instTowerMaxUnramified (L : IntermediateField K (AlgebraicClosure K))
    [Module.Finite K L] : IsScalarTower K (maxUnramifiedSubfield K L) L :=
  IsScalarTower.of_algHom (IntermediateField.inclusion (maxUnramifiedSubfield_le K L))
local instance instValExtMaxUnramified (L : IntermediateField K (AlgebraicClosure K))
    [Module.Finite K L] : ValuativeExtension (maxUnramifiedSubfield K L) L :=
  (IntermediateField.inclusion (maxUnramifiedSubfield_le K L)).valuativeExtension
local instance instFiniteMaxUnramifiedTop (L : IntermediateField K (AlgebraicClosure K))
    [Module.Finite K L] : Module.Finite (maxUnramifiedSubfield K L) L :=
  Module.Finite.of_restrictScalars_finite K (maxUnramifiedSubfield K L) L
local instance instGaloisMaxUnramifiedTop (L : IntermediateField K (AlgebraicClosure K))
    [Module.Finite K L] [IsGalois K L] : IsGalois (maxUnramifiedSubfield K L) L :=
  IsGalois.tower_top_of_isGalois K (maxUnramifiedSubfield K L) L
private def mkFDRepHom {E G : Type*} [Field E] [Group G] {X Y : FDRep E G}
    (φ : X →ₗ[E] Y) (hφ : ∀ (g : G) (x : X), φ (X.ρ g x) = Y.ρ g (φ x)) : X ⟶ Y :=
  { hom := FGModuleCat.ofHom φ
    comm := fun g ↦ FGModuleCat.hom_ext (by simpa using LinearMap.ext (hφ g)) }
private lemma maxUnramifiedSubfield_isUnramified (L : IntermediateField K (AlgebraicClosure K))
    [Module.Finite K L] [IsGalois K L] : IsUnramified K (maxUnramifiedSubfield K L) := by
  have hfix : inertiaSubgroup K ≤ (maxUnramifiedSubfield K L).fixingSubgroup := by
    intro σ hσ; apply (IntermediateField.mem_fixingSubgroup_iff _ _).2; rintro x ⟨y, hy, rfl⟩
    exact (AlgEquiv.restrictNormal_commutes σ L y).symm.trans (congrArg (fun z : L ↦
      (z : AlgebraicClosure K)) ((IntermediateField.mem_fixedField_iff _ _).1 hy _
        (restrictNormal_mem_lowerRamificationGroup_zero L hσ)))
  exact (inertiaSubgroup_le_fixingSubgroup_iff (maxUnramifiedSubfield K L)).1 hfix
private lemma range_restrictScalarsHom_maxUnramifiedSubfield
    (L : IntermediateField K (AlgebraicClosure K)) [Module.Finite K L] :
    (AlgEquiv.restrictScalarsHom (S := maxUnramifiedSubfield K L) (A := L) K).range =
      lowerRamificationGroup K L 0 := by
  ext σ; constructor
  · rintro ⟨τ, rfl⟩
    rw [← IntermediateField.fixingSubgroup_fixedField (lowerRamificationGroup K L 0)]
    intro ⟨y, hy⟩; exact τ.commutes ⟨(y : AlgebraicClosure K), ⟨y, hy, rfl⟩⟩
  · intro hσ
    refine ⟨{ σ with commutes' := fun ⟨x, hx⟩ ↦ ?_ }, AlgEquiv.ext fun _ ↦ rfl⟩
    obtain ⟨y, hy, rfl⟩ := hx; exact (IntermediateField.mem_fixedField_iff _ _).1 hy σ hσ
private lemma exists_mem_weilInertia_restrictNormal_eq
    (L : IntermediateField K (AlgebraicClosure K)) [Module.Finite K L] [IsGalois K L]
    (τ : L ≃ₐ[maxUnramifiedSubfield K L] L) :
    ∃ w ∈ weilInertia K, weilRestrictNormal K L w = τ.restrictScalars K := by
  have hmem : τ.restrictScalars K ∈ lowerRamificationGroup K L 0 := by
    rw [← range_restrictScalarsHom_maxUnramifiedSubfield K L]; exact ⟨τ, rfl⟩
  rwa [← map_weilRestrictNormal_weilInertia K L] at hmem

private lemma rho_eq_of_weilRestrictNormal_eq {E : Type*} [Field E] {ν : WeilGroup K →* Eˣ}
    {V : Type*} [AddCommGroup V] [Module E V] (R : WDRep E ν V)
    (L : IntermediateField K (AlgebraicClosure K)) [Normal K L]
    (hL : IsInertiaSplittingField K R L) {w₁ w₂ : WeilGroup K}
    (hw₁ : w₁ ∈ weilInertia K) (hw₂ : w₂ ∈ weilInertia K)
    (heq : weilRestrictNormal K L w₁ = weilRestrictNormal K L w₂) : R.rho w₁ = R.rho w₂ := by
  have h1 := hL (w₁⁻¹ * w₂) ((weilInertia K).mul_mem ((weilInertia K).inv_mem hw₁) hw₂)
    (by rw [map_mul, map_inv, heq, inv_mul_cancel])
  rw [map_mul, map_inv] at h1; exact inv_mul_eq_one.mp h1

private lemma lowerRamificationGroup_tower_maxUnramified
    (L M : IntermediateField K (AlgebraicClosure K)) [Module.Finite K L] [IsGalois K L]
    [Module.Finite K M] [IsGalois K M] (hLM : L ≤ M)
    [Algebra (maxUnramifiedSubfield K L) M] [IsScalarTower K (maxUnramifiedSubfield K L) M]
    [ValuativeExtension (maxUnramifiedSubfield K L) M] [Module.Finite (maxUnramifiedSubfield K L) M]
    (hinc : ∀ x : maxUnramifiedSubfield K L,
      (algebraMap (maxUnramifiedSubfield K L) M x : AlgebraicClosure K) = x)
    (i : ℤ) (hi : 0 ≤ i) :
    (lowerRamificationGroup (maxUnramifiedSubfield K L) M i).map
        (AlgEquiv.restrictScalarsHom (S := maxUnramifiedSubfield K L) K) =
      lowerRamificationGroup K M i := by
  let _ : Algebra L M := (IntermediateField.inclusion hLM).toAlgebra
  have _ : IsScalarTower K L M := IsScalarTower.of_algHom (IntermediateField.inclusion hLM)
  have _ : ValuativeExtension L M := (IntermediateField.inclusion hLM).valuativeExtension
  have _ : Module.Finite L M := Module.Finite.of_restrictScalars_finite K L M
  rw [map_restrictScalarsHom_lowerRamificationGroup K M (maxUnramifiedSubfield K L) i, inf_eq_right]
  refine (lowerRamificationGroup_antitone K M hi).trans fun σ hσ ↦ ?_
  have hσL : AlgEquiv.restrictNormalHom L σ ∈ lowerRamificationGroup K L 0 := by
    rw [← map_restrictNormalHom_lowerRamificationGroup_zero K L M]
    exact Subgroup.mem_map_of_mem _ hσ
  refine ⟨{ σ with commutes' := fun x ↦ ?_ }, AlgEquiv.ext fun _ ↦ rfl⟩
  obtain ⟨y, hy, hx⟩ := x.2
  have hyfix : AlgEquiv.restrictNormalHom L σ y = y :=
    (IntermediateField.mem_fixedField_iff _ _).1 hy _ hσL
  have hcomm := AlgEquiv.restrictNormal_commutes σ L y
  rw [show algebraMap (maxUnramifiedSubfield K L) M x = IntermediateField.inclusion hLM y from
    Subtype.ext ((hinc x).trans hx.symm)]
  exact Subtype.ext <| (congrArg (fun z : M ↦ (z : AlgebraicClosure K)) hcomm.symm).trans
    (congrArg (fun z : L ↦ (z : AlgebraicClosure K)) hyfix)

private lemma lowerRamificationGroup_maxUnramified
    (L : IntermediateField K (AlgebraicClosure K)) [Module.Finite K L] [IsGalois K L]
    (i : ℤ) (hi : 0 ≤ i) :
    (lowerRamificationGroup (maxUnramifiedSubfield K L) L i).map
        (AlgEquiv.restrictScalarsHom (S := maxUnramifiedSubfield K L) K) =
      lowerRamificationGroup K L i :=
  lowerRamificationGroup_tower_maxUnramified K L L le_rfl (fun _ ↦ rfl) i hi

section FixedEAndV

variable {E : Type*} [Field E] {ν : WeilGroup K →* Eˣ}
variable {V : Type*} [AddCommGroup V] [Module E V]

private def inertiaRep (R : WDRep E ν V) (L : IntermediateField K (AlgebraicClosure K))
    [Module.Finite K L] [IsGalois K L] (hL : IsInertiaSplittingField K R L) :
    Representation E (L ≃ₐ[maxUnramifiedSubfield K L] L) V where
  toFun τ := (R.rho (exists_mem_weilInertia_restrictNormal_eq K L τ).choose).toLinearMap
  map_one' := by
    have h1 := (exists_mem_weilInertia_restrictNormal_eq K L 1).choose_spec
    rw [rho_eq_of_weilRestrictNormal_eq K R L hL h1.1 (weilInertia K).one_mem
      (by rw [h1.2, map_one]; rfl), map_one]; rfl
  map_mul' τ₁ τ₂ := by
    have h1 := (exists_mem_weilInertia_restrictNormal_eq K L τ₁).choose_spec
    have h2 := (exists_mem_weilInertia_restrictNormal_eq K L τ₂).choose_spec
    have h12 := (exists_mem_weilInertia_restrictNormal_eq K L (τ₁ * τ₂)).choose_spec
    rw [rho_eq_of_weilRestrictNormal_eq K R L hL h12.1 ((weilInertia K).mul_mem h1.1 h2.1)
      (by rw [map_mul, h1.2, h2.2, h12.2]; rfl), map_mul]; rfl

private lemma inertiaRep_apply (R : WDRep E ν V) (L : IntermediateField K (AlgebraicClosure K))
    [Module.Finite K L] [IsGalois K L] (hL : IsInertiaSplittingField K R L)
    (w : WeilGroup K) (hw : w ∈ weilInertia K) (τ : L ≃ₐ[maxUnramifiedSubfield K L] L)
    (hτ : weilRestrictNormal K L w = τ.restrictScalars K) :
    inertiaRep K R L hL τ = (R.rho w).toLinearMap := by
  have hspec := (exists_mem_weilInertia_restrictNormal_eq K L τ).choose_spec
  change (R.rho (exists_mem_weilInertia_restrictNormal_eq K L τ).choose).toLinearMap = _
  rw [rho_eq_of_weilRestrictNormal_eq K R L hL hspec.1 hw (hspec.2.trans hτ.symm)]

private lemma finrank_invariants_eq_inertiaFixed {G : Type*} [Group G]
    (R : WDRep E ν V) (W : FDRep E G) (e : W.V ≃ₗ[E] V)
    (H : Subgroup G) (I : Subgroup (WeilGroup K))
    (h1 : ∀ w ∈ I, ∃ g ∈ H, ∀ x : W.V, e (W.ρ g x) = R.rho w (e x))
    (h2 : ∀ g ∈ H, ∃ w ∈ I, ∀ x : W.V, e (W.ρ g x) = R.rho w (e x)) :
    Module.finrank E (Representation.invariants (Subgroup.resFDRep H W).ρ) =
      Module.finrank E (R.inertiaFixed I) :=
  LinearEquiv.finrank_eq
    { toFun := fun x ↦ ⟨e x.1, fun w hw ↦ by
        obtain ⟨g, hg, hgx⟩ := h1 w hw; rw [← hgx x.1]; exact congrArg e (x.2 ⟨g, hg⟩)⟩
      invFun := fun y ↦ ⟨e.symm y.1, fun ⟨g, hg⟩ ↦ by
        obtain ⟨w, hw, hgx⟩ := h2 g hg; apply e.injective
        change e (W.ρ g (e.symm y.1)) = e (e.symm y.1)
        rw [hgx (e.symm y.1), e.apply_symm_apply]; exact y.2 w hw⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add e _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul e _ _)
      left_inv := fun _ ↦ Subtype.ext (e.symm_apply_apply _)
      right_inv := fun _ ↦ Subtype.ext (e.apply_symm_apply _) }

variable [FiniteDimensional E V]
private lemma wdRep_inertiaCodim_eq_sub (R : WDRep E ν V) (H : Subgroup (WeilGroup K)) :
    R.inertiaCodim H = Module.finrank E V - Module.finrank E (R.inertiaFixed H) := by
  have hq := Submodule.finrank_quotient_add_finrank (R.inertiaFixed H)
  rw [WDRep.inertiaCodim_eq_finrank_quotient]; omega
private def inertiaFDRep (R : WDRep E ν V) (L : IntermediateField K (AlgebraicClosure K))
    [Module.Finite K L] [IsGalois K L] (hL : IsInertiaSplittingField K R L) :
    FDRep E (L ≃ₐ[maxUnramifiedSubfield K L] L) :=
  FDRep.ofShrink (inertiaRep K R L hL)
private lemma inertiaFDRep_spec (R : WDRep E ν V) (L : IntermediateField K (AlgebraicClosure K))
    [Module.Finite K L] [IsGalois K L] (hL : IsInertiaSplittingField K R L) :
    ∃ e : (inertiaFDRep K R L hL).V ≃ₗ[E] V,
      ∀ (w : WeilGroup K) (_hw : w ∈ weilInertia K) (τ : L ≃ₐ[maxUnramifiedSubfield K L] L),
        weilRestrictNormal K L w = τ.restrictScalars K →
        ∀ x : (inertiaFDRep K R L hL).V, e ((inertiaFDRep K R L hL).ρ τ x) = R.rho w (e x) := by
  let eqv := FDRep.ofShrinkEquiv (inertiaRep K R L hL)
  exact ⟨eqv.toLinearEquiv, fun w hw τ hτ x ↦ (LinearMap.congr_fun (eqv.isIntertwining' τ) x).trans
    (LinearMap.congr_fun (inertiaRep_apply K R L hL w hw τ hτ) (eqv.toLinearEquiv x))⟩
variable [CharZero E]
private lemma swanConductor_canonicalFiltration_eq_of_factor
    (R : WDRep E ν V) (M : IntermediateField K (AlgebraicClosure K)) [Module.Finite K M]
    [IsGalois K M]
    (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [Algebra K F] [Algebra F M] [IsScalarTower K F M] [ValuativeExtension F M]
    [Module.Finite F M] [IsGalois F M]
    (W : FDRep E (M ≃ₐ[F] M)) (e : W.V ≃ₗ[E] V)
    (hmap : ∀ i : ℤ, 0 ≤ i →
      (lowerRamificationGroup F M i).map (AlgEquiv.restrictScalarsHom (S := F) K) =
        lowerRamificationGroup K M i)
    (he : ∀ (w : WeilGroup K) (_hw : w ∈ weilInertia K) (τ : M ≃ₐ[F] M),
      weilRestrictNormal K M w = τ.restrictScalars K → ∀ x : W.V, e (W.ρ τ x) = R.rho w (e x)) :
    R.swanConductor (canonicalWeilRamificationFiltration K M) =
      (LocalFieldsRamification.swanConductor F M W : ℚ) := by
  let N := lowerRamificationVanishingIndex K M
  have hN_bot : lowerRamificationGroup F M (N + 1 : ℕ) = ⊥ := by
    have hm := hmap (N + 1 : ℕ) (Int.natCast_nonneg _)
    rw [lowerRamificationGroup_eq_bot_of_ge_vanishingIndex K M (Nat.le_succ N)] at hm
    exact (Subgroup.map_eq_bot_iff_of_injective _ (AlgEquiv.restrictScalarsHom_injective K)).mp hm
  rw [natCast_swanConductor_rat, swanConductorRat_eq_sum_range F M W hN_bot,
    wdRep_swanConductor_canonicalFiltration_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcard : ∀ (j : ℤ), 0 ≤ j →
      Nat.card (lowerRamificationGroup F M j) = Nat.card (lowerRamificationGroup K M j) :=
    fun j hj ↦ by
      rw [← hmap j hj, Subgroup.card_map_of_injective (AlgEquiv.restrictScalarsHom_injective K)]
  have hinv : Module.finrank E (Representation.invariants
      (Subgroup.resFDRep (lowerRamificationGroup F M (i + 1 : ℕ)) W).ρ) =
      Module.finrank E (R.inertiaFixed ((lowerRamificationGroup K M (i + 1 : ℕ)).comap
        (weilRestrictNormal K M) ⊓ weilInertia K)) := by
    refine finrank_invariants_eq_inertiaFixed K R W e _ _ ?_ ?_
    · rintro w ⟨hwGi, hwI⟩
      obtain ⟨τ, hτ, hτw⟩ : weilRestrictNormal K M w ∈
          (lowerRamificationGroup F M (i + 1 : ℕ)).map
            (AlgEquiv.restrictScalarsHom (S := F) K) := by
        rw [hmap (i + 1 : ℕ) (Int.natCast_nonneg _)]; exact hwGi
      exact ⟨τ, hτ, he w hwI τ hτw.symm⟩
    · intro τ hτ
      have hτ0 : τ.restrictScalars K ∈ lowerRamificationGroup K M 0 := by
        rw [← hmap 0 le_rfl]
        exact ⟨τ, lowerRamificationGroup_antitone F M (Int.natCast_nonneg _) hτ, rfl⟩
      rw [← map_weilRestrictNormal_weilInertia K M] at hτ0; obtain ⟨w, hwI, hwτ⟩ := hτ0
      refine ⟨w, ⟨?_, hwI⟩, he w hwI τ hwτ⟩
      change weilRestrictNormal K M w ∈ lowerRamificationGroup K M (i + 1 : ℕ)
      rw [hwτ, ← hmap (i + 1 : ℕ) (Int.natCast_nonneg _)]; exact ⟨τ, hτ, rfl⟩
  rw [hcard (i + 1 : ℕ) (Int.natCast_nonneg _), hcard 0 le_rfl,
    show Module.finrank E W = Module.finrank E V from e.finrank_eq, hinv,
    wdRep_inertiaCodim_eq_sub, Nat.cast_sub (Submodule.finrank_le _)]
private lemma swanConductor_canonicalFiltration_eq_inertiaFDRep
    (R : WDRep E ν V) (L : IntermediateField K (AlgebraicClosure K)) [Module.Finite K L]
    [IsGalois K L] (hL : IsInertiaSplittingField K R L) :
    R.swanConductor (canonicalWeilRamificationFiltration K L) =
      (LocalFieldsRamification.swanConductor (maxUnramifiedSubfield K L) L
        (inertiaFDRep K R L hL) : ℚ) := by
  obtain ⟨e, he⟩ := inertiaFDRep_spec K R L hL
  exact swanConductor_canonicalFiltration_eq_of_factor K R L (maxUnramifiedSubfield K L)
    (inertiaFDRep K R L hL) e (lowerRamificationGroup_maxUnramified K L) he

private lemma swanConductor_canonicalFiltration_tower_aux
    (R : WDRep E ν V) (L M : IntermediateField K (AlgebraicClosure K)) [Module.Finite K L]
    [IsGalois K L] [Module.Finite K M] [IsGalois K M]
    (E₀ : Type) [Field E₀] [ValuativeRel E₀] [TopologicalSpace E₀] [IsNonarchimedeanLocalField E₀]
    [Algebra K E₀] [Algebra E₀ L] [Algebra E₀ M] [Algebra L M]
    [IsScalarTower K E₀ L] [IsScalarTower K E₀ M] [IsScalarTower E₀ L M]
    [ValuativeExtension E₀ L] [ValuativeExtension E₀ M] [ValuativeExtension L M]
    [Module.Finite E₀ L] [Module.Finite E₀ M] [Module.Finite L M] [IsGalois E₀ L] [IsGalois E₀ M]
    (W_L : FDRep E (L ≃ₐ[E₀] L)) (e : W_L.V ≃ₗ[E] V)
    (hmapL : ∀ i : ℤ, 0 ≤ i →
      (lowerRamificationGroup E₀ L i).map (AlgEquiv.restrictScalarsHom (S := E₀) K) =
        lowerRamificationGroup K L i)
    (hmapM : ∀ i : ℤ, 0 ≤ i →
      (lowerRamificationGroup E₀ M i).map (AlgEquiv.restrictScalarsHom (S := E₀) K) =
        lowerRamificationGroup K M i)
    (he : ∀ (w : WeilGroup K) (_hw : w ∈ weilInertia K) (τ : L ≃ₐ[E₀] L),
      weilRestrictNormal K L w = τ.restrictScalars K → ∀ x : W_L.V, e (W_L.ρ τ x) = R.rho w (e x))
    (hincLM : ∀ y : L, (algebraMap L M y : AlgebraicClosure K) = y) :
    R.swanConductor (canonicalWeilRamificationFiltration K M) =
      R.swanConductor (canonicalWeilRamificationFiltration K L) := by
  set W_M : FDRep E (M ≃ₐ[E₀] M) :=
    (Action.res (FGModuleCat E) (AlgEquiv.restrictNormalHom (F := E₀) (K₁ := M) L)).obj W_L
  rw [swanConductor_canonicalFiltration_eq_of_factor K R L E₀ W_L e hmapL he,
    ← swanConductor_actionRes_restrictNormalHom E₀ L M W_L]
  refine swanConductor_canonicalFiltration_eq_of_factor K R M E₀ W_M e hmapM ?_
  intro w hwI τ hτw x
  refine he w hwI _ (AlgEquiv.ext fun y ↦ ?_) x
  let σw : Gal(AlgebraicClosure K/K) := weilToAbsolute K w
  have hτM : (τ (algebraMap L M y) : AlgebraicClosure K) = σw (y : AlgebraicClosure K) :=
    (congrArg (fun f : M ≃ₐ[K] M ↦ (f (algebraMap L M y) : AlgebraicClosure K)) hτw.symm).trans
      ((AlgEquiv.restrictNormal_commutes σw M (algebraMap L M y)).trans (congrArg σw (hincLM y)))
  have h3' : (algebraMap L M ((AlgEquiv.restrictNormalHom (F := E₀) L τ) y) :
      AlgebraicClosure K) = (τ (algebraMap L M y) : AlgebraicClosure K) :=
    congrArg (fun z : M ↦ (z : AlgebraicClosure K)) (AlgEquiv.restrictNormal_commutes τ L y)
  exact Subtype.ext <| (AlgEquiv.restrictNormal_commutes σw L y).trans
    (hτM.symm.trans (h3'.symm.trans (hincLM _)))

/-- **Tower Inflation Invariance of `swanConductor` on `canonicalWeilRamificationFiltration`**:
for any tower $M \ge L \ge K$ splitting `R` on inertia, the Swan conductors at $M$ and $L$ agree. -/
theorem swanConductor_canonicalFiltration_tower
    (R : WDRep E ν V) (L M : IntermediateField K (AlgebraicClosure K)) [Module.Finite K L]
    [IsGalois K L] [Module.Finite K M] [IsGalois K M] (hLM : L ≤ M)
    (hL : IsInertiaSplittingField K R L) :
    R.swanConductor (canonicalWeilRamificationFiltration K M) =
      R.swanConductor (canonicalWeilRamificationFiltration K L) := by
  let hEM := (maxUnramifiedSubfield_le K L).trans hLM
  let _ : Algebra (maxUnramifiedSubfield K L) M := (IntermediateField.inclusion hEM).toAlgebra
  have _ : IsScalarTower K (maxUnramifiedSubfield K L) M := IsScalarTower.of_algHom _
  have _ : ValuativeExtension (maxUnramifiedSubfield K L) M :=
    (IntermediateField.inclusion hEM).valuativeExtension
  have _ : Module.Finite (maxUnramifiedSubfield K L) M :=
    Module.Finite.of_restrictScalars_finite K (maxUnramifiedSubfield K L) M
  have _ : IsGalois (maxUnramifiedSubfield K L) M :=
    IsGalois.tower_top_of_isGalois K (maxUnramifiedSubfield K L) M
  let _ : Algebra L M := (IntermediateField.inclusion hLM).toAlgebra
  have _ : IsScalarTower K L M := IsScalarTower.of_algHom (IntermediateField.inclusion hLM)
  have _ : IsScalarTower (maxUnramifiedSubfield K L) L M :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : ValuativeExtension L M := (IntermediateField.inclusion hLM).valuativeExtension
  have _ : Module.Finite L M := Module.Finite.of_restrictScalars_finite K L M
  obtain ⟨e, he⟩ := inertiaFDRep_spec K R L hL
  exact swanConductor_canonicalFiltration_tower_aux K R L M (maxUnramifiedSubfield K L)
    (inertiaFDRep K R L hL) e (lowerRamificationGroup_maxUnramified K L)
    (lowerRamificationGroup_tower_maxUnramified K L M hLM fun _ ↦ rfl) he fun _ ↦ rfl
/-- **Complete Splitting-Field Independence (Inflation Invariance)** across ANY two finite Galois
inertia-splitting fields `L₁, L₂` of `R`. -/
theorem swanConductor_canonicalFiltration_indep (R : WDRep E ν V)
    (L₁ L₂ : IntermediateField K (AlgebraicClosure K))
    [Module.Finite K L₁] [IsGalois K L₁] [Module.Finite K L₂] [IsGalois K L₂]
    (hL₁ : IsInertiaSplittingField K R L₁) (hL₂ : IsInertiaSplittingField K R L₂) :
    R.swanConductor (canonicalWeilRamificationFiltration K L₁) =
      R.swanConductor (canonicalWeilRamificationFiltration K L₂) := by
  let M : IntermediateField K (AlgebraicClosure K) := L₁ ⊔ L₂
  have _ : Module.Finite K M := IntermediateField.finiteDimensional_sup L₁ L₂
  have _ : IsGalois K M := inferInstance
  rw [← swanConductor_canonicalFiltration_tower K R L₁ M le_sup_left hL₁,
    swanConductor_canonicalFiltration_tower K R L₂ M le_sup_right hL₂]
/-- **Canonical `ℕ`-valued Swan conductor** $\mathrm{sw}(\rho) \in \mathbb{N}$ of any smooth
finite-dimensional Weil–Deligne representation on `WeilGroup K`, independent of splitting field. -/
def canonicalSwanConductor (R : WDRep E ν V) (hopen : WDRep.HasOpenInertiaKernel K R) : ℕ :=
  let h := exists_isInertiaSplittingField_of_hasOpenInertiaKernel K hopen
  let L := h.choose; have _ : Module.Finite K L := h.choose_spec.choose
  have _ : IsGalois K L := h.choose_spec.choose_spec.choose
  LocalFieldsRamification.swanConductor (maxUnramifiedSubfield K L) L
    (inertiaFDRep K R L h.choose_spec.choose_spec.choose_spec)
/-- **Canonical `ℕ`-valued inertia Artin conductor** $a(\rho) = \mathrm{sw}(\rho) +
\dim(V / V^{I_K})$. -/
@[expose] def canonicalInertiaArtinConductor
    (R : WDRep E ν V) (hopen : WDRep.HasOpenInertiaKernel K R) : ℕ :=
  canonicalSwanConductor K R hopen + R.inertiaCodim (weilInertia K)
/-- **Canonical `ℕ`-valued Weil–Deligne Artin conductor**
$a(\rho, N) = a(\rho) + (\dim V^{I_K} - \dim V^{I_K, N = 0})$. -/
@[expose] def canonicalWDArtinConductor
    (R : WDRep E ν V) (hopen : WDRep.HasOpenInertiaKernel K R) : ℕ :=
  canonicalInertiaArtinConductor K R hopen + R.monodromyConductor (weilInertia K)
/-- Exact decomposition $a(\rho) = \mathrm{sw}(\rho) + \dim(V / V^{I_K})$. -/
@[simp, grind =] theorem canonicalInertiaArtinConductor_eq_swan_add
    (R : WDRep E ν V) (hopen : WDRep.HasOpenInertiaKernel K R) :
    canonicalInertiaArtinConductor K R hopen =
      canonicalSwanConductor K R hopen + R.inertiaCodim (weilInertia K) := rfl
/-- Exact decomposition $a(\rho, N) = \mathrm{sw}(\rho) + \dim(V / V^{I_K}) +
\dim(V^{I_K} / V^{I_K, N=0})$. -/
@[simp, grind =] theorem canonicalWDArtinConductor_eq_swan_add
    (R : WDRep E ν V) (hopen : WDRep.HasOpenInertiaKernel K R) :
    canonicalWDArtinConductor K R hopen =
      canonicalSwanConductor K R hopen + R.inertiaCodim (weilInertia K) +
        R.monodromyConductor (weilInertia K) := rfl
/-- **Splitting-field specification for `canonicalSwanConductor`**: for EVERY inertia-splitting
field `L`, `(canonicalSwanConductor K R hopen : ℚ)` equals `R.swanConductor` at `L`. -/
theorem canonicalSwanConductor_eq_wdRep (R : WDRep E ν V) (hopen : WDRep.HasOpenInertiaKernel K R)
    (L : IntermediateField K (AlgebraicClosure K)) [Module.Finite K L] [IsGalois K L]
    (hL : IsInertiaSplittingField K R L) :
    (canonicalSwanConductor K R hopen : ℚ) =
      R.swanConductor (canonicalWeilRamificationFiltration K L) := by
  let h := exists_isInertiaSplittingField_of_hasOpenInertiaKernel K hopen
  let L₀ := h.choose; have _ : Module.Finite K L₀ := h.choose_spec.choose
  have _ : IsGalois K L₀ := h.choose_spec.choose_spec.choose
  exact (swanConductor_canonicalFiltration_eq_inertiaFDRep K R L₀
    h.choose_spec.choose_spec.choose_spec).symm.trans
    (swanConductor_canonicalFiltration_indep K R L₀ L h.choose_spec.choose_spec.choose_spec hL)

private lemma canonicalSwanConductor_eq_inertiaFDRep
    (R : WDRep E ν V) (hopen : WDRep.HasOpenInertiaKernel K R)
    (L : IntermediateField K (AlgebraicClosure K)) [Module.Finite K L] [IsGalois K L]
    (hL : IsInertiaSplittingField K R L) :
    canonicalSwanConductor K R hopen =
      LocalFieldsRamification.swanConductor (maxUnramifiedSubfield K L) L
        (inertiaFDRep K R L hL) :=
  Nat.cast_injective (R := ℚ) <| (canonicalSwanConductor_eq_wdRep K R hopen L hL).trans
    (swanConductor_canonicalFiltration_eq_inertiaFDRep K R L hL)

private lemma canonicalInertiaArtinConductor_eq_inertiaFDRep
    (R : WDRep E ν V) (hopen : WDRep.HasOpenInertiaKernel K R)
    (L : IntermediateField K (AlgebraicClosure K)) [Module.Finite K L] [IsGalois K L]
    (hL : IsInertiaSplittingField K R L) :
    canonicalInertiaArtinConductor K R hopen =
      LocalFieldsRamification.artinConductor (maxUnramifiedSubfield K L) L
        (inertiaFDRep K R L hL) := by
  obtain ⟨e, he⟩ := inertiaFDRep_spec K R L hL
  have hmap0 := lowerRamificationGroup_maxUnramified K L 0 le_rfl
  have hinv0 : Module.finrank E (Representation.invariants
      (Subgroup.resFDRep (lowerRamificationGroup (maxUnramifiedSubfield K L) L 0)
        (inertiaFDRep K R L hL)).ρ) =
      Module.finrank E (R.inertiaFixed (weilInertia K)) := by
    refine finrank_invariants_eq_inertiaFixed K R _ e _ _ ?_ ?_
    · intro w hwI
      obtain ⟨τ, hτ, hτw⟩ : weilRestrictNormal K L w ∈
          (lowerRamificationGroup (maxUnramifiedSubfield K L) L 0).map
            (AlgEquiv.restrictScalarsHom (S := maxUnramifiedSubfield K L) K) := by
        rw [hmap0, ← map_weilRestrictNormal_weilInertia K L]; exact Subgroup.mem_map_of_mem _ hwI
      exact ⟨τ, hτ, he w hwI τ hτw.symm⟩
    · intro τ _
      obtain ⟨w, hwI, hwτ⟩ := exists_mem_weilInertia_restrictNormal_eq K L τ
      exact ⟨w, hwI, he w hwI τ hwτ⟩
  rw [artinConductor_eq_swanConductor_add, ← canonicalSwanConductor_eq_inertiaFDRep K R hopen L hL,
    canonicalInertiaArtinConductor, wdRep_inertiaCodim_eq_sub, e.finrank_eq, hinv0]
/-- **Exact Agreement with `WDRep.wdArtinConductor`** on `canonicalWeilRamificationFiltration K L`.
-/
theorem canonicalWDArtinConductor_eq_wdRep (R : WDRep E ν V)
    (hopen : WDRep.HasOpenInertiaKernel K R)
    (L : IntermediateField K (AlgebraicClosure K)) [Module.Finite K L] [IsGalois K L]
    (hL : IsInertiaSplittingField K R L) :
    (canonicalInertiaArtinConductor K R hopen : ℚ) =
        R.inertiaArtinConductor (canonicalWeilRamificationFiltration K L) ∧
    (canonicalWDArtinConductor K R hopen : ℚ) =
        R.wdArtinConductor (canonicalWeilRamificationFiltration K L) := by
  have hI : (canonicalInertiaArtinConductor K R hopen : ℚ) =
      R.inertiaArtinConductor (canonicalWeilRamificationFiltration K L) := by
    change (canonicalInertiaArtinConductor K R hopen : ℚ) =
      (R.inertiaCodim (weilInertia K) : ℚ) +
        R.swanConductor (canonicalWeilRamificationFiltration K L)
    rw [canonicalInertiaArtinConductor, Nat.cast_add,
      canonicalSwanConductor_eq_wdRep K R hopen L hL, add_comm]
  exact ⟨hI, by
    change (canonicalWDArtinConductor K R hopen : ℚ) =
      R.inertiaArtinConductor (canonicalWeilRamificationFiltration K L) +
        (R.monodromyConductor (weilInertia K) : ℚ)
    rw [canonicalWDArtinConductor, Nat.cast_add, hI]⟩
/-- **Global Galois Compatibility**: if `R` factors through `W : FDRep E (L ≃ₐ[K] L)` along
`weilRestrictNormal K L`, canonical conductors equal `LocalFieldsRamification.artinConductor` and
`swanConductor` verbatim. -/
theorem canonicalInertiaArtinConductor_eq_galois
    (R : WDRep E ν V) (hopen : WDRep.HasOpenInertiaKernel K R)
    (L : IntermediateField K (AlgebraicClosure K)) [Module.Finite K L] [IsGalois K L]
    (W : FDRep E (L ≃ₐ[K] L)) (e : W.V ≃ₗ[E] V)
    (hfactor : ∀ (w : WeilGroup K) (x : W.V),
      e (W.ρ (weilRestrictNormal K L w) x) = R.rho w (e x)) :
    let _ := finiteIntermediateFieldValuativeRel K (AlgebraicClosure K) L
    let _ := finiteIntermediateFieldTopology K (AlgebraicClosure K) L
    have _ := finiteIntermediateField_isNonarchimedeanLocalField K (AlgebraicClosure K) L
    have _ := finiteIntermediateField_valuativeExtension K (AlgebraicClosure K) L
    canonicalInertiaArtinConductor K R hopen = LocalFieldsRamification.artinConductor K L W ∧
    canonicalSwanConductor K R hopen = LocalFieldsRamification.swanConductor K L W := by
  dsimp only
  have hL : IsInertiaSplittingField K R L := fun w _ hw ↦ LinearEquiv.ext fun v ↦ by
    have h1 := hfactor w (e.symm v)
    rw [hw, map_one, one_apply_eq_self, e.apply_symm_apply] at h1; exact h1.symm
  have hsw : canonicalSwanConductor K R hopen = LocalFieldsRamification.swanConductor K L W := by
    apply Nat.cast_injective (R := ℚ)
    rw [canonicalSwanConductor_eq_wdRep K R hopen L hL]
    refine swanConductor_canonicalFiltration_eq_of_factor K R L K W e
      (fun _ _ ↦ Subgroup.map_id _) fun w _ τ hτ x ↦ ?_
    have hτ' : weilRestrictNormal K L w = τ := hτ
    rw [← hτ']; exact hfactor w x
  have hinv0 : Module.finrank E (Representation.invariants
      (Subgroup.resFDRep (lowerRamificationGroup K L 0) W).ρ) =
      Module.finrank E (R.inertiaFixed (weilInertia K)) :=
    finrank_invariants_eq_inertiaFixed K R W e _ _
      (fun w hwI ↦ ⟨weilRestrictNormal K L w, by
        rw [← map_weilRestrictNormal_weilInertia K L]; exact Subgroup.mem_map_of_mem _ hwI,
        hfactor w⟩)
      (fun σ hσ ↦ by
        rw [← map_weilRestrictNormal_weilInertia K L] at hσ; obtain ⟨w, hwI, hwσ⟩ := hσ
        exact ⟨w, hwI, fun x ↦ by rw [← hwσ]; exact hfactor w x⟩)
  exact ⟨by rw [artinConductor_eq_swanConductor_add, ← hsw, canonicalInertiaArtinConductor,
    wdRep_inertiaCodim_eq_sub, e.finrank_eq, hinv0], hsw⟩
/-- **Exact Unramified Criterion**: $a(\rho, N) = 0 \iff (\forall i \in I_K,\, \rho(i) = 1) \wedge
N = 0$. -/
theorem canonicalWDArtinConductor_eq_zero_iff
    (R : WDRep E ν V) (hopen : WDRep.HasOpenInertiaKernel K R) :
    canonicalWDArtinConductor K R hopen = 0 ↔
      (∀ i ∈ weilInertia K, R.rho i = 1) ∧ R.monodromy = 0 := by
  obtain ⟨L, _, _, hL⟩ := exists_isInertiaSplittingField_of_hasOpenInertiaKernel K hopen
  rw [← Nat.cast_eq_zero (R := ℚ), (canonicalWDArtinConductor_eq_wdRep K R hopen L hL).2,
    WDRep.wdArtinConductor_eq_zero_iff]
/-- **Exact Tame Ramification Criterion**: $\mathrm{sw}(\rho) = 0 \iff \forall w \in P_K,\,
\rho(w) = 1$. -/
theorem canonicalSwanConductor_eq_zero_iff
    (R : WDRep E ν V) (hopen : WDRep.HasOpenInertiaKernel K R) :
    canonicalSwanConductor K R hopen = 0 ↔ ∀ w ∈ weilWildInertia K, R.rho w = 1 := by
  obtain ⟨L, _, _, hL⟩ := exists_isInertiaSplittingField_of_hasOpenInertiaKernel K hopen
  rw [canonicalSwanConductor_eq_inertiaFDRep K R hopen L hL, swanConductor_eq_zero_iff]
  obtain ⟨e, he⟩ := inertiaFDRep_spec K R L hL
  have hmap1 := lowerRamificationGroup_maxUnramified K L 1 (by norm_num)
  constructor
  · intro hall w hwP
    have hw1 : weilRestrictNormal K L w ∈ lowerRamificationGroup K L 1 := by
      rw [← map_weilRestrictNormal_weilWildInertia K L]; exact Subgroup.mem_map_of_mem _ hwP
    rw [← hmap1] at hw1; obtain ⟨τ, hτ, hτw⟩ := hw1
    refine LinearEquiv.ext fun v ↦ ?_
    have h1 := he w (weilWildInertia_le_weilInertia K hwP) τ hτw.symm (e.symm v)
    rw [hall τ hτ, one_apply_eq_self, e.apply_symm_apply] at h1; exact h1.symm
  · intro hall τ hτ
    have hτ1 : τ.restrictScalars K ∈ lowerRamificationGroup K L 1 := by
      rw [← hmap1]; exact ⟨τ, hτ, rfl⟩
    rw [← map_weilRestrictNormal_weilWildInertia K L] at hτ1; obtain ⟨w, hwP, hwτ⟩ := hτ1
    ext x; apply e.injective
    rw [he w (weilWildInertia_le_weilInertia K hwP) τ hwτ x, hall w hwP]; rfl
/-- When `R` is unramified on inertia, `canonicalSwanConductor = 0` and
`canonicalInertiaArtinConductor = 0`. -/
theorem canonicalInertiaArtinConductor_eq_zero_of_unramified
    (R : WDRep E ν V) (hopen : WDRep.HasOpenInertiaKernel K R)
    (hunr : ∀ i ∈ weilInertia K, R.rho i = 1) :
    canonicalSwanConductor K R hopen = 0 ∧ canonicalInertiaArtinConductor K R hopen = 0 := by
  have hsw := (canonicalSwanConductor_eq_zero_iff K R hopen).mpr fun w hw ↦
    hunr w (weilWildInertia_le_weilInertia K hw)
  exact ⟨hsw, by rw [canonicalInertiaArtinConductor, hsw,
    (R.inertiaCodim_eq_zero_iff (weilInertia K)).mpr hunr]⟩
end FixedEAndV
/-- **Isomorphism Invariance** of canonical Swan, inertia Artin, and WD Artin conductors. -/
theorem canonicalWDArtinConductor_congr {E : Type*} [Field E] [CharZero E] {ν : WeilGroup K →* Eˣ}
    {V₁ V₂ : Type*} [AddCommGroup V₁] [Module E V₁] [FiniteDimensional E V₁]
    [AddCommGroup V₂] [Module E V₂] [FiniteDimensional E V₂]
    {R₁ : WDRep E ν V₁} {R₂ : WDRep E ν V₂} (e : WDIso R₁ R₂)
    (h₁ : WDRep.HasOpenInertiaKernel K R₁) (h₂ : WDRep.HasOpenInertiaKernel K R₂) :
    canonicalSwanConductor K R₁ h₁ = canonicalSwanConductor K R₂ h₂ ∧
    canonicalInertiaArtinConductor K R₁ h₁ = canonicalInertiaArtinConductor K R₂ h₂ ∧
    canonicalWDArtinConductor K R₁ h₁ = canonicalWDArtinConductor K R₂ h₂ := by
  obtain ⟨L, _, _, hL₁⟩ := exists_isInertiaSplittingField_of_hasOpenInertiaKernel K h₁
  have hL₂ : IsInertiaSplittingField K R₂ L := fun w hw hres ↦ LinearEquiv.ext fun v ↦ by
    have hmap := e.map_rho w (e.toLinearEquiv.symm v); rw [hL₁ w hw hres] at hmap
    change e.toLinearEquiv (e.toLinearEquiv.symm v) =
      R₂.rho w (e.toLinearEquiv (e.toLinearEquiv.symm v)) at hmap
    rw [e.toLinearEquiv.apply_symm_apply] at hmap; exact hmap.symm
  have hsw : canonicalSwanConductor K R₁ h₁ = canonicalSwanConductor K R₂ h₂ := by
    apply Nat.cast_injective (R := ℚ)
    rw [canonicalSwanConductor_eq_wdRep K R₁ h₁ L hL₁,
      canonicalSwanConductor_eq_wdRep K R₂ h₂ L hL₂]
    change ((canonicalWeilRamificationFiltration K L).steps.map fun p ↦
      p.2 * (R₁.inertiaCodim p.1 : ℚ)).sum =
      ((canonicalWeilRamificationFiltration K L).steps.map fun p ↦
        p.2 * (R₂.inertiaCodim p.1 : ℚ)).sum
    congr 1; exact List.map_congr_left fun p _ ↦ by rw [e.inertiaCodim_eq p.1]
  have hI : canonicalInertiaArtinConductor K R₁ h₁ = canonicalInertiaArtinConductor K R₂ h₂ := by
    rw [canonicalInertiaArtinConductor, canonicalInertiaArtinConductor, hsw,
      e.inertiaCodim_eq (weilInertia K)]
  exact ⟨hsw, hI, by rw [canonicalWDArtinConductor, canonicalWDArtinConductor, hI,
    e.monodromyConductor_eq (weilInertia K)]⟩

/-- If `R₁` and `R₂` have open inertia kernels, then so does `R₁.directSum R₂`. -/
theorem hasOpenInertiaKernel_directSum {E : Type*} [Field E] {ν : WeilGroup K →* Eˣ}
    {V₁ V₂ : Type*} [AddCommGroup V₁] [Module E V₁] [AddCommGroup V₂] [Module E V₂]
    {R₁ : WDRep E ν V₁} {R₂ : WDRep E ν V₂}
    (h₁ : WDRep.HasOpenInertiaKernel K R₁) (h₂ : WDRep.HasOpenInertiaKernel K R₂) :
    WDRep.HasOpenInertiaKernel K (R₁.directSum R₂) := by
  obtain ⟨J₁, hJ₁o, hJ₁⟩ := h₁; obtain ⟨J₂, hJ₂o, hJ₂⟩ := h₂
  refine ⟨J₁ ⊓ J₂, hJ₁o.inter hJ₂o, fun u hu ↦ LinearEquiv.ext fun ⟨v₁, v₂⟩ ↦ ?_⟩
  change (R₁.rho (inertiaToWeil K u) v₁, R₂.rho (inertiaToWeil K u) v₂) = (v₁, v₂)
  rw [hJ₁ u hu.1, hJ₂ u hu.2]; rfl

/-- **Exact Direct-Sum Additivity** of canonical Swan, inertia Artin, and WD Artin conductors. -/
theorem canonicalWDArtinConductor_directSum {E : Type*} [Field E] [CharZero E]
    {ν : WeilGroup K →* Eˣ}
    {V₁ V₂ : Type*} [AddCommGroup V₁] [Module E V₁] [FiniteDimensional E V₁]
    [AddCommGroup V₂] [Module E V₂] [FiniteDimensional E V₂]
    (R₁ : WDRep E ν V₁) (R₂ : WDRep E ν V₂)
    (h₁ : WDRep.HasOpenInertiaKernel K R₁) (h₂ : WDRep.HasOpenInertiaKernel K R₂) :
    canonicalSwanConductor K (R₁.directSum R₂) (hasOpenInertiaKernel_directSum K h₁ h₂) =
        canonicalSwanConductor K R₁ h₁ + canonicalSwanConductor K R₂ h₂ ∧
    canonicalInertiaArtinConductor K (R₁.directSum R₂) (hasOpenInertiaKernel_directSum K h₁ h₂) =
        canonicalInertiaArtinConductor K R₁ h₁ + canonicalInertiaArtinConductor K R₂ h₂ ∧
    canonicalWDArtinConductor K (R₁.directSum R₂) (hasOpenInertiaKernel_directSum K h₁ h₂) =
        canonicalWDArtinConductor K R₁ h₁ + canonicalWDArtinConductor K R₂ h₂ := by
  obtain ⟨L₁, _, _, hL₁⟩ := exists_isInertiaSplittingField_of_hasOpenInertiaKernel K h₁
  obtain ⟨L₂, _, _, hL₂⟩ := exists_isInertiaSplittingField_of_hasOpenInertiaKernel K h₂
  let M : IntermediateField K (AlgebraicClosure K) := L₁ ⊔ L₂
  have _ : Module.Finite K M := IntermediateField.finiteDimensional_sup L₁ L₂
  have _ : IsGalois K M := inferInstance
  have hM₁ := hL₁.mono K (M := M) le_sup_left; have hM₂ := hL₂.mono K (M := M) le_sup_right
  have hM12 : IsInertiaSplittingField K (R₁.directSum R₂) M := fun w hw hres ↦ by
    ext ⟨v₁, v₂⟩
    · change R₁.rho w v₁ = v₁; rw [hM₁ w hw hres]; rfl
    · change R₂.rho w v₂ = v₂; rw [hM₂ w hw hres]; rfl
  have hsw : canonicalSwanConductor K (R₁.directSum R₂) (hasOpenInertiaKernel_directSum K h₁ h₂) =
      canonicalSwanConductor K R₁ h₁ + canonicalSwanConductor K R₂ h₂ :=
    Nat.cast_injective (R := ℚ) <| by
      rw [Nat.cast_add, canonicalSwanConductor_eq_wdRep K _ _ M hM12,
        canonicalSwanConductor_eq_wdRep K _ _ M hM₁,
        canonicalSwanConductor_eq_wdRep K _ _ M hM₂, WDRep.swanConductor_directSum]
  have hI : canonicalInertiaArtinConductor K (R₁.directSum R₂)
      (hasOpenInertiaKernel_directSum K h₁ h₂) =
      canonicalInertiaArtinConductor K R₁ h₁ + canonicalInertiaArtinConductor K R₂ h₂ := by
    rw [canonicalInertiaArtinConductor, canonicalInertiaArtinConductor,
      canonicalInertiaArtinConductor, hsw, WDRep.inertiaCodim_directSum]; omega
  exact ⟨hsw, hI, by rw [canonicalWDArtinConductor, canonicalWDArtinConductor,
    canonicalWDArtinConductor, hI, WDRep.monodromyConductor_directSum]; omega⟩
/-- **Additivity in Short Exact Sequences** (`0 → V₁ → V₂ → V₃ → 0` of smooth Weil representations,
bridging `LocalFieldsRamification.artinConductor_add_of_shortExact`). -/
theorem canonicalInertiaArtinConductor_add_of_shortExact {E : Type*} [Field E] [CharZero E]
    {ν : WeilGroup K →* Eˣ}
    {V₁ V₂ V₃ : Type*} [AddCommGroup V₁] [Module E V₁] [FiniteDimensional E V₁]
    [AddCommGroup V₂] [Module E V₂] [FiniteDimensional E V₂]
    [AddCommGroup V₃] [Module E V₃] [FiniteDimensional E V₃]
    (R₁ : WDRep E ν V₁) (R₂ : WDRep E ν V₂) (R₃ : WDRep E ν V₃)
    (h₁ : WDRep.HasOpenInertiaKernel K R₁) (h₂ : WDRep.HasOpenInertiaKernel K R₂)
    (h₃ : WDRep.HasOpenInertiaKernel K R₃)
    (f : V₁ →ₗ[E] V₂) (g : V₂ →ₗ[E] V₃)
    (hf_inj : Function.Injective f) (hg_surj : Function.Surjective g)
    (hexact : LinearMap.ker g = LinearMap.range f)
    (hf_eq : ∀ (w : WeilGroup K) (v : V₁), f (R₁.rho w v) = R₂.rho w (f v))
    (hg_eq : ∀ (w : WeilGroup K) (v : V₂), g (R₂.rho w v) = R₃.rho w (g v)) :
    canonicalInertiaArtinConductor K R₂ h₂ =
        canonicalInertiaArtinConductor K R₁ h₁ + canonicalInertiaArtinConductor K R₃ h₃ ∧
    canonicalSwanConductor K R₂ h₂ =
        canonicalSwanConductor K R₁ h₁ + canonicalSwanConductor K R₃ h₃ := by
  obtain ⟨L₁, _, _, hL₁⟩ := exists_isInertiaSplittingField_of_hasOpenInertiaKernel K h₁
  obtain ⟨L₂, _, _, hL₂⟩ := exists_isInertiaSplittingField_of_hasOpenInertiaKernel K h₂
  obtain ⟨L₃, _, _, hL₃⟩ := exists_isInertiaSplittingField_of_hasOpenInertiaKernel K h₃
  let L₁₂ : IntermediateField K (AlgebraicClosure K) := L₁ ⊔ L₂
  have _ : Module.Finite K L₁₂ := IntermediateField.finiteDimensional_sup L₁ L₂
  let L : IntermediateField K (AlgebraicClosure K) := L₁₂ ⊔ L₃
  have _ : Module.Finite K L := IntermediateField.finiteDimensional_sup L₁₂ L₃
  have _ : IsGalois K L := inferInstance
  have hM₁ := hL₁.mono K (M := L) (le_sup_left.trans le_sup_left)
  have hM₂ := hL₂.mono K (M := L) (le_sup_right.trans le_sup_left)
  have hM₃ := hL₃.mono K (M := L) le_sup_right
  obtain ⟨e₁, he₁⟩ := inertiaFDRep_spec K R₁ L hM₁; obtain ⟨e₂, he₂⟩ := inertiaFDRep_spec K R₂ L hM₂
  obtain ⟨e₃, he₃⟩ := inertiaFDRep_spec K R₃ L hM₃
  let fLin := e₂.symm.toLinearMap.comp (f.comp e₁.toLinearMap)
  let gLin := e₃.symm.toLinearMap.comp (g.comp e₂.toLinearMap)
  let f' : inertiaFDRep K R₁ L hM₁ ⟶ inertiaFDRep K R₂ L hM₂ := mkFDRepHom fLin fun τ x ↦ by
    obtain ⟨w, hwI, hwτ⟩ := exists_mem_weilInertia_restrictNormal_eq K L τ; apply e₂.injective
    change e₂ (e₂.symm (f (e₁ ((inertiaFDRep K R₁ L hM₁).ρ τ x)))) =
      e₂ ((inertiaFDRep K R₂ L hM₂).ρ τ (e₂.symm (f (e₁ x))))
    rw [e₂.apply_symm_apply, he₁ w hwI τ hwτ x, hf_eq w (e₁ x),
      he₂ w hwI τ hwτ (e₂.symm (f (e₁ x))), e₂.apply_symm_apply]
  let g' : inertiaFDRep K R₂ L hM₂ ⟶ inertiaFDRep K R₃ L hM₃ := mkFDRepHom gLin fun τ x ↦ by
    obtain ⟨w, hwI, hwτ⟩ := exists_mem_weilInertia_restrictNormal_eq K L τ; apply e₃.injective
    change e₃ (e₃.symm (g (e₂ ((inertiaFDRep K R₂ L hM₂).ρ τ x)))) =
      e₃ ((inertiaFDRep K R₃ L hM₃).ρ τ (e₃.symm (g (e₂ x))))
    rw [e₃.apply_symm_apply, he₂ w hwI τ hwτ x, hg_eq w (e₂ x),
      he₃ w hwI τ hwτ (e₃.symm (g (e₂ x))), e₃.apply_symm_apply]
  have hzero : f' ≫ g' = 0 := Action.Hom.ext <| FGModuleCat.hom_ext <| LinearMap.ext fun x ↦ by
    change e₃.symm (g (e₂ (e₂.symm (f (e₁ x))))) = 0
    rw [e₂.apply_symm_apply, LinearMap.mem_ker.mp (hexact.symm ▸ ⟨e₁ x, rfl⟩), map_zero]
  let S : ShortComplex (FDRep E (L ≃ₐ[maxUnramifiedSubfield K L] L)) := ShortComplex.mk f' g' hzero
  have hf'_inj : Function.Injective fLin := e₂.symm.injective.comp (hf_inj.comp e₁.injective)
  have hg'_surj : Function.Surjective gLin := e₃.symm.surjective.comp (hg_surj.comp e₂.surjective)
  have _ : Mono S.f := ⟨fun {Z} _ _ hh ↦ Action.Hom.ext <| FGModuleCat.hom_ext <|
    LinearMap.ext fun x ↦ hf'_inj (congrArg (fun u : Z ⟶ S.X₂ ↦ u.hom.hom.hom x) hh)⟩
  have _ : Epi S.g := ⟨fun {Z} _ _ hh ↦ Action.Hom.ext <| FGModuleCat.hom_ext <|
    LinearMap.ext fun y ↦ by
      obtain ⟨x, rfl⟩ := hg'_surj y; exact congrArg (fun u : S.X₂ ⟶ Z ↦ u.hom.hom.hom x) hh⟩
  have hS_exact : S.Exact := ShortComplex.exact_of_f_is_kernel _ <|
    Limits.KernelFork.IsLimit.ofι' _ _ fun {W} u hu ↦ by
      have hmem : ∀ w : W, ∃ x : S.X₁, fLin x = u.hom.hom.hom w := fun w ↦ by
        have hgu : gLin (u.hom.hom.hom w) = 0 := congrArg (fun m : W ⟶ S.X₃ ↦ m.hom.hom.hom w) hu
        obtain ⟨v₁, hv₁⟩ : e₂ (u.hom.hom.hom w) ∈ LinearMap.range f :=
          hexact ▸ e₃.symm.injective (hgu.trans (map_zero e₃.symm).symm)
        refine ⟨e₁.symm v₁, ?_⟩
        change e₂.symm (f (e₁ (e₁.symm v₁))) = u.hom.hom.hom w
        rw [e₁.apply_symm_apply, hv₁, e₂.symm_apply_apply]
      let liftMap : W →ₗ[E] S.X₁ :=
        { toFun := fun w ↦ (hmem w).choose
          map_add' := fun w₁ w₂ ↦ hf'_inj <| ((hmem (w₁ + w₂)).choose_spec).trans <|
            (map_add _ w₁ w₂).trans <| ((map_add fLin _ _).trans
              (congrArg₂ (· + ·) (hmem w₁).choose_spec (hmem w₂).choose_spec)).symm
          map_smul' := fun c w ↦ hf'_inj <| ((hmem (c • w)).choose_spec).trans <|
            (map_smul _ c w).trans <| ((map_smul fLin c _).trans
              (congrArg (c • ·) (hmem w).choose_spec)).symm }
      refine ⟨mkFDRepHom liftMap fun τ w ↦ hf'_inj ?_,
        Action.Hom.ext <| FGModuleCat.hom_ext <| LinearMap.ext fun w ↦ (hmem w).choose_spec⟩
      exact ((hmem (W.ρ τ w)).choose_spec).trans <|
        (LinearMap.congr_fun (FDRep.hom_hom_hom_comm u τ) w).trans <|
          (congrArg (S.X₂.ρ τ) (hmem w).choose_spec.symm).trans
            (LinearMap.congr_fun (FDRep.hom_hom_hom_comm S.f τ) (liftMap w)).symm
  have hSE : S.ShortExact := ⟨hS_exact⟩
  rw [canonicalInertiaArtinConductor_eq_inertiaFDRep K R₂ h₂ L hM₂,
    canonicalInertiaArtinConductor_eq_inertiaFDRep K R₁ h₁ L hM₁,
    canonicalInertiaArtinConductor_eq_inertiaFDRep K R₃ h₃ L hM₃,
    canonicalSwanConductor_eq_inertiaFDRep K R₂ h₂ L hM₂,
    canonicalSwanConductor_eq_inertiaFDRep K R₁ h₁ L hM₁,
    canonicalSwanConductor_eq_inertiaFDRep K R₃ h₃ L hM₃]
  exact ⟨artinConductor_add_of_shortExact _ L hSE, swanConductor_add_of_shortExact _ L hSE⟩
/-! ### 5. Exact Conductor Formulas: Characters, Principal Series, Steinberg, Induction & Cyclotomic
-/
section ExactFormulas
variable [CharZero K]
/-- Every smooth character `χ : Kˣ →* Eˣ` yields a `WDRep.ofChar` with open inertia kernel. -/
theorem hasOpenInertiaKernel_ofChar {E : Type*} [Field E] {ν : WeilGroup K →* Eˣ}
    {χ : Kˣ →* Eˣ} (hχ : IsSmoothUnitChar K χ) :
    WDRep.HasOpenInertiaKernel K (WDRep.ofChar E ν (weilCharOfUnitChar K χ)) := by
  obtain ⟨n, hn⟩ := hχ
  have hopenIm : IsOpen (((unitFiltration K n).map (localWeilArtinEquiv K).toMonoidHom :
      Set (TopologicalAbelianization (WeilGroup K)))) :=
    (localWeilArtinEquiv K).isOpenMap _ (isOpen_unitFiltration n)
  let π : inertiaSubgroup K →* TopologicalAbelianization (WeilGroup K) :=
    (QuotientGroup.mk' (commutator (WeilGroup K)).topologicalClosure).comp (inertiaToWeil K)
  have hcont : Continuous π :=
    QuotientGroup.continuous_mk.comp (isOpenEmbedding_inertiaToWeil K).continuous
  refine ⟨((unitFiltration K n).map (localWeilArtinEquiv K).toMonoidHom).comap π,
    hopenIm.preimage hcont, fun u ⟨x, hx, hxu⟩ ↦ ?_⟩
  have hval : weilCharOfUnitChar K χ (inertiaToWeil K u) = 1 := by
    rw [weilCharOfUnitChar_apply_of_mk_eq K χ hxu.symm]; exact hn hx
  ext v; simp [WDRep.ofChar_rho_apply, hval]
/-- **Exact Rank-1 Character Artin & Swan Conductor Formula**:
$a(\mathrm{ofChar}(\tilde\chi)) = c(\chi)$ and $\mathrm{sw}(\mathrm{ofChar}(\tilde\chi)) =
\max(c(\chi) - 1, 0)$. -/
theorem canonicalWDArtinConductor_ofChar {E : Type*} [Field E] [CharZero E]
    {ν : WeilGroup K →* Eˣ} {χ : Kˣ →* Eˣ} (hχ : IsSmoothUnitChar K χ) :
    canonicalWDArtinConductor K (WDRep.ofChar E ν (weilCharOfUnitChar K χ))
        (hasOpenInertiaKernel_ofChar K hχ) = unitCharConductorExp K χ ∧
    canonicalSwanConductor K (WDRep.ofChar E ν (weilCharOfUnitChar K χ))
        (hasOpenInertiaKernel_ofChar K hχ) = unitCharConductorExp K χ - 1 := by
  let R := WDRep.ofChar E ν (weilCharOfUnitChar K χ)
  let hopen := hasOpenInertiaKernel_ofChar K (ν := ν) hχ
  obtain ⟨L, _, _, hL⟩ := exists_isInertiaSplittingField_of_hasOpenInertiaKernel K hopen
  have _ : IsUnramified K (maxUnramifiedSubfield K L) := maxUnramifiedSubfield_isUnramified K L
  have hwd_χ : ∀ {w₁ w₂ : WeilGroup K}, w₁ ∈ weilInertia K → w₂ ∈ weilInertia K →
      weilRestrictNormal K L w₁ = weilRestrictNormal K L w₂ →
      weilCharOfUnitChar K χ w₁ = weilCharOfUnitChar K χ w₂ := fun hw₁ hw₂ heq ↦ by
    have h1 := LinearEquiv.congr_fun (rho_eq_of_weilRestrictNormal_eq K R L hL hw₁ hw₂ heq) (1 : E)
    simp only [R, WDRep.ofChar_rho_apply, mul_one] at h1; exact Units.ext h1
  let χ₀ : (L ≃ₐ[maxUnramifiedSubfield K L] L) →* Eˣ :=
    { toFun := fun τ ↦
        weilCharOfUnitChar K χ (exists_mem_weilInertia_restrictNormal_eq K L τ).choose
      map_one' := by
        have h1 := (exists_mem_weilInertia_restrictNormal_eq K L 1).choose_spec
        rw [hwd_χ h1.1 (weilInertia K).one_mem (by rw [h1.2, map_one]; rfl), map_one]
      map_mul' := fun τ₁ τ₂ ↦ by
        have h1 := (exists_mem_weilInertia_restrictNormal_eq K L τ₁).choose_spec
        have h2 := (exists_mem_weilInertia_restrictNormal_eq K L τ₂).choose_spec
        have h12 := (exists_mem_weilInertia_restrictNormal_eq K L (τ₁ * τ₂)).choose_spec
        rw [hwd_χ h12.1 ((weilInertia K).mul_mem h1.1 h2.1)
          (by rw [map_mul, h1.2, h2.2, h12.2]; rfl), map_mul] }
  have hχ₀_eq : ∀ w ∈ weilInertia K, ∀ τ : L ≃ₐ[maxUnramifiedSubfield K L] L,
      weilRestrictNormal K L w = τ.restrictScalars K → χ₀ τ = weilCharOfUnitChar K χ w :=
    fun w hw τ hτ ↦
      hwd_χ (exists_mem_weilInertia_restrictNormal_eq K L τ).choose_spec.1 hw
        ((exists_mem_weilInertia_restrictNormal_eq K L τ).choose_spec.2.trans hτ.symm)
  obtain ⟨e, he⟩ := inertiaFDRep_spec K R L hL
  let iso : inertiaFDRep K R L hL ≅ FDRep.ofLinearCharacter χ₀ :=
    (e.toFDRepIso (X := inertiaFDRep K R L hL)
      (Y := FDRep.of (Representation.ofLinearCharacter χ₀)) fun τ x ↦ by
        obtain ⟨w, hwI, hwτ⟩ := exists_mem_weilInertia_restrictNormal_eq K L τ
        rw [he w hwI τ hwτ x, FDRep.of_ρ', Representation.ofLinearCharacter_apply,
          hχ₀_eq w hwI τ hwτ]; rfl) ≪≫ (eqToIso (FDRep.ofLinearCharacter_def χ₀)).symm
  have hcond_eq : artinConductorExponent (maxUnramifiedSubfield K L) L χ₀ =
      unitCharConductorExp K χ := eq_of_forall_ge_iff fun n ↦ by
    rw [artinConductorExponent_le_iff, unitCharConductorExp_le_iff K hχ,
      ← weilUpperRamificationGroup_le_ker_weilCharOfUnitChar_iff K χ n]
    have hup : (upperRamificationGroup K L ⟨n, Nat.cast_mem_ramificationIndexDomain n⟩).comap
        (AlgEquiv.restrictScalarsHom (S := maxUnramifiedSubfield K L) K) =
        upperRamificationGroup (maxUnramifiedSubfield K L) L
          ⟨n, Nat.cast_mem_ramificationIndexDomain n⟩ := by
      have hc := comap_restrictScalarsHom_upperRamificationGroup K (maxUnramifiedSubfield K L) L
        ⟨n, Nat.cast_mem_ramificationIndexDomain n⟩
      rwa [inverseHerbrand_of_isUnramified K (maxUnramifiedSubfield K L)] at hc
    refine ⟨fun hle w hw ↦ ?_, fun hle τ hτ ↦ ?_⟩
    · have hwI := weilUpperRamificationGroup_le_weilInertia K (Nat.cast_nonneg n) hw
      have hwG : weilRestrictNormal K L w ∈
          upperRamificationGroup K L ⟨n, Nat.cast_mem_ramificationIndexDomain n⟩ :=
        (map_weilRestrictNormal_weilUpperRamificationGroup K L
          (v := ⟨n, Nat.cast_mem_ramificationIndexDomain n⟩) (Nat.cast_nonneg n)) ▸
          Subgroup.mem_map_of_mem _ hw
      obtain ⟨τ, hτw⟩ : weilRestrictNormal K L w ∈
          (AlgEquiv.restrictScalarsHom (S := maxUnramifiedSubfield K L) (A := L) K).range := by
        rw [range_restrictScalarsHom_maxUnramifiedSubfield K L,
          ← map_weilRestrictNormal_weilInertia K L]; exact Subgroup.mem_map_of_mem _ hwI
      have h1 : χ₀ τ = 1 := hle (by rw [← hup, Subgroup.mem_comap]; rwa [hτw])
      rwa [hχ₀_eq w hwI τ hτw.symm] at h1
    · obtain ⟨w, hw, hwτ⟩ : τ.restrictScalars K ∈
          (weilUpperRamificationGroup K ⟨n, Nat.cast_mem_ramificationIndexDomain n⟩).map
            (weilRestrictNormal K L) := by
        rw [map_weilRestrictNormal_weilUpperRamificationGroup K L (Nat.cast_nonneg n)]
        rw [← hup] at hτ; exact hτ
      rw [MonoidHom.mem_ker,
        hχ₀_eq w (weilUpperRamificationGroup_le_weilInertia K (Nat.cast_nonneg n) hw) τ hwτ]
      exact hle hw
  have haI : canonicalInertiaArtinConductor K R hopen = unitCharConductorExp K χ := by
    rw [canonicalInertiaArtinConductor_eq_inertiaFDRep K R hopen L hL,
      artinConductor_congr _ L iso, artinConductor_ofLinearCharacter, hcond_eq]
  have hmon0 : R.monodromyConductor (weilInertia K) = 0 :=
    (R.monodromyConductor_eq_zero_iff (weilInertia K)).mpr fun v _ ↦ by
      rw [WDRep.mem_monodromyFixed]; rfl
  refine ⟨by rw [canonicalWDArtinConductor, haI, hmon0, add_zero], ?_⟩
  change canonicalSwanConductor K R hopen = unitCharConductorExp K χ - 1
  have hdecomp := canonicalInertiaArtinConductor_eq_swan_add K R hopen; rw [haI] at hdecomp
  by_cases hunr : unitFiltration K 0 ≤ χ.ker
  · have hc0 := (unitCharConductorExp_eq_zero_iff K hχ).mpr hunr; omega
  · have hcod1 : R.inertiaCodim (weilInertia K) = 1 := by
      rw [wdRep_inertiaCodim_eq_sub, show R.inertiaFixed (weilInertia K) = ⊥ from
        WDRep.inertiaFixed_ofChar_of_not_le _
          (mt (weilInertia_le_ker_weilCharOfUnitChar_iff K χ).mp hunr),
        finrank_bot, Module.finrank_self]
    omega
/-- **Exact Swan Conductor of a Rank-1 Smooth Character**: $\mathrm{sw}(\chi) = 0 \iff
U(K, 1) \le \ker \chi$. -/
theorem canonicalSwanConductor_ofChar_eq_zero_iff {E : Type*} [Field E] [CharZero E]
    {ν : WeilGroup K →* Eˣ} {χ : Kˣ →* Eˣ} (hχ : IsSmoothUnitChar K χ) :
    canonicalSwanConductor K (WDRep.ofChar E ν (weilCharOfUnitChar K χ))
        (hasOpenInertiaKernel_ofChar K hχ) = 0 ↔ unitFiltration K 1 ≤ χ.ker := by
  rw [(canonicalWDArtinConductor_ofChar K hχ).2, Nat.sub_eq_zero_iff_le,
    unitCharConductorExp_le_iff K hχ]
/-- Every smooth principal series `principalSeriesWD K E χ₁ χ₂` has an open inertia kernel. -/
theorem hasOpenInertiaKernel_principalSeriesWD (E : Type*) [Field E] [CharZero E]
    {χ₁ χ₂ : Kˣ →* Eˣ} (h₁ : IsSmoothUnitChar K χ₁) (h₂ : IsSmoothUnitChar K χ₂) :
    WDRep.HasOpenInertiaKernel K (principalSeriesWD K E χ₁ χ₂) :=
  hasOpenInertiaKernel_directSum K (hasOpenInertiaKernel_ofChar K h₁)
    (hasOpenInertiaKernel_ofChar K h₂)
/-- **Exact Artin & Swan Conductor Formula for Principal Series `principalSeriesWD K E χ₁ χ₂`**:
$a = c(\chi_1) + c(\chi_2)$ and $\mathrm{sw} = \max(c(\chi_1) - 1, 0) + \max(c(\chi_2) - 1, 0)$.
-/
theorem canonicalWDArtinConductor_principalSeriesWD (E : Type*) [Field E] [CharZero E]
    {χ₁ χ₂ : Kˣ →* Eˣ} (h₁ : IsSmoothUnitChar K χ₁) (h₂ : IsSmoothUnitChar K χ₂) :
    canonicalWDArtinConductor K (principalSeriesWD K E χ₁ χ₂)
        (hasOpenInertiaKernel_principalSeriesWD K E h₁ h₂) =
        unitCharConductorExp K χ₁ + unitCharConductorExp K χ₂ ∧
    canonicalSwanConductor K (principalSeriesWD K E χ₁ χ₂)
        (hasOpenInertiaKernel_principalSeriesWD K E h₁ h₂) =
        (unitCharConductorExp K χ₁ - 1) + (unitCharConductorExp K χ₂ - 1) := by
  have hds := canonicalWDArtinConductor_directSum K
    (WDRep.ofChar E (residueWeilNormChar K E) (weilCharOfUnitChar K χ₁))
    (WDRep.ofChar E (residueWeilNormChar K E) (weilCharOfUnitChar K χ₂))
    (hasOpenInertiaKernel_ofChar K h₁) (hasOpenInertiaKernel_ofChar K h₂)
  have hc₁ := canonicalWDArtinConductor_ofChar K (ν := residueWeilNormChar K E) h₁
  have hc₂ := canonicalWDArtinConductor_ofChar K (ν := residueWeilNormChar K E) h₂
  exact ⟨hds.2.2.trans (by rw [hc₁.1, hc₂.1]), hds.1.trans (by rw [hc₁.2, hc₂.2])⟩
private lemma twistedSpecialRep_rho_eval {E : Type*} [Field E] {W : Type*} [Group W]
    (ν χ : W →* Eˣ) (n : ℕ+) (w : W) (v : Fin n → E) (j : Fin n) :
    (twistedSpecialRep E ν χ n).rho w v j = (χ w : E) * ((ν w : E) ^ (j : ℕ) * v j) := by
  change ((specialRep E ν n).twistByChar χ).rho w v j = _
  rw [WDRep.twistByChar_rho_apply, Pi.smul_apply, smul_eq_mul, specialRep_rho_apply]
/-- Every twisted Steinberg representation `Sp(n) ⊗ χ` for smooth `χ` has an open inertia kernel. -/
theorem hasOpenInertiaKernel_twistedSpecialRep (E : Type*) [Field E] [CharZero E]
    {χ : Kˣ →* Eˣ} (hχ : IsSmoothUnitChar K χ) (n : ℕ+) :
    WDRep.HasOpenInertiaKernel K
      (twistedSpecialRep E (residueWeilNormChar K E) (weilCharOfUnitChar K χ) n) := by
  obtain ⟨J, hJo, hJ⟩ := hasOpenInertiaKernel_ofChar K (ν := residueWeilNormChar K E) hχ
  refine ⟨J, hJo, fun u hu ↦ LinearEquiv.ext fun v ↦ funext fun i ↦ ?_⟩
  have h1 := LinearEquiv.congr_fun (hJ u hu) (1 : E)
  change (weilCharOfUnitChar K χ (inertiaToWeil K u) : E) * (1 : E) = (1 : E) at h1
  rw [mul_one] at h1
  have hν1 : (residueWeilNormChar K E (inertiaToWeil K u) : E) = 1 :=
    congrArg Units.val (weilInertia_le_ker_residueWeilNormChar K E (weilDegree_inertiaToWeil u))
  change (twistedSpecialRep E (residueWeilNormChar K E) (weilCharOfUnitChar K χ) n).rho
    (inertiaToWeil K u) v i = v i
  rw [twistedSpecialRep_rho_eval, h1, hν1, one_pow, one_mul, one_mul]
/-- **Exact Steinberg Conductor (Unramified Twist)**: for any unramified character $\chi$,
`Sp(2) ⊗ χ` has $a = 1$, $\mathrm{sw} = 0$, $a_I = 0$, and $N \ne 0$. -/
theorem canonicalWDArtinConductor_twistedSpecialRep_unramified (E : Type*) [Field E] [CharZero E]
    {χ : Kˣ →* Eˣ} (hunr : unitFiltration K 0 ≤ χ.ker) :
    let hχ : IsSmoothUnitChar K χ := ⟨0, hunr⟩
    let R := twistedSpecialRep E (residueWeilNormChar K E) (weilCharOfUnitChar K χ) 2
    canonicalWDArtinConductor K R (hasOpenInertiaKernel_twistedSpecialRep K E hχ 2) = 1 ∧
    canonicalSwanConductor K R (hasOpenInertiaKernel_twistedSpecialRep K E hχ 2) = 0 ∧
    canonicalInertiaArtinConductor K R (hasOpenInertiaKernel_twistedSpecialRep K E hχ 2) = 0 ∧
    R.monodromy ≠ 0 := by
  let hχ : IsSmoothUnitChar K χ := ⟨0, hunr⟩
  let R := twistedSpecialRep E (residueWeilNormChar K E) (weilCharOfUnitChar K χ) 2
  have hopen := hasOpenInertiaKernel_twistedSpecialRep K E hχ 2
  have hI_χ := (weilInertia_le_ker_weilCharOfUnitChar_iff K χ).mpr hunr
  have hI_ν := weilInertia_le_ker_residueWeilNormChar K E
  have htriv : ∀ i ∈ weilInertia K, R.rho i = 1 := fun w hw ↦ LinearEquiv.ext fun v ↦
    funext fun j ↦ by
      change R.rho w v j = v j
      rw [twistedSpecialRep_rho_eval, congrArg Units.val (hI_χ hw),
        congrArg Units.val (hI_ν hw)]; simp
  obtain ⟨hsw0, haI0⟩ := canonicalInertiaArtinConductor_eq_zero_of_unramified K R hopen htriv
  obtain ⟨L, _, _, hL⟩ := exists_isInertiaSplittingField_of_hasOpenInertiaKernel K hopen
  have ha1 : canonicalWDArtinConductor K R hopen = 1 := by
    apply Nat.cast_injective (R := ℚ)
    rw [(canonicalWDArtinConductor_eq_wdRep K R hopen L hL).2,
      wdArtinConductor_twistedSpecialRep_of_le _ 2 _ hI_ν hI_χ]; norm_num
  refine ⟨ha1, hsw0, haI0, fun hN0 ↦ ?_⟩
  have h1 : R.monodromy (Pi.single (M := fun _ : Fin (2 : ℕ+) ↦ E) ⟨0, by decide⟩ (1 : E))
      ⟨1, by decide⟩ = 1 := by
    change specialMonodromy E 2 (Pi.single (M := fun _ : Fin (2 : ℕ+) ↦ E) ⟨0, by decide⟩ (1 : E))
      ⟨1, by decide⟩ = 1
    rw [specialMonodromy_apply]
    exact Pi.single_eq_same (M := fun _ : Fin (2 : ℕ+) ↦ E) ⟨0, by decide⟩ (1 : E)
  rw [hN0, LinearMap.zero_apply, Pi.zero_apply] at h1; exact zero_ne_one h1

/-- **Exact Steinberg Conductor (Ramified Twist)**: for any ramified smooth character $\chi$,
`Sp(2) ⊗ χ` has $a = 2 c(\chi)$ and $\mathrm{sw} = 2 (c(\chi) - 1)$. -/
theorem canonicalWDArtinConductor_twistedSpecialRep_ramified (E : Type*) [Field E] [CharZero E]
    {χ : Kˣ →* Eˣ} (hχ : IsSmoothUnitChar K χ) (hram : ¬ unitFiltration K 0 ≤ χ.ker) :
    let R := twistedSpecialRep E (residueWeilNormChar K E) (weilCharOfUnitChar K χ) 2
    canonicalWDArtinConductor K R (hasOpenInertiaKernel_twistedSpecialRep K E hχ 2) =
        2 * unitCharConductorExp K χ ∧
    canonicalSwanConductor K R (hasOpenInertiaKernel_twistedSpecialRep K E hχ 2) =
        2 * (unitCharConductorExp K χ - 1) := by
  let R := twistedSpecialRep E (residueWeilNormChar K E) (weilCharOfUnitChar K χ) 2
  let hopen := hasOpenInertiaKernel_twistedSpecialRep K E hχ 2
  let P := principalSeriesWD K E χ χ
  let hopenP := hasOpenInertiaKernel_principalSeriesWD K E hχ hχ
  have hI_ν := weilInertia_le_ker_residueWeilNormChar K E
  have hI_not := mt (weilInertia_le_ker_weilCharOfUnitChar_iff K χ).mp hram
  obtain ⟨L₁, _, _, hL₁⟩ := exists_isInertiaSplittingField_of_hasOpenInertiaKernel K hopen
  obtain ⟨L₂, _, _, hL₂⟩ := exists_isInertiaSplittingField_of_hasOpenInertiaKernel K hopenP
  let L : IntermediateField K (AlgebraicClosure K) := L₁ ⊔ L₂
  have _ : Module.Finite K L := IntermediateField.finiteDimensional_sup L₁ L₂
  have _ : IsGalois K L := inferInstance
  let e : (Fin (2 : ℕ+) → E) ≃ₗ[E] (E × E) :=
    { toFun := fun v ↦ (v ⟨0, by decide⟩, v ⟨1, by decide⟩)
      invFun := fun p i ↦ if i.1 = 0 then p.1 else p.2
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      left_inv := fun v ↦ funext fun ⟨i, hi⟩ ↦ by
        have hc : i = 0 ∨ i = 1 := by simp only [PNat.val_ofNat] at hi; omega
        rcases hc with rfl | rfl <;> rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  have he_comm : ∀ w ∈ weilInertia K, ∀ v : Fin (2 : ℕ+) → E,
      e (R.rho w v) = P.rho w (e v) := fun w hw v ↦ by
    have hν1 : (residueWeilNormChar K E w : E) = 1 := congrArg Units.val (hI_ν hw)
    apply Prod.ext
    · change R.rho w v ⟨0, by decide⟩ =
        (WDRep.ofChar E (residueWeilNormChar K E) (weilCharOfUnitChar K χ)).rho w (v ⟨0, by decide⟩)
      rw [twistedSpecialRep_rho_eval, WDRep.ofChar_rho_apply]; simp
    · change R.rho w v ⟨1, by decide⟩ =
        (WDRep.ofChar E (residueWeilNormChar K E) (weilCharOfUnitChar K χ)).rho w (v ⟨1, by decide⟩)
      rw [twistedSpecialRep_rho_eval, WDRep.ofChar_rho_apply, hν1]; simp
  have hcod_eq : ∀ H : Subgroup (WeilGroup K), H ≤ weilInertia K →
      R.inertiaCodim H = P.inertiaCodim H := fun H hHI ↦ by
    have heH : R.inertiaFixed H ≃ₗ[E] P.inertiaFixed H :=
      { toFun := fun x ↦ ⟨e x.1, fun w hw ↦ by rw [← he_comm w (hHI hw) x.1, x.2 w hw]⟩
        invFun := fun y ↦ ⟨e.symm y.1, fun w hw ↦ e.injective <| by
          rw [he_comm w (hHI hw) (e.symm y.1), e.apply_symm_apply, y.2 w hw]⟩
        map_add' := fun _ _ ↦ Subtype.ext (map_add e _ _)
        map_smul' := fun _ _ ↦ Subtype.ext (map_smul e _ _)
        left_inv := fun _ ↦ Subtype.ext (e.symm_apply_apply _)
        right_inv := fun _ ↦ Subtype.ext (e.apply_symm_apply _) }
    have hqR := Submodule.finrank_quotient_add_finrank (R.inertiaFixed H)
    have hqP := Submodule.finrank_quotient_add_finrank (P.inertiaFixed H)
    rw [WDRep.inertiaCodim_eq_finrank_quotient, WDRep.inertiaCodim_eq_finrank_quotient]
    have hdim := e.finrank_eq; have hfix := heH.finrank_eq; omega
  have hsw : canonicalSwanConductor K R hopen = canonicalSwanConductor K P hopenP :=
    Nat.cast_injective (R := ℚ) <| by
      rw [canonicalSwanConductor_eq_wdRep K R hopen L (hL₁.mono K (M := L) le_sup_left),
        canonicalSwanConductor_eq_wdRep K P hopenP L (hL₂.mono K (M := L) le_sup_right)]
      change ((canonicalWeilRamificationFiltration K L).steps.map fun p ↦
        p.2 * (R.inertiaCodim p.1 : ℚ)).sum =
        ((canonicalWeilRamificationFiltration K L).steps.map fun p ↦
          p.2 * (P.inertiaCodim p.1 : ℚ)).sum
      congr 1; exact List.map_congr_left fun p hp ↦ by
        rw [hcod_eq p.1 ((canonicalWeilRamificationFiltration K L).le_inertia p hp)]
  have hmonR : R.monodromyConductor (weilInertia K) = 0 :=
    (R.monodromyConductor_eq_zero_iff (weilInertia K)).mpr <| by
      rw [twistedSpecialRep_inertiaFixed_of_not_le (K := E)
        (ν := residueWeilNormChar K E) (weilCharOfUnitChar K χ) 2 hI_ν hI_not]; exact bot_le
  have hP := canonicalWDArtinConductor_principalSeriesWD K E hχ hχ
  have hmonP : P.monodromyConductor (weilInertia K) = 0 :=
    (P.monodromyConductor_eq_zero_iff (weilInertia K)).mpr fun v _ ↦ by
      rw [WDRep.mem_monodromyFixed, principalSeriesWD_monodromy_eq_zero]; rfl
  have hP_I : canonicalInertiaArtinConductor K P hopenP =
      unitCharConductorExp K χ + unitCharConductorExp K χ := by
    have h := hP.1; rw [canonicalWDArtinConductor, hmonP, add_zero] at h; exact h
  exact ⟨by rw [canonicalWDArtinConductor, canonicalInertiaArtinConductor, hsw,
    hcod_eq (weilInertia K) le_rfl, ← canonicalInertiaArtinConductor, hP_I, hmonR]; omega,
    by rw [hsw, hP.2]; omega⟩
end ExactFormulas
end LocalIntermediateHelpers
end CanonicalConductors
section TowerInductionAndCyclotomic
/-- **Tower Induction Conductor Formula (Discriminant Form)**:
$a(\mathrm{Ind}_H^G \theta) = v_K(\mathfrak{d}_{F/K}) \cdot \dim \theta + f(F/K) \cdot a(\theta)$
for every tower $L/F/K$ of nonarchimedean local fields ($L/K$ Galois). -/
theorem artinConductor_indFDRep_discriminant_tower (K' F L : Type*)
    [Field K'] [ValuativeRel K'] [TopologicalSpace K'] [IsNonarchimedeanLocalField K']
    [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra K' F] [ValuativeExtension K' F] [Algebra F L] [ValuativeExtension F L]
    [Module.Finite F L] [Algebra K' L] [ValuativeExtension K' L] [Module.Finite K' L]
    [IsGalois K' L] [IsScalarTower K' F L] {k : Type*} [Field k] [CharZero k]
    (U : FDRep k (L ≃ₐ[F] L)) :
    have _ : IsGalois F L := IsGalois.tower_top_of_isGalois K' F L
    have _ : Module.Finite K' F := Module.Finite.left K' F L
    have _ : Algebra.IsSeparable K' F := Algebra.isSeparable_tower_bot_of_isSeparable K' F L
    LocalFieldsRamification.artinConductor K' L
        (indFDRep ((Action.res (FGModuleCat k)
          (restrictScalarsRangeEquiv K' F L).toMonoidHom).obj U)) =
      discriminantExponent K' F * Module.finrank k U +
        inertiaDegree K' F * LocalFieldsRamification.artinConductor F L U := by
  have _ : IsGalois F L := IsGalois.tower_top_of_isGalois K' F L
  have _ : Module.Finite K' F := Module.Finite.left K' F L
  have _ : Algebra.IsSeparable K' F := Algebra.isSeparable_tower_bot_of_isSeparable K' F L
  rw [artinConductor_indFDRep_tower K' F L U, mul_add, ← mul_assoc,
    ← discriminantExponent_eq_inertiaDegree_mul_differentExponent K' F]
/-- **Prime-Level Cyclotomic Tame Character Conductor Bridge**: for any prime $p$ and local-field
model $F$ of $\mathbb{Q}_p(\zeta_p)$, $F/\mathbb{Q}_p$ is tamely totally ramified of degree $p - 1$,
and every nontrivial character $\chi : \mathrm{Gal}(F/\mathbb{Q}_p) \to E^\times$ has $a(\chi) = 1$
and $\mathrm{sw}(\chi) = 0$. -/
theorem cyclotomic_prime_tame_char_conductor (p : ℕ) [hp : Fact p.Prime]
    (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [Algebra ℚ_[p] F] [ValuativeExtension ℚ_[p] F] [IsCyclotomicExtension {p} ℚ_[p] F]
    [IsGalois ℚ_[p] F] {E : Type*} [Field E] [CharZero E]
    (χ : (F ≃ₐ[ℚ_[p]] F) →* Eˣ) (hχ : χ ≠ 1) :
    let _ : Module.Finite ℚ_[p] F := finite_cyclotomic_prime p F
    ramificationIndex ℚ_[p] F = p - 1 ∧ inertiaDegree ℚ_[p] F = 1 ∧
    LocalFieldsRamification.swanConductor ℚ_[p] F (FDRep.ofLinearCharacter χ) = 0 ∧
    LocalFieldsRamification.artinConductor ℚ_[p] F (FDRep.ofLinearCharacter χ) = 1 := by
  let _ : Module.Finite ℚ_[p] F := finite_cyclotomic_prime p F
  have he := ramificationIndex_cyclotomic_prime p F
  have htame : IsTamelyRamified ℚ_[p] F := by
    rw [isTamelyRamified_iff_natCast_ne_zero, he]; let _ := Fintype.ofFinite 𝓀[ℚ_[p]]
    have _ : CharP 𝓀[ℚ_[p]] p := charP_residueField_of_natCard (Padic.natCard_residueField p)
    rw [Ne, CharP.cast_eq_zero_iff 𝓀[ℚ_[p]] p (p - 1)]
    exact Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt hp.out.one_lt) (Nat.sub_lt hp.out.pos one_pos)
  have hG1 := (lowerRamificationGroup_one_eq_bot_iff_isTamelyRamified ℚ_[p] F).mpr htame
  have hG0 := (lowerRamificationGroup_zero_eq_top_iff ℚ_[p] F).mpr
    (isTotallyRamified_cyclotomic_prime p F)
  have hsw : LocalFieldsRamification.swanConductor ℚ_[p] F (FDRep.ofLinearCharacter χ) = 0 :=
    (swanConductor_eq_zero_iff ℚ_[p] F _).mpr fun σ hσ ↦ by
      rw [hG1, Subgroup.mem_bot] at hσ; subst hσ; exact map_one _
  have hinv0 : Module.finrank E (Representation.invariants
      (Subgroup.resFDRep (lowerRamificationGroup ℚ_[p] F 0)
        (FDRep.ofLinearCharacter χ)).ρ) = 0 := by
    have hbot : Representation.invariants
        ((Representation.ofLinearCharacter χ).comp (lowerRamificationGroup ℚ_[p] F 0).subtype) =
        ⊥ := (Submodule.eq_bot_iff _).mpr fun x hx ↦ by
      by_contra hx0; apply hχ; ext σ; have hxg := hx ⟨σ, by rw [hG0]; trivial⟩
      rw [MonoidHom.comp_apply, Subgroup.coe_subtype, Representation.ofLinearCharacter_apply] at hxg
      exact mul_right_cancel₀ hx0 (hxg.trans (one_mul x).symm)
    rw [show Module.finrank E (Representation.invariants
          (Subgroup.resFDRep (lowerRamificationGroup ℚ_[p] F 0)
            (FDRep.ofLinearCharacter χ)).ρ) =
        Module.finrank E (Representation.invariants
          ((Representation.ofLinearCharacter χ).comp
            (lowerRamificationGroup ℚ_[p] F 0).subtype)) by
      rw [FDRep.ofLinearCharacter_def]; rfl, hbot, finrank_bot]
  exact ⟨he, inertiaDegree_cyclotomic_prime p F, hsw, by
    rw [artinConductor_eq_sub_of_swanConductor_eq_zero ℚ_[p] F hsw,
      FDRep.finrank_ofLinearCharacter, hinv0]⟩
end TowerInductionAndCyclotomic
end PaperLib.NumberTheory.LocalField.WeilConductorBridge
