/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Transfer.EtaleCohomologyTrace


/-!
# Hecke–Galois Eigenspaces, Alternating Trace Non-Vanishing, and Hodge–Tate Extraction

This module establishes the representation-theoretic and $p$-adic Hodge-theoretic eigenspace
machinery connecting graded Hecke--Galois alternating traces on `ℓ`-adic cohomology to continuous
finite-dimensional Galois representations and Hodge--Tate weight occurrence.

## Main definitions

* `PaperLib.Transfer.gradedGroupAction`: transparent constructor of a `GradedHeckeFrobAction`
  from a commuting graded `(ℋ, Γ)`-action at a group element `g : Γ`.
* `PaperLib.Transfer.ellAdicBaseChangeGalAct`: scalar-extended `Γ`-action on
  `K ⊗[ℚ_[ℓ]] V^i(Y)` induced by `ellAdicCohom.galoisAction`.
* `PaperLib.Transfer.gradedHeckeEigenspace`, `PaperLib.Transfer.gradedHeckeIsotypic`:
  degreewise strict simultaneous Hecke eigenspaces and generalized Hecke-isotypic components.
* `PaperLib.Transfer.baseChangeCpMap`: canonical `ℂ_[p]`-linear extension
  `ℂ_[p] ⊗[ℤ_[p]] T →ₗ[ℂ_[p]] (m → ℂ_[p])` of a `ℚ_[p]`-linear realization
  `φ : T →ₗ[ℚ_[p]] (m → PadicAlgCl p)` along `γ : PadicAlgCl p →ₐ[ℤ_[p]] ℂ_[p]`.

## Main results

* `PaperLib.Transfer.exists_simple_hecke_galois_submodule_of_genEigenspace_ne_bot`,
  `PaperLib.Transfer.hecke_acts_by_char_on_simple_subquotient`: extraction of a nonzero simple
  `(ℋ, Γ)`-submodule on which `ℋ` acts strictly by `χ`, and scalarity of `ℋ` on every simple
  subquotient of a generalized `χ`-eigenspace.
* `PaperLib.Transfer.exists_heckeIsotypic_projection`,
  `PaperLib.Transfer.exists_hecke_separator_graded`: canonical `(ℋ, Γ)`-equivariant isotypic
  projectors and universal character-separating Hecke operators isolating `λ`-isotypic
  alternating traces.
* `PaperLib.Transfer.exists_simple_hecke_galois_submodule_of_isotypic_alternatingTrace_ne_zero`,
  `PaperLib.Transfer.exists_simple_hecke_galois_submodule_of_separated_alternatingTrace_ne_zero`:
  alternating trace non-vanishing forces a cohomological degree `i` carrying a nonzero simple
  `(ℋ, Γ)`-submodule with Hecke character `λ`.
* `PaperLib.Transfer.exists_galRep_of_invariant_submodule`,
  `PaperLib.Transfer.continuous_galRep_of_ellAdic_submodule`,
  `PaperLib.Transfer.isGoodAt_galRep_of_ellAdic_submodule`: matrix `GalRep` realization of any
  `Gal(Ω/E)`-invariant `ellAdicCohom` submodule with automatic continuity and unramifiedness away
  from `ℓ`.
* `PaperLib.Transfer.jump_ne_zero_of_hasHodgeTateWeight_map`,
  `PaperLib.Transfer.occursInWeight_of_ellAdic_hodgeTateWeight`,
  `PaperLib.Transfer.occursInWeight_cyclotomicTwist_of_ellAdic_shifted_hodgeTateWeight`:
  direct Hodge--Tate weight transfer from `HasHodgeTateWeight` vectors in `ℂ_[p] ⊗ V^n(Y)` to
  `Period.jump ≠ 0` and `OccursInWeight` (including cyclotomic shifts).

## References

* R. E. Kottwitz, *Points on some Shimura varieties over finite fields*, J. Amer. Math. Soc. **5**
  (1992), no. 2, 373–444, DOI 10.1090/S0894-0347-1992-1124982-1.
* M. Harris and R. Taylor, *The Geometry and Cohomology of Some Simple Shimura Varieties*,
  Ann. of Math. Stud. **151**, Princeton Univ. Press, 2001, DOI 10.1515/9781400837205.
* S. W. Shin, *Galois representations arising from some compact Shimura varieties*,
  Ann. of Math. (2) **173** (2011), no. 3, 1645–1741, DOI 10.4007/annals.2011.173.3.9.
* A. Caraiani, *Local-global compatibility and the action of monodromy on nearby cycles*,
  Duke Math. J. **161** (2012), no. 12, 2311–2413, DOI 10.1215/00127094-1723706.
-/

noncomputable section

public section

namespace PaperLib.Transfer

open PaperLib
open PaperLib.EtaleCohomologyTrace
open scoped TensorProduct

/-! ## Section 1: Graded Hecke–Galois actions and alternating trace non-vanishing -/

section EllAdicGalAct

universe u


end EllAdicGalAct

section HeckeEigenspaceNonvanishing

open Module Submodule LinearMap Finset Matrix

universe u v w

variable {K : Type u} [Field K] {ℋ : Type w} [CommRing ℋ] [Algebra K ℋ]
variable {Γ : Type*} [Group Γ]

/-- Transparent `GradedHeckeFrobAction` determined by a commuting graded `(ℋ, Γ)`-action at
`g : Γ`. -/
@[expose]
def gradedGroupAction {topDeg : ℕ} {H : Fin (topDeg + 1) → Type v}
    [∀ i, AddCommGroup (H i)] [∀ i, Module K (H i)]
    (heckeAct : ∀ i : Fin (topDeg + 1), ℋ →ₐ[K] Module.End K (H i))
    (galAct : ∀ i : Fin (topDeg + 1), Γ →* Module.End K (H i))
    (hcomm : ∀ (i : Fin (topDeg + 1)) (T : ℋ) (γ : Γ), Commute (heckeAct i T) (galAct i γ))
    (g : Γ) : GradedHeckeFrobAction K ℋ topDeg H :=
  ⟨heckeAct, fun i ↦ galAct i g, fun i T ↦ hcomm i T g⟩

/-- Degree-`i` strict simultaneous Hecke `χ`-eigenspace of a graded Hecke action `heckeAct`. -/
@[expose]
def gradedHeckeEigenspace {topDeg : ℕ} {H : Fin (topDeg + 1) → Type v}
    [∀ i, AddCommGroup (H i)] [∀ i, Module K (H i)]
    (heckeAct : ∀ i : Fin (topDeg + 1), ℋ →ₐ[K] Module.End K (H i))
    (χ : ℋ →ₐ[K] K) (i : Fin (topDeg + 1)) : Submodule K (H i) :=
  ⨅ T : ℋ, (heckeAct i T).eigenspace (χ T)

/-- Degree-`i` generalized Hecke-isotypic component for `χ` of a graded Hecke action `heckeAct`. -/
@[expose]
def gradedHeckeIsotypic {topDeg : ℕ} {H : Fin (topDeg + 1) → Type v}
    [∀ i, AddCommGroup (H i)] [∀ i, Module K (H i)]
    (heckeAct : ∀ i : Fin (topDeg + 1), ℋ →ₐ[K] Module.End K (H i))
    (χ : ℋ →ₐ[K] K) (i : Fin (topDeg + 1)) : Submodule K (H i) :=
  ⨅ T : ℋ, (heckeAct i T).maxGenEigenspace (χ T)

/-- Membership characterization for `gradedHeckeEigenspace`. -/
lemma mem_gradedHeckeEigenspace_iff {topDeg : ℕ} {H : Fin (topDeg + 1) → Type v}
    [∀ i, AddCommGroup (H i)] [∀ i, Module K (H i)]
    (heckeAct : ∀ i : Fin (topDeg + 1), ℋ →ₐ[K] Module.End K (H i))
    (χ : ℋ →ₐ[K] K) (i : Fin (topDeg + 1)) {v : H i} :
    v ∈ gradedHeckeEigenspace heckeAct χ i ↔ ∀ T : ℋ, heckeAct i T v = χ T • v := by
  simp only [gradedHeckeEigenspace, Submodule.mem_iInf, Module.End.mem_eigenspace_iff]

/-- Membership characterization for `gradedHeckeIsotypic`. -/
lemma mem_gradedHeckeIsotypic_iff {topDeg : ℕ} {H : Fin (topDeg + 1) → Type v}
    [∀ i, AddCommGroup (H i)] [∀ i, Module K (H i)]
    (heckeAct : ∀ i : Fin (topDeg + 1), ℋ →ₐ[K] Module.End K (H i))
    (χ : ℋ →ₐ[K] K) (i : Fin (topDeg + 1)) {v : H i} :
    v ∈ gradedHeckeIsotypic heckeAct χ i ↔
      ∀ T : ℋ, ∃ k : ℕ, ((heckeAct i T - χ T • 1) ^ k) v = 0 := by
  simp only [gradedHeckeIsotypic, Submodule.mem_iInf, Module.End.mem_maxGenEigenspace]

/-- `heckeEigenspace` on `gradedGroupAction` coincides with `gradedHeckeEigenspace`. -/
@[simp]
lemma gradedGroupAction_heckeEigenspace {topDeg : ℕ} {H : Fin (topDeg + 1) → Type v}
    [∀ i, AddCommGroup (H i)] [∀ i, Module K (H i)]
    (heckeAct : ∀ i : Fin (topDeg + 1), ℋ →ₐ[K] Module.End K (H i))
    (galAct : ∀ i : Fin (topDeg + 1), Γ →* Module.End K (H i))
    (hcomm : ∀ (i : Fin (topDeg + 1)) (T : ℋ) (γ : Γ), Commute (heckeAct i T) (galAct i γ))
    (g : Γ) (χ : ℋ →ₐ[K] K) (i : Fin (topDeg + 1)) :
    (gradedGroupAction heckeAct galAct hcomm g).heckeEigenspace χ i =
      gradedHeckeEigenspace heckeAct χ i := by
  ext v
  rw [GradedHeckeFrobAction.mem_heckeEigenspace_iff, mem_gradedHeckeEigenspace_iff]
  rfl

/-- `heckeIsotypic` on `gradedGroupAction` coincides with `gradedHeckeIsotypic`. -/
@[simp]
lemma gradedGroupAction_heckeIsotypic {topDeg : ℕ} {H : Fin (topDeg + 1) → Type v}
    [∀ i, AddCommGroup (H i)] [∀ i, Module K (H i)]
    (heckeAct : ∀ i : Fin (topDeg + 1), ℋ →ₐ[K] Module.End K (H i))
    (galAct : ∀ i : Fin (topDeg + 1), Γ →* Module.End K (H i))
    (hcomm : ∀ (i : Fin (topDeg + 1)) (T : ℋ) (γ : Γ), Commute (heckeAct i T) (galAct i γ))
    (g : Γ) (χ : ℋ →ₐ[K] K) (i : Fin (topDeg + 1)) :
    (gradedGroupAction heckeAct galAct hcomm g).heckeIsotypic χ i =
      gradedHeckeIsotypic heckeAct χ i := by
  ext v
  rw [GradedHeckeFrobAction.mem_heckeIsotypic_iff, mem_gradedHeckeIsotypic_iff]
  rfl

/-- Strict simultaneous Hecke eigenspace is contained in the generalized Hecke-isotypic space. -/
lemma gradedHeckeEigenspace_le_gradedHeckeIsotypic {topDeg : ℕ} {H : Fin (topDeg + 1) → Type v}
    [∀ i, AddCommGroup (H i)] [∀ i, Module K (H i)]
    (heckeAct : ∀ i : Fin (topDeg + 1), ℋ →ₐ[K] Module.End K (H i))
    (χ : ℋ →ₐ[K] K) (i : Fin (topDeg + 1)) :
    gradedHeckeEigenspace heckeAct χ i ≤ gradedHeckeIsotypic heckeAct χ i :=
  fun _ hv ↦ (mem_gradedHeckeIsotypic_iff heckeAct χ i).mpr fun T ↦
    ⟨1, by simp [(mem_gradedHeckeEigenspace_iff heckeAct χ i).mp hv T]⟩

/-- `gradedHeckeEigenspace` is preserved by all Hecke operators and all group elements `γ : Γ`. -/
lemma isInvariant_gradedHeckeEigenspace {topDeg : ℕ} {H : Fin (topDeg + 1) → Type v}
    [∀ i, AddCommGroup (H i)] [∀ i, Module K (H i)]
    (heckeAct : ∀ i : Fin (topDeg + 1), ℋ →ₐ[K] Module.End K (H i))
    (galAct : ∀ i : Fin (topDeg + 1), Γ →* Module.End K (H i))
    (hcomm : ∀ (i : Fin (topDeg + 1)) (T : ℋ) (g : Γ), Commute (heckeAct i T) (galAct i g))
    (χ : ℋ →ₐ[K] K) (i : Fin (topDeg + 1)) :
    (∀ (T : ℋ) (x : H i), x ∈ gradedHeckeEigenspace heckeAct χ i →
      heckeAct i T x ∈ gradedHeckeEigenspace heckeAct χ i) ∧
    (∀ (g : Γ) (x : H i), x ∈ gradedHeckeEigenspace heckeAct χ i →
      galAct i g x ∈ gradedHeckeEigenspace heckeAct χ i) := by
  refine ⟨fun T x hx ↦ (mem_gradedHeckeEigenspace_iff heckeAct χ i).mpr fun S ↦ ?_,
    fun g x hx ↦ (mem_gradedHeckeEigenspace_iff heckeAct χ i).mpr fun S ↦ ?_⟩
  · have hc : heckeAct i S (heckeAct i T x) = heckeAct i T (heckeAct i S x) := by
      simpa only [map_mul, mul_apply_eq_comp] using congrArg (fun U ↦ heckeAct i U x) (mul_comm S T)
    rw [hc, (mem_gradedHeckeEigenspace_iff heckeAct χ i).mp hx S, map_smul]
  · rw [← mul_apply_eq_comp, (hcomm i S g).eq, mul_apply_eq_comp,
      (mem_gradedHeckeEigenspace_iff heckeAct χ i).mp hx S, map_smul]

/-- `gradedHeckeIsotypic` is preserved by all Hecke operators and all group elements `γ : Γ`. -/
lemma isInvariant_gradedHeckeIsotypic {topDeg : ℕ} {H : Fin (topDeg + 1) → Type v}
    [∀ i, AddCommGroup (H i)] [∀ i, Module K (H i)]
    (heckeAct : ∀ i : Fin (topDeg + 1), ℋ →ₐ[K] Module.End K (H i))
    (galAct : ∀ i : Fin (topDeg + 1), Γ →* Module.End K (H i))
    (hcomm : ∀ (i : Fin (topDeg + 1)) (T : ℋ) (g : Γ), Commute (heckeAct i T) (galAct i g))
    (χ : ℋ →ₐ[K] K) (i : Fin (topDeg + 1)) :
    (∀ (T : ℋ) (x : H i), x ∈ gradedHeckeIsotypic heckeAct χ i →
      heckeAct i T x ∈ gradedHeckeIsotypic heckeAct χ i) ∧
    (∀ (g : Γ) (x : H i), x ∈ gradedHeckeIsotypic heckeAct χ i →
      galAct i g x ∈ gradedHeckeIsotypic heckeAct χ i) :=
  ⟨fun T _ hx ↦ (Submodule.mem_iInf _).mpr fun S ↦
      (heckeAct i S).mapsTo_genEigenspace_of_comm ((Commute.all S T).map (heckeAct i)) (χ S) ⊤
        ((Submodule.mem_iInf _).mp hx S),
   fun g _ hx ↦ (Submodule.mem_iInf _).mpr fun S ↦
      (heckeAct i S).mapsTo_genEigenspace_of_comm (hcomm i S g) (χ S) ⊤
        ((Submodule.mem_iInf _).mp hx S)⟩

/-- **Simple Hecke–Galois submodule extraction**: on any finite-dimensional `K`-space `V` with
commuting `(ℋ, Γ)`-action, a nonzero generalized `χ`-eigenspace contains a nonzero simple
`Γ`-invariant submodule `S` on which every `T : ℋ` acts strictly by scalar multiplication `χ T`. -/
theorem exists_simple_hecke_galois_submodule_of_genEigenspace_ne_bot
    {V : Type v} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (ρH : ℋ →ₐ[K] Module.End K V) (ρG : Γ →* Module.End K V)
    (hcomm : ∀ (T : ℋ) (g : Γ), Commute (ρH T) (ρG g)) (χ : ℋ →ₐ[K] K)
    (hne : (⨅ T : ℋ, (ρH T).maxGenEigenspace (χ T)) ≠ ⊥) :
    ∃ S : Submodule K V,
      S ≠ ⊥ ∧
      0 < Module.finrank K S ∧
      (∀ (T : ℋ) (v : V), v ∈ S → ρH T v = χ T • v) ∧
      (∀ (g : Γ) (v : V), v ∈ S → ρG g v ∈ S) ∧
      (∀ U : Submodule K V, U ≤ S → (∀ (g : Γ) (v : V), v ∈ U → ρG g v ∈ U) →
        U = ⊥ ∨ U = S) := by
  let E : Submodule K V := ⨅ T : ℋ, (ρH T).eigenspace (χ T)
  have hE_ne : E ≠ ⊥ :=
    GradedHeckeFrobAction.simultaneousEigenspace_ne_bot_of_genEigenspace_ne_bot ρH χ hne
  have hE_G : ∀ (g : Γ) (v : V), v ∈ E → ρG g v ∈ E := fun g v hv ↦
    (Submodule.mem_iInf _).mpr fun T ↦ by
      rw [Module.End.mem_eigenspace_iff, ← mul_apply_eq_comp, (hcomm T g).eq, mul_apply_eq_comp,
        Module.End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp hv T), map_smul]
  let P : Set (Submodule K V) := {U | U ≠ ⊥ ∧ U ≤ E ∧ ∀ (g : Γ) (v : V), v ∈ U → ρG g v ∈ U}
  obtain ⟨S, ⟨hS_ne, hS_le, hS_G⟩, hS_min⟩ := wellFounded_lt.has_min P ⟨E, hE_ne, le_rfl, hE_G⟩
  have hS_pos : 0 < Module.finrank K S := by
    obtain ⟨v, hvS, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS_ne
    exact Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨v, hvS⟩, fun h ↦ hv0 (congrArg Subtype.val h)⟩
  refine ⟨S, hS_ne, hS_pos, fun T v hv ↦
      Module.End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp (hS_le hv) T),
    hS_G, fun U hUS hUG ↦ ?_⟩
  by_cases hU : U = ⊥
  · exact Or.inl hU
  · exact Or.inr (eq_of_le_of_not_lt hUS (hS_min U ⟨hU, hUS.trans hS_le, hUG⟩))

/-- **Hecke scalarity on simple subquotients**: on any simple `(ℋ, Γ)`-subquotient `W / U` of a
generalized `χ`-eigenspace, every `T : ℋ` acts strictly as scalar multiplication by `χ T`. -/
theorem hecke_acts_by_char_on_simple_subquotient
    {V : Type v} [AddCommGroup V] [Module K V]
    (ρH : ℋ →ₐ[K] Module.End K V) (ρG : Γ →* Module.End K V)
    (hcomm : ∀ (T : ℋ) (g : Γ), Commute (ρH T) (ρG g)) (χ : ℋ →ₐ[K] K)
    {U W : Submodule K V} (hUW : U < W)
    (hW_iso : W ≤ ⨅ T : ℋ, (ρH T).maxGenEigenspace (χ T))
    (hU_H : ∀ (T : ℋ) (v : V), v ∈ U → ρH T v ∈ U)
    (hU_G : ∀ (g : Γ) (v : V), v ∈ U → ρG g v ∈ U)
    (hW_H : ∀ (T : ℋ) (v : V), v ∈ W → ρH T v ∈ W)
    (hW_G : ∀ (g : Γ) (v : V), v ∈ W → ρG g v ∈ W)
    (hsimple : ∀ M : Submodule K V, U ≤ M → M ≤ W →
      (∀ (g : Γ) (v : V), v ∈ M → ρG g v ∈ M) → M = U ∨ M = W)
    (T : ℋ) (w : V) (hw : w ∈ W) :
    ρH T w - χ T • w ∈ U := by
  classical
  let f : Module.End K V := ρH T - χ T • 1
  let N : Submodule K V := W ⊓ Submodule.comap f U
  have hUN : U ≤ N := fun u hu ↦
    ⟨hUW.le hu, Submodule.mem_comap.mpr (U.sub_mem (hU_H T u hu) (U.smul_mem (χ T) hu))⟩
  have hNG : ∀ (g : Γ) (v : V), v ∈ N → ρG g v ∈ N := fun g v ⟨hvW, hvU⟩ ↦ by
    refine ⟨hW_G g v hvW, Submodule.mem_comap.mpr ?_⟩
    have hfG : f (ρG g v) = ρG g (f v) := by
      simp only [f, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, map_sub, map_smul]
      rw [← mul_apply_eq_comp, (hcomm T g).eq, mul_apply_eq_comp]
    rw [hfG]
    exact hU_G g _ hvU
  have hN_ne_U : N ≠ U := by
    obtain ⟨w₀, hw₀W, hw₀U⟩ : ∃ w₀ ∈ W, w₀ ∉ U := IsConcreteLE.exists_of_lt hUW
    have hpow_W : ∀ n : ℕ, (f ^ n) w₀ ∈ W := fun n ↦ by
      induction n with
      | zero => exact hw₀W
      | succ n ih =>
        rw [pow_succ', mul_apply_eq_comp]
        exact W.sub_mem (hW_H T _ ih) (W.smul_mem (χ T) ih)
    have hex : ∃ k : ℕ, (f ^ k) w₀ ∈ U := by
      obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace (ρH T) (χ T) w₀).mp
        ((Submodule.mem_iInf _).mp (hW_iso hw₀W) T)
      exact ⟨k, hk.symm ▸ U.zero_mem⟩
    let m := Nat.find hex
    have hm_pos : 0 < m := by
      by_contra h0
      have hm0 : m = 0 := Nat.eq_zero_of_le_zero (not_lt.mp h0)
      have hspec : (f ^ m) w₀ ∈ U := Nat.find_spec hex
      rw [hm0, pow_zero, one_apply_eq_self] at hspec
      exact hw₀U hspec
    have hmemN : (f ^ (m - 1)) w₀ ∈ N := by
      refine ⟨hpow_W (m - 1), Submodule.mem_comap.mpr ?_⟩
      rw [← mul_apply_eq_comp, ← pow_succ', Nat.sub_add_cancel hm_pos]
      exact Nat.find_spec hex
    have hnotU : (f ^ (m - 1)) w₀ ∉ U := Nat.find_min hex (Nat.sub_lt hm_pos Nat.one_pos)
    intro hNU
    exact hnotU (hNU ▸ hmemN)
  have hNW : N = W := (hsimple N hUN inf_le_left hNG).resolve_left hN_ne_U
  exact (hNW ▸ hw : w ∈ N).2

/-- **Canonical `Γ`-equivariant Hecke-isotypic projection**: over `[IsAlgClosed K]`, for any
character `χ₀ : ℋ →ₐ[K] K` on a finite-dimensional commuting `(ℋ, Γ)`-module `V`, there exists a
canonical idempotent projector `P : End K V` onto `⨅ T, maxGenEigenspace (ρH T) (χ₀ T)` commuting
with both `ℋ` and `Γ` and killing every `χ`-isotypic component with `χ ≠ χ₀`. -/
theorem exists_heckeIsotypic_projection [IsAlgClosed K]
    {V : Type v} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (ρH : ℋ →ₐ[K] Module.End K V) (ρG : Γ →* Module.End K V)
    (hcomm : ∀ (T : ℋ) (g : Γ), Commute (ρH T) (ρG g)) (χ₀ : ℋ →ₐ[K] K) :
    ∃ P : Module.End K V,
      P * P = P ∧
      LinearMap.range P = (⨅ T : ℋ, (ρH T).maxGenEigenspace (χ₀ T)) ∧
      (∀ T : ℋ, Commute P (ρH T)) ∧
      (∀ g : Γ, Commute P (ρG g)) ∧
      (∀ v ∈ (⨅ T : ℋ, (ρH T).maxGenEigenspace (χ₀ T)), P v = v) ∧
      (∀ (χ : ℋ →ₐ[K] K), χ ≠ χ₀ →
        ∀ v ∈ (⨅ T : ℋ, (ρH T).maxGenEigenspace (χ T)), P v = 0) := by
  classical
  obtain ⟨S, -, hTop, hOut⟩ :=
    GradedHeckeFrobAction.exists_simultaneousGenEigenspace_decomposition ρH
  let W (χ : ℋ →ₐ[K] K) : Submodule K V := ⨅ T : ℋ, (ρH T).maxGenEigenspace (χ T)
  let S' : Finset (ℋ →ₐ[K] K) := insert χ₀ S
  have hTop' : (⨆ χ : S', W χ.1) = ⊤ := eq_top_iff.mpr (hTop ▸ iSup_le fun χ ↦
    le_iSup (fun ψ : S' ↦ W ψ.1) ⟨χ.1, Finset.mem_insert_of_mem χ.2⟩)
  have hInd' : iSupIndep (fun χ : S' ↦ W χ.1) :=
    (GradedHeckeFrobAction.iSupIndep_simultaneousGenEigenspace ρH).comp Subtype.val_injective
  have hInt : DirectSum.IsInternal (fun χ : S' ↦ W χ.1) :=
    (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr ⟨hInd', hTop'⟩
  let e : (∀ χ : S', W χ.1) ≃ₗ[K] V :=
    (DirectSum.linearEquivFunOnFintype K S' (fun χ ↦ W χ.1)).symm.trans
      (LinearEquiv.ofBijective (DirectSum.coeLinearMap fun χ : S' ↦ W χ.1) hInt)
  have he_single (χ : S') (x : W χ.1) : e (Pi.single χ x) = (x : V) := by
    have hsymm : (DirectSum.linearEquivFunOnFintype K S' (fun ψ ↦ W ψ.1)).symm (Pi.single χ x) =
        DirectSum.of (fun ψ : S' ↦ W ψ.1) χ x := (LinearEquiv.symm_apply_eq _).mpr <| by
      ext ψ; by_cases h : χ = ψ
      · subst h; simp
      · simp [DirectSum.of_apply, h]
    change DirectSum.coeLinearMap (fun ψ : S' ↦ W ψ.1)
      ((DirectSum.linearEquivFunOnFintype K S' (fun ψ ↦ W ψ.1)).symm (Pi.single χ x)) = _
    rw [hsymm, DirectSum.coeLinearMap_of]
  let idx₀ : S' := ⟨χ₀, Finset.mem_insert_self χ₀ S⟩
  let P : Module.End K V :=
    (W χ₀).subtype.comp ((LinearMap.proj idx₀).comp e.symm.toLinearMap)
  have hP_on (χ : S') (v : V) (hv : v ∈ W χ.1) :
      P v = if χ = idx₀ then v else 0 := by
    have hsym : e.symm v = Pi.single χ ⟨v, hv⟩ := e.injective (by
      rw [e.apply_symm_apply, he_single])
    change ((e.symm v idx₀ : W χ₀) : V) = _
    rw [hsym]
    by_cases hχ : χ = idx₀
    · subst hχ; simp
    · simp [hχ]
  have hP_self : ∀ v ∈ W χ₀, P v = v := fun v hv ↦ by simpa using hP_on idx₀ v hv
  have hP_other : ∀ (χ : ℋ →ₐ[K] K), χ ≠ χ₀ → ∀ v ∈ W χ, P v = 0 := fun χ hne v hv ↦ by
    by_cases hmem : χ ∈ S'
    · have hne' : (⟨χ, hmem⟩ : S') ≠ idx₀ := fun h ↦ hne (congrArg Subtype.val h)
      simpa [hne'] using hP_on ⟨χ, hmem⟩ v hv
    · have hnotS : χ ∉ S := fun hS ↦ hmem (Finset.mem_insert_of_mem hS)
      have hv0 : v = 0 := (Submodule.mem_bot K).mp (hOut χ hnotS ▸ hv)
      simp [hv0]
  have hP_mem (v : V) : P v ∈ W χ₀ := (e.symm v idx₀).2
  have hW_H (χ : ℋ →ₐ[K] K) (T : ℋ) (v : V) (hv : v ∈ W χ) : ρH T v ∈ W χ :=
    (Submodule.mem_iInf _).mpr fun U ↦
      (ρH U).mapsTo_genEigenspace_of_comm ((Commute.all U T).map ρH) (χ U) ⊤
        ((Submodule.mem_iInf _).mp hv U)
  have hW_G (χ : ℋ →ₐ[K] K) (g : Γ) (v : V) (hv : v ∈ W χ) : ρG g v ∈ W χ :=
    (Submodule.mem_iInf _).mpr fun U ↦
      (ρH U).mapsTo_genEigenspace_of_comm (hcomm U g) (χ U) ⊤
        ((Submodule.mem_iInf _).mp hv U)
  have h_comm_of_preserve (f : Module.End K V)
      (hf : ∀ (χ : S') (v : V), v ∈ W χ.1 → f v ∈ W χ.1) : Commute P f := by
    refine LinearMap.ext fun v ↦ ?_
    have hv_top : v ∈ ⨆ χ : S', W χ.1 := hTop'.symm ▸ Submodule.mem_top
    induction hv_top using Submodule.iSup_induction' with
    | mem χ w hw =>
      change P (f w) = f (P w)
      rw [hP_on χ (f w) (hf χ w hw), hP_on χ w hw]
      split_ifs <;> simp
    | zero => simp
    | add x y _ _ hx hy =>
      change P (f x) = f (P x) at hx
      change P (f y) = f (P y) at hy
      change P (f (x + y)) = f (P (x + y))
      simp only [map_add]
      rw [hx, hy]
  refine ⟨P, LinearMap.ext fun v ↦ hP_self (P v) (hP_mem v),
    le_antisymm (LinearMap.range_le_iff_comap.mpr (eq_top_iff.mpr fun v _ ↦ hP_mem v))
      (fun v hv ↦ ⟨v, hP_self v hv⟩),
    fun T ↦ h_comm_of_preserve (ρH T) fun χ ↦ hW_H χ.1 T,
    fun g ↦ h_comm_of_preserve (ρG g) fun χ ↦ hW_G χ.1 g,
    hP_self, hP_other⟩


/-- **Hecke-isotypic alternating trace non-vanishing**: if a Hecke character `χ₀ : ℋ →ₐ[K] K` has
nonzero alternating trace on its `χ₀`-isotypic component of graded cohomology `H^*`, then there
exists a cohomological degree `i` where `gradedHeckeIsotypic heckeAct χ₀ i ≠ ⊥`,
`gradedHeckeEigenspace heckeAct χ₀ i ≠ ⊥`, and `H i` contains a nonzero simple `(ℋ, Γ)`-submodule
`S` on which `ℋ` acts strictly by `χ₀`. -/
theorem exists_simple_hecke_galois_submodule_of_isotypic_alternatingTrace_ne_zero
    {topDeg : ℕ} {H : Fin (topDeg + 1) → Type v}
    [∀ i, AddCommGroup (H i)] [∀ i, Module K (H i)] [∀ i, FiniteDimensional K (H i)]
    (heckeAct : ∀ i : Fin (topDeg + 1), ℋ →ₐ[K] Module.End K (H i))
    (galAct : ∀ i : Fin (topDeg + 1), Γ →* Module.End K (H i))
    (hcomm : ∀ (i : Fin (topDeg + 1)) (T : ℋ) (g : Γ), Commute (heckeAct i T) (galAct i g))
    (χ₀ : ℋ →ₐ[K] K) {g : Γ} {T : ℋ} {r : ℕ}
    (h_ne :
      let A := gradedGroupAction heckeAct galAct hcomm g
      (A.restrictSubmodule (A.heckeIsotypic χ₀)
        (A.isInvariant_heckeIsotypic χ₀)).alternatingTrace T r ≠ 0) :
    ∃ (i : Fin (topDeg + 1)) (S : Submodule K (H i)),
      gradedHeckeIsotypic heckeAct χ₀ i ≠ ⊥ ∧
      gradedHeckeEigenspace heckeAct χ₀ i ≠ ⊥ ∧
      S ≠ ⊥ ∧
      0 < Module.finrank K S ∧
      (∀ (U : ℋ) (v : H i), v ∈ S → heckeAct i U v = χ₀ U • v) ∧
      (∀ (γ : Γ) (v : H i), v ∈ S → galAct i γ v ∈ S) ∧
      (∀ U : Submodule K (H i), U ≤ S →
        (∀ (γ : Γ) (v : H i), v ∈ U → galAct i γ v ∈ U) → U = ⊥ ∨ U = S) := by
  let A := gradedGroupAction heckeAct galAct hcomm g
  obtain ⟨i, hi_eig⟩ :=
    A.exists_heckeEigenspace_ne_bot_of_isotypic_alternatingTrace_ne_zero χ₀ h_ne
  have hi_iso : gradedHeckeIsotypic heckeAct χ₀ i ≠ ⊥ := by
    rw [← gradedGroupAction_heckeIsotypic heckeAct galAct hcomm g χ₀ i]
    exact (A.heckeEigenspace_ne_bot_iff_heckeIsotypic_ne_bot χ₀ i).mp hi_eig
  have hi_eig' : gradedHeckeEigenspace heckeAct χ₀ i ≠ ⊥ := by
    rwa [← gradedGroupAction_heckeEigenspace heckeAct galAct hcomm g χ₀ i]
  obtain ⟨S, hS_ne, hS_pos, hS_H, hS_G, hS_simple⟩ :=
    exists_simple_hecke_galois_submodule_of_genEigenspace_ne_bot (heckeAct i) (galAct i)
      (hcomm i) χ₀ hi_iso
  exact ⟨i, S, hi_iso, hi_eig', hS_ne, hS_pos, hS_H, hS_G, hS_simple⟩

/-- **Separated alternating trace non-vanishing**: over `[IsAlgClosed K]`, if `f : ℋ` vanishes on
every Hecke character `χ ≠ χ₀` occurring in `H^*` and has nonzero alternating trace at some
`(g, r)`, then `χ₀ f ≠ 0` and there exists a cohomological degree `i` carrying a nonzero simple
`(ℋ, Γ)`-submodule `S ≤ H i` with Hecke character `χ₀`. -/
theorem exists_simple_hecke_galois_submodule_of_separated_alternatingTrace_ne_zero [IsAlgClosed K]
    {topDeg : ℕ} {H : Fin (topDeg + 1) → Type v}
    [∀ i, AddCommGroup (H i)] [∀ i, Module K (H i)] [∀ i, FiniteDimensional K (H i)]
    (heckeAct : ∀ i : Fin (topDeg + 1), ℋ →ₐ[K] Module.End K (H i))
    (galAct : ∀ i : Fin (topDeg + 1), Γ →* Module.End K (H i))
    (hcomm : ∀ (i : Fin (topDeg + 1)) (T : ℋ) (g : Γ), Commute (heckeAct i T) (galAct i g))
    (χ₀ : ℋ →ₐ[K] K) {g : Γ} {f : ℋ} {r : ℕ}
    (h_sep : ∀ (χ : ℋ →ₐ[K] K), χ ≠ χ₀ →
      (∃ i : Fin (topDeg + 1), gradedHeckeIsotypic heckeAct χ i ≠ ⊥) → χ f = 0)
    (h_ne : (gradedGroupAction heckeAct galAct hcomm g).alternatingTrace f r ≠ 0) :
    χ₀ f ≠ 0 ∧
      ∃ (i : Fin (topDeg + 1)) (S : Submodule K (H i)),
        gradedHeckeIsotypic heckeAct χ₀ i ≠ ⊥ ∧
        gradedHeckeEigenspace heckeAct χ₀ i ≠ ⊥ ∧
        S ≠ ⊥ ∧
        0 < Module.finrank K S ∧
        (∀ (U : ℋ) (v : H i), v ∈ S → heckeAct i U v = χ₀ U • v) ∧
        (∀ (γ : Γ) (v : H i), v ∈ S → galAct i γ v ∈ S) ∧
        (∀ U : Submodule K (H i), U ≤ S →
          (∀ (γ : Γ) (v : H i), v ∈ U → galAct i γ v ∈ U) → U = ⊥ ∨ U = S) := by
  let A := gradedGroupAction heckeAct galAct hcomm g
  obtain ⟨Tset, -, hdecomp⟩ := A.exists_alternatingTrace_eq_sum_heckeIsotypic
  rw [hdecomp f r] at h_ne
  obtain ⟨χ, -, hχ_term⟩ := Finset.exists_ne_zero_of_sum_ne_zero h_ne
  have hχ_f : χ f ≠ 0 := left_ne_zero_of_mul hχ_term
  have hχ_iso_tr : (A.restrictSubmodule (A.heckeIsotypic χ)
      (A.isInvariant_heckeIsotypic χ)).alternatingTrace 1 r ≠ 0 := right_ne_zero_of_mul hχ_term
  obtain ⟨i₀, hi₀⟩ :=
    A.exists_heckeEigenspace_ne_bot_of_isotypic_alternatingTrace_ne_zero χ hχ_iso_tr
  have hχ_eq : χ = χ₀ := by
    by_contra hneq
    have hi₀_iso : gradedHeckeIsotypic heckeAct χ i₀ ≠ ⊥ := by
      rw [← gradedGroupAction_heckeIsotypic heckeAct galAct hcomm g χ i₀]
      exact (A.heckeEigenspace_ne_bot_iff_heckeIsotypic_ne_bot χ i₀).mp hi₀
    exact hχ_f (h_sep χ hneq ⟨i₀, hi₀_iso⟩)
  subst hχ_eq
  exact ⟨hχ_f, exists_simple_hecke_galois_submodule_of_isotypic_alternatingTrace_ne_zero
    heckeAct galAct hcomm χ hχ_iso_tr⟩


end HeckeEigenspaceNonvanishing

/-! ## Section 2: Hodge–Tate weight extraction (`HasHodgeTateWeight` → `OccursInWeight`) -/

section HodgeTateWeightExtraction

open TensorProduct Matrix Filter Submodule LinearMap

variable {p : ℕ} [Fact p.Prime]


end HodgeTateWeightExtraction

/-! ## Section 3: Non-vacuity example -/


end PaperLib.Transfer

end
