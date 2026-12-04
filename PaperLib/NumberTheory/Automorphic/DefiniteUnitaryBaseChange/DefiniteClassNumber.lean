/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.AnisotropicQuotientCompact
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.RepresentationTheory.Invariants

import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.GroupTheory.Coset.Card
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algebraic Modular Forms, Weighted Siegel–Gross Mass, and Finite Double-Coset Hecke Theory

Unconditional finite-quotient theory of algebraic modular forms, arithmetic stabilizers, weighted
Siegel–Gross mass formulas, and finite double-coset Hecke spectral theory (Gross 1999; Borel 1963;
Shimura 1997; Labesse 2011) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`): (1) arithmetic stabilizers $\Gamma_g = \Gamma \cap g K g^{-1}$, topological
finiteness, weighted mass $\mathrm{Mass}(\Gamma, K) = \sum_{x \in X_K} |\Gamma_x|^{-1}$, and
change-of-level index law $\mathrm{Mass}(\Gamma, K') = [K : K'] \mathrm{Mass}(\Gamma, K)$;
(2) scalar/vector-valued algebraic modular forms $M(\Gamma, K; R)$, $M(\Gamma, K; V)$, dimension
formulas, weighted inner product, orthonormal basis $e_x = \sqrt{|\Gamma_x|} \mathbf{1}_x$,
and unitary scaling to `EuclideanSpace ℂ (DoubleCosetQuotient Γ K)`; (3) finite double-coset Hecke
operators $T_{K g K}$, Gross–Shimura adjointness, `IsSymmetric` spectral theorem, and orbital trace
formula; (4) adelic CM unitary rank-one mass/trace via `anisotropicClassSet_finite_rankOne`,
explicit $S_3$ realization ($h = 2$, unequal stabilizers), and unweighted-$\ell^2$ counterexample.

## References
- B. H. Gross, *Algebraic modular forms*, Israel J. Math. **113** (1999), 61–93.
- A. Borel, *Some finiteness properties of adele groups over number fields*, Publ. Math. IHÉS
  **16** (1963), 5–30.
- G. Shimura, *Euler Products and Eisenstein Series*, CBMS **93**, AMS, 1997.
- J.-P. Labesse, *Changement de base CM et séries discrètes*, Astérisque **336** (2011), §1–2.
-/

public noncomputable section
open Complex Function IsDedekindDomain Matrix NumberField Set TopologicalSpace Topology
open scoped BigOperators ComplexConjugate InnerProductSpace NumberField Pointwise
namespace PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange
private lemma doubleCoset_sound {G : Type*} [Group G] {Γ K : Subgroup G} {a b : G}
    (γ : G) (hγ : γ ∈ Γ) (k : G) (hk : k ∈ K) (h : b = γ * a * k) :
    DoubleCosetQuotient.mk Γ K a = DoubleCosetQuotient.mk Γ K b :=
  Quotient.sound (show doubleCosetRel Γ K a b from ⟨γ, hγ, k, hk, h⟩)
/-! ### 1. Arithmetic Stabilizers and Weighted Siegel–Gross Mass Formula -/
section ArithmeticStabilizersAndMass
variable {G : Type*} [Group G]

/-- Arithmetic stabilizer subgroup $\Gamma_g = \Gamma \cap g K g^{-1} \le G$. -/
def doubleCosetStabilizer (Γ K : Subgroup G) (g : G) : Subgroup G :=
  Γ ⊓ K.comap (MulAut.conj g⁻¹).toMonoidHom
theorem mem_doubleCosetStabilizer_iff (Γ K : Subgroup G) (g γ : G) :
    γ ∈ doubleCosetStabilizer Γ K g ↔ γ ∈ Γ ∧ g⁻¹ * γ * g ∈ K := by
  change γ ∈ Γ ∧ (MulAut.conj g⁻¹) γ ∈ K ↔ γ ∈ Γ ∧ g⁻¹ * γ * g ∈ K; simp
@[simp] theorem doubleCosetStabilizer_one (Γ K : Subgroup G) :
    doubleCosetStabilizer Γ K 1 = Γ ⊓ K := by ext γ; simp [mem_doubleCosetStabilizer_iff]
/-- Conjugation isomorphism $\Gamma_{g_1} \simeq \Gamma_{g_2}$ for $g_2 = \gamma_0 g_1 k_0$. -/
def doubleCosetStabilizerConjEquiv {Γ K : Subgroup G} {g₁ g₂ γ₀ k₀ : G} (hγ₀ : γ₀ ∈ Γ)
    (hk₀ : k₀ ∈ K) (h : g₂ = γ₀ * g₁ * k₀) :
    doubleCosetStabilizer Γ K g₁ ≃* doubleCosetStabilizer Γ K g₂ where
  toFun x := ⟨γ₀ * x.1 * γ₀⁻¹, (mem_doubleCosetStabilizer_iff Γ K g₂ _).mpr <| by
    obtain ⟨hxΓ, hxK⟩ := (mem_doubleCosetStabilizer_iff Γ K g₁ x.1).mp x.2
    have hid : ∀ u : G, g₂⁻¹ * (γ₀ * u * γ₀⁻¹) * g₂ = k₀⁻¹ * (g₁⁻¹ * u * g₁) * k₀ :=
      fun _ ↦ by rw [h]; group
    exact ⟨Γ.mul_mem (Γ.mul_mem hγ₀ hxΓ) (Γ.inv_mem hγ₀),
      (hid x.1).symm ▸ K.mul_mem (K.mul_mem (K.inv_mem hk₀) hxK) hk₀⟩⟩
  invFun y := ⟨γ₀⁻¹ * y.1 * γ₀, (mem_doubleCosetStabilizer_iff Γ K g₁ _).mpr <| by
    obtain ⟨hyΓ, hyK⟩ := (mem_doubleCosetStabilizer_iff Γ K g₂ y.1).mp y.2
    have hid : ∀ u : G, g₁⁻¹ * (γ₀⁻¹ * u * γ₀) * g₁ = k₀ * (g₂⁻¹ * u * g₂) * k₀⁻¹ :=
      fun _ ↦ by rw [h]; group
    exact ⟨Γ.mul_mem (Γ.mul_mem (Γ.inv_mem hγ₀) hyΓ) hγ₀,
      (hid y.1).symm ▸ K.mul_mem (K.mul_mem hk₀ hyK) (K.inv_mem hk₀)⟩⟩
  left_inv _ := Subtype.ext (by group)
  right_inv _ := Subtype.ext (by group)
  map_mul' a b := Subtype.ext <| by
    change γ₀ * (a.1 * b.1) * γ₀⁻¹ = (γ₀ * a.1 * γ₀⁻¹) * (γ₀ * b.1 * γ₀⁻¹); group

/-- **Topological Finiteness of Arithmetic Stabilizers**: discrete $\Gamma$ and compact $K$ force
every stabilizer $\Gamma_g = \Gamma \cap g K g^{-1}$ to be finite. -/
theorem finite_doubleCosetStabilizer_of_discrete_isCompact [TopologicalSpace G]
    [IsTopologicalGroup G] (Γ K : Subgroup G) [DiscreteTopology Γ]
    (hK : IsCompact (K : Set G)) (g : G) : Finite (doubleCosetStabilizer Γ K g) := by
  obtain ⟨V, hV_open, hV_pre⟩ := isOpen_induced_iff.mp (isOpen_discrete ({(1 : Γ)} : Set Γ))
  have h1V : (1 : G) ∈ V := by have h : (1 : Γ) ∈ Subtype.val ⁻¹' V := by rw [hV_pre]; rfl
                               exact h
  have hnhds : (fun p : G × G ↦ p.1⁻¹ * p.2) ⁻¹' V ∈ 𝓝 ((1 : G), (1 : G)) :=
    ((continuous_inv.comp continuous_fst).mul continuous_snd).continuousAt.preimage_mem_nhds
      (by simpa using hV_open.mem_nhds h1V)
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hnhds; obtain ⟨A, hA, B, hB, hAB⟩ := hnhds
  obtain ⟨U, hU_sub, hU_open, h1U⟩ := mem_nhds_iff.mp (Filter.inter_mem hA hB)
  have hKc : IsCompact ((fun x ↦ g * x * g⁻¹) '' (K : Set G)) :=
    hK.image ((continuous_const_mul g).mul_const g⁻¹)
  obtain ⟨s, _, hs_fin, hs⟩ := hKc.elim_finite_subcover_image
    (fun x _ ↦ (Homeomorph.mulLeft x).isOpenMap U hU_open)
    (fun x hx ↦ Set.mem_biUnion hx ⟨1, h1U, mul_one x⟩)
  have hsub : ∀ x : G, (((x * ·) '' U) ∩ (Γ : Set G)).Subsingleton := by
    rintro x _ ⟨⟨u₁, hu₁, rfl⟩, hγ₁⟩ _ ⟨⟨u₂, hu₂, rfl⟩, hγ₂⟩
    have hV : (x * u₁)⁻¹ * (x * u₂) ∈ V := (show (x * u₁)⁻¹ * (x * u₂) = u₁⁻¹ * u₂ by group) ▸
      hAB (Set.mk_mem_prod (hU_sub hu₁).1 (hU_sub hu₂).2)
    exact inv_mul_eq_one.mp (congrArg Subtype.val (show
      (⟨(x * u₁)⁻¹ * (x * u₂), Γ.mul_mem (Γ.inv_mem hγ₁) hγ₂⟩ : Γ) ∈ ({(1 : Γ)} : Set Γ) by
        rw [← hV_pre]; exact hV))
  exact ((hs_fin.biUnion fun x _ ↦ (hsub x).finite).subset fun γ hγ ↦ by
    obtain ⟨hγΓ, hγK⟩ := (mem_doubleCosetStabilizer_iff Γ K g γ).mp hγ
    have hmem : γ ∈ (fun x ↦ g * x * g⁻¹) '' (K : Set G) := ⟨g⁻¹ * γ * g, hγK, by group⟩
    obtain ⟨x, hx, hγU⟩ := Set.mem_iUnion₂.mp (hs hmem)
    exact Set.mem_iUnion₂.mpr ⟨x, hx, hγU, hγΓ⟩).to_subtype
/-- Well-defined stabilizer order $|\Gamma_x|$ on $\Gamma \backslash G / K$. -/
def doubleCosetStabilizerCard (Γ K : Subgroup G) : DoubleCosetQuotient Γ K → ℕ :=
  Quotient.lift (fun g ↦ Nat.card (doubleCosetStabilizer Γ K g)) fun _ _ ⟨_, hγ₀, _, hk₀, hEq⟩ ↦
    Nat.card_congr (doubleCosetStabilizerConjEquiv hγ₀ hk₀ hEq).toEquiv
@[simp] theorem doubleCosetStabilizerCard_mk (Γ K : Subgroup G) (g : G) :
    doubleCosetStabilizerCard Γ K (DoubleCosetQuotient.mk Γ K g) =
      Nat.card (doubleCosetStabilizer Γ K g) := by unfold doubleCosetStabilizerCard; rfl
theorem doubleCosetStabilizerCard_pos (Γ K : Subgroup G)
    (hstab : ∀ g : G, Finite (doubleCosetStabilizer Γ K g)) (x : DoubleCosetQuotient Γ K) :
    0 < doubleCosetStabilizerCard Γ K x := Quotient.inductionOn x fun g ↦ by
  have _ := hstab g; have _ : Nonempty (doubleCosetStabilizer Γ K g) := ⟨1⟩; exact Nat.card_pos
/-- Canonical projection $\Gamma \backslash G / K' \twoheadrightarrow \Gamma \backslash G / K$. -/
def doubleCosetLevelProj (Γ : Subgroup G) {K' K : Subgroup G} (hK : K' ≤ K) :
    DoubleCosetQuotient Γ K' → DoubleCosetQuotient Γ K :=
  Quotient.lift (DoubleCosetQuotient.mk Γ K) fun _ _ ⟨γ, hγ, k', hk', hEq⟩ ↦
    doubleCoset_sound γ hγ k' (hK hk') hEq
@[simp] theorem doubleCosetLevelProj_mk (Γ : Subgroup G) {K' K : Subgroup G} (hK : K' ≤ K) (g : G) :
    doubleCosetLevelProj Γ hK (DoubleCosetQuotient.mk Γ K' g) = DoubleCosetQuotient.mk Γ K g := by
  unfold doubleCosetLevelProj; rfl
theorem doubleCosetLevelProj_surjective (Γ : Subgroup G) {K' K : Subgroup G} (hK : K' ≤ K) :
    Function.Surjective (doubleCosetLevelProj Γ hK) :=
  fun x ↦ Quotient.inductionOn x fun g ↦ ⟨DoubleCosetQuotient.mk Γ K' g, rfl⟩

private def levelFiberSurj (Γ : Subgroup G) {K' K : Subgroup G} (hK : K' ≤ K) (g : G) :
    K ⧸ K'.subgroupOf K → {y : DoubleCosetQuotient Γ K' //
      doubleCosetLevelProj Γ hK y = DoubleCosetQuotient.mk Γ K g} :=
  Quotient.lift (fun k : K ↦ ⟨DoubleCosetQuotient.mk Γ K' (g * k.1),
      (doubleCoset_sound 1 Γ.one_mem k.1 k.2 (by rw [one_mul])).symm⟩)
    fun k₁ k₂ hrel ↦ Subtype.ext <| doubleCoset_sound 1 Γ.one_mem (k₁.1⁻¹ * k₂.1)
      ((QuotientGroup.leftRel_apply (s := K'.subgroupOf K)).mp hrel) (by group)
private lemma levelFiberSurj_surjective (Γ : Subgroup G) {K' K : Subgroup G} (hK : K' ≤ K)
    (g : G) : Function.Surjective (levelFiberSurj Γ hK g) := by
  rintro ⟨y, hy⟩; obtain ⟨h, rfl⟩ := Quotient.exists_rep y
  obtain ⟨γ, hγ, k, hk, hEq⟩ := (Quotient.exact hy.symm : doubleCosetRel Γ K g h)
  exact ⟨QuotientGroup.mk ⟨k, hk⟩, Subtype.ext <|
    doubleCoset_sound γ hγ 1 K'.one_mem (by rw [mul_one, ← mul_assoc, hEq])⟩
private lemma levelFiberSurj_fiber_card (Γ : Subgroup G) {K' K : Subgroup G} (hK : K' ≤ K) (g : G)
    (y : {y : DoubleCosetQuotient Γ K' //
      doubleCosetLevelProj Γ hK y = DoubleCosetQuotient.mk Γ K g}) :
    Nat.card {q : K ⧸ K'.subgroupOf K // levelFiberSurj Γ hK g q = y} *
        doubleCosetStabilizerCard Γ K' y.1 =
      doubleCosetStabilizerCard Γ K (DoubleCosetQuotient.mk Γ K g) := by
  obtain ⟨q₀, hq₀⟩ := levelFiberSurj_surjective Γ hK g y; obtain ⟨k₀, rfl⟩ := Quotient.exists_rep q₀
  have hy_eq : y.1 = DoubleCosetQuotient.mk Γ K' (g * k₀.1) := congrArg Subtype.val hq₀.symm
  rw [hy_eq, doubleCosetStabilizerCard_mk, doubleCosetStabilizerCard_mk]
  have hle : doubleCosetStabilizer Γ K' (g * k₀.1) ≤ doubleCosetStabilizer Γ K g := fun γ hγ ↦ by
    obtain ⟨hγΓ, hγK'⟩ := (mem_doubleCosetStabilizer_iff Γ K' (g * k₀.1) γ).mp hγ
    exact (mem_doubleCosetStabilizer_iff Γ K g γ).mpr ⟨hγΓ,
      (show g⁻¹ * γ * g = k₀.1 * ((g * k₀.1)⁻¹ * γ * (g * k₀.1)) * k₀.1⁻¹ by group).symm ▸
        K.mul_mem (K.mul_mem k₀.2 (hK hγK')) (K.inv_mem k₀.2)⟩
  let H := (doubleCosetStabilizer Γ K' (g * k₀.1)).subgroupOf (doubleCosetStabilizer Γ K g)
  let toQ : doubleCosetStabilizer Γ K g →
      {q : K ⧸ K'.subgroupOf K // levelFiberSurj Γ hK g q = y} := fun γ ↦
    ⟨QuotientGroup.mk (⟨g⁻¹ * γ.1 * g, ((mem_doubleCosetStabilizer_iff Γ K g γ.1).mp γ.2).2⟩ * k₀),
      Subtype.ext <| hy_eq.symm ▸ (doubleCoset_sound γ.1
        ((mem_doubleCosetStabilizer_iff Γ K g γ.1).mp γ.2).1 1 K'.one_mem
        (by rw [Subgroup.coe_mul]; change g * ((g⁻¹ * γ.1 * g) * k₀.1) = _; group)).symm⟩
  have htoQ_eq : ∀ γ₁ γ₂, toQ γ₁ = toQ γ₂ ↔ QuotientGroup.leftRel H γ₁ γ₂ := fun γ₁ γ₂ ↦ by
    rw [Subtype.ext_iff, QuotientGroup.eq, QuotientGroup.leftRel_apply]
    change (g⁻¹ * γ₁.1 * g * k₀.1)⁻¹ * (g⁻¹ * γ₂.1 * g * k₀.1) ∈ K' ↔
      (γ₁⁻¹ * γ₂ : doubleCosetStabilizer Γ K g).1 ∈ doubleCosetStabilizer Γ K' (g * k₀.1)
    rw [mem_doubleCosetStabilizer_iff Γ K' (g * k₀.1) (γ₁⁻¹ * γ₂ : doubleCosetStabilizer Γ K g).1,
      show (g⁻¹ * γ₁.1 * g * k₀.1)⁻¹ * (g⁻¹ * γ₂.1 * g * k₀.1) =
        (g * k₀.1)⁻¹ * (γ₁.1⁻¹ * γ₂.1) * (g * k₀.1) by group]
    exact ⟨fun hk ↦ ⟨((mem_doubleCosetStabilizer_iff Γ K g _).mp (γ₁⁻¹ * γ₂).2).1, hk⟩, (·.2)⟩
  have htoQ_surj : Function.Surjective toQ := by
    rintro ⟨q, hq⟩; obtain ⟨k, rfl⟩ := Quotient.exists_rep q
    obtain ⟨γ, hγΓ, k', hk', hEq⟩ := (Quotient.exact (hy_eq.symm.trans
      (congrArg Subtype.val hq).symm) : doubleCosetRel Γ K' (g * k₀.1) (g * k.1))
    refine ⟨⟨γ, (mem_doubleCosetStabilizer_iff Γ K g γ).mpr ⟨hγΓ,
      (show g⁻¹ * γ * g = k.1 * k'⁻¹ * k₀.1⁻¹ from by
        calc g⁻¹ * γ * g = g⁻¹ * (γ * (g * k₀.1) * k') * (k'⁻¹ * k₀.1⁻¹) := by group
          _ = k.1 * k'⁻¹ * k₀.1⁻¹ := by rw [← hEq]; group).symm ▸
        K.mul_mem (K.mul_mem k.2 (K.inv_mem (hK hk'))) (K.inv_mem k₀.2)⟩⟩,
      Subtype.ext <| QuotientGroup.eq.mpr ?_⟩
    change (g⁻¹ * γ * g * k₀.1)⁻¹ * k.1 ∈ K'
    exact (show (g⁻¹ * γ * g * k₀.1)⁻¹ * k.1 = k' from by
      calc (g⁻¹ * γ * g * k₀.1)⁻¹ * k.1 = (γ * (g * k₀.1))⁻¹ * (g * k.1) := by group
        _ = k' := by rw [hEq]; group).symm ▸ hk'
  let e : (doubleCosetStabilizer Γ K g ⧸ H) ≃
      {q : K ⧸ K'.subgroupOf K // levelFiberSurj Γ hK g q = y} :=
    Equiv.ofBijective (Quotient.lift toQ fun _ _ h ↦ (htoQ_eq _ _).mpr h)
      ⟨fun a b hab ↦ Quotient.inductionOn₂ a b (fun _ _ h ↦ Quotient.sound ((htoQ_eq _ _).mp h))
        hab, fun z ↦ let ⟨γ, hγ⟩ := htoQ_surj z; ⟨QuotientGroup.mk γ, hγ⟩⟩
  rw [Nat.card_congr e.symm, ← Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv, mul_comm]
  exact Subgroup.card_mul_index H
/-- Finiteness of $\Gamma \backslash G / K'$ when $\Gamma \backslash G / K$ is finite and
$[K : K'] < \infty$. -/
theorem finite_doubleCosetQuotient_of_relIndex_ne_zero (Γ : Subgroup G) {K' K : Subgroup G}
    (hK : K' ≤ K) (hidx : K'.relIndex K ≠ 0) (hfin : Finite (DoubleCosetQuotient Γ K)) :
    Finite (DoubleCosetQuotient Γ K') := by
  have _ := hfin; have _ : Finite (K ⧸ K'.subgroupOf K) := Subgroup.index_ne_zero_iff_finite.mp hidx
  have _ : ∀ x, Finite {y : DoubleCosetQuotient Γ K' // doubleCosetLevelProj Γ hK y = x} :=
    fun x ↦ Quotient.inductionOn x fun g ↦
      Finite.of_surjective (levelFiberSurj Γ hK g) (levelFiberSurj_surjective Γ hK g)
  exact Finite.of_equiv _ (Equiv.sigmaFiberEquiv (doubleCosetLevelProj Γ hK))
/-- **Weighted Siegel–Gross Mass**: $\mathrm{Mass}(\Gamma, K) =
\sum_{x \in X_K} |\Gamma_x|^{-1}$. -/
@[expose]
def doubleCosetMass (Γ K : Subgroup G) [Fintype (DoubleCosetQuotient Γ K)] : ℝ :=
  ∑ x : DoubleCosetQuotient Γ K, ((doubleCosetStabilizerCard Γ K x : ℝ)⁻¹)
theorem doubleCosetMass_pos (Γ K : Subgroup G) [Fintype (DoubleCosetQuotient Γ K)]
    (hstab : ∀ g : G, Finite (doubleCosetStabilizer Γ K g)) : 0 < doubleCosetMass Γ K :=
  Finset.sum_pos (fun x _ ↦ inv_pos.mpr (Nat.cast_pos.mpr
    (doubleCosetStabilizerCard_pos Γ K hstab x))) ⟨DoubleCosetQuotient.mk Γ K 1, Finset.mem_univ _⟩
theorem doubleCosetMass_le_card (Γ K : Subgroup G) [Fintype (DoubleCosetQuotient Γ K)]
    (hstab : ∀ g : G, Finite (doubleCosetStabilizer Γ K g)) :
    doubleCosetMass Γ K ≤ Fintype.card (DoubleCosetQuotient Γ K) := by
  unfold doubleCosetMass
  exact (Finset.sum_le_sum fun x _ ↦ inv_le_one_of_one_le₀
    (by exact_mod_cast doubleCosetStabilizerCard_pos Γ K hstab x)).trans (by simp)
/-- $\mathrm{Mass}(\Gamma, K) = |\Gamma \backslash G / K|$ iff every stabilizer is trivial. -/
theorem doubleCosetMass_eq_card_iff (Γ K : Subgroup G) [Fintype (DoubleCosetQuotient Γ K)]
    (hstab : ∀ g : G, Finite (doubleCosetStabilizer Γ K g)) :
    doubleCosetMass Γ K = Fintype.card (DoubleCosetQuotient Γ K) ↔
      ∀ g : G, doubleCosetStabilizer Γ K g = ⊥ := by
  unfold doubleCosetMass
  rw [show (Fintype.card (DoubleCosetQuotient Γ K) : ℝ) = ∑ _x : DoubleCosetQuotient Γ K, (1 : ℝ)
        by simp, Finset.sum_eq_sum_iff_of_le fun x _ ↦
      inv_le_one_of_one_le₀ (by exact_mod_cast doubleCosetStabilizerCard_pos Γ K hstab x)]
  refine ⟨fun h g ↦ ?_, fun hbot x _ ↦ Quotient.inductionOn x fun g ↦ ?_⟩
  · have hx := h (DoubleCosetQuotient.mk Γ K g) (Finset.mem_univ _)
    rw [doubleCosetStabilizerCard_mk, inv_eq_one] at hx; have _ := hstab g
    have _ : Subsingleton (doubleCosetStabilizer Γ K g) :=
      (Nat.card_eq_one_iff_unique.mp (by exact_mod_cast hx)).1
    ext γ; exact ⟨fun hγ ↦ congrArg Subtype.val
      (Subsingleton.elim (⟨γ, hγ⟩ : doubleCosetStabilizer Γ K g) 1),
      fun hγ ↦ by rw [Subgroup.mem_bot.mp hγ]; exact Subgroup.one_mem _⟩
  · change ((doubleCosetStabilizerCard Γ K (DoubleCosetQuotient.mk Γ K g) : ℝ)⁻¹) = 1
    rw [doubleCosetStabilizerCard_mk, hbot g]
    have _ : Unique (⊥ : Subgroup G) := ⟨⟨1⟩, fun a ↦ Subtype.ext (Subgroup.mem_bot.mp a.2)⟩
    rw [Nat.card_unique]; norm_num
/-- **Orbit–Stabilizer Fiber Mass Identity**: $\sum_{y \mapsto x} |\Gamma_y|^{-1} =
[K : K'] / |\Gamma_x|$. -/
theorem doubleCosetMass_fiber_sum_eq (Γ : Subgroup G) {K' K : Subgroup G} (hK : K' ≤ K)
    (hidx : K'.relIndex K ≠ 0) [Fintype (DoubleCosetQuotient Γ K')]
    [DecidableEq (DoubleCosetQuotient Γ K)] (hstab : ∀ g : G, Finite (doubleCosetStabilizer Γ K g))
    (x : DoubleCosetQuotient Γ K) :
    ∑ y ∈ Finset.univ.filter (fun y ↦ doubleCosetLevelProj Γ hK y = x),
        ((doubleCosetStabilizerCard Γ K' y : ℝ)⁻¹) =
      (K'.relIndex K : ℝ) / (doubleCosetStabilizerCard Γ K x : ℝ) := by
  classical
  refine Quotient.inductionOn x fun g ↦ ?_
  change ∑ y ∈ Finset.univ.filter (fun y ↦ doubleCosetLevelProj Γ hK y =
      DoubleCosetQuotient.mk Γ K g), ((doubleCosetStabilizerCard Γ K' y : ℝ)⁻¹) =
    (K'.relIndex K : ℝ) / (doubleCosetStabilizerCard Γ K (DoubleCosetQuotient.mk Γ K g) : ℝ)
  have _ : Finite (K ⧸ K'.subgroupOf K) := Subgroup.index_ne_zero_iff_finite.mp hidx
  let _ : Fintype (K ⧸ K'.subgroupOf K) := Fintype.ofFinite _
  have hstab' : ∀ h : G, Finite (doubleCosetStabilizer Γ K' h) := fun h ↦ by
    have _ := hstab h
    exact Finite.of_injective (fun γ : doubleCosetStabilizer Γ K' h ↦
      (⟨γ.1, (mem_doubleCosetStabilizer_iff Γ K h γ.1).mpr
        ⟨((mem_doubleCosetStabilizer_iff Γ K' h γ.1).mp γ.2).1,
         hK ((mem_doubleCosetStabilizer_iff Γ K' h γ.1).mp γ.2).2⟩⟩ : doubleCosetStabilizer Γ K h))
      (fun _ _ h ↦ Subtype.ext (by simpa using congrArg Subtype.val h))
  have hGx_ne : (doubleCosetStabilizerCard Γ K (DoubleCosetQuotient.mk Γ K g) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (doubleCosetStabilizerCard_pos Γ K hstab _).ne'
  rw [← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]
  have hsum_fib : ∑ y : {y : DoubleCosetQuotient Γ K' //
        doubleCosetLevelProj Γ hK y = DoubleCosetQuotient.mk Γ K g},
        ((Nat.card {q : K ⧸ K'.subgroupOf K // levelFiberSurj Γ hK g q = y} : ℝ)) =
      (K'.relIndex K : ℝ) := by
    have hnat : ∑ y, Nat.card {q : K ⧸ K'.subgroupOf K // levelFiberSurj Γ hK g q = y} =
        Nat.card (K ⧸ K'.subgroupOf K) := by
      simp_rw [Nat.card_eq_fintype_card, ← Fintype.card_sigma]
      exact Fintype.card_congr (Equiv.sigmaFiberEquiv (levelFiberSurj Γ hK g))
    exact_mod_cast hnat
  rw [← hsum_fib, Finset.sum_div]; refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hGy_ne : (doubleCosetStabilizerCard Γ K' y.1 : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (doubleCosetStabilizerCard_pos Γ K' hstab' y.1).ne'
  have hmul : (Nat.card {q : K ⧸ K'.subgroupOf K // levelFiberSurj Γ hK g q = y} : ℝ) *
      (doubleCosetStabilizerCard Γ K' y.1 : ℝ) =
      (doubleCosetStabilizerCard Γ K (DoubleCosetQuotient.mk Γ K g) : ℝ) := by
    exact_mod_cast levelFiberSurj_fiber_card Γ hK g y
  field_simp [hGx_ne, hGy_ne]; linarith
/-- **Exact Change-of-Level Mass Index Law**: $\mathrm{Mass}(\Gamma, K') =
[K : K'] \cdot \mathrm{Mass}(\Gamma, K)$. -/
theorem doubleCosetMass_level_index (Γ : Subgroup G) {K' K : Subgroup G} (hK : K' ≤ K)
    (hidx : K'.relIndex K ≠ 0) [Fintype (DoubleCosetQuotient Γ K)]
    [Fintype (DoubleCosetQuotient Γ K')] (hstab : ∀ g : G, Finite (doubleCosetStabilizer Γ K g)) :
    doubleCosetMass Γ K' = (K'.relIndex K : ℝ) * doubleCosetMass Γ K := by
  classical
  unfold doubleCosetMass
  rw [Finset.mul_sum, ← Finset.sum_fiberwise_of_maps_to (g := doubleCosetLevelProj Γ hK)
    (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  exact Finset.sum_congr rfl fun x _ ↦ by
    rw [doubleCosetMass_fiber_sum_eq Γ hK hidx hstab x, div_eq_mul_inv]
/-- **Abelian-Group Mass Formula**: $\mathrm{Mass}(\Gamma, K) = |X_K| / |\Gamma \cap K|$. -/
theorem doubleCosetMass_eq_card_div_of_commGroup {H : Type*} [CommGroup H] (Γ K : Subgroup H)
    [Fintype (DoubleCosetQuotient Γ K)] : doubleCosetMass Γ K =
      (Fintype.card (DoubleCosetQuotient Γ K) : ℝ) / (Nat.card (Γ ⊓ K : Subgroup H) : ℝ) := by
  have hstab_eq : ∀ x, doubleCosetStabilizerCard Γ K x = Nat.card (Γ ⊓ K : Subgroup H) := fun x ↦
    Quotient.inductionOn x fun g ↦ by
      change doubleCosetStabilizerCard Γ K (DoubleCosetQuotient.mk Γ K g) = _
      rw [doubleCosetStabilizerCard_mk, show doubleCosetStabilizer Γ K g = Γ ⊓ K from by
        ext γ; simp [mem_doubleCosetStabilizer_iff, mul_comm g⁻¹ γ]]
  unfold doubleCosetMass; simp_rw [hstab_eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    div_eq_mul_inv]
end ArithmeticStabilizersAndMass
/-! ### 2. Algebraic Modular Forms, Dimension Formulas, and Weighted Siegel–Gross Inner Product -/
section AlgebraicModularFormsAndInnerProduct
variable {G : Type*} [Group G]
/-- Space of scalar algebraic modular forms $M(\Gamma, K; R)$ (Gross 1999). -/
def algModFormSpace (Γ K : Subgroup G) (R : Type*) [Semiring R] : Submodule R (G → R) where
  carrier := {f : G → R | ∀ γ ∈ Γ, ∀ k ∈ K, ∀ g : G, f (γ * g * k) = f g}
  zero_mem' _ _ _ _ _ := rfl
  add_mem' hf₁ hf₂ γ hγ k hk g := by simp only [Pi.add_apply, hf₁ γ hγ k hk g, hf₂ γ hγ k hk g]
  smul_mem' _ _ hf γ hγ k hk g := by simp only [Pi.smul_apply, hf γ hγ k hk g]
/-- Canonical $R$-linear equivalence $M(\Gamma, K; R) \simeq ((\Gamma \backslash G / K) \to R)$. -/
def algModFormSpaceEquiv (Γ K : Subgroup G) (R : Type*) [Semiring R] :
    algModFormSpace Γ K R ≃ₗ[R] (DoubleCosetQuotient Γ K → R) where
  toFun f := Quotient.lift f.1 fun a _ h ↦ by
    obtain ⟨γ, hγ, k, hk, rfl⟩ := h; exact (f.2 γ hγ k hk a).symm
  invFun φ := ⟨fun g ↦ φ (DoubleCosetQuotient.mk Γ K g), fun γ hγ k hk g ↦
    congrArg φ (doubleCoset_sound γ hγ k hk rfl).symm⟩
  map_add' _ _ := funext fun x ↦ Quotient.inductionOn x fun _ ↦ rfl
  map_smul' _ _ := funext fun x ↦ Quotient.inductionOn x fun _ ↦ rfl
  left_inv _ := Subtype.ext (funext fun _ ↦ rfl)
  right_inv _ := funext fun x ↦ Quotient.inductionOn x fun _ ↦ rfl
/-- **Exact Scalar Dimension Formula**: $\dim_{\mathbb{k}} M(\Gamma, K; \mathbb{k}) = |X_K|$. -/
theorem finrank_algModFormSpace {𝕜 : Type*} [DivisionRing 𝕜] (Γ K : Subgroup G)
    [Fintype (DoubleCosetQuotient Γ K)] :
    Module.finrank 𝕜 (algModFormSpace Γ K 𝕜) = Fintype.card (DoubleCosetQuotient Γ K) := by
  rw [(algModFormSpaceEquiv Γ K 𝕜).finrank_eq, Module.finrank_fintype_fun_eq_card]
/-- Restricted representation of $\Gamma_g \le \Gamma$ on $V$. -/
def doubleCosetStabilizerRep {𝕜 V : Type*} [CommRing 𝕜] [AddCommGroup V] [Module 𝕜 V]
    (Γ K : Subgroup G) (ρ : Representation 𝕜 Γ V) (g : G) :
    Representation 𝕜 (doubleCosetStabilizer Γ K g) V :=
  ρ.comp (Subgroup.inclusion (inf_le_left : doubleCosetStabilizer Γ K g ≤ Γ))
/-- Space of vector-valued algebraic modular forms $M(\Gamma, K; V)$ (Gross 1999, §4). -/
def algModFormRepSpace {𝕜 V : Type*} [CommRing 𝕜] [AddCommGroup V] [Module 𝕜 V]
    (Γ K : Subgroup G) (ρ : Representation 𝕜 Γ V) : Submodule 𝕜 (G → V) where
  carrier := {f : G → V | ∀ (γ : Γ), ∀ k ∈ K, ∀ g : G, f ((γ : G) * g * k) = ρ γ (f g)}
  zero_mem' _ _ _ _ := by simp
  add_mem' hf₁ hf₂ γ k hk g := by simp [hf₁ γ k hk g, hf₂ γ k hk g]
  smul_mem' _ _ hf γ k hk g := by simp [hf γ k hk g]
/-- **Evaluation Isomorphism for Vector-Valued Algebraic Modular Forms** (Gross 1999, §4):
$M(\Gamma, K; V) \simeq \prod_{x \in X_K} V^{\Gamma_{\mathrm{rep}\,x}}$. -/
def algModFormRepSpaceEquiv {𝕜 V : Type*} [CommRing 𝕜] [AddCommGroup V] [Module 𝕜 V]
    (Γ K : Subgroup G) (ρ : Representation 𝕜 Γ V) (rep : DoubleCosetQuotient Γ K → G)
    (hrep : ∀ x, DoubleCosetQuotient.mk Γ K (rep x) = x) :
    algModFormRepSpace Γ K ρ ≃ₗ[𝕜]
      ∀ x : DoubleCosetQuotient Γ K, (doubleCosetStabilizerRep Γ K ρ (rep x)).invariants where
  toFun f x := ⟨f.1 (rep x), (Representation.mem_invariants _ _).mpr fun γ ↦ by
    obtain ⟨hγΓ, hγK⟩ := (mem_doubleCosetStabilizer_iff Γ K (rep x) γ.1).mp γ.2
    have hact := f.2 ⟨γ.1, hγΓ⟩ _ (by simpa [mul_assoc] using K.inv_mem hγK) (rep x)
    rw [show γ.1 * rep x * ((rep x)⁻¹ * (γ.1⁻¹ * rep x)) = rep x by group] at hact; exact hact.symm⟩
  invFun v :=
    ⟨fun g ↦ have hrel : ∃ γ ∈ Γ, ∃ k ∈ K, g = γ * rep (DoubleCosetQuotient.mk Γ K g) * k :=
        Quotient.exact (hrep _)
      ρ ⟨hrel.choose, hrel.choose_spec.1⟩ (v (DoubleCosetQuotient.mk Γ K g)).1,
     fun γ₀ k₀ hk₀ g ↦ by
      dsimp only; let x := DoubleCosetQuotient.mk Γ K g
      have hx : DoubleCosetQuotient.mk Γ K ((γ₀ : G) * g * k₀) = x :=
        (doubleCoset_sound γ₀.1 γ₀.2 k₀ hk₀ rfl).symm
      have hrel₁ : ∃ γ ∈ Γ, ∃ k ∈ K, g = γ * rep x * k := Quotient.exact (hrep x)
      have hrel₂ : ∃ γ ∈ Γ, ∃ k ∈ K, (γ₀ : G) * g * k₀ =
          γ * rep (DoubleCosetQuotient.mk Γ K ((γ₀ : G) * g * k₀)) * k := Quotient.exact (hrep _)
      let γ₁ : Γ := ⟨hrel₁.choose, hrel₁.choose_spec.1⟩
      let γ₂ : Γ := ⟨hrel₂.choose, hrel₂.choose_spec.1⟩
      obtain ⟨k₁, hk₁, hg₁⟩ := hrel₁.choose_spec.2; obtain ⟨k₂, hk₂, hg₂⟩ := hrel₂.choose_spec.2
      have hstab_mem : ((γ₀ * γ₁)⁻¹ * γ₂ : Γ).1 ∈ doubleCosetStabilizer Γ K (rep x) :=
        (mem_doubleCosetStabilizer_iff Γ K (rep x) _).mpr ⟨((γ₀ * γ₁)⁻¹ * γ₂).2,
          (show (rep x)⁻¹ * (((γ₀ * γ₁)⁻¹ * γ₂ : Γ) : G) * rep x = k₁ * k₀ * k₂⁻¹ from by
            have hg₂' : (γ₂ : G) * rep x * k₂ = (γ₀ : G) * ((γ₁ : G) * rep x * k₁) * k₀ :=
              calc (γ₂ : G) * rep x * k₂
                  = (γ₂ : G) * rep (DoubleCosetQuotient.mk Γ K ((γ₀ : G) * g * k₀)) * k₂ := by
                    rw [congrArg rep hx]
                _ = (γ₀ : G) * ((γ₁ : G) * rep x * k₁) * k₀ := hg₂.symm.trans (by rw [hg₁])
            calc (rep x)⁻¹ * (((γ₀ * γ₁)⁻¹ * γ₂ : Γ) : G) * rep x
                = (rep x)⁻¹ * (γ₁ : G)⁻¹ * (γ₀ : G)⁻¹ * ((γ₂ : G) * rep x * k₂) * k₂⁻¹ := by
                  simp only [Subgroup.coe_mul, Subgroup.coe_inv]; group
              _ = k₁ * k₀ * k₂⁻¹ := by rw [hg₂']; group).symm ▸
            K.mul_mem (K.mul_mem hk₁ hk₀) (K.inv_mem hk₂)⟩
      have hfix := (Representation.mem_invariants _ _).mp (v x).2 ⟨_, hstab_mem⟩
      change ρ γ₂ (v (DoubleCosetQuotient.mk Γ K ((γ₀ : G) * g * k₀))).1 = ρ γ₀ (ρ γ₁ (v x).1)
      rw [hx, ← mul_apply_eq_comp, ← map_mul, ← mul_inv_cancel_left (γ₀ * γ₁) γ₂, map_mul,
        mul_apply_eq_comp]; exact congrArg (ρ (γ₀ * γ₁)) hfix⟩
  map_add' _ _ := funext fun _ ↦ Subtype.ext rfl
  map_smul' _ _ := funext fun _ ↦ Subtype.ext rfl
  left_inv f := Subtype.ext <| funext fun g ↦ by
    dsimp only; have hrel : ∃ γ ∈ Γ, ∃ k ∈ K, g = γ * rep (DoubleCosetQuotient.mk Γ K g) * k :=
      Quotient.exact (hrep _)
    obtain ⟨k, hk, hg⟩ := hrel.choose_spec.2
    rw [← f.2 ⟨hrel.choose, hrel.choose_spec.1⟩ k hk _, ← hg]
  right_inv v := funext fun x ↦ Subtype.ext <| by
    dsimp only; have hrel : ∃ γ ∈ Γ, ∃ k ∈ K,
        rep x = γ * rep (DoubleCosetQuotient.mk Γ K (rep x)) * k := Quotient.exact (hrep _)
    let γ : Γ := ⟨hrel.choose, hrel.choose_spec.1⟩; obtain ⟨k, hk, hg⟩ := hrel.choose_spec.2
    have hstab_mem : γ.1 ∈ doubleCosetStabilizer Γ K (rep x) :=
      (mem_doubleCosetStabilizer_iff Γ K (rep x) γ.1).mpr ⟨γ.2,
        (show (rep x)⁻¹ * γ.1 * rep x = k⁻¹ from by
          calc (rep x)⁻¹ * γ.1 * rep x
              = (rep x)⁻¹ * (γ.1 * rep (DoubleCosetQuotient.mk Γ K (rep x)) * k) * k⁻¹ := by
                rw [congrArg rep (hrep x)]; group
            _ = k⁻¹ := by rw [← hg]; group).symm ▸ K.inv_mem hk⟩
    change ρ γ (v (DoubleCosetQuotient.mk Γ K (rep x))).1 = (v x).1
    rw [hrep x]; exact (Representation.mem_invariants _ _).mp (v x).2 ⟨γ.1, hstab_mem⟩
private lemma invariants_conj_mem {𝕜 V : Type*} [CommRing 𝕜] [AddCommGroup V] [Module 𝕜 V]
    {Γ K : Subgroup G} (ρ : Representation 𝕜 Γ V) {g₁ g₂ γ₀ k₀ : G} (hγ₀ : γ₀ ∈ Γ) (hk₀ : k₀ ∈ K)
    (h : g₂ = γ₀ * g₁ * k₀) {v : V} (hv : v ∈ (doubleCosetStabilizerRep Γ K ρ g₁).invariants) :
    ρ ⟨γ₀, hγ₀⟩ v ∈ (doubleCosetStabilizerRep Γ K ρ g₂).invariants :=
  (Representation.mem_invariants _ _).mpr fun γ₂ ↦ by
    let γ₁ := (doubleCosetStabilizerConjEquiv hγ₀ hk₀ h).symm γ₂
    have hEq : (⟨γ₂.1, ((mem_doubleCosetStabilizer_iff Γ K g₂ γ₂.1).mp γ₂.2).1⟩ : Γ) * ⟨γ₀, hγ₀⟩ =
        ⟨γ₀, hγ₀⟩ * ⟨γ₁.1, ((mem_doubleCosetStabilizer_iff Γ K g₁ γ₁.1).mp γ₁.2).1⟩ :=
      Subtype.ext (by change γ₂.1 * γ₀ = γ₀ * (γ₀⁻¹ * γ₂.1 * γ₀); group)
    change ρ ⟨γ₂.1, _⟩ (ρ ⟨γ₀, hγ₀⟩ v) = ρ ⟨γ₀, hγ₀⟩ v
    rw [← mul_apply_eq_comp, ← map_mul, hEq, map_mul, mul_apply_eq_comp]
    exact congrArg (ρ ⟨γ₀, hγ₀⟩) ((Representation.mem_invariants _ _).mp hv γ₁)
/-- Representative-independent stabilizer-invariant dimension $\dim_{\mathbb{k}} V^{\Gamma_x}$. -/
def doubleCosetInvariantsFinrank {𝕜 V : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V]
    (Γ K : Subgroup G) (ρ : Representation 𝕜 Γ V) : DoubleCosetQuotient Γ K → ℕ :=
  Quotient.lift (fun g ↦ Module.finrank 𝕜 (doubleCosetStabilizerRep Γ K ρ g).invariants)
    fun _ _ ⟨γ₀, hγ₀, k₀, hk₀, hEq⟩ ↦ LinearEquiv.finrank_eq
      { toFun := fun v ↦ ⟨ρ ⟨γ₀, hγ₀⟩ v.1, invariants_conj_mem ρ hγ₀ hk₀ hEq v.2⟩
        invFun := fun w ↦ ⟨ρ ⟨γ₀⁻¹, Γ.inv_mem hγ₀⟩ w.1,
          invariants_conj_mem ρ (Γ.inv_mem hγ₀) (K.inv_mem hk₀) (by rw [hEq]; group) w.2⟩
        map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
        map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _)
        left_inv := fun v ↦ Subtype.ext <| by
          change ρ ⟨γ₀⁻¹, _⟩ (ρ ⟨γ₀, _⟩ v.1) = v.1
          rw [← mul_apply_eq_comp, ← map_mul, show (⟨γ₀⁻¹, Γ.inv_mem hγ₀⟩ : Γ) * ⟨γ₀, hγ₀⟩ = 1
            from Subtype.ext (inv_mul_cancel γ₀), map_one, one_apply_eq_self]
        right_inv := fun w ↦ Subtype.ext <| by
          change ρ ⟨γ₀, _⟩ (ρ ⟨γ₀⁻¹, _⟩ w.1) = w.1
          rw [← mul_apply_eq_comp, ← map_mul, show (⟨γ₀, hγ₀⟩ : Γ) * ⟨γ₀⁻¹, Γ.inv_mem hγ₀⟩ = 1
            from Subtype.ext (mul_inv_cancel γ₀), map_one, one_apply_eq_self] }
@[simp] theorem doubleCosetInvariantsFinrank_mk {𝕜 V : Type*} [Field 𝕜] [AddCommGroup V]
    [Module 𝕜 V] (Γ K : Subgroup G) (ρ : Representation 𝕜 Γ V) (g : G) :
    doubleCosetInvariantsFinrank Γ K ρ (DoubleCosetQuotient.mk Γ K g) =
      Module.finrank 𝕜 (doubleCosetStabilizerRep Γ K ρ g).invariants := by
  unfold doubleCosetInvariantsFinrank; rfl
/-- **Gross Vector-Valued Dimension Formula** (Gross 1999, Prop. 4.3):
$\dim_{\mathbb{k}} M(\Gamma, K; V) = \sum_{x \in X_K} \dim_{\mathbb{k}} V^{\Gamma_x}$. -/
theorem finrank_algModFormRepSpace {𝕜 V : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V]
    [FiniteDimensional 𝕜 V] (Γ K : Subgroup G) (ρ : Representation 𝕜 Γ V)
    [Fintype (DoubleCosetQuotient Γ K)] :
    Module.finrank 𝕜 (algModFormRepSpace Γ K ρ) =
      ∑ x : DoubleCosetQuotient Γ K, doubleCosetInvariantsFinrank Γ K ρ x := by
  rw [(algModFormRepSpaceEquiv Γ K ρ Quotient.out Quotient.out_eq).finrank_eq,
    Module.finrank_pi_fintype]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hmk : DoubleCosetQuotient.mk Γ K (Quotient.out x) = x := Quotient.out_eq x
  conv_rhs => rw [← hmk, doubleCosetInvariantsFinrank_mk]
/-- **Weighted Siegel–Gross Hermitian Inner Product** on $X_K \to \mathbb{C}$. -/
@[expose]
def weightedDoubleCosetInner (Γ K : Subgroup G) [Fintype (DoubleCosetQuotient Γ K)]
    (f₁ f₂ : DoubleCosetQuotient Γ K → ℂ) : ℂ :=
  ∑ x : DoubleCosetQuotient Γ K,
    (((doubleCosetStabilizerCard Γ K x : ℝ)⁻¹ : ℝ) : ℂ) * conj (f₁ x) * f₂ x
theorem weightedDoubleCosetInner_conj_symm (Γ K : Subgroup G) [Fintype (DoubleCosetQuotient Γ K)]
    (f₁ f₂ : DoubleCosetQuotient Γ K → ℂ) :
    conj (weightedDoubleCosetInner Γ K f₂ f₁) = weightedDoubleCosetInner Γ K f₁ f₂ := by
  unfold weightedDoubleCosetInner; rw [map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [map_mul, map_mul, Complex.conj_ofReal, Complex.conj_conj]; ring
theorem weightedDoubleCosetInner_sesquilinear (Γ K : Subgroup G)
    [Fintype (DoubleCosetQuotient Γ K)] :
    (∀ f₁ f₂ f₃, weightedDoubleCosetInner Γ K (f₁ + f₂) f₃ =
      weightedDoubleCosetInner Γ K f₁ f₃ + weightedDoubleCosetInner Γ K f₂ f₃) ∧
    (∀ f₁ f₂ f₃, weightedDoubleCosetInner Γ K f₁ (f₂ + f₃) =
      weightedDoubleCosetInner Γ K f₁ f₂ + weightedDoubleCosetInner Γ K f₁ f₃) ∧
    (∀ c f₁ f₂, weightedDoubleCosetInner Γ K (c • f₁) f₂ =
      conj c * weightedDoubleCosetInner Γ K f₁ f₂) ∧
    (∀ c f₁ f₂, weightedDoubleCosetInner Γ K f₁ (c • f₂) =
      c * weightedDoubleCosetInner Γ K f₁ f₂) := by
  refine ⟨fun _ _ _ ↦ ?_, fun _ _ _ ↦ ?_, fun _ _ _ ↦ ?_, fun _ _ _ ↦ ?_⟩ <;>
    unfold weightedDoubleCosetInner
  · rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Pi.add_apply, map_add]; ring
  · rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Pi.add_apply]; ring
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul, map_mul]; ring
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring
/-- **Positive-Definiteness** of the weighted Siegel–Gross Hermitian inner product. -/
theorem weightedDoubleCosetInner_self_posDef (Γ K : Subgroup G) [Fintype (DoubleCosetQuotient Γ K)]
    (hstab : ∀ g : G, Finite (doubleCosetStabilizer Γ K g)) (f : DoubleCosetQuotient Γ K → ℂ) :
    0 ≤ (weightedDoubleCosetInner Γ K f f).re ∧ (f ≠ 0 → 0 < (weightedDoubleCosetInner Γ K f f).re)
      ∧ (weightedDoubleCosetInner Γ K f f = 0 ↔ f = 0) := by
  have hreal : weightedDoubleCosetInner Γ K f f =
      ((∑ x : DoubleCosetQuotient Γ K, (doubleCosetStabilizerCard Γ K x : ℝ)⁻¹ * ‖f x‖ ^ 2 : ℝ) :
        ℂ) := by
    unfold weightedDoubleCosetInner; rw [Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by
      rw [mul_assoc, mul_comm (conj (f x)) (f x), Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_mul]
  rw [hreal, Complex.ofReal_re, Complex.ofReal_eq_zero]
  have hnn : ∀ x, 0 ≤ (doubleCosetStabilizerCard Γ K x : ℝ)⁻¹ * ‖f x‖ ^ 2 :=
    fun _ ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (sq_nonneg _)
  have hpos : f ≠ 0 → 0 < ∑ x, (doubleCosetStabilizerCard Γ K x : ℝ)⁻¹ * ‖f x‖ ^ 2 := fun hf ↦ by
    obtain ⟨x₀, hx₀⟩ : ∃ x, f x ≠ 0 := by by_contra h; push Not at h; exact hf (funext h)
    exact Finset.sum_pos' (fun x _ ↦ hnn x) ⟨x₀, Finset.mem_univ x₀,
      mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (doubleCosetStabilizerCard_pos Γ K hstab x₀)))
        (sq_pos_of_pos (norm_pos_iff.mpr hx₀))⟩
  exact ⟨Finset.sum_nonneg fun x _ ↦ hnn x, hpos,
    ⟨fun h0 ↦ by by_contra hne; exact (hpos hne).ne' h0, fun h0 ↦ by simp [h0]⟩⟩
theorem weightedDoubleCosetInner_const_one (Γ K : Subgroup G) [Fintype (DoubleCosetQuotient Γ K)] :
    weightedDoubleCosetInner Γ K (fun _ ↦ 1) (fun _ ↦ 1) = (doubleCosetMass Γ K : ℂ) := by
  unfold weightedDoubleCosetInner doubleCosetMass
  rw [Complex.ofReal_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by simp
/-- Explicit weighted orthonormal basis $e_{x_0} = \sqrt{|\Gamma_{x_0}|} \mathbf{1}_{x_0}$. -/
def weightedDoubleCosetBasisFun (Γ K : Subgroup G) (x₀ : DoubleCosetQuotient Γ K) :
    DoubleCosetQuotient Γ K → ℂ := by
  classical
  exact fun x ↦ if x = x₀ then ((Real.sqrt (doubleCosetStabilizerCard Γ K x₀) : ℝ) : ℂ) else 0
private lemma sqrt_stab_ne_zero (Γ K : Subgroup G)
    (hstab : ∀ g : G, Finite (doubleCosetStabilizer Γ K g)) (x : DoubleCosetQuotient Γ K) :
    ((Real.sqrt (doubleCosetStabilizerCard Γ K x) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
  (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (doubleCosetStabilizerCard_pos Γ K hstab x))).ne'
/-- **Orthonormality and Basis Expansion** of $e_x = \sqrt{|\Gamma_x|} \cdot \mathbf{1}_x$. -/
theorem weightedDoubleCosetInner_basisFun (Γ K : Subgroup G) [Fintype (DoubleCosetQuotient Γ K)]
    (hstab : ∀ g : G, Finite (doubleCosetStabilizer Γ K g)) :
    (∀ x, weightedDoubleCosetInner Γ K (weightedDoubleCosetBasisFun Γ K x)
        (weightedDoubleCosetBasisFun Γ K x) = 1) ∧
    (∀ x y, x ≠ y → weightedDoubleCosetInner Γ K (weightedDoubleCosetBasisFun Γ K x)
        (weightedDoubleCosetBasisFun Γ K y) = 0) ∧
    (∀ f : DoubleCosetQuotient Γ K → ℂ, f = ∑ x : DoubleCosetQuotient Γ K,
      weightedDoubleCosetInner Γ K (weightedDoubleCosetBasisFun Γ K x) f •
        weightedDoubleCosetBasisFun Γ K x) := by
  classical
  have hsq : ∀ x : DoubleCosetQuotient Γ K, (((doubleCosetStabilizerCard Γ K x : ℝ)⁻¹ : ℝ) : ℂ) *
      ((Real.sqrt (doubleCosetStabilizerCard Γ K x) : ℝ) : ℂ) *
      ((Real.sqrt (doubleCosetStabilizerCard Γ K x) : ℝ) : ℂ) = 1 := fun x ↦ by
    rw [mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _),
      ← Complex.ofReal_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr
        (doubleCosetStabilizerCard_pos Γ K hstab x).ne'), Complex.ofReal_one]
  refine ⟨fun x ↦ ?_, fun x y hxy ↦ ?_, fun f ↦ funext fun y ↦ ?_⟩
  · unfold weightedDoubleCosetInner weightedDoubleCosetBasisFun
    rw [Finset.sum_eq_single x (fun _ _ h ↦ by simp [h]) (fun h ↦ (h (Finset.mem_univ _)).elim)]
    simp only [↓reduceIte, Complex.conj_ofReal]; exact hsq x
  · unfold weightedDoubleCosetInner weightedDoubleCosetBasisFun
    rw [Finset.sum_eq_single x (fun _ _ h ↦ by simp [h]) (fun h ↦ (h (Finset.mem_univ _)).elim)]
    simp [hxy]
  · rw [Finset.sum_apply, Finset.sum_eq_single y (fun _ _ h ↦ by
      simp [weightedDoubleCosetBasisFun, Ne.symm h]) (fun h ↦ (h (Finset.mem_univ _)).elim)]
    unfold weightedDoubleCosetInner weightedDoubleCosetBasisFun
    rw [Finset.sum_eq_single y (fun _ _ h ↦ by simp [h]) (fun h ↦ (h (Finset.mem_univ _)).elim)]
    simp only [Pi.smul_apply, smul_eq_mul, ↓reduceIte, Complex.conj_ofReal]
    calc f y = 1 * f y := (one_mul _).symm
      _ = _ := by rw [← hsq y]; ring
/-- Unitary scaling isomorphism $\Psi : (X_K \to \mathbb{C}) \xrightarrow{\sim} \ell^2(X_K)$. -/
def weightedDoubleCosetScalingEquiv (Γ K : Subgroup G)
    (hstab : ∀ g : G, Finite (doubleCosetStabilizer Γ K g)) :
    (DoubleCosetQuotient Γ K → ℂ) ≃ₗ[ℂ] EuclideanSpace ℂ (DoubleCosetQuotient Γ K) where
  toFun f := WithLp.toLp 2 fun x ↦ ((Real.sqrt (doubleCosetStabilizerCard Γ K x) : ℝ)⁻¹ : ℂ) * f x
  invFun v x := ((Real.sqrt (doubleCosetStabilizerCard Γ K x) : ℝ) : ℂ) * v.ofLp x
  map_add' _ _ := by ext x; simp [mul_add]
  map_smul' _ _ := by ext x; simp [mul_left_comm]
  left_inv _ := funext fun x ↦ by
    simp [← mul_assoc, mul_inv_cancel₀ (sqrt_stab_ne_zero Γ K hstab x)]
  right_inv _ := by ext x; simp [← mul_assoc, inv_mul_cancel₀ (sqrt_stab_ne_zero Γ K hstab x)]
/-- Exact isometry property of `weightedDoubleCosetScalingEquiv`. -/
theorem weightedDoubleCosetScalingEquiv_inner (Γ K : Subgroup G) [Fintype (DoubleCosetQuotient Γ K)]
    (hstab : ∀ g : G, Finite (doubleCosetStabilizer Γ K g)) :
    (∀ f₁ f₂ : DoubleCosetQuotient Γ K → ℂ,
      ⟪weightedDoubleCosetScalingEquiv Γ K hstab f₁,
        weightedDoubleCosetScalingEquiv Γ K hstab f₂⟫_ℂ = weightedDoubleCosetInner Γ K f₁ f₂) ∧
    (∀ x₀ : DoubleCosetQuotient Γ K,
      (weightedDoubleCosetScalingEquiv Γ K hstab (weightedDoubleCosetBasisFun Γ K x₀)).ofLp x₀ = 1 ∧
      ∀ x, x ≠ x₀ → (weightedDoubleCosetScalingEquiv Γ K hstab
        (weightedDoubleCosetBasisFun Γ K x₀)).ofLp x = 0) := by
  refine ⟨fun f₁ f₂ ↦ ?_, fun x₀ ↦ ⟨?_, fun x hne ↦ ?_⟩⟩
  · rw [EuclideanSpace.inner_eq_star_dotProduct]
    unfold weightedDoubleCosetInner weightedDoubleCosetScalingEquiv dotProduct
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Pi.star_apply, RCLike.star_def,
      map_mul, map_inv₀, Complex.conj_ofReal]
    rw [show (((Real.sqrt (doubleCosetStabilizerCard Γ K x) : ℝ) : ℂ)⁻¹ * f₂ x) *
          (((Real.sqrt (doubleCosetStabilizerCard Γ K x) : ℝ) : ℂ)⁻¹ * conj (f₁ x)) =
        (((Real.sqrt (doubleCosetStabilizerCard Γ K x) : ℝ) : ℂ)⁻¹ *
          ((Real.sqrt (doubleCosetStabilizerCard Γ K x) : ℝ) : ℂ)⁻¹) * conj (f₁ x) * f₂ x by ring,
      ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_inv]
  · unfold weightedDoubleCosetScalingEquiv weightedDoubleCosetBasisFun
    simp [inv_mul_cancel₀ (sqrt_stab_ne_zero Γ K hstab x₀)]
  · unfold weightedDoubleCosetScalingEquiv weightedDoubleCosetBasisFun; simp [hne]
end AlgebraicModularFormsAndInnerProduct
/-! ### 3. Finite Double-Coset Hecke Operators, Gross–Shimura Adjointness, and Trace Formula -/
section HeckeOperatorsAndTraceFormula
variable {G : Type*} [Group G]
/-- Double coset $K g K \subseteq G$. -/
def heckeDoubleCosetSet (K : Subgroup G) (g : G) : Set G :=
  {x : G | ∃ k₁ ∈ K, ∃ k₂ ∈ K, x = k₁ * g * k₂}
/-- Set of left $K$-cosets $x K \in G / K$ contained in $K g K$. -/
def heckeLeftCosets (K : Subgroup G) (g : G) : Set (G ⧸ K) :=
  {c : G ⧸ K | ∃ k ∈ K, c = QuotientGroup.mk (k * g)}
theorem heckeLeftCosets_eq_image_doubleCoset (K : Subgroup G) (g : G) (c : G ⧸ K) :
    c ∈ heckeLeftCosets K g ↔ ∃ x ∈ heckeDoubleCosetSet K g, c = QuotientGroup.mk x :=
  ⟨fun ⟨k, hk, hc⟩ ↦ ⟨k * g, ⟨k, hk, 1, K.one_mem, by rw [mul_one]⟩, hc⟩,
    fun ⟨_, ⟨k₁, hk₁, k₂, hk₂, rfl⟩, hc⟩ ↦
      ⟨k₁, hk₁, hc.trans (QuotientGroup.eq.mpr (by simpa [mul_assoc] using K.inv_mem hk₂))⟩⟩
/-- Canonical bijection $K g K / K \simeq K / (K \cap g K g^{-1})$. -/
def heckeLeftCosetsEquiv (K : Subgroup G) (g : G) :
    heckeLeftCosets K g ≃ K ⧸ (doubleCosetStabilizer K K g).subgroupOf K :=
  (Equiv.ofBijective
    (Quotient.lift
      (fun k : K ↦ (⟨QuotientGroup.mk (k.1 * g), ⟨k.1, k.2, rfl⟩⟩ : heckeLeftCosets K g))
      fun k₁ k₂ hrel ↦ Subtype.ext <| QuotientGroup.eq.mpr <| by
        have hconj := ((mem_doubleCosetStabilizer_iff K K g (k₁.1⁻¹ * k₂.1)).mp
          ((QuotientGroup.leftRel_apply (s := (doubleCosetStabilizer K K g).subgroupOf K)).mp
            hrel)).2
        rwa [show (k₁.1 * g)⁻¹ * (k₂.1 * g) = g⁻¹ * (k₁.1⁻¹ * k₂.1) * g by group])
    ⟨fun a b hab ↦ Quotient.inductionOn₂ a b (fun k₁ k₂ h ↦ QuotientGroup.eq.mpr <|
        (mem_doubleCosetStabilizer_iff K K g _).mpr ⟨K.mul_mem (K.inv_mem k₁.2) k₂.2,
          (show g⁻¹ * (k₁.1⁻¹ * k₂.1) * g = (k₁.1 * g)⁻¹ * (k₂.1 * g) by group).symm ▸
            QuotientGroup.eq.mp (congrArg Subtype.val h)⟩) hab,
     fun ⟨_, ⟨k, hk, hc⟩⟩ ↦ ⟨QuotientGroup.mk ⟨k, hk⟩, Subtype.ext hc.symm⟩⟩).symm
/-- **Shimura Commensurability Criterion**: $(K g K / K)$ is finite iff
$[K : K \cap g K g^{-1}] < \infty$. -/
theorem heckeLeftCosets_finite_iff (K : Subgroup G) (g : G) :
    (heckeLeftCosets K g).Finite ↔ (doubleCosetStabilizer K K g).relIndex K ≠ 0 := by
  rw [← Set.finite_coe_iff, (heckeLeftCosetsEquiv K g).finite_iff]
  exact Subgroup.index_ne_zero_iff_finite.symm
/-- Target double coset $\Gamma h x K$ for $h \in G$ and $x K \in G / K$. -/
def heckeCosetTarget (Γ K : Subgroup G) (h : G) : G ⧸ K → DoubleCosetQuotient Γ K :=
  Quotient.lift (fun x : G ↦ DoubleCosetQuotient.mk Γ K (h * x)) fun x₁ x₂ hrel ↦
    doubleCoset_sound 1 Γ.one_mem (x₁⁻¹ * x₂) (QuotientGroup.leftRel_apply.mp hrel) (by group)
/-- Well-defined evaluation $x K \mapsto f(\Gamma h x K)$ on left $K$-cosets $G / K$. -/
def heckeCosetEval (Γ K : Subgroup G) (f : DoubleCosetQuotient Γ K → ℂ) (h : G) (c : G ⧸ K) : ℂ :=
  f (heckeCosetTarget Γ K h c)
@[simp] theorem heckeCosetEval_mk (Γ K : Subgroup G) (f : DoubleCosetQuotient Γ K → ℂ) (h x : G) :
    heckeCosetEval Γ K f h (QuotientGroup.mk x) = f (DoubleCosetQuotient.mk Γ K (h * x)) := by
  unfold heckeCosetEval heckeCosetTarget; rfl
private lemma heckeSum_invariant (Γ K : Subgroup G) (g : G) (hfin : (heckeLeftCosets K g).Finite)
    (f : DoubleCosetQuotient Γ K → ℂ) {h₁ h₂ : G} (hrel : doubleCosetRel Γ K h₁ h₂) :
    ∑ c ∈ hfin.toFinset, heckeCosetEval Γ K f h₁ c =
      ∑ c ∈ hfin.toFinset, heckeCosetEval Γ K f h₂ c := by
  obtain ⟨γ, hγ, k, hk, rfl⟩ := hrel
  refine Finset.sum_bij (fun c _ ↦ Quotient.lift (fun x : G ↦ QuotientGroup.mk (k⁻¹ * x))
      (fun _ _ hx ↦ QuotientGroup.eq.mpr
        (by simpa [mul_assoc] using QuotientGroup.leftRel_apply.mp hx)) c) ?_ ?_ ?_ ?_
  · intro c hc; obtain ⟨k₁, hk₁, rfl⟩ := (Set.Finite.mem_toFinset _).mp hc
    refine (Set.Finite.mem_toFinset _).mpr ⟨k⁻¹ * k₁, K.mul_mem (K.inv_mem hk) hk₁, ?_⟩
    change QuotientGroup.mk (k⁻¹ * (k₁ * g)) = QuotientGroup.mk (k⁻¹ * k₁ * g); rw [mul_assoc]
  · intro c₁ _ c₂ _ heq; exact Quotient.inductionOn₂ c₁ c₂ (fun _ _ h ↦ QuotientGroup.eq.mpr
      (by simpa [mul_assoc] using QuotientGroup.eq.mp h)) heq
  · intro c hc; obtain ⟨k₁, hk₁, rfl⟩ := (Set.Finite.mem_toFinset _).mp hc
    refine ⟨QuotientGroup.mk ((k * k₁) * g),
      (Set.Finite.mem_toFinset _).mpr ⟨k * k₁, K.mul_mem hk hk₁, rfl⟩, ?_⟩
    change QuotientGroup.mk (k⁻¹ * (k * k₁ * g)) = QuotientGroup.mk (k₁ * g)
    rw [show k⁻¹ * (k * k₁ * g) = k₁ * g by group]
  · intro c _; exact Quotient.inductionOn c fun x ↦
      congrArg f (doubleCoset_sound γ hγ 1 K.one_mem (by group))
/-- **Finite Double-Coset Hecke Operator** $T_{K g K}$ on $X_K \to \mathbb{C}$. -/
def heckeOperator (Γ K : Subgroup G) (g : G) (hfin : (heckeLeftCosets K g).Finite) :
    (DoubleCosetQuotient Γ K → ℂ) →ₗ[ℂ] (DoubleCosetQuotient Γ K → ℂ) where
  toFun f := Quotient.lift (fun h ↦ ∑ c ∈ hfin.toFinset, heckeCosetEval Γ K f h c)
    fun _ _ hrel ↦ heckeSum_invariant Γ K g hfin f hrel
  map_add' f₁ f₂ := funext fun x ↦ Quotient.inductionOn x fun h ↦ by
    change ∑ c ∈ hfin.toFinset, heckeCosetEval Γ K (f₁ + f₂) h c =
      (∑ c ∈ hfin.toFinset, heckeCosetEval Γ K f₁ h c) +
      (∑ c ∈ hfin.toFinset, heckeCosetEval Γ K f₂ h c)
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun c _ ↦ Quotient.inductionOn c fun _ ↦ rfl
  map_smul' a f := funext fun x ↦ Quotient.inductionOn x fun h ↦ by
    change ∑ c ∈ hfin.toFinset, heckeCosetEval Γ K (a • f) h c =
      a * ∑ c ∈ hfin.toFinset, heckeCosetEval Γ K f h c
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ ↦ Quotient.inductionOn c fun _ ↦ rfl
theorem heckeOperator_apply_mk (Γ K : Subgroup G) (g : G) (hfin : (heckeLeftCosets K g).Finite)
    (f : DoubleCosetQuotient Γ K → ℂ) (h : G) :
    heckeOperator Γ K g hfin f (DoubleCosetQuotient.mk Γ K h) =
      ∑ c ∈ hfin.toFinset, heckeCosetEval Γ K f h c := by unfold heckeOperator; rfl
/-- **Coset-Representative Formula**: $(T_{K g K} f)(\Gamma h K) = \sum_j f(\Gamma h r_j K)$. -/
theorem heckeOperator_apply_of_cosetReps {I : Type*} [Fintype I] (Γ K : Subgroup G) (g : G)
    (hfin : (heckeLeftCosets K g).Finite) (r : I → G)
    (hmem : ∀ j : I, QuotientGroup.mk (s := K) (r j) ∈ heckeLeftCosets K g)
    (hbij : Function.Bijective (fun j : I ↦
      (⟨QuotientGroup.mk (s := K) (r j), hmem j⟩ : heckeLeftCosets K g)))
    (f : DoubleCosetQuotient Γ K → ℂ) (h : G) :
    heckeOperator Γ K g hfin f (DoubleCosetQuotient.mk Γ K h) =
      ∑ j : I, f (DoubleCosetQuotient.mk Γ K (h * r j)) := by
  rw [heckeOperator_apply_mk]; symm
  exact Finset.sum_bij (fun j _ ↦ QuotientGroup.mk (s := K) (r j))
    (fun j _ ↦ (Set.Finite.mem_toFinset _).mpr (hmem j))
    (fun _ _ _ _ heq ↦ hbij.1 (Subtype.ext heq))
    (fun c hc ↦ let ⟨j, hj⟩ := hbij.2 ⟨c, (Set.Finite.mem_toFinset _).mp hc⟩
      ⟨j, Finset.mem_univ j, congrArg Subtype.val hj⟩) (fun _ _ ↦ rfl)
theorem heckeOperator_one (Γ K : Subgroup G) (hfin : (heckeLeftCosets K 1).Finite) :
    heckeOperator Γ K 1 hfin = LinearMap.id := by
  ext f x; refine Quotient.inductionOn x fun h ↦ ?_
  change heckeOperator Γ K 1 hfin f (DoubleCosetQuotient.mk Γ K h) =
    f (DoubleCosetQuotient.mk Γ K h)
  rw [heckeOperator_apply_mk, show hfin.toFinset = {QuotientGroup.mk (s := K) (1 : G)} from by
    ext c; rw [Set.Finite.mem_toFinset, Finset.mem_singleton]
    exact ⟨fun ⟨k, hk, hc⟩ ↦ hc.trans (QuotientGroup.eq.mpr (by simpa using K.inv_mem hk)),
      fun hc ↦ ⟨1, K.one_mem, hc.trans (by simp)⟩⟩,
    Finset.sum_singleton, heckeCosetEval_mk, mul_one]
theorem heckeOperator_eq_of_doubleCoset_eq (Γ K : Subgroup G) {g₁ g₂ : G}
    (hfin₁ : (heckeLeftCosets K g₁).Finite) (hfin₂ : (heckeLeftCosets K g₂).Finite)
    (heq : heckeDoubleCosetSet K g₁ = heckeDoubleCosetSet K g₂) :
    heckeOperator Γ K g₁ hfin₁ = heckeOperator Γ K g₂ hfin₂ := by
  have hfs : hfin₁.toFinset = hfin₂.toFinset := by
    ext c; simp only [Set.Finite.mem_toFinset, heckeLeftCosets_eq_image_doubleCoset, heq]
  ext f x; refine Quotient.inductionOn x fun h ↦ ?_
  change heckeOperator Γ K g₁ hfin₁ f (DoubleCosetQuotient.mk Γ K h) =
    heckeOperator Γ K g₂ hfin₂ f (DoubleCosetQuotient.mk Γ K h)
  rw [heckeOperator_apply_mk, heckeOperator_apply_mk, hfs]
/-- Double-coset orbital set $\mathcal{E}(h_1, h_2; g) = \{\gamma \in \Gamma \mid
h_1^{-1} \gamma h_2 \in K g K\}$. -/
def heckeOrbitalSet (Γ K : Subgroup G) (g h₁ h₂ : G) : Set Γ :=
  {γ : Γ | h₁⁻¹ * (γ : G) * h₂ ∈ heckeDoubleCosetSet K g}
/-- **Exact Double-Coset Bijection Counting Identity**. -/
theorem heckeOrbitalSet_card_eq_stabilizer_mul_count (Γ K : Subgroup G) (g h₁ h₂ : G)
    (hfin : (heckeLeftCosets K g).Finite) (hstab₂ : Finite (doubleCosetStabilizer Γ K h₂)) :
    let S : Set (G ⧸ K) := {c ∈ heckeLeftCosets K g |
      heckeCosetTarget Γ K h₁ c = DoubleCosetQuotient.mk Γ K h₂}
    (heckeOrbitalSet Γ K g h₁ h₂).Finite ∧
      Nat.card (heckeOrbitalSet Γ K g h₁ h₂) =
        Nat.card (doubleCosetStabilizer Γ K h₂) * Nat.card S := by
  classical
  intro S; have hS_fin : S.Finite := hfin.subset fun _ hc ↦ hc.1
  let _ : Fintype S := hS_fin.fintype
  let _ : Fintype (doubleCosetStabilizer Γ K h₂) := Fintype.ofFinite _
  let Φ : heckeOrbitalSet Γ K g h₁ h₂ → S := fun γ ↦
    ⟨QuotientGroup.mk (s := K) (h₁⁻¹ * (γ.1 : G) * h₂),
      (heckeLeftCosets_eq_image_doubleCoset K g _).mpr ⟨_, γ.2, rfl⟩,
      (doubleCoset_sound γ.1.1 γ.1.2 1 K.one_mem (by group)).symm⟩
  have hΦ_surj : Function.Surjective Φ := by
    rintro ⟨c, hc_mem, hc_eq⟩
    obtain ⟨u, ⟨k₁, hk₁, k₂, hk₂, rfl⟩, rfl⟩ :=
      (heckeLeftCosets_eq_image_doubleCoset K g c).mp hc_mem
    obtain ⟨γ, hγΓ, k, hkK, hEq⟩ :=
      (Quotient.exact hc_eq.symm : doubleCosetRel Γ K h₂ (h₁ * (k₁ * g * k₂)))
    refine ⟨⟨⟨γ, hγΓ⟩, ⟨k₁, hk₁, k₂ * k⁻¹, K.mul_mem hk₂ (K.inv_mem hkK), by
      calc h₁⁻¹ * γ * h₂ = h₁⁻¹ * (γ * h₂ * k) * k⁻¹ := by group
        _ = k₁ * g * (k₂ * k⁻¹) := by rw [← hEq]; group⟩⟩, Subtype.ext <| QuotientGroup.eq.mpr <|
      (show (h₁⁻¹ * γ * h₂)⁻¹ * (k₁ * g * k₂) = k from by
        calc (h₁⁻¹ * γ * h₂)⁻¹ * (k₁ * g * k₂) = (γ * h₂)⁻¹ * (h₁ * (k₁ * g * k₂)) := by group
          _ = k := by rw [hEq]; group).symm ▸ hkK⟩
  have hfib_equiv : ∀ s : S,
      {γ : heckeOrbitalSet Γ K g h₁ h₂ // Φ γ = s} ≃ doubleCosetStabilizer Γ K h₂ := fun s ↦ by
    let γ₀ := (hΦ_surj s).choose; have hγ₀ : Φ γ₀ = s := (hΦ_surj s).choose_spec
    exact
      { toFun := fun ⟨γ, hγ⟩ ↦ ⟨γ₀.1.1⁻¹ * γ.1.1, (mem_doubleCosetStabilizer_iff Γ K h₂ _).mpr
          ⟨Γ.mul_mem (Γ.inv_mem γ₀.1.2) γ.1.2, by
            have hk := QuotientGroup.eq.mp (congrArg Subtype.val (hγ₀.trans hγ.symm))
            rwa [show h₂⁻¹ * (γ₀.1.1⁻¹ * γ.1.1) * h₂ =
              (h₁⁻¹ * γ₀.1.1 * h₂)⁻¹ * (h₁⁻¹ * γ.1.1 * h₂) by group]⟩⟩
        invFun := fun δ ↦ ⟨⟨⟨γ₀.1.1 * δ.1, Γ.mul_mem γ₀.1.2
            ((mem_doubleCosetStabilizer_iff Γ K h₂ δ.1).mp δ.2).1⟩, by
          obtain ⟨k₁, hk₁, k₂, hk₂, hγ₀_dc⟩ := γ₀.2
          exact ⟨k₁, hk₁, k₂ * (h₂⁻¹ * δ.1 * h₂),
            K.mul_mem hk₂ ((mem_doubleCosetStabilizer_iff Γ K h₂ δ.1).mp δ.2).2, by
              calc h₁⁻¹ * (γ₀.1.1 * δ.1) * h₂ = (h₁⁻¹ * γ₀.1.1 * h₂) * (h₂⁻¹ * δ.1 * h₂) := by group
                _ = k₁ * g * (k₂ * (h₂⁻¹ * δ.1 * h₂)) := by rw [hγ₀_dc]; group⟩⟩,
          (Subtype.ext (QuotientGroup.eq.mpr <|
            (show (h₁⁻¹ * (γ₀.1.1 * δ.1) * h₂)⁻¹ * (h₁⁻¹ * γ₀.1.1 * h₂) =
                (h₂⁻¹ * δ.1 * h₂)⁻¹ by group).symm ▸
              K.inv_mem ((mem_doubleCosetStabilizer_iff Γ K h₂ δ.1).mp δ.2).2)).trans hγ₀⟩
        left_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ ↦ Subtype.ext (Subtype.ext (Subtype.ext (by group)))
        right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (by group) }
  let σ : (Σ _ : S, doubleCosetStabilizer Γ K h₂) ≃ heckeOrbitalSet Γ K g h₁ h₂ :=
    (Equiv.sigmaCongrRight fun s ↦ (hfib_equiv s).symm).trans (Equiv.sigmaFiberEquiv Φ)
  refine ⟨Set.finite_coe_iff.mp (Finite.of_equiv _ σ), ?_⟩
  rw [Nat.card_congr σ.symm, Nat.card_sigma]
  simp only [Nat.card_eq_fintype_card, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
private lemma heckeOperator_expand_sum (Γ K : Subgroup G) [Fintype (DoubleCosetQuotient Γ K)]
    (g : G) (hfin : (heckeLeftCosets K g).Finite)
    (f : DoubleCosetQuotient Γ K → ℂ) (h : G) :
    heckeOperator Γ K g hfin f (DoubleCosetQuotient.mk Γ K h) =
      ∑ y : DoubleCosetQuotient Γ K,
        ((Nat.card {c ∈ heckeLeftCosets K g | heckeCosetTarget Γ K h c = y} : ℝ) : ℂ) * f y := by
  classical
  rw [heckeOperator_apply_mk, ← Finset.sum_fiberwise_of_maps_to
    (g := heckeCosetTarget Γ K h) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hcongr : ∑ c ∈ hfin.toFinset.filter (fun c ↦ heckeCosetTarget Γ K h c = y),
      heckeCosetEval Γ K f h c =
      ∑ _c ∈ hfin.toFinset.filter (fun c ↦ heckeCosetTarget Γ K h c = y), f y :=
    Finset.sum_congr rfl fun c hc ↦ by unfold heckeCosetEval; rw [(Finset.mem_filter.mp hc).2]
  have hfinS : ({c ∈ heckeLeftCosets K g | heckeCosetTarget Γ K h c = y}).Finite :=
    hfin.subset fun _ hc ↦ hc.1
  have hcard : (hfin.toFinset.filter (fun c ↦ heckeCosetTarget Γ K h c = y)).card =
      Nat.card {c ∈ heckeLeftCosets K g | heckeCosetTarget Γ K h c = y} := by
    rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card _ hfinS]
    congr 1; ext c; simp [Set.Finite.mem_toFinset]
  rw [hcongr, Finset.sum_const, nsmul_eq_mul, hcard, Complex.ofReal_natCast]
/-- **Gross–Shimura Exact Adjointness Identity** (Gross 1999; Shimura 1997). -/
theorem heckeOperator_weighted_adjoint (Γ K : Subgroup G) [Fintype (DoubleCosetQuotient Γ K)]
    (hstab : ∀ h : G, Finite (doubleCosetStabilizer Γ K h)) (g : G)
    (hfin : (heckeLeftCosets K g).Finite) (hfin_inv : (heckeLeftCosets K g⁻¹).Finite)
    (f₁ f₂ : DoubleCosetQuotient Γ K → ℂ) :
    weightedDoubleCosetInner Γ K (heckeOperator Γ K g hfin f₁) f₂ =
      weightedDoubleCosetInner Γ K f₁ (heckeOperator Γ K g⁻¹ hfin_inv f₂) := by
  classical
  have hinv_mem : ∀ (u h₁ h₂ : G) (γ : Γ), γ ∈ heckeOrbitalSet Γ K u h₁ h₂ →
      γ⁻¹ ∈ heckeOrbitalSet Γ K u⁻¹ h₂ h₁ := fun u h₁ h₂ γ ⟨k₁, hk₁, k₂, hk₂, hEq⟩ ↦
    ⟨k₂⁻¹, K.inv_mem hk₂, k₁⁻¹, K.inv_mem hk₁, by
      calc h₂⁻¹ * (γ⁻¹ : Γ).1 * h₁ = (h₁⁻¹ * γ.1 * h₂)⁻¹ := by simp; group
        _ = k₂⁻¹ * u⁻¹ * k₁⁻¹ := by rw [hEq]; group⟩
  have hsym_weight : ∀ h₁ h₂ : G,
      (doubleCosetStabilizerCard Γ K (DoubleCosetQuotient.mk Γ K h₁) : ℝ)⁻¹ *
        (Nat.card {c ∈ heckeLeftCosets K g |
          heckeCosetTarget Γ K h₁ c = DoubleCosetQuotient.mk Γ K h₂} : ℝ) =
      (doubleCosetStabilizerCard Γ K (DoubleCosetQuotient.mk Γ K h₂) : ℝ)⁻¹ *
        (Nat.card {c ∈ heckeLeftCosets K g⁻¹ |
          heckeCosetTarget Γ K h₂ c = DoubleCosetQuotient.mk Γ K h₁} : ℝ) := fun h₁ h₂ ↦ by
    have hc₁ := (heckeOrbitalSet_card_eq_stabilizer_mul_count Γ K g h₁ h₂ hfin (hstab h₂)).2
    have hc₂ := (heckeOrbitalSet_card_eq_stabilizer_mul_count Γ K g⁻¹ h₂ h₁ hfin_inv (hstab h₁)).2
    let invEquiv : heckeOrbitalSet Γ K g h₁ h₂ ≃ heckeOrbitalSet Γ K g⁻¹ h₂ h₁ :=
      ⟨fun ⟨γ, hγ⟩ ↦ ⟨γ⁻¹, hinv_mem g h₁ h₂ γ hγ⟩,
       fun ⟨γ, hγ⟩ ↦ ⟨γ⁻¹, inv_inv g ▸ hinv_mem g⁻¹ h₂ h₁ γ hγ⟩,
       fun ⟨_, _⟩ ↦ Subtype.ext (inv_inv _), fun ⟨_, _⟩ ↦ Subtype.ext (inv_inv _)⟩
    have hcast : (Nat.card (doubleCosetStabilizer Γ K h₂) : ℝ) *
          (Nat.card {c ∈ heckeLeftCosets K g |
            heckeCosetTarget Γ K h₁ c = DoubleCosetQuotient.mk Γ K h₂} : ℝ) =
        (Nat.card (doubleCosetStabilizer Γ K h₁) : ℝ) *
          (Nat.card {c ∈ heckeLeftCosets K g⁻¹ |
            heckeCosetTarget Γ K h₂ c = DoubleCosetQuotient.mk Γ K h₁} : ℝ) := by
      exact_mod_cast hc₁.symm.trans ((Nat.card_congr invEquiv).trans hc₂)
    have hne : ∀ h : G, (Nat.card (doubleCosetStabilizer Γ K h) : ℝ) ≠ 0 := fun h ↦
      Nat.cast_ne_zero.mpr (doubleCosetStabilizerCard_pos Γ K hstab
        (DoubleCosetQuotient.mk Γ K h)).ne'
    simp only [doubleCosetStabilizerCard_mk]; field_simp [hne h₁, hne h₂]; linarith
  unfold weightedDoubleCosetInner
  have h1 : ∀ x : DoubleCosetQuotient Γ K, (((doubleCosetStabilizerCard Γ K x : ℝ)⁻¹ : ℝ) : ℂ) *
      conj (heckeOperator Γ K g hfin f₁ x) * f₂ x = ∑ y,
      (((doubleCosetStabilizerCard Γ K x : ℝ)⁻¹ * (Nat.card {c ∈ heckeLeftCosets K g |
        heckeCosetTarget Γ K (Quotient.out x) c = y} : ℝ) : ℝ) : ℂ) * conj (f₁ y) * f₂ x :=
    fun x ↦ by
      have hx : DoubleCosetQuotient.mk Γ K (Quotient.out x) = x := Quotient.out_eq x
      conv_lhs => rw [← hx, heckeOperator_expand_sum, hx]
      rw [map_sum, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [map_mul, Complex.conj_ofReal, Complex.ofReal_mul]; ring
  have h2 : ∀ y : DoubleCosetQuotient Γ K, (((doubleCosetStabilizerCard Γ K y : ℝ)⁻¹ : ℝ) : ℂ) *
      conj (f₁ y) * heckeOperator Γ K g⁻¹ hfin_inv f₂ y = ∑ x,
      (((doubleCosetStabilizerCard Γ K y : ℝ)⁻¹ * (Nat.card {c ∈ heckeLeftCosets K g⁻¹ |
        heckeCosetTarget Γ K (Quotient.out y) c = x} : ℝ) : ℝ) : ℂ) * conj (f₁ y) * f₂ x :=
    fun y ↦ by
      have hy : DoubleCosetQuotient.mk Γ K (Quotient.out y) = y := Quotient.out_eq y
      conv_lhs => rw [← hy, heckeOperator_expand_sum, hy]
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [Complex.ofReal_mul]; ring
  simp_rw [h1, h2]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  have hwt := hsym_weight (Quotient.out x) (Quotient.out y)
  have hx : DoubleCosetQuotient.mk Γ K (Quotient.out x) = x := Quotient.out_eq x
  have hy : DoubleCosetQuotient.mk Γ K (Quotient.out y) = y := Quotient.out_eq y
  rw [hx, hy] at hwt; rw [hwt]

/-- **Self-Adjointness of Symmetric Double-Coset Hecke Operators** when $K g K = K g^{-1} K$. -/
theorem heckeOperator_weighted_selfAdjoint (Γ K : Subgroup G) [Fintype (DoubleCosetQuotient Γ K)]
    (hstab : ∀ h : G, Finite (doubleCosetStabilizer Γ K h)) (g : G)
    (hfin : (heckeLeftCosets K g).Finite)
    (hsym : heckeDoubleCosetSet K g = heckeDoubleCosetSet K g⁻¹)
    (f₁ f₂ : DoubleCosetQuotient Γ K → ℂ) :
    weightedDoubleCosetInner Γ K (heckeOperator Γ K g hfin f₁) f₂ =
      weightedDoubleCosetInner Γ K f₁ (heckeOperator Γ K g hfin f₂) := by
  have hfin_inv : (heckeLeftCosets K g⁻¹).Finite :=
    (show heckeLeftCosets K g = heckeLeftCosets K g⁻¹ from by
      ext c; simp only [heckeLeftCosets_eq_image_doubleCoset, hsym]) ▸ hfin
  rw [heckeOperator_weighted_adjoint Γ K hstab g hfin hfin_inv f₁ f₂,
    heckeOperator_eq_of_doubleCoset_eq Γ K hfin_inv hfin hsym.symm]
/-- **`LinearMap.IsSymmetric` on the Weighted Hilbert Space** whenever $K g K = K g^{-1} K$. -/
theorem heckeOperator_weighted_isSymmetric (Γ K : Subgroup G) [Fintype (DoubleCosetQuotient Γ K)]
    (hstab : ∀ h : G, Finite (doubleCosetStabilizer Γ K h)) (g : G)
    (hfin : (heckeLeftCosets K g).Finite)
    (hsym : heckeDoubleCosetSet K g = heckeDoubleCosetSet K g⁻¹) :
    ((weightedDoubleCosetScalingEquiv Γ K hstab).conj (heckeOperator Γ K g hfin)).IsSymmetric := by
  intro v w; let Ψ := weightedDoubleCosetScalingEquiv Γ K hstab
  have hinner := (weightedDoubleCosetScalingEquiv_inner Γ K hstab).1
  change ⟪Ψ (heckeOperator Γ K g hfin (Ψ.symm v)), w⟫_ℂ =
    ⟪v, Ψ (heckeOperator Γ K g hfin (Ψ.symm w))⟫_ℂ
  conv_lhs => rw [← Ψ.apply_symm_apply w]
  conv_rhs => rw [← Ψ.apply_symm_apply v]
  rw [hinner, hinner]; exact heckeOperator_weighted_selfAdjoint Γ K hstab g hfin hsym _ _
/-- **Spectral Theorem for Symmetric Double-Coset Hecke Operators** (Gross 1999; Shimura 1997). -/
theorem heckeOperator_spectral_decomposition (Γ K : Subgroup G) [Fintype (DoubleCosetQuotient Γ K)]
    (hstab : ∀ h : G, Finite (doubleCosetStabilizer Γ K h)) (g : G)
    (hfin : (heckeLeftCosets K g).Finite)
    (hsym : heckeDoubleCosetSet K g = heckeDoubleCosetSet K g⁻¹) :
    let T := heckeOperator Γ K g hfin
    (∀ μ : ℂ, Module.End.HasEigenvalue T μ → conj μ = μ) ∧
    (∀ μ ν : ℂ, μ ≠ ν → ∀ f₁ ∈ Module.End.eigenspace T μ, ∀ f₂ ∈ Module.End.eigenspace T ν,
      weightedDoubleCosetInner Γ K f₁ f₂ = 0) ∧
    ∃ (ev : Fin (Fintype.card (DoubleCosetQuotient Γ K)) → ℝ)
      (v : Fin (Fintype.card (DoubleCosetQuotient Γ K)) → (DoubleCosetQuotient Γ K → ℂ)),
      (∀ i j, weightedDoubleCosetInner Γ K (v i) (v j) = if i = j then 1 else 0) ∧
      (∀ i, T (v i) = (ev i : ℂ) • v i) ∧
      (∀ f, f = ∑ i, weightedDoubleCosetInner Γ K (v i) f • v i) ∧
      LinearMap.trace ℂ (DoubleCosetQuotient Γ K → ℂ) T = ∑ i, (ev i : ℂ) := by
  classical
  intro T; let Ψ := weightedDoubleCosetScalingEquiv Γ K hstab; let T_eucl := Ψ.conj T
  have hT_sym : T_eucl.IsSymmetric := heckeOperator_weighted_isSymmetric Γ K hstab g hfin hsym
  have hinner := (weightedDoubleCosetScalingEquiv_inner Γ K hstab).1
  have hT_inter : ∀ f, T_eucl (Ψ f) = Ψ (T f) := fun f ↦ by
    change Ψ (T (Ψ.symm (Ψ f))) = Ψ (T f); rw [Ψ.symm_apply_apply]
  have hdim : Module.finrank ℂ (EuclideanSpace ℂ (DoubleCosetQuotient Γ K)) =
      Fintype.card (DoubleCosetQuotient Γ K) := finrank_euclideanSpace
  let b := hT_sym.eigenvectorBasis hdim; let ev := hT_sym.eigenvalues hdim
  let v := fun i ↦ Ψ.symm (b i)
  refine ⟨fun μ hμ ↦ by
      obtain ⟨f, hf_mem, hf_ne⟩ := hμ.exists_hasEigenvector
      exact hT_sym.conj_eigenvalue_eq_self (Module.End.hasEigenvalue_of_hasEigenvector
        ⟨Module.End.mem_eigenspace_iff.mpr
          (by rw [hT_inter, Module.End.mem_eigenspace_iff.mp hf_mem, map_smul]),
         fun h0 ↦ hf_ne (Ψ.injective (h0.trans (map_zero Ψ).symm))⟩),
    fun μ ν hμν f₁ hf₁ f₂ hf₂ ↦ by
      rw [← hinner f₁ f₂]; exact hT_sym.orthogonalFamily_eigenspaces hμν
        ⟨Ψ f₁, Module.End.mem_eigenspace_iff.mpr
          (by rw [hT_inter, Module.End.mem_eigenspace_iff.mp hf₁, map_smul])⟩
        ⟨Ψ f₂, Module.End.mem_eigenspace_iff.mpr
          (by rw [hT_inter, Module.End.mem_eigenspace_iff.mp hf₂, map_smul])⟩,
    ev, v, fun i j ↦ by
      rw [← hinner (v i) (v j)]; dsimp only [v]; rw [Ψ.apply_symm_apply, Ψ.apply_symm_apply]
      exact orthonormal_iff_ite.mp b.orthonormal i j,
    fun i ↦ Ψ.injective (by
      rw [← hT_inter (v i), map_smul]; dsimp only [v]; rw [Ψ.apply_symm_apply]
      exact hT_sym.apply_eigenvectorBasis hdim i),
    fun f ↦ Ψ.injective (by
      rw [map_sum, ← b.sum_repr' (Ψ f)]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, ← hinner (v i) f]; dsimp only [v]; rw [Ψ.apply_symm_apply]), by
    rw [show LinearMap.trace ℂ _ T = LinearMap.trace ℂ _ T_eucl from
        (LinearMap.trace_conj' T Ψ).symm,
      LinearMap.trace_eq_matrix_trace ℂ b.toBasis T_eucl, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, hT_sym.apply_eigenvectorBasis hdim i,
      b.repr_apply_apply, inner_smul_right, orthonormal_iff_ite.mp b.orthonormal i i]; simp [ev]⟩
/-- Orbital count $|\{\gamma \in \Gamma \mid h_x^{-1} \gamma h_x \in K g K\}|$. -/
def heckeOrbitalCount (Γ K : Subgroup G) (g : G) : DoubleCosetQuotient Γ K → ℕ :=
  Quotient.lift (fun h ↦ Nat.card (heckeOrbitalSet Γ K g h h)) fun h₁ _ hrel ↦ by
    obtain ⟨γ₀, hγ₀, k₀, hk₀, rfl⟩ := hrel
    exact Nat.card_congr
      { toFun := fun ⟨γ, hγ⟩ ↦
          ⟨⟨γ₀ * γ.1 * γ₀⁻¹, Γ.mul_mem (Γ.mul_mem hγ₀ γ.2) (Γ.inv_mem hγ₀)⟩, by
            obtain ⟨k₁, hk₁, k₂, hk₂, hEq⟩ := hγ
            exact ⟨k₀⁻¹ * k₁, K.mul_mem (K.inv_mem hk₀) hk₁, k₂ * k₀, K.mul_mem hk₂ hk₀, by
              calc (γ₀ * h₁ * k₀)⁻¹ * (γ₀ * γ.1 * γ₀⁻¹) * (γ₀ * h₁ * k₀)
                  = k₀⁻¹ * (h₁⁻¹ * γ.1 * h₁) * k₀ := by group
                _ = (k₀⁻¹ * k₁) * g * (k₂ * k₀) := by rw [hEq]; group⟩⟩
        invFun := fun ⟨γ, hγ⟩ ↦
          ⟨⟨γ₀⁻¹ * γ.1 * γ₀, Γ.mul_mem (Γ.mul_mem (Γ.inv_mem hγ₀) γ.2) hγ₀⟩, by
            obtain ⟨k₁, hk₁, k₂, hk₂, hEq⟩ := hγ
            exact ⟨k₀ * k₁, K.mul_mem hk₀ hk₁, k₂ * k₀⁻¹, K.mul_mem hk₂ (K.inv_mem hk₀), by
              calc h₁⁻¹ * (γ₀⁻¹ * γ.1 * γ₀) * h₁
                  = k₀ * ((γ₀ * h₁ * k₀)⁻¹ * γ.1 * (γ₀ * h₁ * k₀)) * k₀⁻¹ := by group
                _ = (k₀ * k₁) * g * (k₂ * k₀⁻¹) := by rw [hEq]; group⟩⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ Subtype.ext (Subtype.ext (by group))
        right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ Subtype.ext (Subtype.ext (by group)) }
@[simp] theorem heckeOrbitalCount_mk (Γ K : Subgroup G) (g h : G) :
    heckeOrbitalCount Γ K g (DoubleCosetQuotient.mk Γ K h) =
      Nat.card (heckeOrbitalSet Γ K g h h) := by unfold heckeOrbitalCount; rfl
/-- **Exact Gross–Selberg Algebraic Trace Formula** (Gross 1999; Labesse 2011). -/
theorem heckeOperator_trace_eq_orbital_sum (Γ K : Subgroup G) [Fintype (DoubleCosetQuotient Γ K)]
    (hstab : ∀ h : G, Finite (doubleCosetStabilizer Γ K h)) (g : G)
    (hfin : (heckeLeftCosets K g).Finite) :
    LinearMap.trace ℂ (DoubleCosetQuotient Γ K → ℂ) (heckeOperator Γ K g hfin) =
      ∑ x : DoubleCosetQuotient Γ K,
        (((heckeOrbitalCount Γ K g x : ℝ) / (doubleCosetStabilizerCard Γ K x : ℝ)) : ℂ) := by
  classical
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (DoubleCosetQuotient Γ K)), Matrix.trace]
  refine Finset.sum_congr rfl fun x _ ↦ Quotient.inductionOn x fun h ↦ ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr]
  change heckeOperator Γ K g hfin (Pi.single (DoubleCosetQuotient.mk Γ K h) 1)
      (DoubleCosetQuotient.mk Γ K h) =
    (((heckeOrbitalCount Γ K g (DoubleCosetQuotient.mk Γ K h) : ℝ) /
      (doubleCosetStabilizerCard Γ K (DoubleCosetQuotient.mk Γ K h) : ℝ)) : ℂ)
  rw [heckeOperator_expand_sum, heckeOrbitalCount_mk, doubleCosetStabilizerCard_mk,
    Finset.sum_eq_single (DoubleCosetQuotient.mk Γ K h) (fun _ _ hy ↦ by simp [hy])
      (fun hm ↦ (hm (Finset.mem_univ _)).elim), Pi.single_eq_same, mul_one, ← Complex.ofReal_div]
  have hcast : (Nat.card (heckeOrbitalSet Γ K g h h) : ℝ) =
      (Nat.card (doubleCosetStabilizer Γ K h) : ℝ) * (Nat.card {c ∈ heckeLeftCosets K g |
        heckeCosetTarget Γ K h c = DoubleCosetQuotient.mk Γ K h} : ℝ) := by
    exact_mod_cast (heckeOrbitalSet_card_eq_stabilizer_mul_count Γ K g h h hfin (hstab h)).2
  have hne : (Nat.card (doubleCosetStabilizer Γ K h) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr
    (doubleCosetStabilizerCard_pos Γ K hstab (DoubleCosetQuotient.mk Γ K h)).ne'
  exact congrArg Complex.ofReal (by rw [hcast, mul_div_cancel_left₀ _ hne])
/-- **Abelian Hecke Trace Formula**: $\mathrm{tr}(T_{K g K}) = |X_K|$ if $g \in \Gamma K$ else
$0$. -/
theorem heckeOperator_trace_of_commGroup {H : Type*} [CommGroup H] (Γ K : Subgroup H)
    [Fintype (DoubleCosetQuotient Γ K)] (g : H) :
    (heckeLeftCosets K g).Finite ∧ ∀ hfin : (heckeLeftCosets K g).Finite,
      ((∃ γ ∈ Γ, ∃ k ∈ K, g = γ * k) →
        LinearMap.trace ℂ (DoubleCosetQuotient Γ K → ℂ) (heckeOperator Γ K g hfin) =
          (Fintype.card (DoubleCosetQuotient Γ K) : ℂ)) ∧
      (¬ (∃ γ ∈ Γ, ∃ k ∈ K, g = γ * k) →
        LinearMap.trace ℂ (DoubleCosetQuotient Γ K → ℂ) (heckeOperator Γ K g hfin) = 0) := by
  classical
  have hsingle : heckeLeftCosets K g = {QuotientGroup.mk (s := K) g} := by
    ext c; exact ⟨fun ⟨k, hk, hc⟩ ↦ hc.trans (QuotientGroup.eq.mpr
      (by rw [show (k * g)⁻¹ * g = k⁻¹ by rw [mul_comm k g]; group]; exact K.inv_mem hk)),
      fun hc ↦ ⟨1, K.one_mem, hc.trans (by simp)⟩⟩
  refine ⟨hsingle ▸ Set.finite_singleton _, fun hfin ↦ ?_⟩
  have hfs : hfin.toFinset = {QuotientGroup.mk (s := K) g} := by
    ext c; rw [Set.Finite.mem_toFinset, Finset.mem_singleton, hsingle]; rfl
  have hdiag : ∀ h : H, LinearMap.toMatrix (Pi.basisFun ℂ (DoubleCosetQuotient Γ K))
      (Pi.basisFun ℂ (DoubleCosetQuotient Γ K)) (heckeOperator Γ K g hfin)
      (DoubleCosetQuotient.mk Γ K h) (DoubleCosetQuotient.mk Γ K h) =
      Pi.single (M := fun _ ↦ ℂ) (DoubleCosetQuotient.mk Γ K h) 1
        (DoubleCosetQuotient.mk Γ K (h * g)) := fun h ↦ by
    rw [LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr]
    change heckeOperator Γ K g hfin (Pi.single (DoubleCosetQuotient.mk Γ K h) 1)
      (DoubleCosetQuotient.mk Γ K h) = _
    rw [heckeOperator_apply_mk, hfs, Finset.sum_singleton, heckeCosetEval_mk]
  refine ⟨fun ⟨γ, hγ, k, hk, hg⟩ ↦ ?_, fun hnex ↦ ?_⟩
  · rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (DoubleCosetQuotient Γ K)), Matrix.trace,
      show (Fintype.card (DoubleCosetQuotient Γ K) : ℂ) =
        ∑ _x : DoubleCosetQuotient Γ K, (1 : ℂ) by simp]
    refine Finset.sum_congr rfl fun x _ ↦ Quotient.inductionOn x fun h ↦ ?_
    rw [Matrix.diag_apply]; exact (hdiag h).trans <| by
      rw [hg, (doubleCoset_sound γ hγ k hk (by ac_rfl) :
        DoubleCosetQuotient.mk Γ K h = DoubleCosetQuotient.mk Γ K (h * (γ * k))).symm,
        Pi.single_eq_same]
  · rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (DoubleCosetQuotient Γ K)), Matrix.trace]
    refine Finset.sum_eq_zero fun x _ ↦ Quotient.inductionOn x fun h ↦ ?_
    rw [Matrix.diag_apply]; refine (hdiag h).trans (Pi.single_eq_of_ne (fun heq ↦ ?_) 1)
    obtain ⟨γ, hγ, k, hk, hEq⟩ := (Quotient.exact heq.symm : doubleCosetRel Γ K h (h * g))
    exact hnex ⟨γ, hγ, k, hk, by
      calc g = h⁻¹ * (h * g) := by group
        _ = (h⁻¹ * h) * (γ * k) := by rw [hEq]; ac_rfl
        _ = γ * k := by rw [inv_mul_cancel, one_mul]⟩
end HeckeOperatorsAndTraceFormula
/-! ### 4. Concrete Realizations, Rank-One CM Unitary Instantiation, and Sharpness -/
section RealizationsAndSharpness
/-- **Unconditional Arithmetic Stabilizer Finiteness for Adelic CM Unitary Groups**. -/
theorem anisotropicClassSet_stabilizer_finite_of_isCompact (E : Type*) [Field E] [NumberField E]
    [IsCMField E] {n : ℕ} (J : Matrix (Fin n) (Fin n) E) :
    let _ := cmAdelicTensorTopology E
    let G := cmUnitaryGroup E J
      (AdeleRing (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E))
    ∀ (K : Subgroup G), IsCompact (K : Set G) → ∀ g : G,
      Finite (doubleCosetStabilizer (cmRatToAdelicU J).range K g) := by
  dsimp only; let _ := cmAdelicTensorTopology E; intro K hK g
  have _ : IsTopologicalGroup _ := isTopologicalGroup_cmAdelicUnitary E J
  have _ : DiscreteTopology (cmRatToAdelicU J).range := discreteTopology_range_cmRatToAdelicU E J
  exact finite_doubleCosetStabilizer_of_discrete_isCompact (cmRatToAdelicU J).range K hK g
/-- **Unconditional Rank-One CM Definite Unitary Mass, Dimension, and Hecke Trace Formula**. -/
theorem anisotropicClassSet_mass_and_trace_rankOne (E : Type*) [Field E] [NumberField E]
    [IsCMField E] {J : Matrix (Fin 1) (Fin 1) E} (hJ : IsUnit J.det) :
    let _ := cmAdelicTensorTopology E
    let G := cmUnitaryGroup E J
      (AdeleRing (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E))
    ∀ (K : Subgroup G), IsCompact (K : Set G) → IsOpen (K : Set G) →
      ∃ (_ : Fintype (anisotropicClassSet J K)),
        0 < doubleCosetMass (cmRatToAdelicU J).range K ∧
        doubleCosetMass (cmRatToAdelicU J).range K =
          (Fintype.card (anisotropicClassSet J K) : ℝ) /
            (Nat.card ((cmRatToAdelicU J).range ⊓ K : Subgroup _) : ℝ) ∧
        Module.finrank ℂ (algModFormSpace (cmRatToAdelicU J).range K ℂ) =
          Fintype.card (anisotropicClassSet J K) ∧
        ∀ g : G, ∃ hfin : (heckeLeftCosets K g).Finite,
          ((∃ γ ∈ (cmRatToAdelicU J).range, ∃ k ∈ K, g = γ * k) →
            LinearMap.trace ℂ (anisotropicClassSet J K → ℂ)
              (heckeOperator (cmRatToAdelicU J).range K g hfin) =
              (Fintype.card (anisotropicClassSet J K) : ℂ)) ∧
          (¬ (∃ γ ∈ (cmRatToAdelicU J).range, ∃ k ∈ K, g = γ * k) →
            LinearMap.trace ℂ (anisotropicClassSet J K → ℂ)
              (heckeOperator (cmRatToAdelicU J).range K g hfin) = 0) := by
  dsimp only; let _ := cmAdelicTensorTopology E; intro K hK_comp hK_open
  have _ : Finite (anisotropicClassSet J K) := anisotropicClassSet_finite_rankOne E hJ K hK_open
  let instF : Fintype (anisotropicClassSet J K) := Fintype.ofFinite _
  have hstab := anisotropicClassSet_stabilizer_finite_of_isCompact E J K hK_comp
  let hcomm : CommGroup (cmUnitaryGroup E J
      (AdeleRing (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E))) :=
    { (inferInstance : Group _) with
      mul_comm := fun a b ↦ Subtype.ext (Units.ext (Matrix.ext fun i j ↦ by
        rw [Fin.eq_zero i, Fin.eq_zero j]
        change (a.1.val * b.1.val) 0 0 = (b.1.val * a.1.val) 0 0
        rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_one, Fin.sum_univ_one, mul_comm])) }
  refine ⟨instF, doubleCosetMass_pos (cmRatToAdelicU J).range K hstab,
    @doubleCosetMass_eq_card_div_of_commGroup _ hcomm (cmRatToAdelicU J).range K instF,
    finrank_algModFormSpace (𝕜 := ℂ) (cmRatToAdelicU J).range K, fun g ↦ ?_⟩
  obtain ⟨hfin, htr⟩ := @heckeOperator_trace_of_commGroup _ hcomm (cmRatToAdelicU J).range K instF g
  exact ⟨hfin, htr hfin⟩
/-- Concrete Gaussian CM instantiation for $E = \mathbb{Q}(\zeta_4)$ and $J = (1)$. -/
theorem anisotropicClassSet_gaussianRat_rankOne_mass :
    let _ : IsCMField (CyclotomicField 4 ℚ) := isCMField_gaussianRat
    let _ := cmAdelicTensorTopology (CyclotomicField 4 ℚ)
    let J : Matrix (Fin 1) (Fin 1) (CyclotomicField 4 ℚ) := 1
    let G := cmUnitaryGroup (CyclotomicField 4 ℚ) J
      (AdeleRing (𝓞 (maximalRealSubfield (CyclotomicField 4 ℚ)))
        (maximalRealSubfield (CyclotomicField 4 ℚ)))
    ∀ (K : Subgroup G), IsCompact (K : Set G) → IsOpen (K : Set G) →
      ∃ (_ : Fintype (anisotropicClassSet J K)),
        0 < doubleCosetMass (cmRatToAdelicU J).range K ∧
        doubleCosetMass (cmRatToAdelicU J).range K =
          (Fintype.card (anisotropicClassSet J K) : ℝ) /
            (Nat.card ((cmRatToAdelicU J).range ⊓ K : Subgroup _) : ℝ) := by
  dsimp only; let _ : IsCMField (CyclotomicField 4 ℚ) := isCMField_gaussianRat
  let _ := cmAdelicTensorTopology (CyclotomicField 4 ℚ); intro K hK_comp hK_open
  obtain ⟨instF, hpos, hmass, _, _⟩ := anisotropicClassSet_mass_and_trace_rankOne
    (CyclotomicField 4 ℚ) (J := (1 : Matrix (Fin 1) (Fin 1) _)) (by simp) K hK_comp hK_open
  exact ⟨instF, hpos, hmass⟩
/-- Arithmetic subgroup $\Gamma = \langle (0\;1) \rangle \le S_3$ of order $2$. -/
def s3Gamma : Subgroup (Equiv.Perm (Fin 3)) := Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)
/-- Level subgroup $K = \langle (1\;2) \rangle \le S_3$ of order $2$. -/
def s3Level : Subgroup (Equiv.Perm (Fin 3)) := Subgroup.zpowers (Equiv.swap (1 : Fin 3) 2)
/-- Symmetric Hecke element $g = (0\;1) \in S_3$ with $g^2 = 1$ and $K g K = K g^{-1} K$. -/
def s3HeckeElem : Equiv.Perm (Fin 3) := Equiv.swap (0 : Fin 3) 1
private lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  rcases i with ⟨_ | _ | _ | k, hk⟩; · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · omega
private lemma mem_zpowers_involution {G : Type*} [Group G] {a : G} (ha : a * a = 1) (x : G) :
    x ∈ Subgroup.zpowers a ↔ x = 1 ∨ x = a := by
  refine ⟨fun ⟨n, hn⟩ ↦ ?_, fun h ↦ h.elim (· ▸ Subgroup.one_mem _) (· ▸ Subgroup.mem_zpowers a)⟩
  have hpow : ∀ k : ℕ, a ^ k = 1 ∨ a ^ k = a := by
    intro k; induction k with
    | zero => exact Or.inl (pow_zero a)
    | succ k ih =>
      rw [pow_succ]; rcases ih with h | h <;> simp [h, ha]
  rw [← (hn : a ^ n = x)]; cases n with
  | ofNat k => change a ^ (k : ℤ) = 1 ∨ a ^ (k : ℤ) = a; rw [zpow_natCast]; exact hpow k
  | negSucc k =>
    change a ^ (Int.negSucc k) = 1 ∨ a ^ (Int.negSucc k) = a
    rw [zpow_negSucc, ← inv_pow, inv_eq_of_mul_eq_one_right ha]; exact hpow (k + 1)
private lemma card_zpowers_involution {G : Type*} [Group G] {a : G} (ha : a * a = 1)
    (hne : a ≠ 1) : Nat.card (Subgroup.zpowers a) = 2 := by
  classical
  refine (Nat.card_congr (Equiv.mk (fun x : Subgroup.zpowers a ↦ if x.1 = 1 then (0 : Fin 2) else 1)
    (fun i : Fin 2 ↦ if i = 0 then (1 : Subgroup.zpowers a) else ⟨a, Subgroup.mem_zpowers a⟩)
    (fun ⟨x, hx⟩ ↦ Subtype.ext <| by
      rcases (mem_zpowers_involution ha x).mp hx with rfl | rfl <;> simp [hne])
    (fun i ↦ by rcases i with ⟨_ | _ | k, hk⟩; · simp
                · simp [hne]
                · omega))).trans (by simp)
private lemma s3_x0_ne_x1 :
    DoubleCosetQuotient.mk s3Gamma s3Level (1 : Equiv.Perm (Fin 3)) ≠
      DoubleCosetQuotient.mk s3Gamma s3Level (Equiv.swap (0 : Fin 3) 2) := fun heq ↦ by
  obtain ⟨γ, hγ, k, hk, hrel⟩ := (Quotient.exact heq : doubleCosetRel s3Gamma s3Level 1 _)
  rw [mul_one] at hrel
  rcases (mem_zpowers_involution (Equiv.swap_mul_self _ _) γ).mp hγ with rfl | rfl <;>
    rcases (mem_zpowers_involution (Equiv.swap_mul_self _ _) k).mp hk with rfl | rfl
  · have h := congrArg (fun p : Equiv.Perm (Fin 3) ↦ p 0) hrel; simp at h
  · have h := congrArg (fun p : Equiv.Perm (Fin 3) ↦ p 0) hrel; simp [Equiv.swap_apply_def] at h
  · have h := congrArg (fun p : Equiv.Perm (Fin 3) ↦ p 2) hrel; simp [Equiv.swap_apply_def] at h
  · have h := congrArg (fun p : Equiv.Perm (Fin 3) ↦ p 0) hrel; simp [Equiv.swap_apply_def] at h
private lemma s3_quot_cases (x : DoubleCosetQuotient s3Gamma s3Level) :
    x = DoubleCosetQuotient.mk s3Gamma s3Level 1 ∨
      x = DoubleCosetQuotient.mk s3Gamma s3Level (Equiv.swap (0 : Fin 3) 2) :=
  Quotient.inductionOn x fun σ ↦ by
    have h01 : σ 0 ≠ σ 1 := fun h ↦ Fin.zero_ne_one (σ.injective h)
    have h02 : σ 0 ≠ σ 2 := fun h ↦ (by omega : (0 : Fin 3) ≠ 2) (σ.injective h)
    have h12 : σ 1 ≠ σ 2 := fun h ↦ (by omega : (1 : Fin 3) ≠ 2) (σ.injective h)
    let e01 := Equiv.swap (0 : Fin 3) 1; let e12 := Equiv.swap (1 : Fin 3) 2
    let e02 := Equiv.swap (0 : Fin 3) 2
    have hG : e01 ∈ s3Gamma := Subgroup.mem_zpowers _
    have hK : e12 ∈ s3Level := Subgroup.mem_zpowers _
    have hcase : ∀ (a γ k : Equiv.Perm (Fin 3)), γ ∈ s3Gamma → k ∈ s3Level →
        (σ 0 = (γ * a * k) 0 ∧ σ 1 = (γ * a * k) 1 ∧ σ 2 = (γ * a * k) 2) →
        DoubleCosetQuotient.mk s3Gamma s3Level σ = DoubleCosetQuotient.mk s3Gamma s3Level a :=
      fun a γ k hγ hk ⟨u0, u1, u2⟩ ↦ (doubleCoset_sound γ hγ k hk (Equiv.ext fun i ↦ by
        rcases fin3_cases i with rfl | rfl | rfl <;> assumption)).symm
    rcases fin3_cases (σ 0) with h0 | h0 | h0 <;> rcases fin3_cases (σ 1) with h1 | h1 | h1 <;>
      rcases fin3_cases (σ 2) with h2 | h2 | h2
    all_goals solve
      | exact (h01 (h0.trans h1.symm)).elim | exact (h02 (h0.trans h2.symm)).elim
      | exact (h12 (h1.trans h2.symm)).elim
      | (refine Or.inl (hcase 1 1 1 s3Gamma.one_mem s3Level.one_mem ?_); simp [h0, h1, h2])
      | (refine Or.inl (hcase 1 e01 1 hG s3Level.one_mem ?_);
          simp [e01, h0, h1, h2, Equiv.swap_apply_def])
      | (refine Or.inl (hcase 1 1 e12 s3Gamma.one_mem hK ?_);
          simp [e12, h0, h1, h2, Equiv.swap_apply_def])
      | (refine Or.inl (hcase 1 e01 e12 hG hK ?_);
          simp [e01, e12, h0, h1, h2, Equiv.swap_apply_def])
      | (refine Or.inr (hcase e02 1 1 s3Gamma.one_mem s3Level.one_mem ?_);
          simp [e02, h0, h1, h2, Equiv.swap_apply_def])
      | (refine Or.inr (hcase e02 e01 1 hG s3Level.one_mem ?_);
          simp [e01, e02, h0, h1, h2, Equiv.swap_apply_def])
private lemma s3_univ (inst : Fintype (DoubleCosetQuotient s3Gamma s3Level))
    [DecidableEq (DoubleCosetQuotient s3Gamma s3Level)] :
    @Finset.univ _ inst = {DoubleCosetQuotient.mk s3Gamma s3Level 1,
      DoubleCosetQuotient.mk s3Gamma s3Level (Equiv.swap 0 2)} := by ext x; simp [s3_quot_cases x]
/-- **Concrete $h = 2$ Realization with Unequal Stabilizers and Level-Index Mass Law**:
$|\Gamma_{x_0}| = 1$, $|\Gamma_{x_1}| = 2$, $\mathrm{Mass}(\Gamma, K) = 3/2$,
$\mathrm{Mass}(\Gamma, \{1\}) = 3$. -/
theorem s3_doubleCoset_classNumber_stabilizers_mass :
    ∃ (inst : Fintype (DoubleCosetQuotient s3Gamma s3Level))
      (instBot : Fintype (DoubleCosetQuotient s3Gamma ⊥)),
      @Fintype.card _ inst = 2 ∧ DoubleCosetQuotient.mk s3Gamma s3Level 1 ≠
        DoubleCosetQuotient.mk s3Gamma s3Level (Equiv.swap 0 2) ∧
      doubleCosetStabilizerCard s3Gamma s3Level (DoubleCosetQuotient.mk s3Gamma s3Level 1) = 1 ∧
      doubleCosetStabilizerCard s3Gamma s3Level
        (DoubleCosetQuotient.mk s3Gamma s3Level (Equiv.swap 0 2)) = 2 ∧
      @doubleCosetMass _ _ s3Gamma s3Level inst = 3 / 2 ∧
      @doubleCosetMass _ _ s3Gamma ⊥ instBot = 3 ∧
      (⊥ : Subgroup (Equiv.Perm (Fin 3))).relIndex s3Level = 2 := by
  classical
  let inst : Fintype (DoubleCosetQuotient s3Gamma s3Level) := Fintype.ofFinite _
  let instBot : Fintype (DoubleCosetQuotient s3Gamma ⊥) := Fintype.ofFinite _
  have hcard : @Fintype.card _ inst = 2 := by
    change (@Finset.univ _ inst).card = 2; rw [s3_univ inst, Finset.card_pair s3_x0_ne_x1]
  have hcard0 : doubleCosetStabilizerCard s3Gamma s3Level (DoubleCosetQuotient.mk _ _ 1) = 1 := by
    rw [doubleCosetStabilizerCard_mk, show doubleCosetStabilizer s3Gamma s3Level 1 = ⊥ from by
      ext γ; rw [mem_doubleCosetStabilizer_iff, Subgroup.mem_bot, inv_one, one_mul, mul_one]
      unfold s3Gamma s3Level; rw [mem_zpowers_involution (Equiv.swap_mul_self _ _),
        mem_zpowers_involution (Equiv.swap_mul_self _ _)]
      refine ⟨fun ⟨h1, h2⟩ ↦ h1.elim id fun h ↦ h2.elim id fun h' ↦ ?_,
        fun h ↦ ⟨Or.inl h, Or.inl h⟩⟩
      have h0 := congrArg (fun p : Equiv.Perm (Fin 3) ↦ p 0) (h.symm.trans h')
      simp [Equiv.swap_apply_def] at h0]
    have _ : Unique (⊥ : Subgroup (Equiv.Perm (Fin 3))) :=
      ⟨⟨1⟩, fun a ↦ Subtype.ext (Subgroup.mem_bot.mp a.2)⟩
    exact Nat.card_unique
  have hcard1 : doubleCosetStabilizerCard s3Gamma s3Level
      (DoubleCosetQuotient.mk _ _ (Equiv.swap 0 2)) = 2 := by
    rw [doubleCosetStabilizerCard_mk, show doubleCosetStabilizer s3Gamma s3Level (Equiv.swap 0 2) =
      s3Gamma from by
        ext γ; rw [mem_doubleCosetStabilizer_iff]; refine ⟨(·.1), fun hγ ↦ ⟨hγ, ?_⟩⟩
        rcases (mem_zpowers_involution (Equiv.swap_mul_self _ _) γ).mp hγ with rfl | rfl; · simp
        · rw [show (Equiv.swap (0 : Fin 3) 2)⁻¹ * Equiv.swap 0 1 * Equiv.swap 0 2 =
            Equiv.swap 1 2 from Equiv.ext fun i ↦ by
              rcases fin3_cases i with rfl | rfl | rfl <;> simp [Equiv.swap_apply_def]]
          exact Subgroup.mem_zpowers _]
    exact card_zpowers_involution (Equiv.swap_mul_self _ _) fun h ↦ by
      have h0 := congrArg (fun p : Equiv.Perm (Fin 3) ↦ p 0) h; simp at h0
  have hmass : @doubleCosetMass _ _ s3Gamma s3Level inst = 3 / 2 := by
    unfold doubleCosetMass; rw [s3_univ inst, Finset.sum_pair s3_x0_ne_x1, hcard0, hcard1]; norm_num
  have hidx : (⊥ : Subgroup (Equiv.Perm (Fin 3))).relIndex s3Level = 2 := by
    change ((⊥ : Subgroup (Equiv.Perm (Fin 3))).subgroupOf s3Level).index = 2
    rw [show (⊥ : Subgroup (Equiv.Perm (Fin 3))).subgroupOf s3Level = ⊥ from by ext k; simp,
      Subgroup.index_bot]
    exact card_zpowers_involution (Equiv.swap_mul_self _ _) fun h ↦ by
      have h1 := congrArg (fun p : Equiv.Perm (Fin 3) ↦ p 1) h; simp at h1
  have hmass_bot : @doubleCosetMass _ _ s3Gamma ⊥ instBot = 3 := by
    rw [@doubleCosetMass_level_index _ _ s3Gamma ⊥ s3Level bot_le (by rw [hidx]; omega)
      inst instBot (fun _ ↦ inferInstance), hidx, hmass]; norm_num
  exact ⟨inst, instBot, hcard, s3_x0_ne_x1, hcard0, hcard1, hmass, hmass_bot, hidx⟩
/-- **Concrete Non-Diagonal Hecke Operator, Weighted Self-Adjointness, and Eigenvalues on $S_3$**:
matrix $\begin{pmatrix} 1 & 1 \\ 2 & 0 \end{pmatrix}$, trace $1$, real eigenvalues $2, -1$. -/
theorem s3_heckeOperator_matrix_and_weighted_selfAdjoint :
    let hfin : (heckeLeftCosets s3Level s3HeckeElem).Finite := Set.toFinite _
    let T := heckeOperator s3Gamma s3Level s3HeckeElem hfin
    let x₀ := DoubleCosetQuotient.mk s3Gamma s3Level 1
    let x₁ := DoubleCosetQuotient.mk s3Gamma s3Level (Equiv.swap 0 2)
    heckeDoubleCosetSet s3Level s3HeckeElem = heckeDoubleCosetSet s3Level s3HeckeElem⁻¹ ∧
    (∀ f : DoubleCosetQuotient s3Gamma s3Level → ℂ, T f x₀ = f x₀ + f x₁ ∧ T f x₁ = 2 * f x₀) ∧
    (∃ inst : Fintype (DoubleCosetQuotient s3Gamma s3Level),
      (∀ f₁ f₂, @weightedDoubleCosetInner _ _ s3Gamma s3Level inst (T f₁) f₂ =
        @weightedDoubleCosetInner _ _ s3Gamma s3Level inst f₁ (T f₂)) ∧
      LinearMap.trace ℂ (DoubleCosetQuotient s3Gamma s3Level → ℂ) T = 1 ∧
      Module.End.HasEigenvalue T 2 ∧ Module.End.HasEigenvalue T (-1)) := by
  classical
  let hfin : (heckeLeftCosets s3Level s3HeckeElem).Finite := Set.toFinite _
  let T := heckeOperator s3Gamma s3Level s3HeckeElem hfin
  let x₀ := DoubleCosetQuotient.mk s3Gamma s3Level 1
  let x₁ := DoubleCosetQuotient.mk s3Gamma s3Level (Equiv.swap 0 2)
  have hsym : heckeDoubleCosetSet s3Level s3HeckeElem =
      heckeDoubleCosetSet s3Level s3HeckeElem⁻¹ := by
    unfold s3HeckeElem; rw [inv_eq_of_mul_eq_one_right (Equiv.swap_mul_self (0 : Fin 3) 1)]
  have hq_ne : QuotientGroup.mk (s := s3Level) (Equiv.swap (0 : Fin 3) 1) ≠
      QuotientGroup.mk (s := s3Level) (Equiv.swap (0 : Fin 3) 2) := fun h ↦ by
    rcases (mem_zpowers_involution (Equiv.swap_mul_self _ _) _).mp (QuotientGroup.eq.mp h) with
      h1 | h2
    · have h0 := congrArg (fun p : Equiv.Perm (Fin 3) ↦ p 0) h1; simp [Equiv.swap_apply_def] at h0
    · have h0 := congrArg (fun p : Equiv.Perm (Fin 3) ↦ p 0) h2; simp [Equiv.swap_apply_def] at h0
  have h12_eq : (Equiv.swap (0 : Fin 3) 2)⁻¹ * (Equiv.swap 1 2 * Equiv.swap 0 1) =
      Equiv.swap 1 2 := Equiv.ext fun i ↦ by
    rcases fin3_cases i with rfl | rfl | rfl <;> simp [Equiv.swap_apply_def]
  have hcosets : hfin.toFinset = {QuotientGroup.mk (s := s3Level) (Equiv.swap (0 : Fin 3) 1),
      QuotientGroup.mk (s := s3Level) (Equiv.swap (0 : Fin 3) 2)} := by
    ext c; rw [Set.Finite.mem_toFinset, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨k, hk, hc⟩ ↦ ?_, fun h ↦ h.elim
      (fun hc ↦ ⟨1, s3Level.one_mem, by simpa [s3HeckeElem] using hc⟩)
      (fun hc ↦ ⟨Equiv.swap 1 2, Subgroup.mem_zpowers _, hc.trans (QuotientGroup.eq.mpr <| by
        change (Equiv.swap (0 : Fin 3) 2)⁻¹ * (Equiv.swap 1 2 * Equiv.swap 0 1) ∈ s3Level
        rw [h12_eq]; exact Subgroup.mem_zpowers _)⟩)⟩
    rcases (mem_zpowers_involution (Equiv.swap_mul_self _ _) k).mp hk with rfl | rfl
    · exact Or.inl (by simpa [s3HeckeElem] using hc)
    · exact Or.inr (hc.trans (QuotientGroup.eq.mpr <| by
        change (Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1)⁻¹ * Equiv.swap 0 2 ∈ s3Level
        rw [show (Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1)⁻¹ * Equiv.swap 0 2 =
          ((Equiv.swap (0 : Fin 3) 2)⁻¹ * (Equiv.swap 1 2 * Equiv.swap 0 1))⁻¹ by group, h12_eq]
        exact s3Level.inv_mem (Subgroup.mem_zpowers _)))
  have h01_eq_x0 : DoubleCosetQuotient.mk s3Gamma s3Level (Equiv.swap (0 : Fin 3) 1) = x₀ :=
    (doubleCoset_sound (Equiv.swap 0 1) (Subgroup.mem_zpowers _) 1 s3Level.one_mem (by simp)).symm
  have h0201_eq_x0 :
      DoubleCosetQuotient.mk s3Gamma s3Level (Equiv.swap (0 : Fin 3) 2 * Equiv.swap 0 1) = x₀ := by
    rw [show Equiv.swap (0 : Fin 3) 2 * Equiv.swap 0 1 = Equiv.swap 0 1 * Equiv.swap 1 2 from
      Equiv.ext fun i ↦ by rcases fin3_cases i with rfl | rfl | rfl <;> simp [Equiv.swap_apply_def]]
    exact (doubleCoset_sound (Equiv.swap 0 1) (Subgroup.mem_zpowers _) (Equiv.swap 1 2)
      (Subgroup.mem_zpowers _) (by simp)).symm
  have hact : ∀ f : DoubleCosetQuotient s3Gamma s3Level → ℂ,
      T f x₀ = f x₀ + f x₁ ∧ T f x₁ = 2 * f x₀ := fun f ↦ ⟨by
    change heckeOperator s3Gamma s3Level s3HeckeElem hfin f (DoubleCosetQuotient.mk _ _ 1) = _
    rw [heckeOperator_apply_mk, hcosets, Finset.sum_pair hq_ne, heckeCosetEval_mk,
      heckeCosetEval_mk, one_mul, one_mul, h01_eq_x0], by
    change heckeOperator s3Gamma s3Level s3HeckeElem hfin f
      (DoubleCosetQuotient.mk _ _ (Equiv.swap 0 2)) = _
    rw [heckeOperator_apply_mk, hcosets, Finset.sum_pair hq_ne, heckeCosetEval_mk,
      heckeCosetEval_mk, h0201_eq_x0, Equiv.swap_mul_self]; ring⟩
  let inst : Fintype (DoubleCosetQuotient s3Gamma s3Level) := Fintype.ofFinite _
  have htr : LinearMap.trace ℂ (DoubleCosetQuotient s3Gamma s3Level → ℂ) T = 1 := by
    rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (DoubleCosetQuotient s3Gamma s3Level)),
      Matrix.trace, s3_univ inst, Finset.sum_pair s3_x0_ne_x1]
    simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr]
    rw [(hact (Pi.single x₀ 1)).1, (hact (Pi.single x₁ 1)).2, Pi.single_eq_same,
      Pi.single_eq_of_ne s3_x0_ne_x1.symm, Pi.single_eq_of_ne s3_x0_ne_x1]; norm_num
  have heig2 : Module.End.HasEigenvalue T 2 := Module.End.hasEigenvalue_of_hasEigenvector
    (x := fun _ ↦ (1 : ℂ)) ⟨Module.End.mem_eigenspace_iff.mpr (funext fun x ↦ by
      rcases s3_quot_cases x with rfl | rfl; · rw [(hact _).1]; simp; norm_num
      · rw [(hact _).2]; simp), fun h0 ↦ one_ne_zero (congrFun h0 x₀)⟩
  have heig_neg1 : Module.End.HasEigenvalue T (-1) := by
    let v : DoubleCosetQuotient s3Gamma s3Level → ℂ := fun x ↦ if x = x₀ then 1 else -2
    have hv0 : v x₀ = 1 := by simp [v]
    have hv1 : v x₁ = -2 := by simp [v, x₀, x₁, s3_x0_ne_x1.symm]
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := v)
      ⟨Module.End.mem_eigenspace_iff.mpr (funext fun x ↦ by
        rcases s3_quot_cases x with rfl | rfl
        · change T v x₀ = (-1 : ℂ) * v x₀; rw [(hact v).1, hv0, hv1]; norm_num
        · change T v x₁ = (-1 : ℂ) * v x₁; rw [(hact v).2, hv0, hv1]; norm_num),
       fun h0 ↦ one_ne_zero (hv0 ▸ congrFun h0 x₀)⟩
  exact ⟨hsym, hact, inst, fun f₁ f₂ ↦
    @heckeOperator_weighted_selfAdjoint _ _ s3Gamma s3Level inst (fun _ ↦ inferInstance)
      s3HeckeElem hfin hsym f₁ f₂, htr, heig2, heig_neg1⟩
/-- **Sharpness Counterexample — Strict Necessity of Siegel–Gross Stabilizer Weights**:
the same symmetric double coset $K g K = K g^{-1} K$ fails unweighted $\ell^2$ self-adjointness. -/
theorem s3_heckeOperator_not_selfAdjoint_unweighted :
    let hfin : (heckeLeftCosets s3Level s3HeckeElem).Finite := Set.toFinite _
    let T := heckeOperator s3Gamma s3Level s3HeckeElem hfin
    heckeDoubleCosetSet s3Level s3HeckeElem = heckeDoubleCosetSet s3Level s3HeckeElem⁻¹ ∧
    ∃ (inst : Fintype (DoubleCosetQuotient s3Gamma s3Level))
      (f₁ f₂ : DoubleCosetQuotient s3Gamma s3Level → ℂ),
      (∑ x ∈ @Finset.univ _ inst, conj (T f₁ x) * f₂ x) ≠
        (∑ x ∈ @Finset.univ _ inst, conj (f₁ x) * T f₂ x) := by
  classical
  obtain ⟨hsym, hact, inst, _, _, _, _⟩ := s3_heckeOperator_matrix_and_weighted_selfAdjoint
  let x₀ := DoubleCosetQuotient.mk s3Gamma s3Level 1
  let x₁ := DoubleCosetQuotient.mk s3Gamma s3Level (Equiv.swap 0 2)
  let f₁ : DoubleCosetQuotient s3Gamma s3Level → ℂ := fun x ↦ if x = x₁ then 1 else 0
  let f₂ : DoubleCosetQuotient s3Gamma s3Level → ℂ := fun x ↦ if x = x₀ then 1 else 0
  refine ⟨hsym, inst, f₁, f₂, ?_⟩
  rw [s3_univ inst, Finset.sum_pair s3_x0_ne_x1, Finset.sum_pair s3_x0_ne_x1,
    (hact f₁).1, (hact f₁).2, (hact f₂).1, (hact f₂).2]
  simp only [f₁, f₂, x₀, x₁, ↓reduceIte, s3_x0_ne_x1, s3_x0_ne_x1.symm]; norm_num
end RealizationsAndSharpness
end PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange
