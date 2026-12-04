/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Hodge.BottChernSymmetry
public import TauCeti.Geometry.Hodge.Dimension
public import TauCeti.Geometry.Manifold.DeRham.KodairaThurston

/-!
# The $\partial\bar{\partial}$-Lemma, Pure Weight-$k$ Hodge Structures, and Odd-Betti Parity

On a complex manifold $M$ modelled on $E$ with coefficients in $F$, this module establishes:

1. **Bidegree injectivity, surjectivity, and isomorphism criteria**: in bidegree $(p, q)$,
   `TauCeti.bottChernCohomology.toAeppli_injective_iff` characterizes injectivity of
   $H^{p, q}_{\mathrm{BC}} \to H^{p, q}_{\mathrm{A}}$ via
   $Z^{p, q}_{\mathrm{BC}} \cap B^{p, q}_{\mathrm{A}} = B^{p, q}_{\mathrm{BC}}$, implying
   injectivity of $H^{p, q}_{\mathrm{BC}} \to H^{p, q}_{\bar{\partial}}$, while
   `TauCeti.bottChernCohomology.toComplexDeRham_injective_iff` characterizes injectivity into
   $H^{p+q}_{\mathrm{dR}}(M; \mathbb{C})$. Adjacent-bidegree $\partial\bar{\partial}$-inclusions at
   $(p + 1, q)$ and $(p, q + 1)$ yield surjectivity and full $\mathbb{C}$-linear isomorphisms
   $H^{p, q}_{\mathrm{BC}} \simeq H^{p, q}_{\bar{\partial}} \simeq H^{p, q}_{\mathrm{A}}$.
2. **Canonical conjugation on complex de Rham cohomology, pure Hodge structures, and parity**:
   `TauCeti.complexDeRhamCohomology.conjugation` equips $H^k_{\mathrm{dR}}(M; \mathbb{C})$ with its
   canonical real-structure involution agreeing with coefficient conjugation on closed forms. Under
   global degree-$k$ $\partial\bar{\partial}$ decomposition hypotheses, the Bott–Chern images
   `TauCeti.complexDeRhamCohomology.hodgePiece` form an effective pure Hodge structure of weight
   $k$. Pure Hodge symmetry forces evenness of odd-weight Betti numbers, obstructing any pure
   weight-$1$ Hodge structure on the first complex de Rham cohomology of the Kodaira–Thurston
   $4$-manifold ($b_1 = 3$).

## Main declarations

- `TauCeti.bottChernCohomology.toAeppli_injective_iff`,
  `TauCeti.bottChernCohomology.toDolbeault_injective_of_inf_eq`,
  `TauCeti.bottChernCohomology.toComplexDeRham_injective_iff`: bidegree injectivity criteria.
- `TauCeti.dolbeaultCohomology.toAeppli_surjective_of_adjacent`,
  `TauCeti.bottChernCohomology.toDolbeault_surjective_of_adjacent`,
  `TauCeti.bottChernCohomology.equivDolbeaultOfDdbar`,
  `TauCeti.dolbeaultCohomology.equivAeppliOfDdbar`,
  `TauCeti.bottChernCohomology.equivAeppliOfDdbar`: adjacent-bidegree surjectivity and comparison
  isomorphisms.
- `TauCeti.complexDeRhamCohomology.conjugation`,
  `TauCeti.complexDeRhamCohomology.hodgePiece`,
  `TauCeti.complexDeRhamCohomology.hodgeStructureOfDdbar`,
  `TauCeti.complexDeRhamCohomology.isEffective_hodgeStructureOfDdbar`: real-structure conjugation
  and effective pure weight-$k$ Hodge structure on complex de Rham cohomology.
- `TauCeti.Hodge.HodgeStructureOn.even_finrank_of_odd`,
  `TauCeti.complexDeRhamCohomology.even_finrank_deRhamCohomology_of_odd`,
  `TauCeti.KodairaThurston.isEmpty_hodgeStructureOn_one`: odd-weight dimension parity and the
  Kodaira–Thurston non-Hodge obstruction.
-/

public section

noncomputable section

open scoped Manifold ContDiff Topology ComplexConjugate TensorProduct TauCeti.ComplexManifold

namespace TauCeti

/-! ### 1. Bidegree $\partial\bar{\partial}$-lemma injectivity, surjectivity, and isomorphisms -/

section DdbarLemma

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

open SmoothAlmostComplexStructure

/-- In bidegree `(p, q)`, `bottChernCohomology.toAeppli` is injective iff every Bott–Chern cocycle
that is Aeppli exact is already Bott–Chern exact. -/
theorem bottChernCohomology.toAeppli_injective_iff (p q : ℕ) :
    Function.Injective (bottChernCohomology.toAeppli (E := E) (M := M) (F := F) p q) ↔
      BottChern.closedForms E M F p q ⊓ Aeppli.exactForms E M F p q =
        BottChern.exactForms E M F p q := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  have hge : BottChern.exactForms E M F p q ≤
      BottChern.closedForms E M F p q ⊓ Aeppli.exactForms E M F p q :=
    le_inf (BottChern.exactForms_le_closedForms p q)
      (Aeppli.bottChernExactForms_le_exactForms p q)
  refine ⟨fun h ↦ le_antisymm (fun ψ hψ ↦ ?_) hge, fun h x hx ↦ ?_⟩
  · have hker : mk p q ⟨ψ, hψ.1⟩ ∈ LinearMap.ker (toAeppli p q) := by
      rw [LinearMap.mem_ker, toAeppli_mk, aeppliCohomology.mk_eq_zero_iff]
      exact hψ.2
    exact (mk_eq_zero_iff p q ⟨ψ, hψ.1⟩).mp (h hker)
  · obtain ⟨φ, rfl⟩ := mk_surjective p q x
    rw [LinearMap.mem_ker, toAeppli_mk, aeppliCohomology.mk_eq_zero_iff] at hx
    rw [Submodule.mem_bot, mk_eq_zero_iff, ← h]
    exact ⟨φ.2, hx⟩

/-- If `Z^{p, q}_BC ⊓ B^{p, q}_A = B^{p, q}_BC`, then `bottChernCohomology.toDolbeault p q`
is injective. -/
theorem bottChernCohomology.toDolbeault_injective_of_inf_eq {p q : ℕ}
    (h : BottChern.closedForms E M F p q ⊓ Aeppli.exactForms E M F p q =
      BottChern.exactForms E M F p q) :
    Function.Injective (bottChernCohomology.toDolbeault (E := E) (M := M) (F := F) p q) := by
  have hinj := (toAeppli_injective_iff (E := E) (M := M) (F := F) p q).mpr h
  rw [← dolbeaultCohomology.toAeppli_comp_toDolbeault, LinearMap.coe_comp] at hinj
  exact hinj.of_comp

/-- In bidegree `(p, q)` with scalar coefficients `ℂ`, `toComplexDeRham` is injective iff every
`d`-exact Bott–Chern cocycle is `∂∂bar`-exact. -/
theorem bottChernCohomology.toComplexDeRham_injective_iff (p q : ℕ) :
    Function.Injective (bottChernCohomology.toComplexDeRham (E := E) (M := M) p q) ↔
      BottChern.closedForms E M ℂ p q ⊓
          (complexExactForms 𝓘(ℝ, E) M (p + q)).comap
            ((ofComplexManifold E M).typeForms (F := ℂ) p q).subtype =
        BottChern.exactForms E M ℂ p q := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  have hge : BottChern.exactForms E M ℂ p q ≤
      BottChern.closedForms E M ℂ p q ⊓
        (complexExactForms 𝓘(ℝ, E) M (p + q)).comap
          ((ofComplexManifold E M).typeForms (F := ℂ) p q).subtype :=
    le_inf (BottChern.exactForms_le_closedForms p q)
      fun _ hφ ↦ BottChern.exactForms_toComplexExactForms p q hφ
  refine ⟨fun h ↦ le_antisymm (fun ψ hψ ↦ ?_) hge, fun h x hx ↦ ?_⟩
  · have hker : mk p q ⟨ψ, hψ.1⟩ ∈ LinearMap.ker (toComplexDeRham p q) := by
      rw [LinearMap.mem_ker, toComplexDeRham_mk, complexDeRhamCohomology.mk_eq_zero_iff,
        BottChern.coe_toComplexClosedForms]
      exact hψ.2
    exact (mk_eq_zero_iff p q ⟨ψ, hψ.1⟩).mp (h hker)
  · obtain ⟨φ, rfl⟩ := mk_surjective p q x
    rw [LinearMap.mem_ker, toComplexDeRham_mk, complexDeRhamCohomology.mk_eq_zero_iff,
      BottChern.coe_toComplexClosedForms] at hx
    rw [Submodule.mem_bot, mk_eq_zero_iff, ← h]
    exact ⟨φ.2, hx⟩

/-- Under the `(p, q + 1)` `∂∂bar`-inclusion
`ker(∂_{p, q + 1}) ⊓ B^{p, q + 1}_{∂bar} ≤ B^{p, q + 1}_BC`,
every Aeppli `(p, q)`-class lifts to a Dolbeault `(p, q)`-class. -/
theorem dolbeaultCohomology.toAeppli_surjective_of_adjacent {p q : ℕ}
    (hq1 : LinearMap.ker ((ofComplexManifold E M).delType (F := F) p (q + 1)) ⊓
      Aeppli.delBarExactForms E M F p (q + 1) ≤ BottChern.exactForms E M F p (q + 1)) :
    Function.Surjective (dolbeaultCohomology.toAeppli (E := E) (M := M) (F := F) p q) := by
  intro c
  obtain ⟨η, rfl⟩ := aeppliCohomology.mk_surjective p q c
  have hbar_mem : (ofComplexManifold E M).delBarType p q η.1 ∈
      Aeppli.delBarExactForms E M F p (q + 1) := by
    rw [Aeppli.mem_delBarExactForms_succ]
    exact ⟨η.1, rfl⟩
  have hker_del : (ofComplexManifold E M).delBarType p q η.1 ∈
      LinearMap.ker ((ofComplexManifold E M).delType (F := F) p (q + 1)) := by
    have hη : η.1 ∈ LinearMap.ker (delDelBarType E M F p q) := by
      rw [← Aeppli.closedForms_def]
      exact η.2
    rw [LinearMap.mem_ker] at hη ⊢
    rw [← LinearMap.comp_apply, ← delDelBarType_def]
    exact hη
  have hmem : (ofComplexManifold E M).delBarType p q η.1 ∈ BottChern.exactForms E M F p (q + 1) :=
    hq1 ⟨hker_del, hbar_mem⟩
  cases p with
  | zero =>
    rw [BottChern.exactForms_zero_left, Submodule.mem_bot] at hmem
    have hclosed : η.1 ∈ Dolbeault.closedForms E M F 0 q := by
      rw [Dolbeault.mem_closedForms, ← (ofComplexManifold E M).coe_delBarType 0 q η.1,
        hmem, Submodule.coe_zero]
    refine ⟨dolbeaultCohomology.mk 0 q ⟨η.1, hclosed⟩, ?_⟩
    rw [dolbeaultCohomology.toAeppli_mk]
    rfl
  | succ p =>
    rw [BottChern.mem_exactForms_succ_succ] at hmem
    obtain ⟨α, hα⟩ := hmem
    have hbar_eq : (η.1 + (ofComplexManifold E M).delType p q α) ∈
        Dolbeault.closedForms E M F (p + 1) q := by
      have hcast_neg :
          LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) M F n)
            (by omega : p + q + 1 + 1 = p + 1 + (q + 1))
            ((ofComplexManifold E M).delBar ((ofComplexManifold E M).del α.1)) =
          -(delDelBarType E M F p q α : SmoothForm 𝓘(ℝ, E) M F (p + 1 + (q + 1))) := by
        rw [coe_delDelBarType_eq_neg_delBar_del, _root_.neg_neg]
      rw [Dolbeault.mem_closedForms, Submodule.coe_add, map_add, coe_delType, delBar_cast,
        hcast_neg, hα, coe_delBarType, add_neg_cancel]
    refine ⟨dolbeaultCohomology.mk (p + 1) q ⟨_, hbar_eq⟩, ?_⟩
    rw [dolbeaultCohomology.toAeppli_mk, aeppliCohomology.mk_eq_iff, Aeppli.exactForms_def]
    change (η.1 + (ofComplexManifold E M).delType p q α) - η.1 ∈ _
    rw [add_sub_cancel_left]
    exact Submodule.mem_sup_left ((Aeppli.mem_delExactForms_succ p q _).mpr ⟨α, rfl⟩)

/-- Under the `(p + 1, q)` `∂∂bar`-inclusion
`ker(∂bar_{p + 1, q}) ⊓ B^{p + 1, q}_∂ ≤ B^{p + 1, q}_BC`,
every Dolbeault `(p, q)`-class lifts to a Bott–Chern `(p, q)`-class. -/
theorem bottChernCohomology.toDolbeault_surjective_of_adjacent {p q : ℕ}
    (hp1 : LinearMap.ker ((ofComplexManifold E M).delBarType (F := F) (p + 1) q) ⊓
      Aeppli.delExactForms E M F (p + 1) q ≤ BottChern.exactForms E M F (p + 1) q) :
    Function.Surjective (bottChernCohomology.toDolbeault (E := E) (M := M) (F := F) p q) := by
  intro c
  obtain ⟨ψ, rfl⟩ := dolbeaultCohomology.mk_surjective p q c
  have hbar_del : (ofComplexManifold E M).delBarType (p + 1) q
      ((ofComplexManifold E M).delType p q ψ.1) = 0 := by
    apply Subtype.ext
    rw [coe_delBarType, coe_delType, delBar_cast, Submodule.coe_zero,
      delBar_del_ofComplexManifold, (Dolbeault.mem_closedForms p q ψ.1).mp ψ.2,
      map_zero, neg_zero, map_zero]
  have hdel_mem : (ofComplexManifold E M).delType p q ψ.1 ∈
      Aeppli.delExactForms E M F (p + 1) q :=
    (Aeppli.mem_delExactForms_succ p q _).mpr ⟨ψ.1, rfl⟩
  have hmem : (ofComplexManifold E M).delType p q ψ.1 ∈ BottChern.exactForms E M F (p + 1) q :=
    hp1 ⟨hbar_del, hdel_mem⟩
  cases q with
  | zero =>
    rw [BottChern.exactForms_zero_right, Submodule.mem_bot] at hmem
    have hbc : ψ.1 ∈ BottChern.closedForms E M F p 0 := by
      rw [BottChern.closedForms_def, Submodule.mem_inf]
      refine ⟨hmem, ?_⟩
      rw [LinearMap.mem_ker]
      apply Subtype.ext
      rw [coe_delBarType, Submodule.coe_zero]
      exact (Dolbeault.mem_closedForms p 0 ψ.1).mp ψ.2
    refine ⟨mk p 0 ⟨ψ.1, hbc⟩, ?_⟩
    rw [toDolbeault_mk]
    rfl
  | succ q =>
    rw [BottChern.mem_exactForms_succ_succ] at hmem
    obtain ⟨β, hβ⟩ := hmem
    have hdel_eq : (ofComplexManifold E M).delType p (q + 1)
        (ψ.1 - (ofComplexManifold E M).delBarType p q β) = 0 := by
      rw [map_sub, ← LinearMap.comp_apply, ← delDelBarType_def, hβ, sub_self]
    have hbar_eq : (ofComplexManifold E M).delBarType p (q + 1)
        (ψ.1 - (ofComplexManifold E M).delBarType p q β) = 0 := by
      have hψ0 : (ofComplexManifold E M).delBarType p (q + 1) ψ.1 = 0 := by
        apply Subtype.ext
        rw [coe_delBarType, Submodule.coe_zero]
        exact (Dolbeault.mem_closedForms p (q + 1) ψ.1).mp ψ.2
      rw [map_sub, hψ0, ← LinearMap.comp_apply,
        delBarType_comp_delBarType, LinearMap.zero_apply, sub_zero]
    have hbc : ψ.1 - (ofComplexManifold E M).delBarType p q β ∈
        BottChern.closedForms E M F p (q + 1) := by
      rw [BottChern.closedForms_def]
      exact ⟨hdel_eq, hbar_eq⟩
    refine ⟨mk p (q + 1) ⟨_, hbc⟩, ?_⟩
    rw [toDolbeault_mk, dolbeaultCohomology.mk_eq_iff]
    change (ψ.1 - (ofComplexManifold E M).delBarType p q β) - ψ.1 ∈ _
    rw [sub_sub_cancel_left]
    exact neg_mem ((Dolbeault.mem_exactForms_succ p q _).mpr
      ⟨β, ((ofComplexManifold E M).coe_delBarType p q β).symm⟩)

/-- Under both adjacent `∂∂bar`-inclusions at `(p + 1, q)` and `(p, q + 1)`, the composite
comparison map `bottChernCohomology.toAeppli p q` is surjective. -/
theorem bottChernCohomology.toAeppli_surjective_of_adjacent {p q : ℕ}
    (hp1 : LinearMap.ker ((ofComplexManifold E M).delBarType (F := F) (p + 1) q) ⊓
      Aeppli.delExactForms E M F (p + 1) q ≤ BottChern.exactForms E M F (p + 1) q)
    (hq1 : LinearMap.ker ((ofComplexManifold E M).delType (F := F) p (q + 1)) ⊓
      Aeppli.delBarExactForms E M F p (q + 1) ≤ BottChern.exactForms E M F p (q + 1)) :
    Function.Surjective (bottChernCohomology.toAeppli (E := E) (M := M) (F := F) p q) := by
  rw [← dolbeaultCohomology.toAeppli_comp_toDolbeault, LinearMap.coe_comp]
  exact (dolbeaultCohomology.toAeppli_surjective_of_adjacent hq1).comp
    (toDolbeault_surjective_of_adjacent hp1)

/-- Full `ℂ`-linear isomorphism `H^{p, q}_BC(M; F) ≃ₗ[ℂ] H^{p, q}_{∂bar}(M; F)` under the `(p, q)`
and `(p + 1, q)` `∂∂bar`-conditions. -/
def bottChernCohomology.equivDolbeaultOfDdbar {p q : ℕ}
    (hp1 : LinearMap.ker ((ofComplexManifold E M).delBarType (F := F) (p + 1) q) ⊓
      Aeppli.delExactForms E M F (p + 1) q ≤ BottChern.exactForms E M F (p + 1) q)
    (hinj : BottChern.closedForms E M F p q ⊓ Aeppli.exactForms E M F p q =
      BottChern.exactForms E M F p q) :
    bottChernCohomology E M F p q ≃ₗ[ℂ] dolbeaultCohomology E M F p q :=
  LinearEquiv.ofBijective (toDolbeault p q)
    ⟨toDolbeault_injective_of_inf_eq hinj, toDolbeault_surjective_of_adjacent hp1⟩

@[simp]
theorem bottChernCohomology.equivDolbeaultOfDdbar_apply {p q : ℕ}
    (hp1 : LinearMap.ker ((ofComplexManifold E M).delBarType (F := F) (p + 1) q) ⊓
      Aeppli.delExactForms E M F (p + 1) q ≤ BottChern.exactForms E M F (p + 1) q)
    (hinj : BottChern.closedForms E M F p q ⊓ Aeppli.exactForms E M F p q =
      BottChern.exactForms E M F p q)
    (x : bottChernCohomology E M F p q) :
    equivDolbeaultOfDdbar hp1 hinj x = toDolbeault p q x := by
  rfl

/-- Full `ℂ`-linear isomorphism `H^{p, q}_{∂bar}(M; F) ≃ₗ[ℂ] H^{p, q}_A(M; F)` under the `(p, q)`,
`(p + 1, q)`, and `(p, q + 1)` `∂∂bar`-conditions. -/
def dolbeaultCohomology.equivAeppliOfDdbar {p q : ℕ}
    (hp1 : LinearMap.ker ((ofComplexManifold E M).delBarType (F := F) (p + 1) q) ⊓
      Aeppli.delExactForms E M F (p + 1) q ≤ BottChern.exactForms E M F (p + 1) q)
    (hq1 : LinearMap.ker ((ofComplexManifold E M).delType (F := F) p (q + 1)) ⊓
      Aeppli.delBarExactForms E M F p (q + 1) ≤ BottChern.exactForms E M F p (q + 1))
    (hinj : BottChern.closedForms E M F p q ⊓ Aeppli.exactForms E M F p q =
      BottChern.exactForms E M F p q) :
    dolbeaultCohomology E M F p q ≃ₗ[ℂ] aeppliCohomology E M F p q :=
  LinearEquiv.ofBijective (toAeppli p q)
    ⟨by
      have hsurj := bottChernCohomology.toDolbeault_surjective_of_adjacent hp1
      have hcomp := (bottChernCohomology.toAeppli_injective_iff p q).mpr hinj
      rw [← toAeppli_comp_toDolbeault, LinearMap.coe_comp] at hcomp
      intro x y hxy
      obtain ⟨x', rfl⟩ := hsurj x
      obtain ⟨y', rfl⟩ := hsurj y
      exact congrArg (bottChernCohomology.toDolbeault p q) (hcomp hxy),
     toAeppli_surjective_of_adjacent hq1⟩

@[simp]
theorem dolbeaultCohomology.equivAeppliOfDdbar_apply {p q : ℕ}
    (hp1 : LinearMap.ker ((ofComplexManifold E M).delBarType (F := F) (p + 1) q) ⊓
      Aeppli.delExactForms E M F (p + 1) q ≤ BottChern.exactForms E M F (p + 1) q)
    (hq1 : LinearMap.ker ((ofComplexManifold E M).delType (F := F) p (q + 1)) ⊓
      Aeppli.delBarExactForms E M F p (q + 1) ≤ BottChern.exactForms E M F p (q + 1))
    (hinj : BottChern.closedForms E M F p q ⊓ Aeppli.exactForms E M F p q =
      BottChern.exactForms E M F p q)
    (x : dolbeaultCohomology E M F p q) :
    equivAeppliOfDdbar hp1 hq1 hinj x = toAeppli p q x := by
  rfl

/-- Full `ℂ`-linear isomorphism `H^{p, q}_BC(M; F) ≃ₗ[ℂ] H^{p, q}_A(M; F)` under the `(p, q)`,
`(p + 1, q)`, and `(p, q + 1)` `∂∂bar`-conditions. -/
def bottChernCohomology.equivAeppliOfDdbar {p q : ℕ}
    (hp1 : LinearMap.ker ((ofComplexManifold E M).delBarType (F := F) (p + 1) q) ⊓
      Aeppli.delExactForms E M F (p + 1) q ≤ BottChern.exactForms E M F (p + 1) q)
    (hq1 : LinearMap.ker ((ofComplexManifold E M).delType (F := F) p (q + 1)) ⊓
      Aeppli.delBarExactForms E M F p (q + 1) ≤ BottChern.exactForms E M F p (q + 1))
    (hinj : BottChern.closedForms E M F p q ⊓ Aeppli.exactForms E M F p q =
      BottChern.exactForms E M F p q) :
    bottChernCohomology E M F p q ≃ₗ[ℂ] aeppliCohomology E M F p q :=
  equivDolbeaultOfDdbar hp1 hinj ≪≫ₗ dolbeaultCohomology.equivAeppliOfDdbar hp1 hq1 hinj

end DdbarLemma

/-! ### 2. Real conjugation on complex de Rham cohomology, pure Hodge structure, and parity -/

section ComplexDeRhamConjugation

variable {Eᵣ Hᵣ : Type*} [NormedAddCommGroup Eᵣ] [NormedSpace ℝ Eᵣ] [TopologicalSpace Hᵣ]
  (I : ModelWithCorners ℝ Eᵣ Hᵣ) (Mᵣ : Type*) [TopologicalSpace Mᵣ] [ChartedSpace Hᵣ Mᵣ]
  [IsManifold I 2 Mᵣ]

namespace complexDeRhamCohomology

/-- Canonical Hodge conjugation on `complexDeRhamCohomology I Mᵣ k`, transported from
`Hodge.complexificationConjugation` along `complexificationEquiv I k`. -/
def conjugation (k : ℕ) : Hodge.Conjugation (complexDeRhamCohomology I Mᵣ k) where
  toEquiv := LinearEquiv.ofInvolutive
    (LinearEquiv.conjugationOfComplexification (complexificationEquiv I (M := Mᵣ) k))
    (LinearEquiv.conjugationOfComplexification_involutive (complexificationEquiv I (M := Mᵣ) k))
  involutive :=
    LinearEquiv.conjugationOfComplexification_involutive (complexificationEquiv I (M := Mᵣ) k)

theorem conjugation_def (k : ℕ) (x : complexDeRhamCohomology I Mᵣ k) :
    (conjugation I Mᵣ k).toEquiv x =
      LinearEquiv.conjugationOfComplexification (complexificationEquiv I (M := Mᵣ) k) x := by
  rfl

variable {Mᵣ}

/-- On pure tensors, `complexDeRhamCohomology.conjugation` conjugates the complex scalar and fixes
real de Rham classes. -/
@[simp]
theorem conjugation_toEquiv_tmul (k : ℕ) (c : ℂ) (a : deRhamCohomology I Mᵣ k) :
    (conjugation I Mᵣ k).toEquiv (c • ofReal I k a) = conj c • ofReal I k a := by
  change (complexificationEquiv I k).conjugationOfComplexification (c • ofReal I k a) =
    star c • ofReal I k a
  rw [← complexificationEquiv_tmul I k c a, ← complexificationEquiv_tmul I k (star c) a]
  exact LinearEquiv.conjugationOfComplexification_apply_tmul (complexificationEquiv I k) c a

/-- Pointwise coefficient conjugation preserves `d`-closed complex-valued forms. -/
def closedFormsConj (k : ℕ) (φ : complexClosedForms I Mᵣ k) : complexClosedForms I Mᵣ k :=
  ⟨SmoothForm.mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ) φ.1, by
    rw [mem_complexClosedForms, SmoothForm.mextDerivₗ_mapCoeff,
      (mem_complexClosedForms I φ.1).mp φ.2, map_zero]⟩

@[simp]
theorem coe_closedFormsConj (k : ℕ) (φ : complexClosedForms I Mᵣ k) :
    (closedFormsConj I k φ).1 = SmoothForm.mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ) φ.1 := by
  rfl

/-- Canonical real-structure conjugation on `complexDeRhamCohomology` agrees on every closed
representative with pointwise complex conjugation of form coefficients. -/
@[simp]
theorem conjugation_toEquiv_mk (k : ℕ) (φ : complexClosedForms I Mᵣ k) :
    (conjugation I Mᵣ k).toEquiv (mk I k φ) = mk I k (closedFormsConj I k φ) := by
  rw [conjugation_def, LinearEquiv.conjugationOfComplexification_apply,
    complexificationEquiv_symm_mk, map_add, tmulConj_tmul, tmulConj_tmul, map_one,
    Complex.conj_I, map_add, complexificationEquiv_tmul, complexificationEquiv_tmul,
    one_smul, neg_smul, ofReal_mk, ofReal_mk, ← map_smul, ← map_neg, ← map_add]
  refine congrArg (mk I k) (Subtype.ext ?_)
  apply Subtype.ext
  funext x
  ext v
  simp only [Submodule.coe_add, Submodule.coe_neg, Submodule.coe_smul, closedForms.coe_ofReal,
    complexClosedForms.coe_re, complexClosedForms.coe_im, coe_closedFormsConj,
    SmoothForm.coe_mapCoeff, SmoothForm.smul_toRoughForm, Pi.add_apply, Pi.neg_apply, Pi.smul_apply,
    ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.neg_apply,
    ContinuousAlternatingMap.smul_apply, RoughForm.mapCoeff_apply, Complex.ofRealCLM_apply,
    Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul]
  change ((φ.1.1 x v).re : ℂ) + -(Complex.I * ((φ.1.1 x v).im : ℂ)) = conj (φ.1.1 x v)
  have hre : ((φ.1.1 x v).re : ℂ) = ((conj (φ.1.1 x v)).re : ℂ) := by rw [Complex.conj_re]
  have him : -(Complex.I * ((φ.1.1 x v).im : ℂ)) = ((conj (φ.1.1 x v)).im : ℂ) * Complex.I := by
    rw [Complex.conj_im, Complex.ofReal_neg, neg_mul, mul_comm]
  rw [hre, him]
  exact Complex.re_add_im (conj (φ.1.1 x v))

end complexDeRhamCohomology

end ComplexDeRhamConjugation

section PureHodgeAndParity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

open SmoothAlmostComplexStructure

/-- Transporting `complexDeRhamCohomology 𝓘(ℝ, E) M` across an equality of degrees as a `ℂ`-linear
equivalence. -/
def complexDeRhamCohomology.castEquiv {k l : ℕ} (h : k = l) :
    complexDeRhamCohomology 𝓘(ℝ, E) M k ≃ₗ[ℂ] complexDeRhamCohomology 𝓘(ℝ, E) M l :=
  LinearEquiv.cast (R := ℂ) (M := fun n ↦ complexDeRhamCohomology 𝓘(ℝ, E) M n) h

/-- Degree-casting a complex de Rham class acts by casting the underlying closed form. -/
theorem complexDeRhamCohomology.castEquiv_mk {k l : ℕ} (h : k = l)
    (φ : complexClosedForms 𝓘(ℝ, E) M k) :
    castEquiv h (mk 𝓘(ℝ, E) k φ) =
      mk 𝓘(ℝ, E) l ⟨LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) M ℂ n) h φ.1,
        by subst l; exact φ.2⟩ := by
  subst l
  rfl

/-- Conjugation on `complexDeRhamCohomology` intertwines `bottChernCohomology.toComplexDeRham`
with `bottChernCohomology.conjEquiv` up to `p + q = q + p`. -/
theorem complexDeRhamCohomology.conjugation_toComplexDeRham (p q : ℕ)
    (x : bottChernCohomology E M ℂ p q) :
    (conjugation 𝓘(ℝ, E) M (p + q)).toEquiv (bottChernCohomology.toComplexDeRham p q x) =
      castEquiv (Nat.add_comm q p)
        (bottChernCohomology.toComplexDeRham q p (bottChernCohomology.conjEquiv p q x)) := by
  obtain ⟨φ, rfl⟩ := bottChernCohomology.mk_surjective p q x
  rw [bottChernCohomology.toComplexDeRham_mk, conjugation_toEquiv_mk,
    bottChernCohomology.conjEquiv_mk, bottChernCohomology.toComplexDeRham_mk, castEquiv_mk]
  refine congrArg (mk 𝓘(ℝ, E) (p + q)) (Subtype.ext ?_)
  simp

private theorem complexDeRhamCohomology.conjugation_castEquiv_toComplexDeRham {p q k : ℕ}
    (hpq : p + q = k) (hqp : q + p = k) (x : bottChernCohomology E M ℂ p q) :
    (conjugation 𝓘(ℝ, E) M k).toEquiv (castEquiv hpq (bottChernCohomology.toComplexDeRham p q x)) =
      castEquiv hqp (bottChernCohomology.toComplexDeRham q p
        (bottChernCohomology.conjEquiv p q x)) := by
  subst hpq
  have hid : castEquiv (E := E) (M := M) (rfl : p + q = p + q) = LinearEquiv.refl ℂ _ := rfl
  have heq : hqp = Nat.add_comm q p := Subsingleton.elim _ _
  rw [hid, LinearEquiv.refl_apply, heq]
  exact conjugation_toComplexDeRham (E := E) (M := M) p q x

namespace complexDeRhamCohomology

variable (E M) in
/-- The Hodge piece `H^{p, k - p}(M) ⊆ H^k_dR(M; ℂ)`: the image of
`bottChernCohomology.toComplexDeRham` when `0 ≤ p ≤ k`, and `⊥` outside `[0, k]`. -/
def hodgePiece (k : ℕ) (p : ℤ) : Submodule ℂ (complexDeRhamCohomology 𝓘(ℝ, E) M k) :=
  if hp : 0 ≤ p ∧ p ≤ k then
    (LinearMap.range
      (bottChernCohomology.toComplexDeRham (E := E) (M := M) p.toNat (k - p.toNat))).map
      (castEquiv (Nat.add_sub_of_le (Int.toNat_le.mpr hp.2))).toLinearMap
  else ⊥

theorem hodgePiece_def (k : ℕ) (p : ℤ) :
    hodgePiece E M k p =
      if hp : 0 ≤ p ∧ p ≤ k then
        (LinearMap.range
          (bottChernCohomology.toComplexDeRham (E := E) (M := M) p.toNat (k - p.toNat))).map
          (castEquiv (Nat.add_sub_of_le (Int.toNat_le.mpr hp.2))).toLinearMap
      else ⊥ := by
  rfl

@[simp]
theorem hodgePiece_of_neg {k : ℕ} {p : ℤ} (hp : p < 0) :
    hodgePiece E M k p = ⊥ := by
  rw [hodgePiece_def, dite_eq_right_iff]
  intro h
  omega

@[simp]
theorem hodgePiece_of_gt {k : ℕ} {p : ℤ} (hp : (k : ℤ) < p) :
    hodgePiece E M k p = ⊥ := by
  rw [hodgePiece_def, dite_eq_right_iff]
  intro h
  omega

private theorem range_toComplexDeRham_map_congr {a₁ b₁ a₂ b₂ k : ℕ}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (h₁ : a₁ + b₁ = k) (h₂ : a₂ + b₂ = k) :
    (LinearMap.range (bottChernCohomology.toComplexDeRham (E := E) (M := M) a₁ b₁)).map
        (castEquiv h₁).toLinearMap =
      (LinearMap.range (bottChernCohomology.toComplexDeRham (E := E) (M := M) a₂ b₂)).map
        (castEquiv h₂).toLinearMap := by
  subst ha hb
  rfl

/-- For natural bidegrees `p + q = k`, `hodgePiece E M k p` is the image of
`bottChernCohomology.toComplexDeRham p q` transported along `p + q = k`. -/
theorem hodgePiece_nat {p q k : ℕ} (hpq : p + q = k) :
    hodgePiece E M k p =
      (LinearMap.range (bottChernCohomology.toComplexDeRham (E := E) (M := M) p q)).map
        (castEquiv hpq).toLinearMap := by
  have hp : 0 ≤ (p : ℤ) ∧ (p : ℤ) ≤ k := by omega
  rw [hodgePiece_def, dite_eq_left_of_eq_true (eq_true hp)]
  exact range_toComplexDeRham_map_congr (Int.toNat_natCast p) (by omega) _ hpq

/-- Under the degree-`k` `∂∂bar`-decomposition hypotheses — that every `(p, q)`-component of a
`d`-exact `k`-form is Bott–Chern exact and every `k`-th complex de Rham class is represented by a
sum of Bott–Chern cocycles — the subspaces `hodgePiece E M k` form a weight-`k` Hodge
decomposition on `complexDeRhamCohomology 𝓘(ℝ, E) M k`. -/
theorem isHodgeDecomposition_hodgePiece (k : ℕ)
    (hexact : ∀ p q (hpq : p + q = k) (η : SmoothForm 𝓘(ℝ, E) M ℂ k),
      η ∈ complexExactForms 𝓘(ℝ, E) M k →
        ∀ hmem : LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) M ℂ n) hpq.symm
            ((ofComplexManifold E M).typeProjection p q η) ∈
            (ofComplexManifold E M).typeForms (F := ℂ) p q,
          (⟨_, hmem⟩ : (ofComplexManifold E M).typeForms (F := ℂ) p q) ∈
            BottChern.exactForms E M ℂ p q)
    (hspan : ∀ c : complexDeRhamCohomology 𝓘(ℝ, E) M k,
      ∃ φ : (pq : Finset.antidiagonal k) → BottChern.closedForms E M ℂ pq.1.1 pq.1.2,
        ∑ pq : Finset.antidiagonal k,
          castEquiv (Finset.mem_antidiagonal.mp pq.2)
            (bottChernCohomology.toComplexDeRham pq.1.1 pq.1.2
              (bottChernCohomology.mk pq.1.1 pq.1.2 (φ pq))) = c) :
    Hodge.IsHodgeDecomposition (conjugation 𝓘(ℝ, E) M k) k (hodgePiece E M k) where
  exists_forall_lt_eq_bot := ⟨0, fun _ hp ↦ hodgePiece_of_neg hp⟩
  map_conj p := by
    by_cases hp : 0 ≤ p ∧ p ≤ k
    · obtain ⟨p₀, hp₀⟩ := Int.eq_ofNat_of_zero_le hp.1
      have hp₀le : p₀ ≤ k := by omega
      let q₀ := k - p₀
      have hpq : p₀ + q₀ = k := Nat.add_sub_of_le hp₀le
      have hqp : q₀ + p₀ = k := Nat.add_comm p₀ q₀ ▸ hpq
      have hsub : (k : ℤ) - p = q₀ := by omega
      rw [hsub, hp₀, hodgePiece_nat hpq, hodgePiece_nat hqp]
      apply le_antisymm
      · rintro _ ⟨_, ⟨_, ⟨x, rfl⟩, rfl⟩, rfl⟩
        simp only [LinearEquiv.coe_toLinearMap,
          conjugation_castEquiv_toComplexDeRham hpq hqp x]
        exact ⟨_, ⟨bottChernCohomology.conjEquiv p₀ q₀ x, rfl⟩, rfl⟩
      · rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
        refine ⟨castEquiv hpq
          (bottChernCohomology.toComplexDeRham p₀ q₀
            (bottChernCohomology.conjEquiv q₀ p₀ y)),
          ⟨_, ⟨bottChernCohomology.conjEquiv q₀ p₀ y, rfl⟩, rfl⟩, ?_⟩
        simp only [LinearEquiv.coe_toLinearMap,
          conjugation_castEquiv_toComplexDeRham hpq hqp,
          bottChernCohomology.conjEquiv_conjEquiv]
    · have h1 : hodgePiece E M k p = ⊥ := by
        rcases lt_or_ge p 0 with hlt | hge
        · exact hodgePiece_of_neg hlt
        · exact hodgePiece_of_gt (by omega)
      have h2 : hodgePiece E M k ((k : ℤ) - p) = ⊥ := by
        rcases lt_or_ge p 0 with hlt | hge
        · exact hodgePiece_of_gt (by omega)
        · exact hodgePiece_of_neg (by omega)
      rw [h1, h2, Submodule.map_bot]
  isInternal := by
    classical
    refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
    · intro p
      by_cases hp : 0 ≤ p ∧ p ≤ k
      · obtain ⟨p₀, rfl⟩ := Int.eq_ofNat_of_zero_le hp.1
        have hp₀le : p₀ ≤ k := by omega
        set q₀ := k - p₀
        have hpq₀ : p₀ + q₀ = k := Nat.add_sub_of_le hp₀le
        rw [Submodule.disjoint_def]
        intro c hc₁ hc₂
        let Fset : Finset (ℕ × ℕ) := (Finset.antidiagonal k).filter (fun pq ↦ pq.1 ≠ p₀)
        have hc₂' : c ∈ ⨆ pq : Fset, hodgePiece E M k pq.1.1 := by
          have hle_sup : (⨆ r : ℤ, ⨆ (_ : r ≠ (p₀ : ℤ)), hodgePiece E M k r) ≤
              ⨆ pq : Fset, hodgePiece E M k pq.1.1 := by
            refine iSup₂_le fun r hr ↦ ?_
            by_cases hr' : 0 ≤ r ∧ r ≤ k
            · obtain ⟨r₀, rfl⟩ := Int.eq_ofNat_of_zero_le hr'.1
              have hr₀le : r₀ ≤ k := by omega
              have hmemF : (r₀, k - r₀) ∈ Fset :=
                Finset.mem_filter.mpr ⟨Finset.mem_antidiagonal.mpr (Nat.add_sub_of_le hr₀le),
                  fun heq ↦ hr (congrArg Nat.cast heq)⟩
              exact le_iSup_of_le ⟨(r₀, k - r₀), hmemF⟩ le_rfl
            · have hbot : hodgePiece E M k r = ⊥ := by
                rcases lt_or_ge r 0 with hlt | hge
                · exact hodgePiece_of_neg hlt
                · exact hodgePiece_of_gt (by omega)
              rw [hbot]
              exact bot_le
          exact hle_sup hc₂
        rw [hodgePiece_nat hpq₀] at hc₁
        obtain ⟨_, ⟨x₀, rfl⟩, rfl⟩ := hc₁
        obtain ⟨φ₀, rfl⟩ := bottChernCohomology.mk_surjective p₀ q₀ x₀
        let castCF : ∀ {a b : ℕ} (hab : a + b = k),
            BottChern.closedForms E M ℂ a b →ₗ[ℂ] complexClosedForms 𝓘(ℝ, E) M k :=
          fun {a b} hab ↦
            { toFun α := ⟨LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) M ℂ n)
                hab α.1.1, by
                  subst hab
                  exact (mem_complexClosedForms 𝓘(ℝ, E) _).mpr
                    ((BottChern.mem_closedForms_iff_mextDerivₗ_eq_zero a b α.1).mp α.2)⟩
              map_add' _ _ := Subtype.ext (map_add _ _ _)
              map_smul' r α := Subtype.ext <|
                (LinearEquiv.cast (R := ℂ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) M ℂ n) hab).map_smul
                  r α.1.1 }
        have hcoe_castCF : ∀ {a b : ℕ} (hab : a + b = k) (α : BottChern.closedForms E M ℂ a b),
            (castCF hab α).1 =
              LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) M ℂ n) hab α.1.1 :=
          fun _ _ ↦ rfl
        have hmk_cast : ∀ {a b : ℕ} (hab : a + b = k) (α : BottChern.closedForms E M ℂ a b),
            castEquiv hab
              (bottChernCohomology.toComplexDeRham a b (bottChernCohomology.mk a b α)) =
              mk 𝓘(ℝ, E) k (castCF hab α) := fun {a b} hab α ↦ by
          subst hab
          have hid : castEquiv (E := E) (M := M) (rfl : a + b = a + b) = LinearEquiv.refl ℂ _ := rfl
          rw [hid, LinearEquiv.refl_apply, bottChernCohomology.toComplexDeRham_mk]
          refine congrArg (mk 𝓘(ℝ, E) _) (Subtype.ext ?_)
          rw [BottChern.coe_toComplexClosedForms, hcoe_castCF]
          rfl
        have hexists :
            ∃ ψ : (pq : Fset) → BottChern.closedForms E M ℂ pq.1.1 pq.1.2,
              castEquiv hpq₀
                (bottChernCohomology.toComplexDeRham p₀ q₀ (bottChernCohomology.mk p₀ q₀ φ₀)) =
                mk 𝓘(ℝ, E) k (∑ pq : Fset,
                  castCF (Finset.mem_antidiagonal.mp (Finset.mem_filter.mp pq.2).1) (ψ pq)) := by
          refine Submodule.iSup_induction (fun pq : Fset ↦ hodgePiece E M k pq.1.1)
            (motive := fun d ↦
              ∃ ψ : (pq : Fset) → BottChern.closedForms E M ℂ pq.1.1 pq.1.2,
                d = mk 𝓘(ℝ, E) k (∑ pq : Fset,
                  castCF (Finset.mem_antidiagonal.mp (Finset.mem_filter.mp pq.2).1) (ψ pq)))
            hc₂' ?_ ⟨0, by simp⟩ ?_
          · rintro pq y hy
            have hpq_eq := Finset.mem_antidiagonal.mp (Finset.mem_filter.mp pq.2).1
            rw [hodgePiece_nat hpq_eq] at hy
            obtain ⟨_, ⟨z, rfl⟩, rfl⟩ := hy
            obtain ⟨α, rfl⟩ := bottChernCohomology.mk_surjective pq.1.1 pq.1.2 z
            refine ⟨Pi.single pq α, ?_⟩
            rw [LinearEquiv.coe_toLinearMap, hmk_cast hpq_eq α, Fintype.sum_eq_single pq]
            · simp
            · intro pq' hpq'
              simp [Pi.single_eq_of_ne hpq']
          · rintro y₁ y₂ ⟨ψ₁, rfl⟩ ⟨ψ₂, rfl⟩
            refine ⟨ψ₁ + ψ₂, ?_⟩
            rw [← map_add, ← Finset.sum_add_distrib]
            congr 1
            refine Finset.sum_congr rfl fun pq _ ↦ ?_
            simp [map_add]
        obtain ⟨ψ, hψ⟩ := hexists
        rw [hmk_cast hpq₀ φ₀, ← sub_eq_zero, ← map_sub, mk_eq_zero_iff] at hψ
        set η : SmoothForm 𝓘(ℝ, E) M ℂ k :=
          (castCF hpq₀ φ₀ - ∑ pq : Fset,
            castCF (Finset.mem_antidiagonal.mp (Finset.mem_filter.mp pq.2).1) (ψ pq)).1
        have hproj : (ofComplexManifold E M).typeProjection p₀ q₀ η =
            LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) M ℂ n) hpq₀ φ₀.1.1 := by
          simp only [η, Submodule.coe_sub, Submodule.coe_sum, map_sub, map_sum, hcoe_castCF]
          have hself : (ofComplexManifold E M).typeProjection p₀ q₀
              (LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) M ℂ n) hpq₀ φ₀.1.1) =
              LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) M ℂ n) hpq₀ φ₀.1.1 :=
            ((((ofComplexManifold E M).mem_typeForms p₀ q₀ _).mp
              φ₀.1.2).cast hpq₀).typeProjection_self
          have hother : ∑ pq : Fset,
              (ofComplexManifold E M).typeProjection p₀ q₀
                (LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) M ℂ n)
                  (Finset.mem_antidiagonal.mp (Finset.mem_filter.mp pq.2).1) (ψ pq).1.1) = 0 :=
            Finset.sum_eq_zero fun pq _ ↦
              ((((ofComplexManifold E M).mem_typeForms pq.1.1 pq.1.2 _).mp (ψ pq).1.2).cast
                (Finset.mem_antidiagonal.mp (Finset.mem_filter.mp pq.2).1)).typeProjection_of_ne
                (fun h ↦ (Finset.mem_filter.mp pq.2).2 (Prod.mk.inj h).1.symm)
          rw [hself, hother, sub_zero]
        have hmem_type : LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) M ℂ n)
            hpq₀.symm ((ofComplexManifold E M).typeProjection p₀ q₀ η) ∈
            (ofComplexManifold E M).typeForms (F := ℂ) p₀ q₀ := by
          have hcast_id : ∀ α : SmoothForm 𝓘(ℝ, E) M ℂ (p₀ + q₀),
              LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) M ℂ n) rfl α = α :=
            fun _ ↦ rfl
          rw [hproj, SmoothForm.cast_cast, hcast_id]
          exact φ₀.1.2
        have hbc_exact := hexact p₀ q₀ hpq₀ η hψ hmem_type
        have hφ₀_exact : φ₀.1 ∈ BottChern.exactForms E M ℂ p₀ q₀ := by
          have heq_sub :
              (⟨LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) M ℂ n) hpq₀.symm
                  ((ofComplexManifold E M).typeProjection p₀ q₀ η), hmem_type⟩ :
                (ofComplexManifold E M).typeForms (F := ℂ) p₀ q₀) = φ₀.1 := by
            apply Subtype.ext
            change LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) M ℂ n) hpq₀.symm
              ((ofComplexManifold E M).typeProjection p₀ q₀ η) = φ₀.1.1
            have hcast_id : ∀ α : SmoothForm 𝓘(ℝ, E) M ℂ (p₀ + q₀),
                LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) M ℂ n) rfl α = α :=
              fun _ ↦ rfl
            rw [hproj, SmoothForm.cast_cast, hcast_id]
          exact heq_sub ▸ hbc_exact
        rw [(bottChernCohomology.mk_eq_zero_iff p₀ q₀ φ₀).mpr hφ₀_exact, map_zero, map_zero]
      · have hbot : hodgePiece E M k p = ⊥ := by
          rcases lt_or_ge p 0 with hlt | hge
          · exact hodgePiece_of_neg hlt
          · exact hodgePiece_of_gt (by omega)
        rw [hbot]
        exact disjoint_bot_left
    · rw [eq_top_iff]
      intro c _
      obtain ⟨φ, rfl⟩ := hspan c
      refine Submodule.sum_mem _ fun pq _ ↦ Submodule.mem_iSup_of_mem (pq.1.1 : ℤ) ?_
      rw [hodgePiece_nat (Finset.mem_antidiagonal.mp pq.2)]
      exact ⟨_, ⟨bottChernCohomology.mk pq.1.1 pq.1.2 (φ pq), rfl⟩, rfl⟩

/-- Effective pure weight-`k` Hodge structure on `H^k_dR(M; ℂ)` induced by global degree-`k`
`∂∂bar` decomposition hypotheses. -/
def hodgeStructureOfDdbar (k : ℕ)
    (hexact : ∀ p q (hpq : p + q = k) (η : SmoothForm 𝓘(ℝ, E) M ℂ k),
      η ∈ complexExactForms 𝓘(ℝ, E) M k →
        ∀ hmem : LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) M ℂ n) hpq.symm
            ((ofComplexManifold E M).typeProjection p q η) ∈
            (ofComplexManifold E M).typeForms (F := ℂ) p q,
          (⟨_, hmem⟩ : (ofComplexManifold E M).typeForms (F := ℂ) p q) ∈
            BottChern.exactForms E M ℂ p q)
    (hspan : ∀ c : complexDeRhamCohomology 𝓘(ℝ, E) M k,
      ∃ φ : (pq : Finset.antidiagonal k) → BottChern.closedForms E M ℂ pq.1.1 pq.1.2,
        ∑ pq : Finset.antidiagonal k,
          castEquiv (Finset.mem_antidiagonal.mp pq.2)
            (bottChernCohomology.toComplexDeRham pq.1.1 pq.1.2
              (bottChernCohomology.mk pq.1.1 pq.1.2 (φ pq))) = c) :
    Hodge.HodgeStructureOn (complexDeRhamCohomology 𝓘(ℝ, E) M k)
      (conjugation 𝓘(ℝ, E) M k) k :=
  Hodge.HodgeStructureOn.ofDecomposition (isHodgeDecomposition_hodgePiece k hexact hspan)

@[simp]
theorem hodgeStructureOfDdbar_piece (k : ℕ) (hexact) (hspan) (p : ℤ) :
    (hodgeStructureOfDdbar (E := E) (M := M) k hexact hspan).piece p = hodgePiece E M k p :=
  Hodge.HodgeStructureOn.ofDecomposition_piece _ p

/-- The pure weight-`k` Hodge structure on `complexDeRhamCohomology 𝓘(ℝ, E) M k` is effective. -/
theorem isEffective_hodgeStructureOfDdbar (k : ℕ) (hexact) (hspan) :
    (hodgeStructureOfDdbar (E := E) (M := M) k hexact hspan).IsEffective :=
  (Hodge.HodgeStructureOn.ofDecomposition_isEffective_iff _).mpr fun _ hp ↦ hodgePiece_of_neg hp

end complexDeRhamCohomology

/-- **Odd-weight Hodge parity.** Every pure Hodge structure of odd weight `n` on a
finite-dimensional complex vector space has even complex dimension. -/
theorem Hodge.HodgeStructureOn.even_finrank_of_odd {W : Type*} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] {conjW : Hodge.Conjugation W} {n : ℤ}
    (hs : Hodge.HodgeStructureOn W conjW n) (hn : Odd n) :
    Even (Module.finrank ℂ W) := by
  classical
  rw [← hs.finsum_hodgeNumber_eq_finrank]
  have hfin : (Function.support hs.hodgeNumber).Finite := hs.finite_setOf_hodgeNumber_ne_zero
  let S : Finset ℤ := hfin.toFinset ∪ hfin.toFinset.image (fun p ↦ n - p)
  have hsub : Function.support hs.hodgeNumber ⊆ (S : Set ℤ) := fun p hp ↦
    Finset.mem_coe.mpr (Finset.mem_union_left _ (hfin.mem_toFinset.mpr hp))
  rw [finsum_eq_sum_of_support_subset _ hsub]
  have hmap : ∀ p ∈ S, n - p ∈ S := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp1 | hp2
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp1)
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp2
      simpa only [sub_sub_cancel] using Finset.mem_union_left _ hq
  have hsplit : ∑ p ∈ S, hs.hodgeNumber p =
      (∑ p ∈ S with 2 * p < n, hs.hodgeNumber p) +
        ∑ p ∈ S with ¬ 2 * p < n, hs.hodgeNumber p :=
    (Finset.sum_filter_add_sum_filter_not S (fun p ↦ 2 * p < n) hs.hodgeNumber).symm
  have hbij : (∑ p ∈ S with ¬ 2 * p < n, hs.hodgeNumber p) =
      ∑ p ∈ S with 2 * p < n, hs.hodgeNumber p := by
    refine Finset.sum_bij (fun p _ ↦ n - p) ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨hpS, _⟩ := Finset.mem_filter.mp hp
      obtain ⟨m, rfl⟩ := hn
      exact Finset.mem_filter.mpr ⟨hmap p hpS, by omega⟩
    · intro p₁ _ p₂ _ h
      omega
    · intro q hq
      obtain ⟨hqS, _⟩ := Finset.mem_filter.mp hq
      obtain ⟨m, rfl⟩ := hn
      exact ⟨2 * m + 1 - q, Finset.mem_filter.mpr ⟨hmap q hqS, by omega⟩, by omega⟩
    · intro p _
      exact hs.hodgeNumber_symm p
  rw [hsplit, hbij]
  exact ⟨_, rfl⟩

/-- If `H^k_dR(M; ℂ)` carries a pure Hodge structure of odd weight `k` with respect to its
canonical conjugation and `H^k_dR(M; ℝ)` is finite-dimensional, then the `k`-th Betti number
`dim_ℝ H^k_dR(M; ℝ)` is even. -/
theorem complexDeRhamCohomology.even_finrank_deRhamCohomology_of_odd
    {Eᵣ Hᵣ Mᵣ : Type*} [NormedAddCommGroup Eᵣ] [NormedSpace ℝ Eᵣ] [TopologicalSpace Hᵣ]
    (I : ModelWithCorners ℝ Eᵣ Hᵣ) [TopologicalSpace Mᵣ] [ChartedSpace Hᵣ Mᵣ]
    [IsManifold I 2 Mᵣ] {k : ℕ} [FiniteDimensional ℝ (deRhamCohomology I Mᵣ k)]
    (hs : Hodge.HodgeStructureOn (complexDeRhamCohomology I Mᵣ k) (conjugation I Mᵣ k) k)
    (hk : Odd k) :
    Even (Module.finrank ℝ (deRhamCohomology I Mᵣ k)) := by
  have : FiniteDimensional ℂ (complexDeRhamCohomology I Mᵣ k) :=
    Module.Finite.equiv (complexificationEquiv I (M := Mᵣ) k)
  have heq : Module.finrank ℝ (deRhamCohomology I Mᵣ k) =
      Module.finrank ℂ (complexDeRhamCohomology I Mᵣ k) := by
    rw [← (complexificationEquiv I (M := Mᵣ) k).finrank_eq, Module.finrank_baseChange]
  rw [heq]
  exact hs.even_finrank_of_odd hk.natCast

/-- **Kodaira–Thurston non-Kähler / Hodge obstruction.** Because `b₁(KT) = 3` is odd, the first
complex de Rham cohomology of the compact symplectic Kodaira–Thurston `4`-manifold admits no pure
weight-`1` Hodge structure with respect to its canonical real-structure conjugation. -/
theorem KodairaThurston.isEmpty_hodgeStructureOn_one :
    IsEmpty (Hodge.HodgeStructureOn
      (complexDeRhamCohomology 𝓘(ℝ, KodairaThurston.Cover) KodairaThurston 1)
      (complexDeRhamCohomology.conjugation 𝓘(ℝ, KodairaThurston.Cover) KodairaThurston 1) 1) := by
  refine ⟨fun hs ↦ ?_⟩
  have : FiniteDimensional ℝ (deRhamCohomology 𝓘(ℝ, KodairaThurston.Cover) KodairaThurston 1) :=
    Module.Finite.equiv KodairaThurston.deRhamCohomologyOneEquiv.symm
  have heven := complexDeRhamCohomology.even_finrank_deRhamCohomology_of_odd
    𝓘(ℝ, KodairaThurston.Cover) hs odd_one
  rw [KodairaThurston.finrank_deRhamCohomology_one] at heven
  exact absurd heven (by decide)

end PureHodgeAndParity

end TauCeti
