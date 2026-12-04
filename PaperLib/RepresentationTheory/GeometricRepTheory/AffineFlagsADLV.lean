module

public import PaperLib.AlgebraicGeometry.ParahoricFlag.ExtendedBruhat
public import PaperLib.AlgebraicGeometry.ParahoricFlag.IwahoriParahoric
public import PaperLib.GroupTheory.Coxeter.TitsSystem.DeligneLusztig
public import PaperLib.RepresentationTheory.KottwitzModuli.KottwitzSet
public import PaperLib.RepresentationTheory.ModPGeometricSatake.AffineIwahori
public import PaperLib.RepresentationTheory.ModPGeometricSatake.AffineSchubert
public import PaperLib.RepresentationTheory.ReductiveGroup.BorelParabolicBruhat

import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Affine Flag Ind-Quotients, Kottwitz `\sigma`-Conjugacy, and Affine Deligne–Lusztig Varieties

Building on `PaperLib.RepresentationTheory.ReductiveGroup.BorelParabolicBruhat`,
`PaperLib.RepresentationTheory.ModPGeometricSatake.AffineIwahori`,
`PaperLib.RepresentationTheory.ModPGeometricSatake.AffineSchubert`,
`PaperLib.RepresentationTheory.KottwitzModuli.KottwitzSet`,
`PaperLib.AlgebraicGeometry.ParahoricFlag.IwahoriParahoric`,
`PaperLib.AlgebraicGeometry.ParahoricFlag.ExtendedBruhat`, and
`PaperLib.GroupTheory.Coxeter.TitsSystem.DeligneLusztig`, this module develops the Chevalley affine
flag quotient, general Iwahori/parahoric affine Deligne–Lusztig varieties (ADLVs),
`\sigma`-centralizer symmetry, descent to the Kottwitz set `B(G)`, Kottwitz `\pi_1`-obstruction to
non-emptiness, and Deligne–Lusztig reduction steps under standard Lean axioms:

1. **Chevalley affine flag ind-quotient `\mathrm{Fl}_G(k)` and projection to `\mathrm{Gr}_G(k)`
   (`TauCeti.DynkinType.ChevalleyDatum`)**:
   constant-term evaluation `arcConstCoeffHom : G(k\llbracket X \rrbracket) \to^* G(k)` with
   splitting section `arcConstSectionHom`, loop Iwahori subgroup `loopIwahoriSubgroup`
   (`\mathcal{I}(k) \le L^+G(k)`), affine flag quotient `AffineFlagVariety`
   (`\mathrm{Fl}_G(k) = LG(k) / \mathcal{I}(k)`), surjective `LG(k)`-equivariant fibration
   `affineFlagToGrassmannian : \mathrm{Fl}_G(k) \twoheadrightarrow \mathrm{Gr}_G(k)`, and explicit
   identification `affineFlagBaseFiberEquiv` of the neutral fiber over `1 \cdot L^+G` with the
   classical finite flag variety `G(k) / B(k)`.
2. **Parahoric and extended-affine Deligne–Lusztig varieties `X_C(b)` (`TauCeti.KottwitzSet`)**:
   for any group `G`, parahoric/Iwahori subgroup `P \le G`, and `\sigma : G \to^* G` with
   `\sigma(P) \subseteq P`, the double-coset ADLV `adlvSet P σ hP C b \subseteq G / P` cut out by
   `g^{-1} b \sigma(g) \in C` (`C \in P \backslash G / P`), representative-independence
   `mk_mem_adlvSet_iff`, disjoint partition of `G / P`, left action of
   `J_b = \mathrm{sigmaCentralizer}\,G\,\sigma\,b`, and canonical `\sigma`-conjugation bijection
   `adlvSigmaConjEquiv : X_C(b) \simeq X_C(h b \sigma(h)^{-1})` intertwining
   `sigmaCentralizerConjEquiv`.
3. **Descent to `B(G)` and the Kottwitz `\pi_1(G)_\Gamma` non-emptiness obstruction
   (`TauCeti.KottwitzSet`)**:
   well-defined non-emptiness predicate `IsADLVNonempty` on
   `B(G) = \mathrm{KottwitzSet}\,G\,\sigma`, double-coset Kottwitz projection
   `doubleCosetKottwitzMap`, and the fundamental obstruction theorem
   `adlvSet_eq_empty_of_kottwitz_ne` proving `X_C(b) = \emptyset` whenever
   `\kappa(C) \neq \kappa([b])`, illustrated by a non-degenerate loop coweight dichotomy witness.
4. **Affine Tits-system specialization and Deligne–Lusztig reduction (`TauCeti.TitsSystem`)**:
   exact identification `adlvSet_bruhat_eq_lusztigSet` between `adlvSet` for `P = I` on an affine
   Tits system and `T.lusztigSet`, transporting `sigmaCentralizer` equivariance and the
   Deligne–Lusztig equal-length and length-drop reduction equivalences directly to `X_w(b)`.

## Main declarations

* `TauCeti.DynkinType.ChevalleyDatum.arcConstCoeffHom`,
  `TauCeti.DynkinType.ChevalleyDatum.arcConstSectionHom`,
  `TauCeti.DynkinType.ChevalleyDatum.arcIwahoriSubgroup`,
  `TauCeti.DynkinType.ChevalleyDatum.loopIwahoriSubgroup`,
  `TauCeti.DynkinType.ChevalleyDatum.AffineFlagVariety`,
  `TauCeti.DynkinType.ChevalleyDatum.affineFlagToGrassmannian`,
  `TauCeti.DynkinType.ChevalleyDatum.affineFlagBaseFiberEquiv`
* `TauCeti.KottwitzSet.adlvSet`, `TauCeti.KottwitzSet.smul_mem_adlvSet_of_mem_sigmaCentralizer`,
  `TauCeti.KottwitzSet.adlvSigmaConjEquiv`, `TauCeti.KottwitzSet.IsADLVNonempty`,
  `TauCeti.KottwitzSet.doubleCosetKottwitzMap`,
  `TauCeti.KottwitzSet.adlvSet_eq_empty_of_kottwitz_ne`,
  `TauCeti.KottwitzSet.int_loop_adlv_kottwitz_dichotomy`
* `TauCeti.TitsSystem.bruhatDoubleCoset`,
  `TauCeti.TitsSystem.adlvSet_bruhat_eq_lusztigSet`,
  `TauCeti.TitsSystem.adlvEqualLengthEquiv`
-/

@[expose] public section

open scoped PowerSeries LaurentSeries Pointwise

universe u v

/-! ### 1. Chevalley Affine Flag Ind-Quotient `Fl_G(k)` and Fibration over `Gr_G(k)` -/

namespace TauCeti.DynkinType.ChevalleyDatum

variable {t : TauCeti.DynkinType} {ht : t.Valid} (D : t.ChevalleyDatum ht)
variable (k : Type u) [CommRing k]

/-- Constant-coefficient evaluation homomorphism `G(k\llbracket X \rrbracket) \to^* G(k)` sending
`X \mapsto 0`. -/
noncomputable def arcConstCoeffHom : D.points k⟦X⟧ →* D.points k :=
  (D.pointsPresentation k⟦X⟧).map (D.pointsPresentation k) (PowerSeries.constantCoeff (R := k))

theorem arcConstCoeffHom_def :
    D.arcConstCoeffHom k =
      (D.pointsPresentation k⟦X⟧).map (D.pointsPresentation k)
        (PowerSeries.constantCoeff (R := k)) := rfl

/-- Constant power-series section `G(k) \to^* G(k\llbracket X \rrbracket)` embedding
`k \hookrightarrow k\llbracket X \rrbracket`. -/
noncomputable def arcConstSectionHom : D.points k →* D.points k⟦X⟧ :=
  (D.pointsPresentation k).map (D.pointsPresentation k⟦X⟧) (PowerSeries.C (R := k))

theorem arcConstSectionHom_def :
    D.arcConstSectionHom k =
      (D.pointsPresentation k).map (D.pointsPresentation k⟦X⟧) (PowerSeries.C (R := k)) := rfl

/-- `arcConstCoeffHom` splits `arcConstSectionHom`. -/
@[simp, grind =]
theorem arcConstCoeffHom_comp_section :
    (D.arcConstCoeffHom k).comp (D.arcConstSectionHom k) = MonoidHom.id (D.points k) := by
  rw [arcConstCoeffHom_def, arcConstSectionHom_def,
    ← TauCeti.GeneralLinear.IntegralPointsPresentation.map_comp (Q := D.pointsPresentation k⟦X⟧),
    show (PowerSeries.constantCoeff (R := k)).comp (PowerSeries.C (R := k)) = RingHom.id k from
      RingHom.ext fun _ ↦ PowerSeries.constantCoeff_C _,
    TauCeti.GeneralLinear.IntegralPointsPresentation.map_id]

@[simp, grind =]
theorem arcConstCoeffHom_section_apply (g : D.points k) :
    D.arcConstCoeffHom k (D.arcConstSectionHom k g) = g :=
  DFunLike.congr_fun (D.arcConstCoeffHom_comp_section k) g

/-- Surjectivity of `D.arcConstCoeffHom k : G(k\llbracket X \rrbracket) \twoheadrightarrow G(k)`. -/
theorem arcConstCoeffHom_surjective : Function.Surjective (D.arcConstCoeffHom k) :=
  fun g ↦ ⟨D.arcConstSectionHom k g, D.arcConstCoeffHom_section_apply k g⟩

/-- Preimage Iwahori subgroup `\mathcal{I}_0(k) \le G(k\llbracket X \rrbracket)` of `B(k)` under
`arcConstCoeffHom`. -/
noncomputable def arcIwahoriSubgroup : Subgroup (D.points k⟦X⟧) :=
  (D.borelSubgroup k).comap (D.arcConstCoeffHom k)

@[simp, grind =]
theorem mem_arcIwahoriSubgroup_iff (x : D.points k⟦X⟧) :
    x ∈ D.arcIwahoriSubgroup k ↔ D.arcConstCoeffHom k x ∈ D.borelSubgroup k := Iff.rfl

/-- Loop Iwahori subgroup `\mathcal{I}(k) \le G(k\mathopen{(\!(}X\mathclose{)\!)})`, image of
`arcIwahoriSubgroup` under `D.positiveLoopHom k`. -/
noncomputable def loopIwahoriSubgroup : Subgroup (D.points k⸨X⸩) :=
  (D.arcIwahoriSubgroup k).map (D.positiveLoopHom k)

@[simp, grind =]
theorem mem_loopIwahoriSubgroup_iff (g : D.points k⸨X⸩) :
    g ∈ D.loopIwahoriSubgroup k ↔
      ∃ x : D.points k⟦X⟧, x ∈ D.arcIwahoriSubgroup k ∧ D.positiveLoopHom k x = g := Iff.rfl

/-- Inclusion `\mathcal{I}(k) \le L^+G(k)` of the loop Iwahori subgroup inside the positive loop
subgroup. -/
theorem loopIwahoriSubgroup_le_positiveLoopSubgroup :
    D.loopIwahoriSubgroup k ≤ D.positiveLoopSubgroup k := by
  intro _ hx
  obtain ⟨x, _, rfl⟩ := hx
  exact ⟨x, rfl⟩

private lemma positiveLoopHom_injective : Function.Injective (D.positiveLoopHom k) := by
  intro x y hxy
  have hgl : (((D.pointsPresentation k⟦X⟧).map (D.pointsPresentation k⸨X⸩)
      (HahnSeries.ofPowerSeries ℤ k) x : D.points k⸨X⸩) :
      Matrix.GeneralLinearGroup (Fin D.dim) k⸨X⸩) =
    (((D.pointsPresentation k⟦X⟧).map (D.pointsPresentation k⸨X⸩)
      (HahnSeries.ofPowerSeries ℤ k) y : D.points k⸨X⸩) :
      Matrix.GeneralLinearGroup (Fin D.dim) k⸨X⸩) :=
    congrArg Subtype.val hxy
  rw [TauCeti.GeneralLinear.IntegralPointsPresentation.coe_map,
    TauCeti.GeneralLinear.IntegralPointsPresentation.coe_map] at hgl
  apply Subtype.ext
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  have hij := congrArg (fun M : Matrix.GeneralLinearGroup (Fin D.dim) k⸨X⸩ ↦
    (M : Matrix (Fin D.dim) (Fin D.dim) k⸨X⸩) i j) hgl
  simp only [Matrix.GeneralLinearGroup.map_apply] at hij
  exact HahnSeries.ofPowerSeries_injective hij

@[grind =]
theorem positiveLoopHom_mem_loopIwahoriSubgroup_iff (x : D.points k⟦X⟧) :
    D.positiveLoopHom k x ∈ D.loopIwahoriSubgroup k ↔ x ∈ D.arcIwahoriSubgroup k := by
  rw [mem_loopIwahoriSubgroup_iff]
  exact ⟨fun ⟨y, hy, heq⟩ ↦ D.positiveLoopHom_injective k heq ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩

/-- Set-theoretic **Chevalley affine flag ind-quotient**
`\mathrm{Fl}_G(k) = G(k\mathopen{(\!(}X\mathclose{)\!)}) / \mathcal{I}(k)`. -/
abbrev AffineFlagVariety : Type _ := D.points k⸨X⸩ ⧸ D.loopIwahoriSubgroup k

/-- Canonical `LG(k)`-equivariant fibration `\pi : \mathrm{Fl}_G(k) \to \mathrm{Gr}_G(k)` induced by
`\mathcal{I}(k) \le L^+G(k)`. -/
noncomputable def affineFlagToGrassmannian : D.AffineFlagVariety k → D.AffineGrassmannian k :=
  Subgroup.quotientMapOfLE (D.loopIwahoriSubgroup_le_positiveLoopSubgroup k)

@[simp, grind =]
theorem affineFlagToGrassmannian_mk (g : D.points k⸨X⸩) :
    D.affineFlagToGrassmannian k (g : D.AffineFlagVariety k) = (g : D.AffineGrassmannian k) := rfl

theorem affineFlagToGrassmannian_mk_mul (h g : D.points k⸨X⸩) :
    D.affineFlagToGrassmannian k (QuotientGroup.mk (h * g)) =
      (QuotientGroup.mk (h * g) : D.AffineGrassmannian k) := rfl

/-- Surjectivity of `\pi : \mathrm{Fl}_G(k) \twoheadrightarrow \mathrm{Gr}_G(k)`. -/
theorem affineFlagToGrassmannian_surjective :
    Function.Surjective (D.affineFlagToGrassmannian k) :=
  fun y ↦ Quotient.inductionOn' y fun g ↦ ⟨(g : D.AffineFlagVariety k), rfl⟩

/-- Auxiliary projection on `\mathrm{Fl}_G(k)` agreeing on the positive-loop base fiber with the
reduction modulo `X` into `G(k) / B(k)`. -/
noncomputable def affineFlagBaseToClassical (x : D.AffineFlagVariety k) :
    D.points k ⧸ D.borelSubgroup k := by
  classical
  exact Quotient.liftOn' x
    (fun g ↦
      if hg : g ∈ D.positiveLoopSubgroup k then
        QuotientGroup.mk
          (D.arcConstCoeffHom k ((D.mem_positiveLoopSubgroup_iff k g).mp hg).choose)
      else QuotientGroup.mk 1)
    (fun g₁ g₂ hrel ↦ by
      have hI : g₁⁻¹ * g₂ ∈ D.loopIwahoriSubgroup k := QuotientGroup.leftRel_apply.mp hrel
      have hL : g₁⁻¹ * g₂ ∈ D.positiveLoopSubgroup k :=
        D.loopIwahoriSubgroup_le_positiveLoopSubgroup k hI
      by_cases hg₁ : g₁ ∈ D.positiveLoopSubgroup k
      · have hg₂ : g₂ ∈ D.positiveLoopSubgroup k := by
          simpa using mul_mem hg₁ hL
        rw [dite_eq_left hg₁, dite_eq_left hg₂, QuotientGroup.eq]
        obtain ⟨x, hxB, hxEq⟩ := hI
        set c₁ := ((D.mem_positiveLoopSubgroup_iff k g₁).mp hg₁).choose
        set c₂ := ((D.mem_positiveLoopSubgroup_iff k g₂).mp hg₂).choose
        have hc₁ : D.positiveLoopHom k c₁ = g₁ :=
          ((D.mem_positiveLoopSubgroup_iff k g₁).mp hg₁).choose_spec
        have hc₂ : D.positiveLoopHom k c₂ = g₂ :=
          ((D.mem_positiveLoopSubgroup_iff k g₂).mp hg₂).choose_spec
        have hmul : D.positiveLoopHom k (c₁⁻¹ * c₂) = D.positiveLoopHom k x := by
          rw [map_mul, map_inv, hc₁, hc₂, hxEq]
        have hx_eq := D.positiveLoopHom_injective k hmul
        rw [← map_inv, ← map_mul, hx_eq]
        exact hxB
      · have hg₂ : g₂ ∉ D.positiveLoopSubgroup k := fun hg₂ ↦
          hg₁ (by simpa using mul_mem hg₂ (inv_mem hL))
        rw [dite_eq_right hg₁, dite_eq_right hg₂])

/-- On any positive loop `g \in L^+G(k)`, `affineFlagBaseToClassical` evaluates the modulo-`X`
constant term of `g` in `G(k) / B(k)`. -/
theorem affineFlagBaseToClassical_mk_of_mem {g : D.points k⸨X⸩}
    (hg : g ∈ D.positiveLoopSubgroup k) :
    D.affineFlagBaseToClassical k (g : D.AffineFlagVariety k) =
      QuotientGroup.mk
        (D.arcConstCoeffHom k ((D.mem_positiveLoopSubgroup_iff k g).mp hg).choose) := by
  classical
  change (if hy : g ∈ D.positiveLoopSubgroup k then
      QuotientGroup.mk
        (D.arcConstCoeffHom k ((D.mem_positiveLoopSubgroup_iff k g).mp hy).choose)
    else QuotientGroup.mk 1) = _
  exact dite_eq_left hg

/-- **Base-Fiber Identification of `\mathrm{Fl}_G(k) \to \mathrm{Gr}_G(k)`**: the fiber of
`affineFlagToGrassmannian` over the origin basepoint `0(X) L^+G = 1 \cdot L^+G` is canonically in
bijection with the classical flag variety `G(k) / B(k)`. -/
noncomputable def affineFlagBaseFiberEquiv :
    {x : D.AffineFlagVariety k // D.affineFlagToGrassmannian k x = D.loopBasepoint k 0} ≃
      (D.points k ⧸ D.borelSubgroup k) where
  toFun p := D.affineFlagBaseToClassical k p.1
  invFun c := Quotient.liftOn' c
    (fun g ↦ ⟨QuotientGroup.mk (D.positiveLoopHom k (D.arcConstSectionHom k g)), by
      rw [affineFlagToGrassmannian_mk, loopBasepoint_zero, QuotientGroup.eq, mul_one, inv_mem_iff,
        D.mem_positiveLoopSubgroup_iff]
      exact ⟨D.arcConstSectionHom k g, rfl⟩⟩)
    (fun g₁ g₂ hrel ↦ Subtype.ext <| QuotientGroup.eq.mpr <| by
      have hB : g₁⁻¹ * g₂ ∈ D.borelSubgroup k := QuotientGroup.leftRel_apply.mp hrel
      rw [← map_inv, ← map_mul, ← map_inv, ← map_mul, positiveLoopHom_mem_loopIwahoriSubgroup_iff,
        mem_arcIwahoriSubgroup_iff, arcConstCoeffHom_section_apply]
      exact hB)
  left_inv p := by
    rcases p with ⟨x, hx⟩
    refine Subtype.ext (Quotient.inductionOn' x (fun g hg ↦ ?_) hx)
    have hg_mem : g ∈ D.positiveLoopSubgroup k := by
      rw [affineFlagToGrassmannian_mk, loopBasepoint_zero, QuotientGroup.eq, mul_one,
        inv_mem_iff] at hg
      exact hg
    set c := ((D.mem_positiveLoopSubgroup_iff k g).mp hg_mem).choose
    have hc : D.positiveLoopHom k c = g :=
      ((D.mem_positiveLoopSubgroup_iff k g).mp hg_mem).choose_spec
    dsimp only
    rw [D.affineFlagBaseToClassical_mk_of_mem k hg_mem]
    change QuotientGroup.mk
        (D.positiveLoopHom k (D.arcConstSectionHom k (D.arcConstCoeffHom k c))) =
      QuotientGroup.mk g
    rw [QuotientGroup.eq, ← hc, ← map_inv, ← map_mul,
      positiveLoopHom_mem_loopIwahoriSubgroup_iff, mem_arcIwahoriSubgroup_iff, map_mul, map_inv,
      arcConstCoeffHom_section_apply, inv_mul_cancel]
    exact one_mem _
  right_inv c := Quotient.inductionOn' c fun g ↦ by
    have hg : D.positiveLoopHom k (D.arcConstSectionHom k g) ∈ D.positiveLoopSubgroup k :=
      (D.mem_positiveLoopSubgroup_iff k _).mpr ⟨D.arcConstSectionHom k g, rfl⟩
    change D.affineFlagBaseToClassical k
        (D.positiveLoopHom k (D.arcConstSectionHom k g) : D.AffineFlagVariety k) =
      QuotientGroup.mk g
    rw [D.affineFlagBaseToClassical_mk_of_mem k hg,
      D.positiveLoopHom_injective k ((D.mem_positiveLoopSubgroup_iff k _).mp hg).choose_spec,
      D.arcConstCoeffHom_section_apply k g]

@[simp, grind =]
theorem affineFlagBaseFiberEquiv_symm_mk (g : D.points k) :
    ((D.affineFlagBaseFiberEquiv k).symm (g : D.points k ⧸ D.borelSubgroup k)).1 =
      QuotientGroup.mk (D.positiveLoopHom k (D.arcConstSectionHom k g)) := rfl

end TauCeti.DynkinType.ChevalleyDatum

/-! ### 2. Parahoric/Iwahori ADLVs `X_C(b)`, `J_b`-Action, `B(G)` Descent, and `π₁` Obstruction -/

namespace TauCeti.KottwitzSet

section GeneralDoubleCosetADLV

variable {G : Type u} [Group G]

/-- The **parahoric / extended-affine Deligne–Lusztig locus**
`X_C(b) = \{gP \in G / P \mid P (g^{-1} b \sigma(g)) P = C\}` attached to a `\sigma`-stable
subgroup `P \le G` (`\sigma(P) \subseteq P`), a double coset `C \in P \backslash G / P`, and an
element `b \in G`. -/
def adlvSet (P : Subgroup G) (σ : G →* G) (hP : P.map σ ≤ P)
    (C : DoubleCoset.Quotient (P : Set G) P) (b : G) : Set (G ⧸ P) :=
  {x | Quotient.liftOn' x (fun g ↦ DoubleCoset.mk P P (g⁻¹ * b * σ g) = C) fun g₁ g₂ hrel ↦
    propext <| by
      have hp : g₁⁻¹ * g₂ ∈ P := QuotientGroup.leftRel_apply.mp hrel
      have hg₂ : g₂ = g₁ * (g₁⁻¹ * g₂) := (mul_inv_cancel_left g₁ g₂).symm
      have hcoset : DoubleCoset.mk P P (g₂⁻¹ * b * σ g₂) =
          DoubleCoset.mk P P (g₁⁻¹ * b * σ g₁) := by
        rw [DoubleCoset.eq]
        refine ⟨g₁⁻¹ * g₂, hp, (σ (g₁⁻¹ * g₂))⁻¹, inv_mem (hP ⟨g₁⁻¹ * g₂, hp, rfl⟩), ?_⟩
        conv_rhs => rw [hg₂]
        simp only [mul_inv_rev, inv_inv, map_mul, map_inv]
        group
      rw [hcoset]}

theorem adlvSet_def (P : Subgroup G) (σ : G →* G) (hP : P.map σ ≤ P)
    (C : DoubleCoset.Quotient (P : Set G) P) (b g : G) :
    ((g : G ⧸ P) ∈ adlvSet P σ hP C b) = (DoubleCoset.mk P P (g⁻¹ * b * σ g) = C) := rfl

/-- Representative-independent coset criterion for `adlvSet`:
`gP \in X_C(b) \iff [g^{-1} b \sigma(g)]_{P \backslash G / P} = C`. -/
@[simp, grind =]
theorem mk_mem_adlvSet_iff (P : Subgroup G) (σ : G →* G) (hP : P.map σ ≤ P)
    (C : DoubleCoset.Quotient (P : Set G) P) (b g : G) :
    (g : G ⧸ P) ∈ adlvSet P σ hP C b ↔ DoubleCoset.mk P P (g⁻¹ * b * σ g) = C := Iff.rfl

/-- Distinct double cosets cut out disjoint affine Deligne–Lusztig loci. -/
theorem pairwise_disjoint_adlvSet (P : Subgroup G) (σ : G →* G) (hP : P.map σ ≤ P) (b : G) :
    Pairwise (Function.onFun Disjoint fun C ↦ adlvSet P σ hP C b) :=
  fun _ _ hne ↦ Set.disjoint_left.mpr fun x ↦
    Quotient.inductionOn' x fun g ↦ by
      rw [mk_mem_adlvSet_iff, mk_mem_adlvSet_iff]
      exact fun h₁ h₂ ↦ hne (h₁.symm.trans h₂)

/-- The affine Deligne–Lusztig loci `\{X_C(b)\}_{C \in P \backslash G / P}` partition `G / P`. -/
theorem iUnion_adlvSet_eq_univ (P : Subgroup G) (σ : G →* G) (hP : P.map σ ≤ P) (b : G) :
    (⋃ C : DoubleCoset.Quotient (P : Set G) P, adlvSet P σ hP C b) = Set.univ :=
  Set.eq_univ_of_forall fun x ↦
    Quotient.inductionOn' x fun g ↦ Set.mem_iUnion.mpr ⟨DoubleCoset.mk P P (g⁻¹ * b * σ g), rfl⟩

/-- Left translation by any `j \in J_b = \mathrm{sigmaCentralizer}\,G\,\sigma\,b` preserves
`X_C(b)`. -/
theorem smul_mem_adlvSet_of_mem_sigmaCentralizer (P : Subgroup G) (σ : G →* G) (hP : P.map σ ≤ P)
    {C : DoubleCoset.Quotient (P : Set G) P}
    {b j : G} (hj : j ∈ sigmaCentralizer G σ b) {x : G ⧸ P}
    (hx : x ∈ adlvSet P σ hP C b) :
    j • x ∈ adlvSet P σ hP C b := by
  refine Quotient.inductionOn' x (fun g hg ↦ ?_) hx
  change ((j * g : G) : G ⧸ P) ∈ adlvSet P σ hP C b
  rw [mk_mem_adlvSet_iff] at hg ⊢
  have hjb : j⁻¹ * b * σ j = b := by
    have hmul := (mem_sigmaCentralizer_iff_mul_eq b j).mp hj
    calc
      j⁻¹ * b * σ j = j⁻¹ * (b * σ j) := by group
      _ = j⁻¹ * (j * b) := by rw [← hmul]
      _ = b := by group
  have hrew : (j * g)⁻¹ * b * σ (j * g) = g⁻¹ * (j⁻¹ * b * σ j) * σ g := by
    rw [map_mul]; group
  rwa [hrew, hjb]

/-- **Canonical `\sigma`-Conjugation Bijection**
`X_C(b) \xrightarrow{\sim} X_C(h b \sigma(h)^{-1})`: left multiplication by `h \in G` identifies
`X_C(b)` with `X_C(\mathrm{sigmaConj}\,G\,\sigma\,h\,b)`. -/
def adlvSigmaConjEquiv (P : Subgroup G) (σ : G →* G) (hP : P.map σ ≤ P)
    (C : DoubleCoset.Quotient (P : Set G) P) (h b : G) :
    adlvSet P σ hP C b ≃ adlvSet P σ hP C (sigmaConj G σ h b) where
  toFun x := ⟨h • x.1, by
    rcases x with ⟨x, hx⟩
    refine Quotient.inductionOn' x (fun g hg ↦ ?_) hx
    change ((h * g : G) : G ⧸ P) ∈ adlvSet P σ hP C (sigmaConj G σ h b)
    rw [mk_mem_adlvSet_iff] at hg ⊢
    have hrew : (h * g)⁻¹ * sigmaConj G σ h b * σ (h * g) = g⁻¹ * b * σ g := by
      rw [sigmaConj_def, map_mul]; group
    rwa [hrew]⟩
  invFun y := ⟨h⁻¹ • y.1, by
    rcases y with ⟨y, hy⟩
    refine Quotient.inductionOn' y (fun g hg ↦ ?_) hy
    change ((h⁻¹ * g : G) : G ⧸ P) ∈ adlvSet P σ hP C b
    rw [mk_mem_adlvSet_iff] at hg ⊢
    have hrew : (h⁻¹ * g)⁻¹ * b * σ (h⁻¹ * g) = g⁻¹ * sigmaConj G σ h b * σ g := by
      rw [sigmaConj_def, map_mul, map_inv]; group
    rwa [hrew]⟩
  left_inv x := Subtype.ext (inv_smul_smul h x.1)
  right_inv y := Subtype.ext (smul_inv_smul h y.1)

@[simp, grind =]
theorem coe_adlvSigmaConjEquiv (P : Subgroup G) (σ : G →* G) (hP : P.map σ ≤ P)
    (C : DoubleCoset.Quotient (P : Set G) P) (h b : G)
    (x : adlvSet P σ hP C b) :
    (adlvSigmaConjEquiv P σ hP C h b x : G ⧸ P) = h • (x : G ⧸ P) := rfl

/-- `adlvSigmaConjEquiv` intertwines the `\sigma`-centralizer actions via
`sigmaCentralizerConjEquiv h b`. -/
theorem adlvSigmaConjEquiv_smul (P : Subgroup G) (σ : G →* G) (hP : P.map σ ≤ P)
    (C : DoubleCoset.Quotient (P : Set G) P) (h b : G)
    (j : sigmaCentralizer G σ b) (x : adlvSet P σ hP C b) :
    (adlvSigmaConjEquiv P σ hP C h b
        ⟨(j : G) • x.1, smul_mem_adlvSet_of_mem_sigmaCentralizer P σ hP j.2 x.2⟩ : G ⧸ P) =
      (sigmaCentralizerConjEquiv h b j : G) •
        (adlvSigmaConjEquiv P σ hP C h b x : G ⧸ P) := by
  change h • ((j : G) • x.1) = (h * (j : G) * h⁻¹) • (h • x.1)
  rw [smul_smul, smul_smul]
  congr 1
  group

/-- Well-defined **ADLV non-emptiness predicate on the Kottwitz set `B(G)`**: `[b] \in B(G)` lies
in the non-emptiness locus for `C` iff `X_C(b) \neq \emptyset`. -/
def IsADLVNonempty (P : Subgroup G) (σ : G →* G) (hP : P.map σ ≤ P)
    (C : DoubleCoset.Quotient (P : Set G) P) : KottwitzSet G σ → Prop :=
  Quotient.lift (fun b ↦ (adlvSet P σ hP C b).Nonempty) fun b₁ b₂ ⟨h, hh⟩ ↦
    propext <| by
      subst hh
      exact ⟨fun ⟨x, hx⟩ ↦ ⟨(adlvSigmaConjEquiv P σ hP C h b₁ ⟨x, hx⟩).1,
          (adlvSigmaConjEquiv P σ hP C h b₁ ⟨x, hx⟩).2⟩,
        fun ⟨y, hy⟩ ↦ ⟨((adlvSigmaConjEquiv P σ hP C h b₁).symm ⟨y, hy⟩).1,
          ((adlvSigmaConjEquiv P σ hP C h b₁).symm ⟨y, hy⟩).2⟩⟩

@[simp, grind =]
theorem isADLVNonempty_mk_iff (P : Subgroup G) (σ : G →* G) (hP : P.map σ ≤ P)
    (C : DoubleCoset.Quotient (P : Set G) P) (b : G) :
    IsADLVNonempty P σ hP C (mk b) ↔ (adlvSet P σ hP C b).Nonempty := Iff.rfl

/-- Descent of a `P`-trivial homomorphism `\kappa : G \to^* A` into an abelian group `A`
(`\pi_1(G)_\Gamma`) to double cosets `P \backslash G / P \to A`. -/
def doubleCosetKottwitzMap (P : Subgroup G) {A : Type*} [CommGroup A] (κ : G →* A)
    (hκP : P ≤ κ.ker) (C : DoubleCoset.Quotient (P : Set G) P) : A :=
  Quotient.liftOn' C κ fun g₁ g₂ hrel ↦ by
    obtain ⟨p₁, hp₁, p₂, hp₂, hEq⟩ := DoubleCoset.eq.mp (Quotient.sound hrel)
    rw [hEq, map_mul, map_mul, hκP hp₁, hκP hp₂, one_mul, mul_one]

@[simp, grind =]
theorem doubleCosetKottwitzMap_mk (P : Subgroup G) {A : Type*} [CommGroup A] (κ : G →* A)
    (hκP : P ≤ κ.ker) (g : G) :
    doubleCosetKottwitzMap P κ hκP (DoubleCoset.mk P P g) = κ g := rfl

/-- **Kottwitz Invariant Equality for Nonempty ADLVs**: if `X_C(b)` is nonempty, then for any
`\sigma`-invariant Kottwitz homomorphism `\kappa : G \to^* A` into a commutative group `A`
annihilating `P`, `\kappa(C) = \kappa([b])`. -/
theorem kottwitz_eq_of_nonempty_adlvSet (P : Subgroup G) (σ : G →* G) (hP : P.map σ ≤ P)
    {A : Type*} [CommGroup A] (κ : G →* A)
    (hκP : P ≤ κ.ker) (hκσ : ∀ g : G, κ (σ g) = κ g)
    {C : DoubleCoset.Quotient (P : Set G) P} {b : G}
    (hne : (adlvSet P σ hP C b).Nonempty) :
    doubleCosetKottwitzMap P κ hκP C = kottwitzInvariant κ hκσ (mk b) := by
  obtain ⟨x, hx⟩ := hne
  refine Quotient.inductionOn' x (fun g hg ↦ ?_) hx
  rw [mk_mem_adlvSet_iff] at hg
  rw [← hg, doubleCosetKottwitzMap_mk, kottwitzInvariant_mk, map_mul, map_mul, map_inv, hκσ g,
    mul_right_comm, inv_mul_cancel, one_mul]

/-- **Kottwitz Obstruction to ADLV Non-Emptiness**: whenever `\kappa(C) \neq \kappa([b])`, the
affine Deligne–Lusztig locus `X_C(b)` is empty. -/
theorem adlvSet_eq_empty_of_kottwitz_ne (P : Subgroup G) (σ : G →* G) (hP : P.map σ ≤ P)
    {A : Type*} [CommGroup A] (κ : G →* A)
    (hκP : P ≤ κ.ker) (hκσ : ∀ g : G, κ (σ g) = κ g)
    {C : DoubleCoset.Quotient (P : Set G) P} {b : G}
    (hne : doubleCosetKottwitzMap P κ hκP C ≠ kottwitzInvariant κ hκσ (mk b)) :
    adlvSet P σ hP C b = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦
    hne (kottwitz_eq_of_nonempty_adlvSet P σ hP κ hκP hκσ ⟨x, hx⟩)

/-- **Concrete Loop Coweight ADLV Dichotomy Witness**: on the discrete loop coweight group
`G = \mathrm{Multiplicative}\,\mathbb{Z}` with `P = \bot` and `\sigma = \mathrm{id}`, the ADLV
`X_{\mu}(b)` is nonempty at `b = \mu` and empty whenever `b \neq \mu` by Kottwitz obstruction. -/
theorem int_loop_adlv_kottwitz_dichotomy (μ b : Multiplicative ℤ) :
    let P : Subgroup (Multiplicative ℤ) := ⊥
    let σ := MonoidHom.id (Multiplicative ℤ)
    let hP : P.map σ ≤ P := by simp [P, σ]
    (adlvSet P σ hP (DoubleCoset.mk P P μ) μ).Nonempty ∧
      (μ ≠ b → adlvSet P σ hP (DoubleCoset.mk P P μ) b = ∅) := by
  intro P σ hP
  refine ⟨⟨((1 : Multiplicative ℤ) : Multiplicative ℤ ⧸ P), ?_⟩, fun hne ↦ ?_⟩
  · rw [mk_mem_adlvSet_iff]
    simp [σ]
  · exact adlvSet_eq_empty_of_kottwitz_ne P σ hP (MonoidHom.id (Multiplicative ℤ))
      (by simp [P]) (fun _ ↦ rfl) hne

end GeneralDoubleCosetADLV

end TauCeti.KottwitzSet

/-! ### 3. Affine Tits-System Specialization and Deligne–Lusztig Reduction -/

namespace TauCeti.TitsSystem

section AffineTitsADLV

variable {G : Type u} [Group G] (T : TitsSystem G) (δ : G ≃* G)
  (hB : T.subgroupB.map δ.toMonoidHom = T.subgroupB)
  (hN : T.subgroupN.map δ.toMonoidHom = T.subgroupN)

/-- Canonical map `W \to B \backslash G / B` sending a Weyl element `w = \bar{n}` to the Bruhat
double coset `B n B`. -/
def bruhatDoubleCoset (w : T.WeylGroup) :
    DoubleCoset.Quotient (T.subgroupB : Set G) T.subgroupB :=
  Quotient.liftOn' w (fun n : T.subgroupN ↦ DoubleCoset.mk T.subgroupB T.subgroupB (n : G))
    fun n₁ n₂ hrel ↦ by
      have ht : n₁⁻¹ * n₂ ∈ T.intersection := QuotientGroup.leftRel_apply.mp hrel
      have hb : (n₁ : G)⁻¹ * (n₂ : G) ∈ T.subgroupB := ht
      rw [DoubleCoset.eq]
      exact ⟨1, one_mem _, (n₁ : G)⁻¹ * (n₂ : G), hb, by group⟩

@[simp, grind =]
theorem bruhatDoubleCoset_mk (n : T.subgroupN) :
    T.bruhatDoubleCoset (QuotientGroup.mk n) =
      DoubleCoset.mk T.subgroupB T.subgroupB (n : G) := rfl

/-- Membership in `T.bruhatCell w` is equivalent to double-coset equality with
`T.bruhatDoubleCoset w`. -/
theorem mem_bruhatCell_iff_doubleCoset_eq (g : G) (w : T.WeylGroup) :
    g ∈ T.bruhatCell w ↔
      DoubleCoset.mk T.subgroupB T.subgroupB g = T.bruhatDoubleCoset w := by
  refine Quotient.inductionOn' w fun n ↦ ?_
  change g ∈ T.bruhatCell (QuotientGroup.mk n) ↔
    DoubleCoset.mk T.subgroupB T.subgroupB g = DoubleCoset.mk T.subgroupB T.subgroupB (n : G)
  rw [T.bruhatCell_mk, DoubleCoset.eq, DoubleCoset.mem_doubleCoset]
  refine ⟨fun ⟨b₁, hb₁, b₂, hb₂, hg⟩ ↦ ⟨b₁⁻¹, inv_mem hb₁, b₂⁻¹, inv_mem hb₂, by rw [hg]; group⟩,
    fun ⟨b₁, hb₁, b₂, hb₂, hn⟩ ↦ ⟨b₁⁻¹, inv_mem hb₁, b₂⁻¹, inv_mem hb₂, by rw [hn]; group⟩⟩

/-- **Identification of Double-Coset ADLVs with Tits-System Lusztig Sets**: for `P = T.subgroupB`
and `C = T.bruhatDoubleCoset w`, `KottwitzSet.adlvSet` coincides with `T.lusztigSet δ hB b w`. -/
theorem adlvSet_bruhat_eq_lusztigSet (b : G) (w : T.WeylGroup) :
    TauCeti.KottwitzSet.adlvSet T.subgroupB δ.toMonoidHom hB.le (T.bruhatDoubleCoset w) b =
      PaperLib.TitsSystem.lusztigSet T δ hB b w := by
  ext x
  refine Quotient.inductionOn' x fun g ↦ ?_
  rw [TauCeti.KottwitzSet.mk_mem_adlvSet_iff, PaperLib.TitsSystem.mk_mem_lusztigSet_iff T,
    T.mem_bruhatCell_iff_doubleCoset_eq]
  rfl

/-- **Deligne–Lusztig Equal-Length Reduction on ADLVs**: for a diagram permutation `\sigma`
induced by `\delta` on simple reflections `s \in S_{\mathrm{aff}}`, whenever `\ell(s w \sigma(s)) =
\ell(w)`, `X_w(b)` and `X_{s w \sigma(s)}(b)` are canonically in `J_b`-equivariant bijection. -/
noncomputable def adlvEqualLengthEquiv (σ : Equiv.Perm T.simple)
    (hσ : ∀ s : T.simple,
      PaperLib.TitsSystem.weylAut T δ hB hN (T.coxeterSystem.simple s) =
        T.coxeterSystem.simple (σ s))
    (b : G) (s : T.simple) (w : T.WeylGroup)
    (heq : T.coxeterSystem.length (T.coxeterSystem.simple s * w * T.coxeterSystem.simple (σ s)) =
      T.coxeterSystem.length w) :
    TauCeti.KottwitzSet.adlvSet T.subgroupB δ.toMonoidHom hB.le (T.bruhatDoubleCoset w) b ≃
      TauCeti.KottwitzSet.adlvSet T.subgroupB δ.toMonoidHom hB.le
        (T.bruhatDoubleCoset (T.coxeterSystem.simple s * w * T.coxeterSystem.simple (σ s))) b :=
  (Equiv.subtypeEquivRight fun x ↦ by rw [T.adlvSet_bruhat_eq_lusztigSet δ hB b w]).trans
    ((PaperLib.TitsSystem.dlEqualLengthEquiv T δ hB hN σ hσ b s w heq).trans
      (Equiv.subtypeEquivRight fun x ↦ by
        rw [T.adlvSet_bruhat_eq_lusztigSet δ hB b
          (T.coxeterSystem.simple s * w * T.coxeterSystem.simple (σ s))]))

end AffineTitsADLV

end TauCeti.TitsSystem
