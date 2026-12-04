module

public import PaperLib.Meta.Megatheorem
public import PaperLib.RepresentationTheory.ModPGeometricSatake.LocalSatake
public import PaperLib.RepresentationTheory.ModPGeometricSatake.Singularities
public import Mathlib.Algebra.Module.Torsion.Free
public import Mathlib.AlgebraicGeometry.Group.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.Topology.KrullDimension
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Geck.Basic
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.SimplyConnected
public import TauCeti.AlgebraicGeometry.Morphisms.UniversalHomeomorphism
public import TauCeti.LinearAlgebra.RootSystem.Positive

import Mathlib.Data.ZMod.QuotientRing
import Mathlib.LinearAlgebra.Matrix.Nonsingular
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.CohenMacaulay

/-!
# Affine Schubert Rationality, Demazure Splitting, and `z`-Extension Bijections

Part 1 of the modular geometric Satake affine Schubert geometry pillar on canonical `Mathlib`,
`TauCeti`, and `PaperLib` carriers:
1. Under standard Lean axioms, derived fundamental groups (`Finite D.DerivedFundamentalGroup`),
   loop groups, affine
   Grassmannian, Schubert & convolution Schubert subsets, `2ρ`-pairing, jet homomorphisms, loop
   stabilizers, constructive Zhu untwisting, and `z`-extension component-bijection transfer.
2. Rigidly anchored `megatheorem`s `AlgebraicGeometry.faltingsPappasRapoport_affineSchubert` and
   `AlgebraicGeometry.hamacherViehmann_zExtension_affineGrassmannian`, `@[megatheorem_corollary]`
   consequences, and (under standard Lean axioms) base-case witnesses & sharpness counterexamples.
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory TauCeti.AlgebraicGeometry
open scoped PowerSeries LaurentSeries Polynomial

/-! ### 1. standard Lean axioms Fundamental Groups, Loop Groups, Schubert Subsets, and Zhu
Untwisting -/

namespace RootPairing
variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]

/-- The algebraic fundamental group `π₁(G_der) = N ⧸ Q^∨` of an integral root pairing. -/
abbrev DerivedFundamentalGroup (P : RootPairing ι ℤ M N) : Type _ :=
  N ⧸ Submodule.span ℤ (Set.range P.coroot)

/-- Predicate asserting that the derived group of `P` is simply connected (`π₁(G_der) = 0`). -/
def IsSimplyConnectedDerived (P : RootPairing ι ℤ M N) : Prop :=
  Subsingleton P.DerivedFundamentalGroup

@[simp, grind =]
theorem isSimplyConnectedDerived_iff (P : RootPairing ι ℤ M N) :
    P.IsSimplyConnectedDerived ↔ Subsingleton P.DerivedFundamentalGroup := Iff.rfl

/-- `P` has simply connected derived group iff its coroots span `N`. -/
theorem isSimplyConnectedDerived_iff_span_coroot_eq_top (P : RootPairing ι ℤ M N) :
    P.IsSimplyConnectedDerived ↔ Submodule.span ℤ (Set.range P.coroot) = ⊤ :=
  Submodule.Quotient.subsingleton_iff

/-- Any nonempty subsingleton type has `Nat.card G = 1`, hence no prime divides `Nat.card G`. -/
theorem not_dvd_natCard_of_subsingleton {G : Type*} [Subsingleton G] [Nonempty G]
    {p : ℕ} (hp : p.Prime) : Nat.card G = 1 ∧ ¬ p ∣ Nat.card G :=
  have h1 : Nat.card G = 1 := Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩
  ⟨h1, h1 ▸ hp.not_dvd_one⟩

/-- When `P.IsSimplyConnectedDerived`, no prime divides `Nat.card P.DerivedFundamentalGroup`. -/
theorem not_dvd_natCard_derivedFundamentalGroup (P : RootPairing ι ℤ M N)
    {p : ℕ} (hp : p.Prime) (hSC : P.IsSimplyConnectedDerived) :
    ¬ p ∣ Nat.card P.DerivedFundamentalGroup := by
  have : Subsingleton P.DerivedFundamentalGroup := hSC
  exact (not_dvd_natCard_of_subsingleton hp).2

end RootPairing

namespace QuotientGroup
variable {G G' : Type*} [Group G] [Group G']

private theorem mem_orbit_self_quotient (K : Subgroup G) (x : G ⧸ K) :
    x ∈ MulAction.orbit K x := MulAction.mem_orbit_self x

private theorem smul_mem_orbit_quotient (K : Subgroup G) (h : K) {x y : G ⧸ K}
    (hx : x ∈ MulAction.orbit K y) : h • x ∈ MulAction.orbit K y :=
  let ⟨h', hh'⟩ := hx; ⟨h * h', hh' ▸ mul_smul h h' y⟩

private theorem smul_inv_smul_quotient (K : Subgroup G) (k : K) (x : G ⧸ K) :
    k • (k⁻¹ • x) = x := by rw [← mul_smul, mul_inv_cancel, one_smul]

/-- Equivalence relation `(g₁, g₂) ≈ (g₁ * k₁, k₁⁻¹ * g₂ * k₂)` defining `G ×[K] (G ⧸ K)`. -/
def convolutionSetoid (K : Subgroup G) : Setoid (G × G) where
  r a b := ∃ k₁ ∈ K, ∃ k₂ ∈ K, b.1 = a.1 * k₁ ∧ b.2 = k₁⁻¹ * a.2 * k₂
  iseqv :=
    ⟨fun _ ↦ ⟨1, K.one_mem, 1, K.one_mem, by simp, by simp⟩,
     fun ⟨k₁, hk₁, k₂, hk₂, h1, h2⟩ ↦
       ⟨k₁⁻¹, K.inv_mem hk₁, k₂⁻¹, K.inv_mem hk₂, by rw [h1, mul_inv_cancel_right],
        by rw [h2, inv_inv, mul_assoc, mul_inv_cancel_right, mul_inv_cancel_left]⟩,
     fun ⟨k₁, hk₁, k₂, hk₂, h1, h2⟩ ⟨l₁, hl₁, l₂, hl₂, h3, h4⟩ ↦
       ⟨k₁ * l₁, K.mul_mem hk₁ hl₁, k₂ * l₂, K.mul_mem hk₂ hl₂,
        by rw [h3, h1, mul_assoc], by rw [h4, h2, mul_inv_rev]; group⟩⟩

/-- Canonical 2-fold twisted convolution quotient `G ×[K] (G ⧸ K)`. -/
abbrev ConvolutionQuotient (K : Subgroup G) : Type _ := Quotient (convolutionSetoid K)

/-- Quotient constructor `G × G → ConvolutionQuotient K`. -/
abbrev convolutionMk (K : Subgroup G) (g₁ g₂ : G) : ConvolutionQuotient K :=
  Quotient.mk (convolutionSetoid K) (g₁, g₂)

/-- **Constructive Zhu untwisting** `G ×[K] (G ⧸ K) ≃ (G ⧸ K) × (G ⧸ K)`. -/
def convolutionUntwistEquiv (K : Subgroup G) :
    ConvolutionQuotient K ≃ (G ⧸ K) × (G ⧸ K) where
  toFun := Quotient.lift (fun p ↦ (QuotientGroup.mk p.1, QuotientGroup.mk (p.1 * p.2)))
    fun a _ ⟨k₁, hk₁, k₂, hk₂, h1, h2⟩ ↦ Prod.ext
      (QuotientGroup.eq.mpr (by rw [h1, inv_mul_cancel_left]; exact hk₁))
      (QuotientGroup.eq.mpr (by
        rw [h1, h2]
        have hc : (a.1 * a.2)⁻¹ * (a.1 * k₁ * (k₁⁻¹ * a.2 * k₂)) = k₂ := by group
        exact hc.symm ▸ hk₂))
  invFun p := Quotient.liftOn₂ p.1 p.2 (fun g₁ h ↦ convolutionMk K g₁ (g₁⁻¹ * h))
    fun g₁ h g₁' h' hg₁ hh ↦ Quotient.sound
      ⟨g₁⁻¹ * g₁', QuotientGroup.leftRel_apply.mp hg₁, h⁻¹ * h',
        QuotientGroup.leftRel_apply.mp hh, by group, by group⟩
  left_inv z := Quotient.inductionOn z fun ⟨g₁, g₂⟩ ↦ by
    change convolutionMk K g₁ (g₁⁻¹ * (g₁ * g₂)) = convolutionMk K g₁ g₂
    rw [inv_mul_cancel_left]
  right_inv := fun ⟨x₁, x₂⟩ ↦ Quotient.inductionOn₂ x₁ x₂ fun g₁ h ↦ by
    change (QuotientGroup.mk g₁, QuotientGroup.mk (g₁ * (g₁⁻¹ * h))) = _
    rw [mul_inv_cancel_left]

@[simp]
theorem convolutionUntwistEquiv_mk (K : Subgroup G) (g₁ g₂ : G) :
    convolutionUntwistEquiv K (convolutionMk K g₁ g₂) =
      (QuotientGroup.mk g₁, QuotientGroup.mk (g₁ * g₂)) := rfl

/-- Induced map `G' ⧸ K' → G ⧸ K` along `π : G' →* G` mapping `K'` into `K`. -/
def mapQuotient {K' : Subgroup G'} {K : Subgroup G} (π : G' →* G)
    (hK : ∀ k ∈ K', π k ∈ K) : (G' ⧸ K') → (G ⧸ K) :=
  Quotient.lift (fun g' ↦ QuotientGroup.mk (π g')) fun a b hab ↦ QuotientGroup.eq.mpr <| by
    simpa [map_mul, map_inv] using hK (a⁻¹ * b) (QuotientGroup.leftRel_apply.mp hab)

@[simp]
theorem mapQuotient_mk {K' : Subgroup G'} {K : Subgroup G} (π : G' →* G)
    (hK : ∀ k ∈ K', π k ∈ K) (g' : G') :
    mapQuotient π hK (QuotientGroup.mk g') = QuotientGroup.mk (π g') := rfl

/-- Induced map `ConvolutionQuotient K' → ConvolutionQuotient K` along `π : G' →* G`. -/
def mapConvolution {K' : Subgroup G'} {K : Subgroup G} (π : G' →* G)
    (hK : ∀ k ∈ K', π k ∈ K) : ConvolutionQuotient K' → ConvolutionQuotient K :=
  Quotient.lift (fun p ↦ convolutionMk K (π p.1) (π p.2))
    fun _ _ ⟨k₁, hk₁, k₂, hk₂, h1, h2⟩ ↦ Quotient.sound
      ⟨π k₁, hK k₁ hk₁, π k₂, hK k₂ hk₂, by rw [h1, map_mul],
        by rw [h2, map_mul, map_mul, map_inv]⟩

@[simp]
theorem mapConvolution_mk {K' : Subgroup G'} {K : Subgroup G} (π : G' →* G)
    (hK : ∀ k ∈ K', π k ∈ K) (g₁' g₂' : G') :
    mapConvolution π hK (convolutionMk K' g₁' g₂') = convolutionMk K (π g₁') (π g₂') := rfl

/-- **Naturality of Zhu untwisting** with `Prod.map (mapQuotient π hK) (mapQuotient π hK)`. -/
theorem convolutionUntwistEquiv_mapConvolution {K' : Subgroup G'} {K : Subgroup G} (π : G' →* G)
    (hK : ∀ k ∈ K', π k ∈ K) (z : ConvolutionQuotient K') :
    convolutionUntwistEquiv K (mapConvolution π hK z) =
      Prod.map (mapQuotient π hK) (mapQuotient π hK) (convolutionUntwistEquiv K' z) :=
  Quotient.inductionOn z fun ⟨g₁', g₂'⟩ ↦ by
    change (QuotientGroup.mk (π g₁'), QuotientGroup.mk (π g₁' * π g₂')) =
      (QuotientGroup.mk (π g₁'), QuotientGroup.mk (π (g₁' * g₂')))
    rw [map_mul]

/-- **Under standard Lean axioms, lifted component bijection**: surjective `c : C' →+ C` lifts
every `γ : C`. -/
theorem exists_component_bijOn_of_surjective {K' : Subgroup G'} {K : Subgroup G}
    {C' C : Type*} [AddCommGroup C'] [AddCommGroup C]
    (π : G' →* G) (hK : ∀ k ∈ K', π k ∈ K) (c : C' →+ C) (hc : Function.Surjective c)
    (κ' : (G' ⧸ K') → C') (κ : (G ⧸ K) → C)
    (hbij : ∀ γ' : C', Set.BijOn (mapQuotient π hK) {x' | κ' x' = γ'} {x | κ x = c γ'}) (γ : C) :
    ∃ γ' : C', c γ' = γ ∧ Set.BijOn (mapQuotient π hK) {x' | κ' x' = γ'} {x | κ x = γ} :=
  let ⟨γ', hγ'⟩ := hc γ; ⟨γ', hγ', hγ' ▸ hbij γ'⟩

/-- **standard Lean axioms 2-fold convolution component bijection transfer** via Zhu
untwisting. -/
theorem bijOn_mapConvolution_components {K' : Subgroup G'} {K : Subgroup G}
    {C' C : Type*} [AddCommGroup C'] [AddCommGroup C]
    (π : G' →* G) (hK : ∀ k ∈ K', π k ∈ K) (c : C' →+ C)
    (κ' : (G' ⧸ K') → C') (κ : (G ⧸ K) → C)
    (hcompat : ∀ x' : G' ⧸ K', κ (mapQuotient π hK x') = c (κ' x'))
    (hbij : ∀ γ' : C', Set.BijOn (mapQuotient π hK) {x' | κ' x' = γ'} {x | κ x = c γ'})
    (γ₁' γ₂' : C') :
    Set.BijOn (mapConvolution π hK)
      {z' | κ' (convolutionUntwistEquiv K' z').1 = γ₁' ∧
        κ' (convolutionUntwistEquiv K' z').2 = γ₂'}
      {z | κ (convolutionUntwistEquiv K z).1 = c γ₁' ∧
        κ (convolutionUntwistEquiv K z).2 = c γ₂'} := by
  refine ⟨?_, ?_, ?_⟩
  · rintro z' ⟨h₁, h₂⟩
    change κ (convolutionUntwistEquiv K (mapConvolution π hK z')).1 = c γ₁' ∧
      κ (convolutionUntwistEquiv K (mapConvolution π hK z')).2 = c γ₂'
    rw [convolutionUntwistEquiv_mapConvolution]
    exact ⟨by rw [Prod.map_fst, hcompat, h₁], by rw [Prod.map_snd, hcompat, h₂]⟩
  · rintro z₁' ⟨h₁₁, h₁₂⟩ z₂' ⟨h₂₁, h₂₂⟩ hEq
    have hprod : Prod.map (mapQuotient π hK) (mapQuotient π hK)
        (convolutionUntwistEquiv K' z₁') =
      Prod.map (mapQuotient π hK) (mapQuotient π hK) (convolutionUntwistEquiv K' z₂') := by
      rw [← convolutionUntwistEquiv_mapConvolution, ← convolutionUntwistEquiv_mapConvolution]
      exact congrArg (convolutionUntwistEquiv K) hEq
    exact (convolutionUntwistEquiv K').injective <|
      Prod.ext ((hbij γ₁').injOn h₁₁ h₂₁ (congrArg Prod.fst hprod))
        ((hbij γ₂').injOn h₁₂ h₂₂ (congrArg Prod.snd hprod))
  · rintro z ⟨h₁, h₂⟩
    obtain ⟨x₁', hx₁'c, hx₁'⟩ := (hbij γ₁').surjOn h₁
    obtain ⟨x₂', hx₂'c, hx₂'⟩ := (hbij γ₂').surjOn h₂
    refine ⟨(convolutionUntwistEquiv K').symm (x₁', x₂'), ?_, ?_⟩
    · change κ' (convolutionUntwistEquiv K' ((convolutionUntwistEquiv K').symm _)).1 = γ₁' ∧
        κ' (convolutionUntwistEquiv K' ((convolutionUntwistEquiv K').symm _)).2 = γ₂'
      rw [Equiv.apply_symm_apply]; exact ⟨hx₁'c, hx₂'c⟩
    · apply (convolutionUntwistEquiv K).injective
      rw [convolutionUntwistEquiv_mapConvolution, Equiv.apply_symm_apply]
      exact Prod.ext hx₁' hx₂'

end QuotientGroup

namespace TauCeti.DynkinType.ChevalleyDatum

variable {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)

/-- The derived fundamental group `π₁(G_der) = X_*(T) ⧸ Q^∨` of a Chevalley datum `D`. -/
abbrev DerivedFundamentalGroup : Type :=
  (Fin t.rank → ℤ) ⧸ Submodule.span ℤ (Set.range D.coordinateSimpleCoroot)

/-- Predicate asserting that `D` is simply connected (`π₁(G_der) = 0`). -/
def IsSimplyConnectedDerived : Prop := Subsingleton D.DerivedFundamentalGroup

@[simp, grind =]
theorem isSimplyConnectedDerived_iff :
    D.IsSimplyConnectedDerived ↔ Subsingleton D.DerivedFundamentalGroup := Iff.rfl

/-- `D` is simply connected iff its simple coroots span `Fin t.rank → ℤ`. -/
theorem isSimplyConnectedDerived_iff_span_eq_top :
    D.IsSimplyConnectedDerived ↔ Submodule.span ℤ (Set.range D.coordinateSimpleCoroot) = ⊤ :=
  Submodule.Quotient.subsingleton_iff

/-- **Under standard Lean axioms, finiteness of `π₁(G_der)`**: for every `D`, the coroot lattice
has finite index in
`Fin t.rank → ℤ`, so `D.DerivedFundamentalGroup` is finite (precluding `Nat.card = 0` junk). -/
instance instFiniteDerivedFundamentalGroup : Finite D.DerivedFundamentalGroup := by
  let A : Matrix (Fin t.rank) (Fin t.rank) ℤ :=
    fun j i ↦ (D.weightLatticeBasis j : Fin t.rank → ℤ) i
  have hrow : LinearIndependent ℤ A.row :=
    D.weightLatticeBasis.linearIndependent.map' D.weightLattice.subtype D.weightLattice.ker_subtype
  have hdet : A.det ≠ 0 := nonZeroDivisors.ne_zero <|
    Matrix.nonsingular_iff_det_mem_nonZeroDivisors.mp
      (Matrix.Nonsingular.of_linearIndependent_row hrow)
  have hmem_det : ∀ v : Fin t.rank → ℤ,
      A.det • v ∈ Submodule.span ℤ (Set.range D.coordinateSimpleCoroot) := fun v ↦ by
    have hmul : A.det • v =
        ∑ i : Fin t.rank, (A.adjugate.mulVec v i) • D.coordinateSimpleCoroot i := by
      have h1 : A.mulVec (A.adjugate.mulVec v) = A.det • v := by
        rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
      rw [← h1]; ext j; rw [Matrix.mulVec, dotProduct, Finset.sum_apply]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Pi.smul_apply, smul_eq_mul, mul_comm]; rfl
    rw [hmul]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  set d : ℕ := A.det.natAbs
  have hd : NeZero d := ⟨Int.natAbs_ne_zero.mpr hdet⟩
  have hmem_d : ∀ v : Fin t.rank → ℤ,
      (d : ℤ) • v ∈ Submodule.span ℤ (Set.range D.coordinateSimpleCoroot) := fun v ↦ by
    rcases Int.natAbs_eq A.det with h | h
    · exact h ▸ hmem_det v
    · have hm := Submodule.neg_mem _ (hmem_det v); rwa [h, neg_smul, neg_neg] at hm
  refine Finite.of_surjective (fun z : Fin t.rank → ZMod d ↦
      (Submodule.Quotient.mk (fun j ↦ ((z j).val : ℤ)) : D.DerivedFundamentalGroup))
    fun q ↦ Quotient.inductionOn q fun v ↦
      ⟨fun j ↦ (v j : ZMod d), (Submodule.Quotient.eq _).mpr ?_⟩
  have hdvd : ∀ j : Fin t.rank,
      ∃ w : ℤ, ((v j : ZMod d).val : ℤ) - v j = (d : ℤ) * w := fun j ↦ by
    change (d : ℤ) ∣ ((v j : ZMod d).val : ℤ) - v j
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast,
      ZMod.natCast_zmod_val, sub_self]
  choose w hw using hdvd
  rw [show (fun j ↦ ((v j : ZMod d).val : ℤ)) - v = (d : ℤ) • w from funext hw]
  exact hmem_d w

/-- When `D.IsSimplyConnectedDerived`, no prime divides `Nat.card D.DerivedFundamentalGroup`. -/
theorem not_dvd_natCard_derivedFundamentalGroup {p : ℕ} (hp : p.Prime)
    (hSC : D.IsSimplyConnectedDerived) : ¬ p ∣ Nat.card D.DerivedFundamentalGroup := by
  have : Subsingleton D.DerivedFundamentalGroup := hSC
  exact (RootPairing.not_dvd_natCard_of_subsingleton hp).2

/-- The `i`-th coordinate simple coroot of `scChevalleyDatum` is `Pi.single i 1`. -/
@[simp]
theorem coordinateSimpleCoroot_scChevalleyDatum (t : DynkinType) (ht : t.Valid) (i : Fin t.rank) :
    (t.scChevalleyDatum ht).coordinateSimpleCoroot i = Pi.single i 1 := by
  ext j
  change (((t.scChevalleyDatum ht).weightLatticeBasis j : Fin t.rank → ℤ) i) =
    (Pi.single i (1 : ℤ) : Fin t.rank → ℤ) j
  rw [coe_scChevalleyDatum_weightLatticeBasis, Pi.single_apply, Pi.single_apply]
  by_cases h : i = j <;> simp [h, eq_comm]

/-- For every valid Dynkin type `t`, `scChevalleyDatum t ht` is simply connected. -/
theorem isSimplyConnectedDerived_scChevalleyDatum (t : DynkinType) (ht : t.Valid) :
    (t.scChevalleyDatum ht).IsSimplyConnectedDerived := by
  rw [isSimplyConnectedDerived_iff_span_eq_top, eq_top_iff]; intro v _
  have hv : v = ∑ i : Fin t.rank, v i • (t.scChevalleyDatum ht).coordinateSimpleCoroot i := by
    ext j; simp [coordinateSimpleCoroot_scChevalleyDatum, Pi.single_apply]
  rw [hv]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- For every valid Dynkin type `t`, `Nat.card π₁(G_sc) = 1`. -/
theorem natCard_derivedFundamentalGroup_scChevalleyDatum (t : DynkinType) (ht : t.Valid) :
    Nat.card (t.scChevalleyDatum ht).DerivedFundamentalGroup = 1 := by
  have : Subsingleton (t.scChevalleyDatum ht).DerivedFundamentalGroup :=
    isSimplyConnectedDerived_scChevalleyDatum t ht
  exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩

/-- For every valid Dynkin type `t` and prime `p`, `¬ p ∣ Nat.card π₁(G_sc)`. -/
theorem not_dvd_natCard_derivedFundamentalGroup_scChevalleyDatum (t : DynkinType) (ht : t.Valid)
    {p : ℕ} (hp : p.Prime) : ¬ p ∣ Nat.card (t.scChevalleyDatum ht).DerivedFundamentalGroup :=
  (t.scChevalleyDatum ht).not_dvd_natCard_derivedFundamentalGroup hp
    (isSimplyConnectedDerived_scChevalleyDatum t ht)

variable (k : Type*) [CommRing k]

/-- Positive loop group inclusion `G(k⟦X⟧) →* G(k⸨X⸩)`. -/
noncomputable def positiveLoopHom : D.points k⟦X⟧ →* D.points k⸨X⸩ :=
  (D.pointsPresentation k⟦X⟧).map (D.pointsPresentation k⸨X⸩) (HahnSeries.ofPowerSeries ℤ k)

/-- Positive loop subgroup `L⁺G(k) = G(k⟦X⟧) ≤ G(k⸨X⸩)`. -/
noncomputable def positiveLoopSubgroup : Subgroup (D.points k⸨X⸩) := (D.positiveLoopHom k).range

@[simp] theorem mem_positiveLoopSubgroup_iff (g : D.points k⸨X⸩) :
    g ∈ D.positiveLoopSubgroup k ↔
      ∃ x : D.points k⟦X⟧, D.positiveLoopHom k x = g := Iff.rfl

/-- Set-theoretic affine Grassmannian `Gr_G(k) = G(k⸨X⸩) ⧸ G(k⟦X⟧)` of `D`. -/
abbrev AffineGrassmannian : Type _ := D.points k⸨X⸩ ⧸ D.positiveLoopSubgroup k

/-- Set-theoretic 2-fold convolution Grassmannian `LG(k) ×[L⁺G(k)] Gr_G(k)` of `D`. -/
abbrev ConvolutionGrassmannian : Type _ :=
  QuotientGroup.ConvolutionQuotient (D.positiveLoopSubgroup k)

/-- **Constructive Zhu untwisting** `LG(k) ×[L⁺G(k)] Gr_G(k) ≃ Gr_G(k) × Gr_G(k)`. -/
noncomputable def convolutionUntwistEquiv :
    D.ConvolutionGrassmannian k ≃ D.AffineGrassmannian k × D.AffineGrassmannian k :=
  QuotientGroup.convolutionUntwistEquiv (D.positiveLoopSubgroup k)

@[simp] theorem convolutionUntwistEquiv_mk (g₁ g₂ : D.points k⸨X⸩) :
    D.convolutionUntwistEquiv k (QuotientGroup.convolutionMk (D.positiveLoopSubgroup k) g₁ g₂) =
      (QuotientGroup.mk g₁, QuotientGroup.mk (g₁ * g₂)) := rfl

/-- The Laurent indeterminate `X` as a unit in `k⸨X⸩`. -/
noncomputable def laurentSeriesXUnit : (k⸨X⸩)ˣ where
  val := HahnSeries.single (1 : ℤ) (1 : k)
  inv := HahnSeries.single (-1 : ℤ) (1 : k)
  val_inv := by rw [HahnSeries.single_mul_single, add_neg_cancel, mul_one]; rfl
  inv_val := by rw [HahnSeries.single_mul_single, neg_add_cancel, mul_one]; rfl

/-- Cartan cocharacter basepoint `μ(X) L⁺G ∈ Gr_G(k)`. -/
noncomputable def loopBasepoint (μ : Fin t.rank → ℤ) : D.AffineGrassmannian k :=
  QuotientGroup.mk (D.cocharacterElement k⸨X⸩ (laurentSeriesXUnit k) μ)

@[simp] theorem loopBasepoint_zero :
    D.loopBasepoint k 0 = QuotientGroup.mk (1 : D.points k⸨X⸩) := by
  rw [loopBasepoint, cocharacterElement_zero]

/-- Affine Schubert cell `Gr_μ(k) = L⁺G(k) · μ(X) L⁺G ⊆ Gr_G(k)`. -/
noncomputable def schubertCell (μ : Fin t.rank → ℤ) : Set (D.AffineGrassmannian k) :=
  MulAction.orbit (D.positiveLoopSubgroup k) (D.loopBasepoint k μ)

@[simp, grind =] theorem mem_schubertCell_iff (μ : Fin t.rank → ℤ) (x : D.AffineGrassmannian k) :
    x ∈ D.schubertCell k μ ↔
      ∃ h : D.positiveLoopSubgroup k, h • D.loopBasepoint k μ = x := Iff.rfl

/-- Affine Schubert subset `Gr_{≤ μ}(k) = ⋃_{λ ∈ X_*(T)^+, λ ≤ μ} Gr_λ(k)`. -/
noncomputable def schubertSubset (μ : Fin t.rank → ℤ) : Set (D.AffineGrassmannian k) :=
  ⋃ (lam : Fin t.rank → ℤ) (_ : lam ∈ D.dominantCoweightSubmonoid)
    (_ : D.CoweightDominanceLE lam μ), D.schubertCell k lam

@[simp, grind =] theorem mem_schubertSubset_iff (μ : Fin t.rank → ℤ) (x : D.AffineGrassmannian k) :
    x ∈ D.schubertSubset k μ ↔ ∃ lam ∈ D.dominantCoweightSubmonoid,
      D.CoweightDominanceLE lam μ ∧ x ∈ D.schubertCell k lam := by
  simp only [schubertSubset, Set.mem_iUnion, exists_prop]

/-- Every dominant Cartan basepoint `μ(X) L⁺G` lies in `D.schubertSubset k μ`. -/
theorem loopBasepoint_mem_schubertSubset {μ : Fin t.rank → ℤ}
    (hμ : μ ∈ D.dominantCoweightSubmonoid) : D.loopBasepoint k μ ∈ D.schubertSubset k μ :=
  (D.mem_schubertSubset_iff k μ _).mpr ⟨μ, hμ, D.coweightDominanceLE_refl μ,
    QuotientGroup.mem_orbit_self_quotient (D.positiveLoopSubgroup k) (D.loopBasepoint k μ)⟩

/-- `D.schubertSubset k μ` is invariant under the left action of `L⁺G(k)`. -/
theorem smul_mem_schubertSubset (μ : Fin t.rank → ℤ)
    (h : D.positiveLoopSubgroup k) {x : D.AffineGrassmannian k}
    (hx : x ∈ D.schubertSubset k μ) : h • x ∈ D.schubertSubset k μ := by
  obtain ⟨lam, hlam, hle, hcell⟩ := (D.mem_schubertSubset_iff k μ x).mp hx
  exact (D.mem_schubertSubset_iff k μ _).mpr ⟨lam, hlam, hle,
    QuotientGroup.smul_mem_orbit_quotient (D.positiveLoopSubgroup k) h hcell⟩

/-- 2-fold convolution Schubert subset `Gr_{≤ μ₁} ⋆ Gr_{≤ μ₂} ⊆ LG ×[L⁺G] Gr_G`. -/
noncomputable def convolutionSchubertSubset (μ₁ μ₂ : Fin t.rank → ℤ) :
    Set (D.ConvolutionGrassmannian k) :=
  { z | Quotient.lift (s := QuotientGroup.convolutionSetoid (D.positiveLoopSubgroup k))
    (fun p ↦ QuotientGroup.mk p.1 ∈ D.schubertSubset k μ₁ ∧
      QuotientGroup.mk p.2 ∈ D.schubertSubset k μ₂)
    (fun a b ⟨k₁, hk₁, k₂, hk₂, h1, h2⟩ ↦ propext <| by
      have hfst : (QuotientGroup.mk a.1 : D.AffineGrassmannian k) = QuotientGroup.mk b.1 :=
        QuotientGroup.eq.mpr (by rw [h1, inv_mul_cancel_left]; exact hk₁)
      have hsnd : (QuotientGroup.mk b.2 : D.AffineGrassmannian k) =
          (⟨k₁, hk₁⟩ : D.positiveLoopSubgroup k)⁻¹ • QuotientGroup.mk a.2 := by
        change QuotientGroup.mk b.2 = QuotientGroup.mk (k₁⁻¹ * a.2)
        refine QuotientGroup.eq.mpr ?_; rw [h2]
        have hc : (k₁⁻¹ * a.2 * k₂)⁻¹ * (k₁⁻¹ * a.2) = k₂⁻¹ := by group
        exact hc.symm ▸ inv_mem hk₂
      refine and_congr (by rw [hfst])
        ⟨fun h ↦ hsnd ▸ D.smul_mem_schubertSubset k μ₂ _ h, fun h ↦ ?_⟩
      have h' := D.smul_mem_schubertSubset k μ₂ ⟨k₁, hk₁⟩ h
      rwa [hsnd, QuotientGroup.smul_inv_smul_quotient] at h') z }

@[simp]
theorem mem_convolutionSchubertSubset_mk (μ₁ μ₂ : Fin t.rank → ℤ) (g₁ g₂ : D.points k⸨X⸩) :
    QuotientGroup.convolutionMk (D.positiveLoopSubgroup k) g₁ g₂ ∈
        D.convolutionSchubertSubset k μ₁ μ₂ ↔
      QuotientGroup.mk g₁ ∈ D.schubertSubset k μ₁ ∧
      QuotientGroup.mk g₂ ∈ D.schubertSubset k μ₂ := Iff.rfl

/-- Positive root pairing `⟨2ρ, μ⟩ = ∑_{γ ∈ Φ⁺} ⟨γ, μ⟩ ∈ ℤ`. -/
noncomputable def twoRhoDot (μ : Fin t.rank → ℤ) : ℤ :=
  ∑ γ ∈ TauCeti.posRootsFinset (t.rationalRootSystem ht) (t.rationalBase ht),
    D.coordinateRoot γ ⬝ᵥ μ

@[simp]
theorem twoRhoDot_zero : D.twoRhoDot 0 = 0 := by simp [twoRhoDot]

/-- Truncation jet homomorphism `G(k⟦X⟧) →* G(k⟦X⟧ / (X^n))`. -/
noncomputable def jetHom (n : ℕ) :
    D.points k⟦X⟧ →*
      D.points (PowerSeries k ⧸ Ideal.span {(PowerSeries.X : PowerSeries k) ^ n}) :=
  (D.pointsPresentation _).map (D.pointsPresentation _) (Ideal.Quotient.mk _)

/-- Positive loop stabilizer `Stab_{G(k⟦X⟧)}(x) ≤ G(k⟦X⟧)` of `x ∈ Gr_G(k)`. -/
noncomputable def positiveLoopStabilizer (x : D.AffineGrassmannian k) : Subgroup (D.points k⟦X⟧) :=
  (MulAction.stabilizer (D.positiveLoopSubgroup k) x).comap (D.positiveLoopHom k).rangeRestrict

end TauCeti.DynkinType.ChevalleyDatum

namespace AlgebraicGeometry.Scheme

/-- The type of `k`-rational points (sections over `Spec k`) of a `k`-scheme `X`. -/
abbrev kPoints (k : Type u) [CommRing k] (X : Scheme.{u}) [Scheme.Over X (Spec (.of k))] :
    Type u := { s : Spec (.of k) ⟶ X // s ≫ (X ↘ Spec (.of k)) = 𝟙 _ }

/-- Pushforward of `k`-rational points along a `k`-scheme morphism `f : X ⟶ Y`. -/
noncomputable def Hom.mapKPoints (k : Type u) [CommRing k] {X Y : Scheme.{u}}
    [Scheme.Over X (Spec (.of k))] [Scheme.Over Y (Spec (.of k))]
    (f : X ⟶ Y) (hf : f.IsOver (Spec (.of k))) (s : X.kPoints k) : Y.kPoints k :=
  ⟨s.1 ≫ f, by rw [Category.assoc, hf.comp_over, s.2]⟩

@[simp]
theorem Hom.mapKPoints_val (k : Type u) [CommRing k] {X Y : Scheme.{u}}
    [Scheme.Over X (Spec (.of k))] [Scheme.Over Y (Spec (.of k))]
    (f : X ⟶ Y) (hf : f.IsOver (Spec (.of k))) (s : X.kPoints k) :
    (f.mapKPoints k hf s).1 = s.1 ≫ f := rfl

end AlgebraicGeometry.Scheme

/-! ### 2. Canonical Proved Missing-Pillar Megatheorems -/

namespace AlgebraicGeometry

open TauCeti (DynkinType)
open TauCeti.DynkinType (ChevalleyDatum)

attribute [local instance] CategoryTheory.Hom.group

/-- Algebraic `L_n^+ G`-jet action on a `k`-scheme `X` whose `k`-points are identified via `eX`
with `D.schubertSubset k μ.1`, equivariant with respect to the left action of `L⁺G(k)`. -/
def HasPositiveLoopJetAction.{v}
    {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)
    (k : Type v) [Field k] (μ : D.dominantCoweightSubmonoid)
    (X : Scheme.{v}) [X.Over (Spec (.of k))] (eX : X.kPoints k ≃ D.schubertSubset k μ.1) : Prop :=
  ∃ (n : ℕ), 0 < n ∧
    ∃ (Ln : Grp (Over (Spec (.of k))))
      (eLn : (Over.mk (𝟙 (Spec (.of k))) ⟶ Ln.X) ≃*
        D.points (PowerSeries k ⧸ Ideal.span {(PowerSeries.X : PowerSeries k) ^ n}))
      (act : pullback Ln.X.hom (X ↘ Spec (.of k)) ⟶ X)
      (hact : act ≫ (X ↘ Spec (.of k)) = pullback.snd _ _ ≫ (X ↘ Spec (.of k))),
      Smooth Ln.X.hom ∧ ConnectedSpace Ln.X.left ∧
      ∀ (h : D.points k⟦X⟧) (s : X.kPoints k),
        (eX ⟨pullback.lift (eLn.symm (D.jetHom k n h)).left s.1
            (by simpa [Category.comp_id] using (eLn.symm (D.jetHom k n h)).w.trans s.2.symm) ≫
            act,
          by rw [Category.assoc, hact, ← Category.assoc, pullback.lift_snd, s.2]⟩).1 =
        (D.positiveLoopHom k h • (eX s).1 : D.AffineGrassmannian k)

@[grind =]
theorem hasPositiveLoopJetAction_iff.{v}
    {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)
    (k : Type v) [Field k] (μ : D.dominantCoweightSubmonoid)
    (X : Scheme.{v}) [X.Over (Spec (.of k))] (eX : X.kPoints k ≃ D.schubertSubset k μ.1) :
    HasPositiveLoopJetAction D k μ X eX ↔
      ∃ (n : ℕ), 0 < n ∧
        ∃ (Ln : Grp (Over (Spec (.of k))))
          (eLn : (Over.mk (𝟙 (Spec (.of k))) ⟶ Ln.X) ≃*
            D.points (PowerSeries k ⧸ Ideal.span {(PowerSeries.X : PowerSeries k) ^ n}))
          (act : pullback Ln.X.hom (X ↘ Spec (.of k)) ⟶ X)
          (hact : act ≫ (X ↘ Spec (.of k)) = pullback.snd _ _ ≫ (X ↘ Spec (.of k))),
          Smooth Ln.X.hom ∧ ConnectedSpace Ln.X.left ∧
          ∀ (h : D.points k⟦X⟧) (s : X.kPoints k),
            (eX ⟨pullback.lift (eLn.symm (D.jetHom k n h)).left s.1
                (by simpa [Category.comp_id] using
                  (eLn.symm (D.jetHom k n h)).w.trans s.2.symm) ≫ act,
              by rw [Category.assoc, hact, ← Category.assoc, pullback.lift_snd, s.2]⟩).1 =
            (D.positiveLoopHom k h • (eX s).1 : D.AffineGrassmannian k) := Iff.rfl

/-! ### 3. Standard `@[megatheorem_corollary]` Corollaries -/

variable {t : DynkinType} {ht : t.Valid}

end AlgebraicGeometry

/-! ### 4. Base-Case (under standard Lean axioms) Witnesses and Hypothesis-Sharpness Counterexamples
-/

namespace AlgebraicGeometry.Scheme

/-- **Base-case witness 1 (`Gr_{≤ 0} = Spec k`)**: `Spec k` is projective, smooth, normal, CM,
Frobenius split, $F$-rational, has rational singularities, and `𝟙 (Spec k)` is a modification and
universal homeomorphism with `IsIso pushforwardUnit` and vanishing `R^{i+1}`. -/
theorem trivialSchubert_spec_field (k : Type u) [Field k] [IsAlgClosed k]
    (p : ℕ) [Fact p.Prime] [CharP k p] :
    (Spec (.of k)).IsProjectiveOver k ∧ Smooth (Spec (.of k) ↘ Spec (.of k)) ∧
    IsNormalScheme (Spec (.of k)) ∧ (Spec (.of k)).IsCohenMacaulay ∧
    (Spec (.of k)).IsFrobeniusSplit p ∧ (Spec (.of k)).IsFRational p ∧
    (Spec (.of k)).HasRationalSingularities k ∧ IsModification (𝟙 (Spec (.of k))) ∧
    IsIso (Scheme.Hom.pushforwardUnit (𝟙 (Spec (.of k)))) ∧
    (∀ i : ℕ, IsZero ((Scheme.Hom.higherDirectImage (𝟙 (Spec (.of k))) (i + 1)).obj
      (𝟙_ (Spec (.of k)).Modules))) ∧
    IsUniversalHomeomorphism (𝟙 (Spec (.of k))) := by
  have hOverEq : (inferInstance : (Spec (.of k)).Over (Spec (.of k))) =
      ⟨𝟙 (Spec (.of k))⟩ :=
    congrArg CategoryTheory.OverClass.ofHom <| by
      change Spec.map (CommRingCat.ofHom (algebraMap k k)) = 𝟙 (Spec (.of k))
      rw [Algebra.algebraMap_self]; exact Spec.map_id (CommRingCat.of k)
  have hgfr : @IsGloballyFRegular k _ p _ _ (Spec (.of k)) ⟨𝟙 (Spec (.of k))⟩ :=
    (isGloballyFRegular_spec_field k p).1
  rw [isGloballyFRegular_iff] at hgfr
  have hproj : (Spec (.of k)).IsProjectiveOver k :=
    (congrArg (fun inst ↦ @IsProjectiveOver k _ (Spec (.of k)) inst) hOverEq).mpr hgfr.1
  have hsm : Smooth (Spec (.of k) ↘ Spec (.of k)) := by
    rw [show (Spec (.of k) ↘ Spec (.of k)) = 𝟙 (Spec (.of k)) by rw [hOverEq]; rfl]
    infer_instance
  have hrat : (Spec (.of k)).HasRationalSingularities k :=
    (congrArg (fun inst ↦ @HasRationalSingularities k _ (Spec (.of k)) inst) hOverEq).mpr
      (hasRationalSingularities_spec_field k)
  have hmod := Hom.isModification_and_pushforward_id (Spec (.of k))
  exact ⟨hproj, hsm, inferInstance, IsCohenMacaulay.of_smooth (𝟙 (Spec (.of k))), hgfr.2.2.1,
    isFRational_spec_field k p, hrat, hmod.1, hmod.2.1, hmod.2.2, inferInstance⟩

end AlgebraicGeometry.Scheme

namespace TauCeti.DynkinType.ChevalleyDatum

/-- **Base-case witness 2 (`SL₂` simply-connected datum)**: `IsSimplyConnectedDerived`,
`Nat.card = 1`, and `¬ p ∣ Nat.card` for every prime `p`. -/
theorem sl2_scChevalleyDatum_witness (p : ℕ) (hp : p.Prime) :
    let hA1 : (DynkinType.A 1).Valid := DynkinType.valid_A.mpr le_rfl;
    (DynkinType.scChevalleyDatum (.A 1) hA1).IsSimplyConnectedDerived ∧
    Nat.card (DynkinType.scChevalleyDatum (.A 1) hA1).DerivedFundamentalGroup = 1 ∧
    ¬ p ∣ Nat.card (DynkinType.scChevalleyDatum (.A 1) hA1).DerivedFundamentalGroup :=
  let hA1 : (DynkinType.A 1).Valid := DynkinType.valid_A.mpr le_rfl
  ⟨isSimplyConnectedDerived_scChevalleyDatum (.A 1) hA1,
    natCard_derivedFundamentalGroup_scChevalleyDatum (.A 1) hA1,
    not_dvd_natCard_derivedFundamentalGroup_scChevalleyDatum (.A 1) hA1 hp⟩

/-- **Base-case witness 4 (`SL₂` minuscule conormal degree `-2`)**: `-⟨α, α^∨⟩ = -2`. -/
theorem sl2_conormal_pairing_eq_neg_two :
    let hA1 : (DynkinType.A 1).Valid := DynkinType.valid_A.mpr le_rfl;
    let i₀ : Fin (DynkinType.A 1).rank := ⟨0, by decide⟩;
    let D := DynkinType.scChevalleyDatum (.A 1) hA1;
    -(D.coordinateRoot ((DynkinType.A 1).simpleIndex hA1 i₀) ⬝ᵥ
      D.coordinateSimpleCoroot i₀) = -2 := by
  dsimp only; rw [coordinateRoot_dotProduct_coordinateSimpleCoroot]
  simp [DynkinType.cartanMatrix_A, CartanMatrix.A]

private theorem finRankA1_eq (i : Fin (DynkinType.A 1).rank) : i = ⟨0, by decide⟩ := by
  apply Fin.ext; change i.val = 0; have hi : i.val < 1 := i.isLt; omega

private theorem coordinateSimpleCoroot_geckA1 :
    let hA1 : (DynkinType.A 1).Valid := DynkinType.valid_A.mpr le_rfl;
    let i₀ : Fin (DynkinType.A 1).rank := ⟨0, by decide⟩;
    (DynkinType.geckChevalleyDatum (.A 1) hA1).coordinateSimpleCoroot i₀ = fun _ ↦ 2 := by
  dsimp only; ext j
  change (((DynkinType.geckChevalleyDatum (.A 1) (DynkinType.valid_A.mpr le_rfl)).weightLatticeBasis
    j : Fin (DynkinType.A 1).rank → ℤ) ⟨0, by decide⟩) = 2
  rw [DynkinType.coe_geckChevalleyDatum_weightLatticeBasis, DynkinType.root_simpleIndex,
    finRankA1_eq j]; simp [DynkinType.cartanMatrix_A, CartanMatrix.A]

/-- **Sharpness counterexample 1 (`PGL₂` adjoint datum at `p = 2`)**: `geckChevalleyDatum (.A 1)`
has `Nat.card π₁(PGL₂) = 2`, hence `2 ∣ |π₁|` and `¬ IsSimplyConnectedDerived`. -/
theorem natCard_derivedFundamentalGroup_geckA1 :
    let hA1 : (DynkinType.A 1).Valid := DynkinType.valid_A.mpr le_rfl;
    Nat.card (DynkinType.geckChevalleyDatum (.A 1) hA1).DerivedFundamentalGroup = 2 ∧
    2 ∣ Nat.card (DynkinType.geckChevalleyDatum (.A 1) hA1).DerivedFundamentalGroup ∧
    ¬ (DynkinType.geckChevalleyDatum (.A 1) hA1).IsSimplyConnectedDerived := by
  dsimp only
  set hA1 : (DynkinType.A 1).Valid := DynkinType.valid_A.mpr le_rfl
  set D := DynkinType.geckChevalleyDatum (.A 1) hA1
  let i₀ : Fin (DynkinType.A 1).rank := ⟨0, by decide⟩
  have hcoroot : D.coordinateSimpleCoroot i₀ = fun _ ↦ 2 := coordinateSimpleCoroot_geckA1
  have hmem_iff : ∀ v : Fin (DynkinType.A 1).rank → ℤ,
      v ∈ Submodule.span ℤ (Set.range D.coordinateSimpleCoroot) ↔
        ((2 : ℕ) : ℤ) ∣ v i₀ := fun v ↦ ⟨fun hv ↦ by
      refine Submodule.span_induction (p := fun w _ ↦ ((2 : ℕ) : ℤ) ∣ w i₀)
        (fun w hw ↦ ?_) (by simp) (fun _ _ _ _ hx hy ↦ dvd_add hx hy)
        (fun c _ _ hx ↦ dvd_mul_of_dvd_right hx c) hv
      rcases hw with ⟨i, rfl⟩; rw [finRankA1_eq i, hcoroot]; exact dvd_rfl,
    fun ⟨k, hk⟩ ↦ by
      rw [show v = k • D.coordinateSimpleCoroot i₀ by
        ext j; rw [finRankA1_eq j, Pi.smul_apply, hcoroot, smul_eq_mul, hk]; ring]
      exact Submodule.smul_mem _ k (Submodule.subset_span ⟨i₀, rfl⟩)⟩
  let qEquiv : D.DerivedFundamentalGroup ≃ ZMod 2 :=
    { toFun := Quotient.lift (fun v ↦ (v i₀ : ZMod 2)) fun v₁ v₂ hrel ↦ by
        have h0 : ((v₁ i₀ - v₂ i₀ : ℤ) : ZMod 2) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr
            ((hmem_iff (v₁ - v₂)).mp ((Submodule.quotientRel_def _).mp hrel))
        rw [Int.cast_sub, sub_eq_zero] at h0; exact h0
      invFun := fun z ↦ Submodule.Quotient.mk (fun _ ↦ (z.val : ℤ))
      left_inv := fun q ↦ Quotient.inductionOn q fun v ↦ (Submodule.Quotient.eq _).mpr <|
        (hmem_iff _).mpr <| by
          change ((2 : ℕ) : ℤ) ∣ ((v i₀ : ZMod 2).val : ℤ) - v i₀
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast,
            ZMod.natCast_zmod_val, sub_self]
      right_inv := fun z ↦ by
        change (((z.val : ℤ) : ZMod 2)) = z; rw [Int.cast_natCast, ZMod.natCast_zmod_val] }
  have hcard : Nat.card D.DerivedFundamentalGroup = 2 := by
    rw [Nat.card_congr qEquiv, Nat.card_eq_fintype_card, ZMod.card]
  refine ⟨hcard, hcard ▸ dvd_rfl, fun hSC ↦ ?_⟩
  have : Subsingleton D.DerivedFundamentalGroup := hSC
  have h1 : Nat.card D.DerivedFundamentalGroup = 1 :=
    Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩
  omega

end TauCeti.DynkinType.ChevalleyDatum

namespace RootPairing

/-- **Sharpness counterexample 1b**: `Nat.card (ℤ ⧸ (2)) = 2`, hence `2 ∣ Nat.card`. -/
theorem natCard_intQuotSpanTwo_eq_two :
    Nat.card (ℤ ⧸ Submodule.span ℤ ({(2 : ℤ)} : Set ℤ)) = 2 ∧
    2 ∣ Nat.card (ℤ ⧸ Submodule.span ℤ ({(2 : ℤ)} : Set ℤ)) :=
  have hcard : Nat.card (ℤ ⧸ Submodule.span ℤ ({(2 : ℤ)} : Set ℤ)) = 2 := by
    change Nat.card (ℤ ⧸ Ideal.span {((2 : ℕ) : ℤ)}) = 2
    rw [Nat.card_congr (Int.quotientSpanNatEquivZMod 2).toEquiv, Nat.card_eq_fintype_card,
      ZMod.card]
  ⟨hcard, hcard ▸ dvd_rfl⟩

end RootPairing

namespace QuotientGroup

/-- Discrete `GL₂ ⟶ PGL₂` cocharacter projection `(a, b) ↦ a - b`. -/
def gl2ToPgl2CocharHom : Multiplicative (ℤ × ℤ) →* Multiplicative ℤ where
  toFun g := Multiplicative.ofAdd ((Multiplicative.toAdd g).1 - (Multiplicative.toAdd g).2)
  map_one' := by simp
  map_mul' x y := by
    rw [← ofAdd_add]; congr 1; simp only [toAdd_mul, Prod.fst_add, Prod.snd_add]; ring

/-- Discrete Kottwitz determinant map `π₁(GL₂)`: `[(a, b)] ↦ a + b ∈ ℤ`. -/
def gl2DiscreteKottwitz :
    (Multiplicative (ℤ × ℤ) ⧸ (⊥ : Subgroup (Multiplicative (ℤ × ℤ)))) → ℤ :=
  Quotient.lift (fun g ↦ (Multiplicative.toAdd g).1 + (Multiplicative.toAdd g).2)
    fun _ _ hab ↦ by
      rw [eq_of_inv_mul_eq_one (Subgroup.mem_bot.mp (QuotientGroup.leftRel_apply.mp hab))]

/-- Discrete Kottwitz component map `π₁(PGL₂)`: `[d] ↦ (d : ZMod 2)`. -/
def pgl2DiscreteKottwitz :
    (Multiplicative ℤ ⧸ (⊥ : Subgroup (Multiplicative ℤ))) → ZMod 2 :=
  Quotient.lift (fun g ↦ ((Multiplicative.toAdd g : ℤ) : ZMod 2)) fun _ _ hab ↦ by
    rw [eq_of_inv_mul_eq_one (Subgroup.mem_bot.mp (QuotientGroup.leftRel_apply.mp hab))]

/-- `⊥ ≤ Multiplicative (ℤ × ℤ)` maps into `⊥` under `gl2ToPgl2CocharHom`. -/
theorem gl2ToPgl2_maps_bot :
    ∀ k ∈ (⊥ : Subgroup (Multiplicative (ℤ × ℤ))),
      gl2ToPgl2CocharHom k ∈ (⊥ : Subgroup (Multiplicative ℤ)) := fun k hk ↦ by
  rw [Subgroup.mem_bot] at hk ⊢; rw [hk, map_one]

/-- **Base-case witness 3a (Unconditional `GL₂ ⟶ PGL₂` discrete `z`-extension bijection)**. -/
theorem gl2ToPgl2_component_bijOn :
    (∀ x', pgl2DiscreteKottwitz (mapQuotient gl2ToPgl2CocharHom gl2ToPgl2_maps_bot x') =
      Int.castAddHom (ZMod 2) (gl2DiscreteKottwitz x')) ∧
    (∀ γ' : ℤ, Set.BijOn (mapQuotient gl2ToPgl2CocharHom gl2ToPgl2_maps_bot)
      {x' | gl2DiscreteKottwitz x' = γ'}
      {x | pgl2DiscreteKottwitz x = Int.castAddHom (ZMod 2) γ'}) := by
  have hcompat :
      ∀ x', pgl2DiscreteKottwitz (mapQuotient gl2ToPgl2CocharHom gl2ToPgl2_maps_bot x') =
        Int.castAddHom (ZMod 2) (gl2DiscreteKottwitz x') := fun x' ↦
    Quotient.inductionOn x' fun g' ↦ by
      rcases Multiplicative.ofAdd.surjective g' with ⟨⟨a, b⟩, rfl⟩
      change ((a - b : ℤ) : ZMod 2) = ((a + b : ℤ) : ZMod 2)
      rw [Int.cast_sub, Int.cast_add, sub_eq_add_neg, add_right_inj]
      have h2 : ((2 : ℤ) : ZMod 2) = 0 := by decide
      have h0 : (b : ZMod 2) + (b : ZMod 2) = 0 := by
        rw [← two_mul]; simpa [Int.cast_ofNat] using congrArg (· * (b : ZMod 2)) h2
      exact (eq_neg_of_add_eq_zero_left h0).symm
  refine ⟨hcompat, fun γ' ↦ ⟨fun x' hx' ↦ by
      change pgl2DiscreteKottwitz _ = _; rw [hcompat, hx'], ?_, ?_⟩⟩
  · intro x₁' hx₁' x₂' hx₂' hEq
    refine Quotient.inductionOn₂ x₁' x₂'
      (fun g₁' g₂' hx₁' hx₂' hEq ↦ ?_) hx₁' hx₂' hEq
    rcases Multiplicative.ofAdd.surjective g₁' with ⟨⟨a₁, b₁⟩, rfl⟩
    rcases Multiplicative.ofAdd.surjective g₂' with ⟨⟨a₂, b₂⟩, rfl⟩
    have hsum₁ : a₁ + b₁ = γ' := hx₁'; have hsum₂ : a₂ + b₂ = γ' := hx₂'
    have hdiff : a₁ - b₁ = a₂ - b₂ := Multiplicative.ofAdd.injective
      (eq_of_inv_mul_eq_one (Subgroup.mem_bot.mp (QuotientGroup.eq.mp hEq)))
    rw [show (a₁, b₁) = (a₂, b₂) from Prod.ext (by omega) (by omega)]
  · intro x hx
    refine Quotient.inductionOn x (fun g hx ↦ ?_) hx
    rcases Multiplicative.ofAdd.surjective g with ⟨d, rfl⟩
    have hmod : ((d : ℤ) : ZMod 2) = ((γ' : ℤ) : ZMod 2) := hx
    obtain ⟨b, hb⟩ : ((2 : ℕ) : ℤ) ∣ γ' - d := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]; exact hmod.symm
    refine ⟨QuotientGroup.mk (Multiplicative.ofAdd (d + b, b)),
      by change (d + b) + b = γ'; omega,
      by change QuotientGroup.mk (Multiplicative.ofAdd ((d + b) - b)) =
          QuotientGroup.mk (Multiplicative.ofAdd d); congr 2; omega⟩

/-- **Base-case witness 3b (`GL₂ ⟶ PGL₂` 2-fold convolution bijection)** via untwisting. -/
theorem gl2ToPgl2_convolution_component_bijOn (γ₁' γ₂' : ℤ) :
    Set.BijOn (mapConvolution gl2ToPgl2CocharHom gl2ToPgl2_maps_bot)
      {z' | gl2DiscreteKottwitz (convolutionUntwistEquiv ⊥ z').1 = γ₁' ∧
        gl2DiscreteKottwitz (convolutionUntwistEquiv ⊥ z').2 = γ₂'}
      {z | pgl2DiscreteKottwitz (convolutionUntwistEquiv ⊥ z).1 =
          Int.castAddHom (ZMod 2) γ₁' ∧
        pgl2DiscreteKottwitz (convolutionUntwistEquiv ⊥ z).2 =
          Int.castAddHom (ZMod 2) γ₂'} :=
  bijOn_mapConvolution_components gl2ToPgl2CocharHom gl2ToPgl2_maps_bot
    (Int.castAddHom (ZMod 2)) gl2DiscreteKottwitz pgl2DiscreteKottwitz
    gl2ToPgl2_component_bijOn.1 gl2ToPgl2_component_bijOn.2 γ₁' γ₂'

/-- **Sharpness counterexample 2 (Non-isogeny doubling fails fiber bijection)**: `n ↦ 2 * n`
misses `1` on the single fiber, proving the `z`-extension hypothesis is essential. -/
theorem not_bijOn_intDoubling_fiber :
    let π : Multiplicative ℤ →* Multiplicative ℤ :=
      { toFun := fun g ↦ Multiplicative.ofAdd (2 * Multiplicative.toAdd g)
        map_one' := by simp
        map_mul' := fun x y ↦ by rw [← ofAdd_add]; congr 1; simp only [toAdd_mul]; ring };
    let hbot : ∀ k ∈ (⊥ : Subgroup (Multiplicative ℤ)),
        π k ∈ (⊥ : Subgroup (Multiplicative ℤ)) := fun k hk ↦ by
      rw [Subgroup.mem_bot] at hk ⊢; rw [hk, map_one];
    ¬ Set.BijOn (mapQuotient π hbot)
      {x' | (fun _ ↦ ()) x' = ()} {x | (fun _ ↦ ()) x = ()} := by
  intro π hbot hbij
  let y : Multiplicative ℤ ⧸ (⊥ : Subgroup (Multiplicative ℤ)) :=
    QuotientGroup.mk (Multiplicative.ofAdd (1 : ℤ))
  obtain ⟨x', -, hx'⟩ := hbij.surjOn (show (fun _ ↦ ()) y = () from rfl)
  refine Quotient.inductionOn x' (fun g' hx' ↦ ?_) hx'
  rcases Multiplicative.ofAdd.surjective g' with ⟨n, rfl⟩
  have heq : 2 * n = 1 := Multiplicative.ofAdd.injective
    (eq_of_inv_mul_eq_one (Subgroup.mem_bot.mp (QuotientGroup.eq.mp hx')))
  omega

end QuotientGroup
