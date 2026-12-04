/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.PadicHodge.BPair

/-!
# Bloch–Kato Local Subspaces $H^1_e \le H^1_f \le H^1_g$ and Lattice/Torsion Propagation

Foundations under standard Lean axioms for the Bloch–Kato local cohomology filtration
$H^1_e \le H^1_f \le H^1_g$ cut out by compatible $B_e$, $B_{\mathrm{cris}}$, and $B_{\mathrm{dR}}$
comparison maps, instantiation from Berger's $B$-pairs with a strict rational witness, and
exactness of lattice and torsion local-condition propagation:

1. **Bloch–Kato comparison triples (`PadicHodge.BlochKatoComparisonTriple`)**:
   submodules `h1e`, `h1f`, `h1g`, definitional characterizations, containment chain
   `h1e ≤ h1f ≤ h1g`, instantiation `BPair.toBlochKatoComparisonTriple` from Berger's `BPair`,
   and the strict rational witness `exists_strict_blochKatoComparisonTriple_bpair_rat`.
2. **Lattice and torsion local-condition propagation**: `propagatedLatticeCondition`,
   `propagatedTorsionCondition`, induced maps `propagatedLatticeQuotientToRat` and
   `propagatedRatToTorsion`, and short exactness `propagated_exact`.

## Main declarations

* `PadicHodge.BlochKatoComparisonTriple`, `PadicHodge.BlochKatoComparisonTriple.h1e`,
  `PadicHodge.BlochKatoComparisonTriple.h1f`, `PadicHodge.BlochKatoComparisonTriple.h1g`,
  `PadicHodge.BlochKatoComparisonTriple.h1e_le_h1f`,
  `PadicHodge.BlochKatoComparisonTriple.h1f_le_h1g`,
  `PadicHodge.BlochKatoComparisonTriple.h1e_le_h1g`.
* `PadicHodge.BPair.toBlochKatoComparisonTriple`,
  `PadicHodge.exists_strict_blochKatoComparisonTriple_bpair_rat`.
* `PadicHodge.propagatedLatticeCondition`, `PadicHodge.propagatedTorsionCondition`,
  `PadicHodge.propagatedLatticeQuotientToRat`, `PadicHodge.propagatedRatToTorsion`,
  `PadicHodge.propagated_exact`, `PadicHodge.propagatedTorsionCondition_eq_bot_iff`.
-/

public section
noncomputable section

namespace PadicHodge

section BlochKatoTriple

/-- Period-comparison triple encoding Bloch–Kato `B_e`, `B_cris`, and `B_dR` maps out of `H1` with
compatible transition maps `eToCris` and `crisToDR`, cutting out `H¹_e ≤ H¹_f ≤ H¹_g`. -/
structure BlochKatoComparisonTriple (A : Type*) [CommSemiring A]
    (H1 H1e H1cris : Type*) {ι : Type*} (H1dR : ι → Type*)
    [AddCommMonoid H1] [Module A H1] [AddCommMonoid H1e] [Module A H1e]
    [AddCommMonoid H1cris] [Module A H1cris]
    [∀ i, AddCommMonoid (H1dR i)] [∀ i, Module A (H1dR i)] where
  /-- Comparison map to the `B_e`-cohomology target (`φ = 1` locus). -/
  mapBe : H1 →ₗ[A] H1e
  /-- Comparison map to the crystalline `B_cris`-cohomology target. -/
  mapCris : H1 →ₗ[A] H1cris
  /-- Family of de Rham comparison maps across places dividing `p`. -/
  mapDR : ∀ i, H1 →ₗ[A] H1dR i
  /-- Transition map from the `B_e` target to the `B_cris` target. -/
  eToCris : H1e →ₗ[A] H1cris
  /-- Transition maps from the `B_cris` target to each `B_dR` target. -/
  crisToDR : ∀ i, H1cris →ₗ[A] H1dR i
  /-- Factorization `eToCris ∘ mapBe = mapCris`. -/
  comp_eToCris : eToCris.comp mapBe = mapCris
  /-- Factorization `crisToDR i ∘ mapCris = mapDR i`. -/
  comp_crisToDR : ∀ i, (crisToDR i).comp mapCris = mapDR i

namespace BlochKatoComparisonTriple

variable {A H1 H1e H1cris : Type*} {ι : Type*} {H1dR : ι → Type*} [CommSemiring A]
  [AddCommMonoid H1] [Module A H1] [AddCommMonoid H1e] [Module A H1e]
  [AddCommMonoid H1cris] [Module A H1cris]
  [∀ i, AddCommMonoid (H1dR i)] [∀ i, Module A (H1dR i)]
  (T : BlochKatoComparisonTriple A H1 H1e H1cris H1dR)

/-- Bloch–Kato exponential subspace `H¹_e = ker(mapBe)`. -/
def h1e : Submodule A H1 := LinearMap.ker T.mapBe

/-- Bloch–Kato finite (crystalline) subspace `H¹_f = ker(mapCris)`. -/
def h1f : Submodule A H1 := LinearMap.ker T.mapCris

/-- Bloch–Kato geometric (de Rham) subspace `H¹_g = ⨅ i, ker(mapDR i)`. -/
def h1g : Submodule A H1 := ⨅ i, LinearMap.ker (T.mapDR i)

/-- Definitional expansion of `h1e`. -/
theorem h1e_def : T.h1e = LinearMap.ker T.mapBe := by rfl

/-- Definitional expansion of `h1f`. -/
theorem h1f_def : T.h1f = LinearMap.ker T.mapCris := by rfl

/-- Definitional expansion of `h1g`. -/
theorem h1g_def : T.h1g = ⨅ i, LinearMap.ker (T.mapDR i) := by rfl

/-- Membership in `H¹_e` is vanishing under `mapBe`. -/
@[simp, grind =] theorem mem_h1e_iff {x : H1} : x ∈ T.h1e ↔ T.mapBe x = 0 := by rfl

/-- Membership in `H¹_f` is vanishing under `mapCris`. -/
@[simp, grind =] theorem mem_h1f_iff {x : H1} : x ∈ T.h1f ↔ T.mapCris x = 0 := by rfl

/-- Membership in `H¹_g` is vanishing under every de Rham comparison map `mapDR i`. -/
@[simp, grind =] theorem mem_h1g_iff {x : H1} : x ∈ T.h1g ↔ ∀ i, T.mapDR i x = 0 := by
  simp only [h1g, Submodule.mem_iInf, LinearMap.mem_ker]

/-- **Inclusion `H¹_e ≤ H¹_f`.** -/
theorem h1e_le_h1f : T.h1e ≤ T.h1f := fun x hx ↦ by
  rw [T.mem_h1f_iff, ← T.comp_eToCris, LinearMap.comp_apply, T.mem_h1e_iff.mp hx, map_zero]

/-- **Inclusion `H¹_f ≤ H¹_g`.** -/
theorem h1f_le_h1g : T.h1f ≤ T.h1g := fun x hx ↦ T.mem_h1g_iff.mpr fun i ↦ by
  rw [← T.comp_crisToDR i, LinearMap.comp_apply, T.mem_h1f_iff.mp hx, map_zero]

/-- **Inclusion `H¹_e ≤ H¹_g`.** -/
theorem h1e_le_h1g : T.h1e ≤ T.h1g := T.h1e_le_h1f.trans T.h1f_le_h1g

end BlochKatoComparisonTriple

/-- Canonical instantiation of `BlochKatoComparisonTriple` from a Berger `BPair` `W` whose
period comparison map `W.toBdR` factors through an intermediate crystalline module `Wcris`. -/
def BPair.toBlochKatoComparisonTriple {A G Be BdRPlus BdR We WdR Wcris H1 : Type*}
    [CommRing A] [Group G] [CommRing Be] [CommRing BdRPlus] [CommRing BdR]
    [Algebra A Be] [MulSemiringAction G Be] [MulSemiringAction G BdRPlus] [MulSemiringAction G BdR]
    [Algebra Be BdR] [Algebra BdRPlus BdR]
    [AddCommGroup We] [Module Be We] [Module A We] [IsScalarTower A Be We]
    [AddCommGroup WdR] [Module Be WdR] [Module BdRPlus WdR] [Module BdR WdR]
    [IsScalarTower Be BdR WdR] [IsScalarTower BdRPlus BdR WdR]
    [Module A WdR] [IsScalarTower A Be WdR]
    [AddCommGroup Wcris] [Module A Wcris] [AddCommGroup H1] [Module A H1]
    (W : BPair G Be BdRPlus BdR We WdR)
    (loc : H1 →ₗ[A] We) (toCris : We →ₗ[A] Wcris) (crisToWdR : Wcris →ₗ[A] WdR)
    (hfactor : ∀ w : We, crisToWdR (toCris w) = W.toBdR w) :
    BlochKatoComparisonTriple A H1 We Wcris (fun _ : Unit ↦ WdR) where
  mapBe := loc
  mapCris := toCris.comp loc
  mapDR _ := (W.toBdR.restrictScalars A).comp loc
  eToCris := toCris
  crisToDR _ := crisToWdR
  comp_eToCris := rfl
  comp_crisToDR _ := LinearMap.ext fun x ↦ hfactor (loc x)

@[instance_reducible]
private def trivialMulSemiringActionUnit (R : Type*) [Semiring R] : MulSemiringAction Unit R where
  smul _ r := r
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl
  smul_one _ := rfl
  smul_mul _ _ _ := rfl

/-- Non-degenerate rational `BPair` witness exhibiting strict inclusions `H¹_e < H¹_f < H¹_g`. -/
theorem exists_strict_blochKatoComparisonTriple_bpair_rat :
    ∃ T : BlochKatoComparisonTriple ℚ (ℚ × ℚ × ℚ) (ℚ × ℚ × ℚ) (ℚ × ℚ) (fun _ : Unit ↦ ℚ),
      T.h1e < T.h1f ∧ T.h1f < T.h1g := by
  let _ : Algebra (ℚ × ℚ × ℚ) ℚ := (RingHom.fst ℚ (ℚ × ℚ)).toAlgebra
  have : IsScalarTower ℚ (ℚ × ℚ × ℚ) ℚ := .of_algebraMap_eq fun _ ↦ rfl
  let _ := trivialMulSemiringActionUnit (ℚ × ℚ × ℚ)
  let _ := trivialMulSemiringActionUnit ℚ
  have : SMulCommClass Unit (ℚ × ℚ × ℚ) ℚ := ⟨fun _ _ _ ↦ rfl⟩
  have : SMulCommClass Unit ℚ ℚ := ⟨fun _ _ _ ↦ rfl⟩
  have : SMulDistribClass Unit (ℚ × ℚ × ℚ) ℚ := ⟨fun _ _ _ ↦ rfl⟩
  have : SMulDistribClass Unit ℚ ℚ := ⟨fun _ _ _ ↦ rfl⟩
  let W := BPair.trivial (G := Unit) (Be := ℚ × ℚ × ℚ) (BdRPlus := ℚ) (BdR := ℚ)
  let toCris : (ℚ × ℚ × ℚ) →ₗ[ℚ] ℚ × ℚ :=
    (LinearMap.fst ℚ ℚ (ℚ × ℚ)).prod (LinearMap.fst ℚ ℚ ℚ ∘ₗ LinearMap.snd ℚ ℚ (ℚ × ℚ))
  let T := BPair.toBlochKatoComparisonTriple (A := ℚ) W LinearMap.id toCris
    (LinearMap.fst ℚ ℚ ℚ) fun _ ↦ rfl
  refine ⟨T, lt_of_le_of_ne T.h1e_le_h1f fun h ↦ ?_, lt_of_le_of_ne T.h1f_le_h1g fun h ↦ ?_⟩
  · have hmem : ((0 : ℚ), ((0 : ℚ), (1 : ℚ))) ∈ T.h1f := by
      simp [T, BPair.toBlochKatoComparisonTriple, toCris]
    rw [← h] at hmem
    simp [T, BPair.toBlochKatoComparisonTriple] at hmem
  · have hmem : ((0 : ℚ), ((1 : ℚ), (0 : ℚ))) ∈ T.h1g := T.mem_h1g_iff.mpr fun _ ↦ rfl
    rw [← h] at hmem
    simp [T, BPair.toBlochKatoComparisonTriple, toCris] at hmem

end BlochKatoTriple

section Propagation

variable {R H1Int H1Rat H1Tors : Type*} [Ring R]
  [AddCommGroup H1Int] [Module R H1Int] [AddCommGroup H1Rat] [Module R H1Rat]
  [AddCommGroup H1Tors] [Module R H1Tors]

/-- **Propagated integral-lattice local condition** `L_T = ι_*⁻¹(L)`. -/
def propagatedLatticeCondition (ι_star : H1Int →ₗ[R] H1Rat) (L : Submodule R H1Rat) :
    Submodule R H1Int :=
  L.comap ι_star

/-- Definitional expansion of `propagatedLatticeCondition`. -/
theorem propagatedLatticeCondition_def (ι_star : H1Int →ₗ[R] H1Rat) (L : Submodule R H1Rat) :
    propagatedLatticeCondition ι_star L = L.comap ι_star := by rfl

/-- Membership in `propagatedLatticeCondition` is membership of the image in `L`. -/
@[simp, grind =] theorem mem_propagatedLatticeCondition_iff {ι_star : H1Int →ₗ[R] H1Rat}
    {L : Submodule R H1Rat} {x : H1Int} :
    x ∈ propagatedLatticeCondition ι_star L ↔ ι_star x ∈ L := by rfl

/-- Monotonicity of `propagatedLatticeCondition` in `L`. -/
theorem propagatedLatticeCondition_mono (ι_star : H1Int →ₗ[R] H1Rat) :
    Monotone (propagatedLatticeCondition ι_star) := fun _ _ h ↦ Submodule.comap_mono h

/-- `ker ι_*` always lies inside `propagatedLatticeCondition ι_star L`. -/
theorem ker_le_propagatedLatticeCondition (ι_star : H1Int →ₗ[R] H1Rat) (L : Submodule R H1Rat) :
    LinearMap.ker ι_star ≤ propagatedLatticeCondition ι_star L := fun _ hx ↦ by
  rw [mem_propagatedLatticeCondition_iff, LinearMap.mem_ker.mp hx]
  exact L.zero_mem

/-- **Propagated discrete-torsion local condition** `L_{V/T} = π_*(L)`. -/
def propagatedTorsionCondition (π_star : H1Rat →ₗ[R] H1Tors) (L : Submodule R H1Rat) :
    Submodule R H1Tors :=
  L.map π_star

/-- Definitional expansion of `propagatedTorsionCondition`. -/
theorem propagatedTorsionCondition_def (π_star : H1Rat →ₗ[R] H1Tors) (L : Submodule R H1Rat) :
    propagatedTorsionCondition π_star L = L.map π_star := by rfl

/-- Membership in `propagatedTorsionCondition` is existence of a preimage in `L`. -/
@[simp, grind =] theorem mem_propagatedTorsionCondition_iff {π_star : H1Rat →ₗ[R] H1Tors}
    {L : Submodule R H1Rat} {y : H1Tors} :
    y ∈ propagatedTorsionCondition π_star L ↔ ∃ x ∈ L, π_star x = y := Submodule.mem_map

/-- Monotonicity of `propagatedTorsionCondition` in `L`. -/
theorem propagatedTorsionCondition_mono (π_star : H1Rat →ₗ[R] H1Tors) :
    Monotone (propagatedTorsionCondition π_star) := fun _ _ h ↦ Submodule.map_mono h

/-- Induced injective map `L_T ⧸ (ker ι_*) →ₗ[R] L`. -/
def propagatedLatticeQuotientToRat (ι_star : H1Int →ₗ[R] H1Rat) (L : Submodule R H1Rat) :
    (propagatedLatticeCondition ι_star L ⧸
      (LinearMap.ker ι_star).submoduleOf (propagatedLatticeCondition ι_star L)) →ₗ[R] L :=
  Submodule.liftQ _
    ((ι_star.domRestrict (propagatedLatticeCondition ι_star L)).codRestrict L fun x ↦ x.2)
    fun _ hx ↦ Subtype.ext (LinearMap.mem_ker.mp hx)

/-- Evaluation of `propagatedLatticeQuotientToRat` on a quotient class. -/
@[simp] theorem coe_propagatedLatticeQuotientToRat_mk (ι_star : H1Int →ₗ[R] H1Rat)
    (L : Submodule R H1Rat) (x : propagatedLatticeCondition ι_star L) :
    (propagatedLatticeQuotientToRat ι_star L (Submodule.Quotient.mk x) : H1Rat) = ι_star x.1 := by
  rfl

/-- `propagatedLatticeQuotientToRat` is injective. -/
theorem propagatedLatticeQuotientToRat_injective (ι_star : H1Int →ₗ[R] H1Rat)
    (L : Submodule R H1Rat) :
    Function.Injective (propagatedLatticeQuotientToRat ι_star L) := by
  rw [← LinearMap.ker_eq_bot]
  refine (Submodule.eq_bot_iff _).mpr fun q hq ↦ ?_
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  exact (Submodule.Quotient.mk_eq_zero _).mpr (LinearMap.mem_ker.mpr (congrArg Subtype.val hq))

/-- Induced surjective map `L →ₗ[R] L_{V/T}` onto the propagated torsion condition. -/
def propagatedRatToTorsion (π_star : H1Rat →ₗ[R] H1Tors) (L : Submodule R H1Rat) :
    L →ₗ[R] propagatedTorsionCondition π_star L :=
  (π_star.domRestrict L).codRestrict (propagatedTorsionCondition π_star L) fun x ↦
    Submodule.mem_map_of_mem x.2

/-- Evaluation of `propagatedRatToTorsion`. -/
@[simp] theorem coe_propagatedRatToTorsion_apply (π_star : H1Rat →ₗ[R] H1Tors)
    (L : Submodule R H1Rat) (x : L) :
    (propagatedRatToTorsion π_star L x : H1Tors) = π_star x.1 := by rfl

/-- `propagatedRatToTorsion` is surjective. -/
theorem propagatedRatToTorsion_surjective (π_star : H1Rat →ₗ[R] H1Tors) (L : Submodule R H1Rat) :
    Function.Surjective (propagatedRatToTorsion π_star L) := by
  rintro ⟨_, x, hxL, rfl⟩
  exact ⟨⟨x, hxL⟩, rfl⟩

/-- **Exactness of Bloch–Kato lattice/torsion propagation.** If `H¹(T) →[ι_*] H¹(V) →[π_*] H¹(V/T)`
is exact, then `0 → L_T ⧸ (ker ι_*) → L → L_{V/T} → 0` is short exact at `L`. -/
theorem propagated_exact {ι_star : H1Int →ₗ[R] H1Rat} {π_star : H1Rat →ₗ[R] H1Tors}
    (hEx : Function.Exact ι_star π_star) (L : Submodule R H1Rat) :
    Function.Exact (propagatedLatticeQuotientToRat ι_star L)
      (propagatedRatToTorsion π_star L) := by
  rw [LinearMap.exact_iff]
  ext y
  rw [LinearMap.mem_ker, Subtype.ext_iff, coe_propagatedRatToTorsion_apply, ZeroMemClass.coe_zero,
    ← LinearMap.mem_ker, hEx.linearMap_ker_eq, LinearMap.mem_range, LinearMap.mem_range]
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨Submodule.Quotient.mk ⟨x, ?_⟩, Subtype.ext hx⟩, ?_⟩
  · change ι_star x ∈ L
    rw [hx]
    exact y.2
  · rintro ⟨q, rfl⟩
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    exact ⟨x.1, rfl⟩

/-- Characterization of vanishing of the propagated torsion condition under exactness. -/
theorem propagatedTorsionCondition_eq_bot_iff {ι_star : H1Int →ₗ[R] H1Rat}
    {π_star : H1Rat →ₗ[R] H1Tors} (hEx : Function.Exact ι_star π_star) (L : Submodule R H1Rat) :
    propagatedTorsionCondition π_star L = ⊥ ↔ L ≤ LinearMap.range ι_star := by
  rw [eq_bot_iff, propagatedTorsionCondition_def, Submodule.map_le_iff_le_comap]
  change L ≤ LinearMap.ker π_star ↔ L ≤ LinearMap.range ι_star
  rw [hEx.linearMap_ker_eq]

end Propagation

end PadicHodge
