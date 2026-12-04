module

public import PaperLib.RepresentationTheory.Reductive.SiegelBernsteinCore.CommensuratorDensity
public import PaperLib.RepresentationTheory.Reductive.SiegelBernsteinCore.PadicAdmissibility
public import PaperLib.RepresentationTheory.Reductive.SiegelBernsteinCore.RationalCharacters
public import PaperLib.RepresentationTheory.Reductive.SiegelBernsteinCore.SiegelReduction
public import PaperLib.RepresentationTheory.Reductive.SiegelBernsteinCore.SiegelVolume
public import PaperLib.RepresentationTheory.Reductive.SiegelBernsteinCore.SupercuspidalBernstein

/-!
# Siegel Reduction, Borel–Harish-Chandra, Commensurator Density, and Bernstein Admissibility Core

This module synthesizes the unconditional theory developed across the six submodules under
`PaperLib/RepresentationTheory/Reductive/SiegelBernsteinCore/` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Reductive `ℚ`-group forward Borel–Harish-Chandra, Godement, and commensurator synthesis**
   (`PaperLib.HopfAlgebra`):
   - `PaperLib.HopfAlgebra.borel_harish_chandra_forward_and_commensurator`: combines Borel rational
     commensurator containment `G(ℚ) ≤ Comm(Γ)`, triviality of `GroupLike ℚ H` when `Γ` is a Haar
     lattice, and triviality of both rational cocharacters and characters when `Γ` is uniform.
   - `PaperLib.HopfAlgebra.isLattice_integralSubgroup_specialLinear_unconditional` and
     `PaperLib.HopfAlgebra.isLattice_of_isArithmeticSubgroupOf_specialLinear_unconditional`:
     unconditional Haar-lattice theorem for integral and arithmetic subgroups of `SL_n` as a closed
     linear algebraic `ℚ`-group `realPointsSubgroup (SpecialLinear.definingHopfIdeal ℚ n)`,
     transported directly from `isLattice_range_map_intCast_unconditional` along the topological
     group isomorphism `SL (Fin n) ℝ ≃ₜ* ↥(realPointsSubgroup I_n)`.
   - `PaperLib.HopfAlgebra.specialLinear_arithmetic_core`: unconditional synthesis for `SL_n`
     (density of rational points and commensurators, Haar-lattice property for every arithmetic
     subgroup, and non-uniformity for `SL₂`), together with `SO_n` rational-cocharacter triviality
     and the absence of arithmetic lattices in `GL₁`.
2. **Siegel reduction, finite covolume, Mahler–Godement, and rational bilinear forms**
   (`PaperLib.Matrix.SpecialLinearGroup`):
   - `PaperLib.Matrix.SpecialLinearGroup.arithmetic_lattice_and_dense_commensurator`: every
     arithmetic subgroup `Γ ≤ SL (Fin n) ℝ` is a lattice with dense commensurator and positive
     finite covolume, bounded for `SL_n(ℤ)` by the finite Haar measure of the covering Siegel set
     `siegelSet n (2 / √3) (1 / 2)`.
   - `PaperLib.Matrix.SpecialLinearGroup.siegel_mahler_godement_synthesis`: unified Siegel
     covering, finite Siegel Haar measure, Mahler compactness criterion, and Mahler–Godement
     cocompactness characterization for closed subgroups of `SL_n(ℝ)`.
   - `PaperLib.Matrix.SpecialLinearGroup.lorentz_soRatForm_commensurator_synthesis`: rational-point
     commensurator containment and identity-component weak approximation for rational bilinear-form
     groups `SO(J, ℝ)`.
3. **Smooth `p`-adic admissibility and Bernstein–Schur synthesis** (`PaperLib.PadicReductive`):
   - `PaperLib.PadicReductive.isAdmissible_gl_of_borel_or_cartan_supercuspidal`: complete
     admissibility dichotomy for irreducible smooth `ℂ`-representations of `GL_n(F)` combining
     Borel Jacquet non-supercuspidal descent with Cartan-contraction supercuspidal averaging.
   - `PaperLib.PadicReductive.isAdmissible_gl_and_bernstein_schur_synthesis`: unified `GL_n(F)`
     dichotomy, `SL_n(F)` Borel non-supercuspidal admissibility, and Bernstein–Schur center-finite
     Hecke algebra dimension bounds.
-/

public section

open Cardinal MeasureTheory Topology
open PaperLib
open scoped LaurentPolynomial Pointwise

/-! ## Pillar 1: Reductive `ℚ`-Group Borel–Harish-Chandra, Godement, and Commensurator Core -/

namespace PaperLib.HopfAlgebra

open _root_.HopfAlgebra

private def slRealPointsContinuousMulEquiv (n : ℕ) :
    Matrix.SpecialLinearGroup (Fin n) ℝ ≃ₜ*
      ↥(realPointsSubgroup (TauCeti.SpecialLinear.definingHopfIdeal ℚ n)) where
  toFun g :=
    ⟨Matrix.SpecialLinearGroup.toGL g, by
      rw [realPointsSubgroup_specialLinear, MonoidHom.mem_ker, ← Units.val_eq_one,
        Matrix.GeneralLinearGroup.val_det_apply]
      exact g.2⟩
  invFun g :=
    ⟨(g.1 : Matrix (Fin n) (Fin n) ℝ), by
      let x : Matrix.GeneralLinearGroup (Fin n) ℝ := g.1
      have hx : x ∈ realPointsSubgroup (TauCeti.SpecialLinear.definingHopfIdeal ℚ n) := g.2
      rw [realPointsSubgroup_specialLinear, MonoidHom.mem_ker, ← Units.val_eq_one,
        Matrix.GeneralLinearGroup.val_det_apply] at hx
      exact hx⟩
  left_inv _ := by ext i j; rfl
  right_inv _ := Subtype.ext (Units.ext rfl)
  map_mul' _ _ := Subtype.ext (Units.ext rfl)
  continuous_toFun := Matrix.SpecialLinearGroup.continuous_toGL.subtype_mk _
  continuous_invFun := (Units.continuous_val.comp continuous_subtype_val).subtype_mk _

private lemma map_slRealPoints_intRange (n : ℕ) :
    (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) :
      Matrix.SpecialLinearGroup (Fin n) ℤ →* Matrix.SpecialLinearGroup (Fin n) ℝ).range.map
        (slRealPointsContinuousMulEquiv n).toMonoidHom =
      integralSubgroup (TauCeti.SpecialLinear.definingHopfIdeal ℚ n) := by
  ext g
  simp only [Subgroup.mem_map, MonoidHom.mem_range, mem_integralSubgroup_iff]
  constructor
  · rintro ⟨_, ⟨γ, rfl⟩, rfl⟩
    exact ⟨Matrix.SpecialLinearGroup.toGL γ, Units.ext (Matrix.ext fun _ _ ↦ rfl)⟩
  · rintro ⟨u, hu⟩
    let x : Matrix.GeneralLinearGroup (Fin n) ℝ := g.1
    have hx : x ∈ realPointsSubgroup (TauCeti.SpecialLinear.definingHopfIdeal ℚ n) := g.2
    have hdetR : ((u : Matrix (Fin n) (Fin n) ℤ).det : ℝ) = 1 := by
      have h1 : (x : Matrix (Fin n) (Fin n) ℝ).det = 1 := by
        rw [realPointsSubgroup_specialLinear, MonoidHom.mem_ker, ← Units.val_eq_one,
          Matrix.GeneralLinearGroup.val_det_apply] at hx
        exact hx
      have h2 : (x : Matrix (Fin n) (Fin n) ℝ) =
          (Int.castRingHom ℝ).mapMatrix (u : Matrix (Fin n) (Fin n) ℤ) := by
        change (g.1 : Matrix (Fin n) (Fin n) ℝ) = _
        rw [← hu]; rfl
      rw [h2, ← RingHom.map_det] at h1
      simpa using h1
    have hdetZ : (u : Matrix (Fin n) (Fin n) ℤ).det = 1 := by exact_mod_cast hdetR
    refine ⟨Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)
      ⟨(u : Matrix (Fin n) (Fin n) ℤ), hdetZ⟩, ⟨⟨(u : Matrix (Fin n) (Fin n) ℤ), hdetZ⟩, rfl⟩, ?_⟩
    apply Subtype.ext
    apply Units.ext
    ext i j
    change ((u : Matrix (Fin n) (Fin n) ℤ) i j : ℝ) = (g.1 : Matrix (Fin n) (Fin n) ℝ) i j
    rw [← hu]
    rfl

/-- **Unconditional Borel–Harish-Chandra, Godement, and Commensurator Synthesis**: for any
connected reductive `ℚ`-group `G = Spec(O(GL_{n, ℚ}) / I)` and any arithmetic subgroup
`Γ ≤ G(ℝ)`:
1. `G(ℚ) ≤ Comm(Γ)`;
2. if `Γ` is a lattice for some Haar measure `μ` on `G(ℝ)`, then `G` has trivial `ℚ`-character
   group `GroupLike ℚ H`;
3. if `Γ` is a uniform lattice, then both `ℚ`-cocharacters `H →ₐc[ℚ] ℚ[T; T⁻¹]` and
   `ℚ`-characters `GroupLike ℚ H` are trivial. -/
theorem borel_harish_chandra_forward_and_commensurator {n : ℕ}
    (I : TauCeti.HopfIdeal ℚ (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n))
    (hRed : TauCeti.reductiveCommHopfAlgProperty ℚ (generalLinearQuotient ℚ n I))
    {Γ : Subgroup ↥(realPointsSubgroup I)} (hΓ : IsArithmeticSubgroupOf I Γ) :
    ratPointsSubgroup I ≤ Subgroup.Commensurable.commensurator Γ ∧
      (∀ (μ : Measure ↥(realPointsSubgroup I)) [μ.IsHaarMeasure],
        Γ.IsLattice μ → Subsingleton (GroupLike ℚ (generalLinearQuotient ℚ n I).obj)) ∧
      (Γ.IsUniformLattice →
        Subsingleton ((generalLinearQuotient ℚ n I).obj →ₐc[ℚ] LaurentPolynomial ℚ) ∧
          Subsingleton (GroupLike ℚ (generalLinearQuotient ℚ n I).obj)) :=
  ⟨ratPointsSubgroup_le_commensurator_of_isArithmeticSubgroupOf hΓ,
    fun μ _ hLat ↦ subsingleton_groupLike_of_isLattice I hRed hΓ μ hLat,
    fun hUnif ↦ ⟨subsingleton_laurentBialgHom_of_isUniformLattice I hΓ hUnif,
      subsingleton_groupLike_of_isUniformLattice I hRed hΓ hUnif⟩⟩

/-- **Unconditional Haar-Lattice Theorem for `SL_n(ℤ)` as an Algebraic `ℚ`-Group**: for every
`n : ℕ` and every left Haar measure `μ` on `realPointsSubgroup (SpecialLinear.definingHopfIdeal
ℚ n)`, the integral subgroup `integralSubgroup (SpecialLinear.definingHopfIdeal ℚ n)` is a lattice,
transported directly from `Matrix.SpecialLinearGroup.isLattice_range_map_intCast_unconditional` via
the continuous group isomorphism `SL (Fin n) ℝ ≃ₜ* ↥(realPointsSubgroup I_n)`. -/
theorem isLattice_integralSubgroup_specialLinear_unconditional (n : ℕ)
    (μ : Measure ↥(realPointsSubgroup (TauCeti.SpecialLinear.definingHopfIdeal ℚ n)))
    [μ.IsHaarMeasure] :
    (integralSubgroup (TauCeti.SpecialLinear.definingHopfIdeal ℚ n)).IsLattice μ := by
  let I := TauCeti.SpecialLinear.definingHopfIdeal ℚ n
  let e := slRealPointsContinuousMulEquiv n
  let _ : MeasurableSpace (Matrix.SpecialLinearGroup (Fin n) ℝ) := borel _
  have : BorelSpace (Matrix.SpecialLinearGroup (Fin n) ℝ) := ⟨rfl⟩
  let ν : Measure (Matrix.SpecialLinearGroup (Fin n) ℝ) := Measure.map e.symm μ
  have _ : ν.IsHaarMeasure := e.symm.isHaarMeasure_map μ
  let Λ : Subgroup (Matrix.SpecialLinearGroup (Fin n) ℝ) :=
    (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) :
      Matrix.SpecialLinearGroup (Fin n) ℤ →* Matrix.SpecialLinearGroup (Fin n) ℝ).range
  have hLatΛ : Λ.IsLattice ν :=
    Matrix.SpecialLinearGroup.isLattice_range_map_intCast_unconditional n ν
  obtain ⟨F, hF⟩ := hLatΛ.hasFundamentalDomain.ExistsIsFundamentalDomain
  have hmp_symm : MeasurePreserving e.symm μ ν :=
    ⟨e.symm.continuous.measurable, rfl⟩
  let eΓ : integralSubgroup I ≃ Λ :=
    { toFun γ :=
        ⟨e.symm γ.1, by
          have hmem : γ.1 ∈ Λ.map e.toMonoidHom := by
            rw [map_slRealPoints_intRange n]
            exact γ.2
          obtain ⟨x, hx, hxe⟩ := Subgroup.mem_map.mp hmem
          have hx' : e.symm γ.1 = x := by
            rw [← hxe]
            exact e.symm_apply_apply x
          rwa [hx']⟩
      invFun γ :=
        ⟨e γ.1, by
          rw [← map_slRealPoints_intRange n]
          exact Subgroup.mem_map.mpr ⟨γ.1, γ.2, rfl⟩⟩
      left_inv γ := Subtype.ext (e.apply_symm_apply γ.1)
      right_inv γ := Subtype.ext (e.symm_apply_apply γ.1) }
  have hF' : IsFundamentalDomain (integralSubgroup I) (e '' F) μ := by
    refine hF.image_of_equiv e.toEquiv hmp_symm.quasiMeasurePreserving eΓ fun γ x ↦ ?_
    change e (e.symm γ.1 * x) = γ.1 * e x
    rw [map_mul, e.apply_symm_apply]
  have hmeas_F' : μ (e '' F) = ν F := by
    have hpre : e '' F = e.symm ⁻¹' F := Set.ext fun y ↦
      ⟨fun ⟨x, hx, hxy⟩ ↦ by simpa [← hxy] using hx,
        fun hy ↦ ⟨e.symm y, hy, e.apply_symm_apply y⟩⟩
    rw [hpre]
    exact hmp_symm.measure_preimage hF.nullMeasurableSet
  have _ : Countable (integralSubgroup I) := Subgroup.countable_of_discreteTopology _
  have _ : Countable Λ := eΓ.symm.injective.countable
  refine ⟨inferInstance, ⟨e '' F, hF'⟩, ?_⟩
  rw [hF'.covolume_eq_volume μ, hmeas_F', ← hF.covolume_eq_volume ν]
  exact hLatΛ.covolume_lt_top

/-- **Unconditional Haar-Lattice Theorem for Arithmetic Subgroups of `SL_n`**: every arithmetic
subgroup `Γ` of `realPointsSubgroup (SpecialLinear.definingHopfIdeal ℚ n)` is a lattice for every
left Haar measure `μ`. -/
theorem isLattice_of_isArithmeticSubgroupOf_specialLinear_unconditional {n : ℕ}
    {Γ : Subgroup ↥(realPointsSubgroup (TauCeti.SpecialLinear.definingHopfIdeal ℚ n))}
    (hΓ : IsArithmeticSubgroupOf (TauCeti.SpecialLinear.definingHopfIdeal ℚ n) Γ)
    (μ : Measure ↥(realPointsSubgroup (TauCeti.SpecialLinear.definingHopfIdeal ℚ n)))
    [μ.IsHaarMeasure] :
    Γ.IsLattice μ :=
  ((isArithmeticSubgroupOf_iff.mp hΓ).isLattice_iff μ).mpr
    (isLattice_integralSubgroup_specialLinear_unconditional n μ)

/-- **Special Linear Arithmetic Core Synthesis**: unconditional synthesis across `SL_n`, `SO_n`,
and `GL₁` under standard Lean axioms:
1. for every `n : ℕ`, `SL_n(ℚ)` is dense in `SL_n(ℝ)`, and every arithmetic subgroup `Γ ≤ SL_n(ℝ)`
   is a Haar lattice with dense commensurator;
2. no arithmetic subgroup of `SL₂(ℝ)` is a uniform lattice;
3. for every `n : ℕ`, `SO_{n, ℚ}` admits only the trivial rational cocharacter;
4. no arithmetic subgroup of `GL₁(ℝ)` is a Haar lattice for any Haar measure. -/
theorem specialLinear_arithmetic_core :
    (∀ n : ℕ,
      Dense (ratPointsSubgroup (TauCeti.SpecialLinear.definingHopfIdeal ℚ n) :
        Set ↥(realPointsSubgroup (TauCeti.SpecialLinear.definingHopfIdeal ℚ n))) ∧
      (∀ (Γ : Subgroup ↥(realPointsSubgroup (TauCeti.SpecialLinear.definingHopfIdeal ℚ n))),
        IsArithmeticSubgroupOf (TauCeti.SpecialLinear.definingHopfIdeal ℚ n) Γ →
          Dense (Subgroup.Commensurable.commensurator Γ :
            Set ↥(realPointsSubgroup (TauCeti.SpecialLinear.definingHopfIdeal ℚ n))) ∧
          ∀ (μ : Measure ↥(realPointsSubgroup (TauCeti.SpecialLinear.definingHopfIdeal ℚ n)))
            [μ.IsHaarMeasure], Γ.IsLattice μ)) ∧
    (∀ (Γ : Subgroup ↥(realPointsSubgroup (TauCeti.SpecialLinear.definingHopfIdeal ℚ 2))),
      IsArithmeticSubgroupOf (TauCeti.SpecialLinear.definingHopfIdeal ℚ 2) Γ →
        ¬ Γ.IsUniformLattice) ∧
    (∀ n : ℕ,
      Subsingleton ((generalLinearQuotient ℚ n
        (TauCeti.SpecialOrthogonal.definingHopfIdeal ℚ n)).obj →ₐc[ℚ] LaurentPolynomial ℚ)) ∧
    (∀ (Γ : Subgroup ↥(realPointsSubgroup
        (⊥ : TauCeti.HopfIdeal ℚ (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ 1)))),
      IsArithmeticSubgroupOf
        (⊥ : TauCeti.HopfIdeal ℚ (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ 1)) Γ →
      ∀ (μ : Measure ↥(realPointsSubgroup
        (⊥ : TauCeti.HopfIdeal ℚ (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ 1))))
        [μ.IsHaarMeasure], ¬ Γ.IsLattice μ) := by
  refine ⟨fun n ↦ ⟨dense_ratPointsSubgroup_specialLinear n, fun Γ hΓ ↦
    ⟨Matrix.SpecialLinearGroup.dense_commensurator_of_isArithmeticSubgroupOf_specialLinear hΓ,
      fun μ _ ↦ isLattice_of_isArithmeticSubgroupOf_specialLinear_unconditional hΓ μ⟩⟩,
    fun _ hΓ ↦ not_isUniformLattice_of_isArithmeticSubgroupOf_specialLinear_two hΓ,
    fun n ↦ (subsingleton_iff_forall_eq
      ((Bialgebra.unitBialgHom ℚ (LaurentPolynomial ℚ)).comp (Bialgebra.counitBialgHom ℚ _))).mpr
      fun φ ↦ BialgHom.ext (forall_laurentBialgHom_eq_counit_specialOrthogonal n φ),
    fun _ hΓ μ _ ↦ not_isLattice_of_isArithmeticSubgroupOf_generalLinear_one hΓ μ⟩

end PaperLib.HopfAlgebra

/-! ## Pillar 2: Siegel Reduction, Finite Covolume, Mahler–Godement, and Bilinear Forms -/

namespace PaperLib.Matrix.SpecialLinearGroup

open _root_.Matrix _root_.Matrix.SpecialLinearGroup

/-- **Arithmetic Lattice and Dense Commensurator Synthesis for `SL_n(ℝ)`**: for every `n : ℕ`,
every arithmetic subgroup `Γ ≤ SL (Fin n) ℝ`, and every left Haar measure `μ` on `SL (Fin n) ℝ`,
`Γ` is a lattice with dense commensurator and strictly positive finite covolume; moreover, the
covolume of `SL (Fin n) ℤ` is bounded above by the finite Haar measure of the covering Siegel set
`siegelSet n (2 / √3) (1 / 2)`. -/
theorem arithmetic_lattice_and_dense_commensurator {n : ℕ}
    (Γ : Subgroup (SpecialLinearGroup (Fin n) ℝ)) [IsArithmeticSubgroup Γ]
    [MeasurableSpace (SpecialLinearGroup (Fin n) ℝ)]
    [BorelSpace (SpecialLinearGroup (Fin n) ℝ)]
    (μ : Measure (SpecialLinearGroup (Fin n) ℝ)) [μ.IsHaarMeasure] :
    Γ.IsLattice μ ∧
      Dense (Subgroup.Commensurable.commensurator Γ : Set (SpecialLinearGroup (Fin n) ℝ)) ∧
      0 < covolume Γ (SpecialLinearGroup (Fin n) ℝ) μ ∧
      covolume Γ (SpecialLinearGroup (Fin n) ℝ) μ < ⊤ ∧
      covolume (map (Int.castRingHom ℝ) :
        SpecialLinearGroup (Fin n) ℤ →* SpecialLinearGroup (Fin n) ℝ).range
        (SpecialLinearGroup (Fin n) ℝ) μ ≤ μ (siegelSet n (2 / Real.sqrt 3) (1 / 2)) ∧
      μ (siegelSet n (2 / Real.sqrt 3) (1 / 2)) < ⊤ := by
  have hLat : Γ.IsLattice μ := isLattice_of_isArithmeticSubgroup_unconditional Γ μ
  have _ : SecondCountableTopology (SpecialLinearGroup (Fin n) ℝ) :=
    (Topology.IsInducing.mk rfl :
      Topology.IsInducing (fun g : SpecialLinearGroup (Fin n) ℝ ↦
        (g.1 : Fin n → Fin n → ℝ))).secondCountableTopology
  have _ : DiscreteTopology Γ := hLat.discreteTopology
  have _ : Countable Γ := Γ.countable_of_discreteTopology
  have ht_pos : (0 : ℝ) < 2 / Real.sqrt 3 :=
    div_pos zero_lt_two (Real.sqrt_pos.mpr (by norm_num))
  exact ⟨hLat, dense_commensurator_of_isArithmeticSubgroup Γ,
    Subgroup.IsLattice.covolume_pos Γ μ (NeZero.ne μ),
    hLat.covolume_lt_top,
    covolume_range_map_intCast_le_siegelSet n le_rfl le_rfl μ,
    measure_siegelSet_lt_top n ht_pos μ⟩

/-- **Unified Siegel–Mahler–Godement Reduction Synthesis**: for every `n : ℕ`, covering Siegel
parameters `2 / √3 ≤ t` and `1 / 2 ≤ u`, left Haar measure `μ` on `SL (Fin n) ℝ`, and closed
subgroup `H ≤ SL (Fin n) ℝ`:
1. `siegelSet n t u * SL_n(ℤ) = Set.univ` and `μ (siegelSet n t u) < ⊤`;
2. `H` is covered by `K * SL_n(ℤ)` for a compact set `K` if and only if nonzero integer vectors
   have uniformly bounded-below Euclidean norms under `H` (Mahler compactness criterion);
3. `SL_n(ℤ) ∩ H` is a uniform lattice in `H` if and only if `H * SL_n(ℤ)` is closed in `SL_n(ℝ)`
   and `H` satisfies the Mahler uniform lower bound. -/
theorem siegel_mahler_godement_synthesis (n : ℕ) {t u : ℝ} (ht : 2 / Real.sqrt 3 ≤ t)
    (hu : 1 / 2 ≤ u) [MeasurableSpace (SpecialLinearGroup (Fin n) ℝ)]
    [BorelSpace (SpecialLinearGroup (Fin n) ℝ)]
    (μ : Measure (SpecialLinearGroup (Fin n) ℝ)) [μ.IsHaarMeasure]
    (H : Subgroup (SpecialLinearGroup (Fin n) ℝ))
    (hH : IsClosed (H : Set (SpecialLinearGroup (Fin n) ℝ))) :
    siegelSet n t u * ((map (Int.castRingHom ℝ) :
      SpecialLinearGroup (Fin n) ℤ →* SpecialLinearGroup (Fin n) ℝ).range :
        Set (SpecialLinearGroup (Fin n) ℝ)) = Set.univ ∧
    μ (siegelSet n t u) < ⊤ ∧
    ((∃ K : Set (SpecialLinearGroup (Fin n) ℝ), IsCompact K ∧
      (H : Set (SpecialLinearGroup (Fin n) ℝ)) ⊆ K * ((map (Int.castRingHom ℝ) :
        SpecialLinearGroup (Fin n) ℤ →* SpecialLinearGroup (Fin n) ℝ).range :
          Set (SpecialLinearGroup (Fin n) ℝ))) ↔
      ∃ ε : ℝ, 0 < ε ∧ ∀ h ∈ H, ∀ v : Fin n → ℤ, v ≠ 0 →
        ε ≤ ‖WithLp.toLp 2 ((h : Matrix (Fin n) (Fin n) ℝ).mulVec (fun i ↦ (v i : ℝ)))‖) ∧
    (((map (Int.castRingHom ℝ) :
      SpecialLinearGroup (Fin n) ℤ →* SpecialLinearGroup (Fin n) ℝ).range.subgroupOf
        H).IsUniformLattice ↔
      IsClosed ((H : Set (SpecialLinearGroup (Fin n) ℝ)) * ((map (Int.castRingHom ℝ) :
        SpecialLinearGroup (Fin n) ℤ →* SpecialLinearGroup (Fin n) ℝ).range :
          Set (SpecialLinearGroup (Fin n) ℝ))) ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ h ∈ H, ∀ v : Fin n → ℤ, v ≠ 0 →
        ε ≤ ‖WithLp.toLp 2 ((h : Matrix (Fin n) (Fin n) ℝ).mulVec (fun i ↦ (v i : ℝ)))‖) := by
  have ht_pos : 0 < t :=
    lt_of_lt_of_le (div_pos zero_lt_two (Real.sqrt_pos.mpr (by norm_num))) ht
  exact ⟨siegelSet_mul_int_eq_univ n ht hu,
    measure_siegelSet_lt_top n ht_pos μ,
    exists_isCompact_mul_int_iff_mahler (H : Set (SpecialLinearGroup (Fin n) ℝ)),
    isUniformLattice_int_subgroupOf_iff_isClosed_mul_and_mahler H hH⟩

/-- **Rational Bilinear-Form Commensurator Synthesis**: for any invertible rational matrix
`J : Matrix ι ι ℚ` and any subgroup `Γ ≤ soRatFormGroup J` commensurable with
`soRatFormIntSubgroup J`, the rational points `soRatFormRatSubgroup J` lie in `commensurator Γ`
(in particular in `commensurator (soRatFormIntSubgroup J)`), and the identity component
`connectedComponent 1` of `soRatFormGroup J` is contained in the closure of `commensurator Γ`. -/
theorem lorentz_soRatForm_commensurator_synthesis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (J : Matrix ι ι ℚ) (hJ : IsUnit J.det) {Γ : Subgroup ↥(soRatFormGroup J)}
    (hΓ : Γ.Commensurable (soRatFormIntSubgroup J)) :
    soRatFormRatSubgroup J ≤ Subgroup.Commensurable.commensurator (soRatFormIntSubgroup J) ∧
      soRatFormRatSubgroup J ≤ Subgroup.Commensurable.commensurator Γ ∧
      connectedComponent (1 : ↥(soRatFormGroup J)) ⊆
        closure (Subgroup.Commensurable.commensurator (soRatFormIntSubgroup J) :
          Set ↥(soRatFormGroup J)) ∧
      connectedComponent (1 : ↥(soRatFormGroup J)) ⊆
        closure (Subgroup.Commensurable.commensurator Γ : Set ↥(soRatFormGroup J)) := by
  have hleΓ : soRatFormRatSubgroup J ≤ Subgroup.Commensurable.commensurator Γ := by
    rw [Subgroup.Commensurable.eq hΓ]
    exact soRatFormRatSubgroup_le_commensurator_soRatFormIntSubgroup J
  exact ⟨soRatFormRatSubgroup_le_commensurator_soRatFormIntSubgroup J, hleΓ,
    connectedComponent_one_subset_closure_commensurator_soRatForm hJ (.refl _),
    connectedComponent_one_subset_closure_commensurator_soRatForm hJ hΓ⟩

private example :
    let _ : MeasurableSpace (SpecialLinearGroup (Fin 2) ℝ) := borel _
    let Γ₂ : Subgroup (SpecialLinearGroup (Fin 2) ℝ) :=
      (SpecialLinearGroup.map (Int.castRingHom ℝ)).range
    let J₁ : Matrix (Fin 3) (Fin 3) ℚ := Matrix.diagonal ![-1, 1, 1]
    let J₂ : Matrix (Fin 3) (Fin 3) ℚ := Matrix.diagonal ![1, 1, -3]
    (∃ g : SpecialLinearGroup (Fin 2) ℝ, g ≠ 1 ∧ g ∈ siegelSet 2 (2 / Real.sqrt 3) (1 / 2)) ∧
      (coneHaarMeasure 2).IsHaarMeasure ∧
      Γ₂.IsLattice (coneHaarMeasure 2) ∧
      0 < covolume Γ₂ (SpecialLinearGroup (Fin 2) ℝ) (coneHaarMeasure 2) ∧
      Dense (Subgroup.Commensurable.commensurator Γ₂ : Set (SpecialLinearGroup (Fin 2) ℝ)) ∧
      connectedComponent (1 : ↥(soRatFormGroup J₁)) ⊆
        closure (Subgroup.Commensurable.commensurator (soRatFormIntSubgroup J₁) :
          Set ↥(soRatFormGroup J₁)) ∧
      connectedComponent (1 : ↥(soRatFormGroup J₂)) ⊆
        closure (Subgroup.Commensurable.commensurator (soRatFormIntSubgroup J₂) :
          Set ↥(soRatFormGroup J₂)) := by
  let _ : MeasurableSpace (SpecialLinearGroup (Fin 2) ℝ) := borel _
  obtain ⟨hHaar, hLatAll⟩ := isLattice_and_covolume_pos_lt_top_fin_two
  obtain ⟨hLat, hPos, _, _⟩ := hLatAll (coneHaarMeasure 2)
  have hJ₁ : IsUnit (Matrix.diagonal ![-1, 1, 1] : Matrix (Fin 3) (Fin 3) ℚ).det := by
    rw [isUnit_iff_ne_zero]; simp [Matrix.det_diagonal, Fin.prod_univ_three]
  have hJ₂ : IsUnit (Matrix.diagonal ![1, 1, -3] : Matrix (Fin 3) (Fin 3) ℚ).det := by
    rw [isUnit_iff_ne_zero]; simp [Matrix.det_diagonal, Fin.prod_univ_three]
  exact ⟨exists_ne_one_mem_siegelSet_two, hHaar, hLat, hPos,
    dense_commensurator_of_isArithmeticSubgroup _,
    connectedComponent_one_subset_closure_commensurator_soRatForm hJ₁ (.refl _),
    connectedComponent_one_subset_closure_commensurator_soRatForm hJ₂ (.refl _)⟩

end PaperLib.Matrix.SpecialLinearGroup

/-! ## Pillar 3: Smooth `p`-Adic Admissibility and Bernstein–Schur Synthesis -/

namespace PaperLib.PadicReductive

universe u

/-- **Unconditional `GL_n(F)` Admissibility Dichotomy**: for any non-archimedean local field `F`,
any `n : ℕ`, and any irreducible smooth `ℂ`-representation `ρ` of `GL (Fin n) F`, if either
1. `ρ` is not supercuspidal along the upper-triangular Borel subgroup (Jacquet finite-generation
   and parabolic induction descent), or
2. the smooth contragredient `ρ.smoothDual` has trivial coinvariants along every maximal opposite
   unipotent radical `Ū_r` (`r : Fin (n - 1)`) (Cartan contraction and congruence averaging),
then `ρ` is admissible under standard Lean axioms. -/
theorem isAdmissible_gl_of_borel_or_cartan_supercuspidal
    {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (n : ℕ) {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (GL (Fin n) F) V} (hρ : ρ.IsSmooth) [ρ.IsIrreducible]
    (hcase : ¬ ρ.IsSupercuspidalAlong (TauCeti.upperTriangularGroup (Fin n) F)
        TauCeti.UpperTriangularGroup.diag ∨
      ∀ r : Fin (n - 1),
        Subsingleton (Representation.Coinvariants
          (ρ.smoothDual.comp (oppositeMaxParabolicUnipotent F n r).subtype))) :
    ρ.IsAdmissible :=
  hcase.elim (isAdmissible_gl_of_not_isSupercuspidal_borel n hρ)
    (isAdmissible_gl_of_cartan_supercuspidal n hρ)

/-- **Unified `GL_n(F)`, `SL_n(F)`, and Bernstein–Schur Admissibility Synthesis**: for any
non-archimedean local field `F` and any `n : ℕ`:
1. every irreducible smooth `ℂ`-representation of `GL (Fin n) F` that is either Borel
   non-supercuspidal or opposite-maximal-parabolic supercuspidal on its smooth contragredient is
   admissible;
2. every irreducible smooth `ℂ`-representation of `SL (Fin n) F` that is Borel non-supercuspidal
   is admissible;
3. for any smooth `ℂ`-representation `ρ` of `GL (Fin n) F`, every compact open `K`-invariant space
   simple over a countable-dimensional center-finite subalgebra `A ⊆ End_ℂ(V^K)` generated by `r`
   elements has `Module.Finite ℂ V^K ∧ Module.finrank ℂ V^K ≤ r`, and if this holds for every
   compact open `K` (or `V^K` is trivial), then `ρ` is admissible. -/
theorem isAdmissible_gl_and_bernstein_schur_synthesis
    {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (n : ℕ) :
    (∀ {V : Type u} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ (GL (Fin n) F) V},
      ρ.IsSmooth → ρ.IsIrreducible →
      (¬ ρ.IsSupercuspidalAlong (TauCeti.upperTriangularGroup (Fin n) F)
          TauCeti.UpperTriangularGroup.diag ∨
        ∀ r : Fin (n - 1),
          Subsingleton (Representation.Coinvariants
            (ρ.smoothDual.comp (oppositeMaxParabolicUnipotent F n r).subtype))) →
      ρ.IsAdmissible) ∧
    (∀ {V : Type u} [AddCommGroup V] [Module ℂ V]
      {ρ : Representation ℂ (Matrix.SpecialLinearGroup (Fin n) F) V},
      ρ.IsSmooth → ρ.IsIrreducible →
      ¬ ρ.IsSupercuspidalAlong (slUpperTriangularGroup F n) (slDiagHom F n) →
      ρ.IsAdmissible) ∧
    (∀ {V : Type u} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ (GL (Fin n) F) V}
      (K : OpenSubgroup (GL (Fin n) F))
      (A : Subalgebra ℂ (Module.End ℂ (Representation.invariants (ρ.comp K.toSubgroup.subtype)))),
      Module.rank ℂ A ≤ ℵ₀ →
      ∀ {r : ℕ}, (∃ s : Fin r → A, Submodule.span (Subalgebra.center ℂ A) (Set.range s) = ⊤) →
      IsSimpleModule A (Representation.invariants (ρ.comp K.toSubgroup.subtype)) →
      Module.Finite ℂ (Representation.invariants (ρ.comp K.toSubgroup.subtype)) ∧
        Module.finrank ℂ (Representation.invariants (ρ.comp K.toSubgroup.subtype)) ≤ r) ∧
    (∀ {V : Type u} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ (GL (Fin n) F) V},
      ρ.IsSmooth →
      (∀ K : OpenSubgroup (GL (Fin n) F), IsCompact (K : Set (GL (Fin n) F)) →
        Subsingleton (Representation.invariants (ρ.comp K.toSubgroup.subtype)) ∨
        ∃ (A : Subalgebra ℂ
            (Module.End ℂ (Representation.invariants (ρ.comp K.toSubgroup.subtype))))
          (r : ℕ),
          Module.rank ℂ A ≤ ℵ₀ ∧
          (∃ s : Fin r → A, Submodule.span (Subalgebra.center ℂ A) (Set.range s) = ⊤) ∧
          IsSimpleModule A (Representation.invariants (ρ.comp K.toSubgroup.subtype))) →
      ρ.IsAdmissible) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro V _ _ ρ hρ hIrr hcase
    exact @isAdmissible_gl_of_borel_or_cartan_supercuspidal _ _ _ _ _ n V _ _ ρ hρ hIrr hcase
  · intro V _ _ ρ hρ hIrr hnsc
    exact @isAdmissible_sl_of_not_isSupercuspidal_borel _ _ _ _ _ n V _ _ ρ hρ hIrr hnsc
  · intro V _ _ ρ K A hcnt r hgen hSimple
    exact @finrank_invariants_le_of_center_fg_subalgebra _ V _ _ _ _ ρ K A hcnt r hgen hSimple
  · intro V _ _ ρ hρ hK
    exact isAdmissible_of_invariants_simple_center_fg hρ hK

private example :
    IsCompact (glCongruenceSubgroup ℚ_[3] 2 1 : Set (GL (Fin 2) ℚ_[3])) ∧
      glCongruenceSubgroup ℚ_[3] 2 1 ≤ Matrix.GeneralLinearGroup.integralOpenSubgroup ℚ_[3] 2 :=
  ⟨isCompact_glCongruenceSubgroup 2 1, glCongruenceSubgroup_le_integralOpenSubgroup 2 1⟩

end PaperLib.PadicReductive
