module

public import PaperLib.Algebra.Order.CircularExtension.Basic
public import PaperLib.Dynamics.Circle.TranslationQuasimorphism
public import PaperLib.Meta.Megatheorem
public import PaperLib.Topology.SurfaceMappingClass.Bordered.Defs
public import PaperLib.Topology.SurfaceMappingClass.Bordered.Orientation

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import PaperLib.Algebra.Order.DynamicalOrderIso
import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.WordMetric
import PaperLib.Topology.SurfaceMappingClass.AnnulusIsotopy
import TauCeti.Topology.Circle.Degree

/-!
# Standard Boundary Action, Capping Pullback, and Fractional Dehn Twist Coefficients

This module develops the boundary-parallel collar predicate, base-case and sharpness results on
`CompactAnnulus`, an unconditional proof (under standard Lean axioms) that distinct boundary
collars on hyperbolic bordered surfaces are not boundary-parallel, a general non-cofinality
criterion for globally fixed-point-free actions on `ℝ`, and the consolidated canonical megatheorem
`PaperLib.Topology.SurfaceMappingClass.exists_standardBoundaryAction_capping` providing the
faithful standard boundary action `ρ_{C_i} : Mod(Σ_{g,n}^b) ↪ Homeo_+(S¹)~`
(`Units CircleDeg1Lift`) together with its capping-equivariant Nielsen circle-action pullback
for `(b, n) = (1, 0)`, fractional Dehn twist coefficient (FDTC) quasimorphism, left-orderability,
finite generation, countability, low-genus abelianization, and cofinality/non-cofinality
corollaries.

## Main definitions

- `PaperLib.TopologicalSpace.IsBoundaryParallelCollar`: predicate that an annular collar has
  core circle freely homotopic into the `i`-th boundary component.
- `PaperLib.Topology.SurfaceMappingClass.IsCappingLiftAction`: predicate that a homomorphism
  `Mod(Σ_g^1) →* Units CircleDeg1Lift` is the capping-equivariant pullback of a faithful
  orientation-preserving Nielsen circle action of `Mod^+(Σ_{g,1})`.
- `PaperLib.TopologicalSpace.IsStandardBoundaryAction`: specification predicate for the
  standard boundary action at boundary component `i`.
- `PaperLib.TopologicalSpace.standardBoundaryAction`: chosen standard boundary action into
  `Units CircleDeg1Lift`.
- `PaperLib.TopologicalSpace.fdtc`: fractional Dehn twist coefficient at boundary component `i`.
- `PaperLib.TopologicalSpace.standardActionOne`, `PaperLib.TopologicalSpace.fdtcOne`:
  once-bordered specializations.

## Main results

- Base cases, sharpness, boundary separation, and general non-cofinality (under standard Lean
  axioms): `PaperLib.TopologicalSpace.isBoundaryParallelCollar_boundaryCollar_self`,
  `PaperLib.TopologicalSpace.annulus_standardAction_faithful`,
  `PaperLib.TopologicalSpace.compactAnnulus_boundary_components_freely_homotopic`,
  `PaperLib.TopologicalSpace.not_isBoundaryParallelCollar_boundaryCollar_of_ne`,
  `PaperLib.Topology.SurfaceMappingClass.not_exists_intShift_hom_of_subsingleton`,
  `PaperLib.TopologicalSpace.not_isCofinal_of_exists_fixedPt_orderCompatible`.
- Canonical megatheorem:
  `PaperLib.Topology.SurfaceMappingClass.exists_standardBoundaryAction_capping`.
- `@[megatheorem_corollary]` consequences:
  `PaperLib.Topology.SurfaceMappingClass.exists_nielsenCircleAction_orientedPuncturedMod`,
  `PaperLib.TopologicalSpace.exists_standardBoundaryAction`, `standardBoundaryAction_injective`,
  `standardBoundaryAction_boundaryTwist`, `exists_fixedPt_standardBoundaryAction_dehnTwist`,
  `fdtc_boundaryTwist`, `fdtc_eq_zero_of_not_isBoundaryParallelCollar`,
  `fdtc_other_boundaryTwist_eq_zero`, `exists_rat_fdtc`,
  `fg_borderedMappingClassGroup_hyperbolic`, `countable_borderedMappingClassGroup_hyperbolic`,
  `isLeftOrderable_borderedMappingClassGroup`, `exists_low_genus_abelianization_twist`,
  `isCofinal_boundaryTwist_of_orderCompatible`,
  `not_isCofinal_dehnTwistClass_of_orderCompatible`,
  `not_isCofinal_other_boundaryTwist_of_orderCompatible`.

## References

- J. Nielsen, *Untersuchungen zur Topologie der geschlossenen zweiseitigen Flächen*,
  Acta Math. **50** (1927), 189–358. DOI: `10.1007/BF02421324`.
- C. Rourke and B. Wiest, *Order automatic mapping class groups*,
  Pacific J. Math. **194** (2000), no. 1, 209–227, Theorem 1.1 and Section 2.
  DOI: `10.2140/pjm.2000.194.209`.
- A. V. Malyutin, *Twist number of (closed) braids*, Algebra i Analiz **16** (2004), no. 5,
  59–91; English transl., St. Petersburg Math. J. **16** (2005), no. 5, 791–813.
  DOI: `10.1090/S1061-0022-05-00879-4`.
- K. Honda, W. H. Kazez, and G. Matić, *Right-veering diffeomorphisms of compact surfaces with
  boundary*, Invent. Math. **169** (2007), no. 2, 427–449, Section 2.
  DOI: `10.1007/s00222-007-0051-4`.
- T. Ito and K. Kawamuro, *Essential open book foliations and fractional Dehn twist coefficient*,
  Geom. Dedicata **187** (2017), 17–67. DOI: `10.1007/s10711-016-0188-7`.
- M. Korkmaz, *Low-dimensional homology groups of mapping class groups: a survey*,
  Turkish J. Math. **26** (2002), no. 1, 101–114.
- B. Farb and D. Margalit, *A Primer on Mapping Class Groups*, Princeton Mathematical Series 49,
  Princeton University Press, 2012, Proposition 3.19, Theorem 4.6, Chapters 4, 5, 8 (Theorem 8.1),
  and 9. ISBN `978-0-691-14794-9`, DOI: `10.1515/9781400839049`.
-/

public section

open Set Topology TopologicalSpace

namespace PaperLib.TopologicalSpace

/-! ### 1. Boundary-Parallel Collars, Annulus Base Case, and Sharpness -/

/-- A continuous annular map `ι : C(CompactAnnulus, StandardSurface g b n)` is *boundary-parallel
to the `i`-th boundary component* if its core circle `θ ↦ ι (θ, 1 / 2)` is freely homotopic in
`StandardSurface g b n` into `standardBoundaryComponent g b n i`. -/
def IsBoundaryParallelCollar (g b n : ℕ) (i : Fin b)
    (ι : C(CompactAnnulus, StandardSurface g b n)) : Prop :=
  ∃ H : C(unitInterval × AddCircle (1 : ℝ), StandardSurface g b n),
    (∀ θ : AddCircle (1 : ℝ), H (0, θ) = ι (θ, ⟨1 / 2, by norm_num, by norm_num⟩)) ∧
    (∀ θ : AddCircle (1 : ℝ), H (1, θ) ∈ standardBoundaryComponent g b n i)

/-- Definitional unfolding of `IsBoundaryParallelCollar`. -/
theorem isBoundaryParallelCollar_def (g b n : ℕ) (i : Fin b)
    (ι : C(CompactAnnulus, StandardSurface g b n)) :
    IsBoundaryParallelCollar g b n i ι =
      ∃ H : C(unitInterval × AddCircle (1 : ℝ), StandardSurface g b n),
        (∀ θ : AddCircle (1 : ℝ), H (0, θ) = ι (θ, ⟨1 / 2, by norm_num, by norm_num⟩)) ∧
        (∀ θ : AddCircle (1 : ℝ), H (1, θ) ∈ standardBoundaryComponent g b n i) := by rfl

/-- Characterization of `IsBoundaryParallelCollar`. -/
@[grind =] theorem isBoundaryParallelCollar_iff (g b n : ℕ) (i : Fin b)
    (ι : C(CompactAnnulus, StandardSurface g b n)) :
    IsBoundaryParallelCollar g b n i ι ↔
      ∃ H : C(unitInterval × AddCircle (1 : ℝ), StandardSurface g b n),
        (∀ θ : AddCircle (1 : ℝ), H (0, θ) = ι (θ, ⟨1 / 2, by norm_num, by norm_num⟩)) ∧
        (∀ θ : AddCircle (1 : ℝ), H (1, θ) ∈ standardBoundaryComponent g b n i) := Iff.rfl

/-- Base case (under standard Lean axioms): for every `g, b, n : ℕ` and `i : Fin b`,
`boundaryCollar g b n i` is boundary-parallel to the `i`-th boundary component via linear radial
contraction from `s = 1 / 2` to `s = 0`. -/
theorem isBoundaryParallelCollar_boundaryCollar_self (g b n : ℕ) (i : Fin b) :
    IsBoundaryParallelCollar g b n i (boundaryCollar g b n i) := by
  let rad : C(unitInterval × AddCircle (1 : ℝ), CompactAnnulus) :=
    { toFun := fun p ↦ (p.2, ⟨(1 - p.1.1) / 2, by linarith [p.1.2.2], by linarith [p.1.2.1]⟩)
      continuous_toFun := continuous_snd.prodMk (Continuous.subtype_mk
        ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).div_const 2) _) }
  refine ⟨(boundaryCollar g b n i).comp rad, fun θ ↦ ?_, fun θ ↦ ?_⟩
  · rw [ContinuousMap.comp_apply]
    exact congrArg (boundaryCollar g b n i)
      (Prod.ext rfl (Subtype.ext (by change (1 - (0 : ℝ)) / 2 = 1 / 2; norm_num)))
  · rw [mem_standardBoundaryComponent_iff]
    have hval := boundaryCollar_val_val g b n i (rad (1, θ))
    have ht : ((boundaryCollar g b n i (rad (1, θ))).1 : ℂ × ℝ).2 = 1 := congrArg Prod.snd hval
    have hz : ((boundaryCollar g b n i (rad (1, θ))).1 : ℂ × ℝ).1 = diskCenter g b n i +
        (((1 + (1 - (1 : ℝ)) / 2) * diskRadius b n : ℝ) : ℂ) * (AddCircle.toCircle θ : ℂ) :=
      congrArg Prod.fst hval
    refine ⟨ht, ?_⟩
    rw [Metric.mem_sphere, Complex.dist_eq]
    change ‖((boundaryCollar g b n i (rad (1, θ))).1 : ℂ × ℝ).1 - diskCenter g b n i‖ =
      diskRadius b n
    rw [hz, add_sub_cancel_left]
    have h1 : (1 + (1 - (1 : ℝ)) / 2) * diskRadius b n = diskRadius b n := by ring
    rw [h1, norm_mul, Complex.norm_real, Real.norm_of_nonneg (diskRadius_pos b n).le,
      Circle.norm_coe, mul_one]

/-- Base case (under standard Lean axioms) on `CompactAnnulus`:
`RelMappingClassGroup CompactAnnulus annulusBoundary` admits an explicit injective homomorphism
into `Units CircleDeg1Lift` sending the model Dehn twist `isAnnularCollar_id.dehnTwistClass 1` to
`CircleDeg1Lift.intShiftHom (Multiplicative.ofAdd 1)`, with translation number `1` and rational
translation numbers on all elements. -/
theorem annulus_standardAction_faithful :
    ∃ ρ : Homeomorph.RelMappingClassGroup CompactAnnulus annulusBoundary →* Units CircleDeg1Lift,
      Function.Injective ρ ∧
      ρ (isAnnularCollar_id.dehnTwistClass 1) =
        CircleDeg1Lift.intShiftHom (Multiplicative.ofAdd 1) ∧
      CircleDeg1Lift.unitTranslationNumber (ρ (isAnnularCollar_id.dehnTwistClass 1)) = 1 ∧
      (∀ h : Homeomorph.RelMappingClassGroup CompactAnnulus annulusBoundary,
        ∃ q : ℚ, CircleDeg1Lift.unitTranslationNumber (ρ h) = q) := by
  let ρ : Homeomorph.RelMappingClassGroup CompactAnnulus annulusBoundary →* Units CircleDeg1Lift :=
    CircleDeg1Lift.intShiftHom.comp relMappingClassGroupCompactAnnulusMulEquiv.symm.toMonoidHom
  have hgen : ρ (isAnnularCollar_id.dehnTwistClass 1) =
      CircleDeg1Lift.intShiftHom (Multiplicative.ofAdd 1) := by
    change CircleDeg1Lift.intShiftHom
        (relMappingClassGroupCompactAnnulusMulEquiv.symm (isAnnularCollar_id.dehnTwistClass 1)) = _
    rw [dehnTwistClass_isAnnularCollar_id, ← relMappingClassGroupCompactAnnulusMulEquiv_apply,
      relMappingClassGroupCompactAnnulusMulEquiv.symm_apply_apply]
  refine ⟨ρ, CircleDeg1Lift.injective_intShiftHom.comp
    relMappingClassGroupCompactAnnulusMulEquiv.symm.injective, hgen, ?_, fun h ↦ ?_⟩
  · rw [hgen, CircleDeg1Lift.unitTranslationNumber_intShiftHom]; norm_num
  · set k : ℤ := Multiplicative.toAdd (relMappingClassGroupCompactAnnulusMulEquiv.symm h)
    refine ⟨(k : ℚ), ?_⟩
    have hρh : ρ h = CircleDeg1Lift.intShiftHom (Multiplicative.ofAdd k) := by
      change CircleDeg1Lift.intShiftHom (relMappingClassGroupCompactAnnulusMulEquiv.symm h) = _
      rw [ofAdd_toAdd]
    rw [hρh, CircleDeg1Lift.unitTranslationNumber_intShiftHom, Rat.cast_intCast]

/-- Sharpness counterexample (under standard Lean axioms) for `2 < 2 * g + b + n`: on
`CompactAnnulus` (modeling $\Sigma_{0,0}^2$, where $2g + b + n = 2$), the two disjoint boundary
circles `{p | p.2.1 = 0}` and `{p | p.2.1 = 1}` are freely homotopic via `H (s, θ) = (θ, s)`. -/
theorem compactAnnulus_boundary_components_freely_homotopic :
    Disjoint {p : CompactAnnulus | p.2.1 = 0} {p : CompactAnnulus | p.2.1 = 1} ∧
    ∃ H : C(unitInterval × AddCircle (1 : ℝ), CompactAnnulus),
      (∀ θ : AddCircle (1 : ℝ), H (0, θ) = (θ, (0 : Set.Icc (0 : ℝ) 1))) ∧
      (∀ θ : AddCircle (1 : ℝ), H (1, θ) = (θ, (1 : Set.Icc (0 : ℝ) 1))) ∧
      (∀ θ : AddCircle (1 : ℝ), (H (0, θ)).2.1 = 0) ∧
      (∀ θ : AddCircle (1 : ℝ), (H (1, θ)).2.1 = 1) :=
  ⟨Set.disjoint_left.mpr fun _ h0 h1 ↦ zero_ne_one (h0.symm.trans h1),
    ⟨fun p ↦ (p.2, p.1), continuous_snd.prodMk continuous_fst⟩,
    fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-! ### 2. Order-Automorphism Embedding and Non-Cofinality Criterion -/

private lemma toOrderIso_injective :
    Function.Injective (CircleDeg1Lift.toOrderIso : Units CircleDeg1Lift → ℝ ≃o ℝ) :=
  fun _ _ h ↦ Units.ext (CircleDeg1Lift.ext fun x ↦
    by simpa only [CircleDeg1Lift.coe_toOrderIso] using DFunLike.congr_fun h x)

/-- General non-cofinality criterion (under standard Lean axioms): if a linearly ordered group `G`
acts on `ℝ` via `ρ : G →* (ℝ ≃o ℝ)` with no global fixed points and is order-compatible at a
basepoint `x₀ : ℝ` (`g₁ ≤ g₂ → ρ g₁ x₀ ≤ ρ g₂ x₀`), then any element `h : G` fixing some `y : ℝ`
is not cofinal. -/
theorem not_isCofinal_of_exists_fixedPt_orderCompatible {G : Type*} [Group G] [LinearOrder G]
    (ρ : G →* (ℝ ≃o ℝ)) (x₀ : ℝ) (hngf : ∀ y : ℝ, ∃ g : G, ρ g y ≠ y)
    (hcompat : ∀ g₁ g₂ : G, g₁ ≤ g₂ → ρ g₁ x₀ ≤ ρ g₂ x₀)
    {h : G} {y : ℝ} (hy : ρ h y = y) : ¬ Group.IsCofinal h := by
  have hinv : (ρ h)⁻¹ y = y := (ρ h).injective
    (by rw [← RelIso.mul_apply, mul_inv_cancel, RelIso.coe_one, id_eq, hy])
  have hfix : ∀ n : ℤ, ρ (h ^ n) y = y := fun n ↦ by
    rw [map_zpow]
    induction n using Int.induction_on with
    | zero => simp
    | succ k ih => rw [zpow_add_one, RelIso.mul_apply, hy, ih]
    | pred k ih => rw [zpow_sub_one, RelIso.mul_apply, hinv, ih]
  let O : Set ℝ := Set.range (fun g : G ↦ ρ g x₀)
  have hO_ne : O.Nonempty := ⟨ρ 1 x₀, 1, rfl⟩
  have hO_image (k : G) : (ρ k : ℝ → ℝ) '' O = O := by
    ext r; constructor
    · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
      exact ⟨k * g, by dsimp only; rw [map_mul, RelIso.mul_apply]⟩
    · rintro ⟨g, rfl⟩
      exact ⟨ρ (k⁻¹ * g) x₀, ⟨k⁻¹ * g, rfl⟩,
        by dsimp only; rw [← RelIso.mul_apply, ← map_mul, mul_inv_cancel_left]⟩
  have hnot_above : ¬ BddAbove O := fun hbdd ↦ by
    obtain ⟨k, hk⟩ := hngf (sSup O); apply hk
    calc ρ k (sSup O) = ⨆ x : O, ρ k x := (ρ k).map_csSup hO_ne hbdd
      _ = sSup ((ρ k : ℝ → ℝ) '' O) := (sSup_image' (s := O) (f := ρ k)).symm
      _ = sSup O := by rw [hO_image k]
  have hnot_below : ¬ BddBelow O := fun hbdd ↦ by
    obtain ⟨k, hk⟩ := hngf (sInf O); apply hk
    calc ρ k (sInf O) = ⨅ x : O, ρ k x := (ρ k).map_csInf hO_ne hbdd
      _ = sInf ((ρ k : ℝ → ℝ) '' O) := (sInf_image' (s := O) (f := ρ k)).symm
      _ = sInf O := by rw [hO_image k]
  intro hcof
  rcases le_or_gt x₀ y with hxy | hyx
  · rw [bddAbove_def] at hnot_above; push Not at hnot_above
    obtain ⟨_, ⟨g, rfl⟩, hgy⟩ := hnot_above y
    obtain ⟨_, _, _, ⟨k, rfl⟩, _, hgk⟩ := hcof g
    have h1 := hcompat g (h ^ k) hgk.le
    have h2 : ρ (h ^ k) x₀ ≤ y := by simpa only [hfix k] using (ρ (h ^ k)).monotone hxy
    linarith
  · rw [bddBelow_def] at hnot_below; push Not at hnot_below
    obtain ⟨_, ⟨g, rfl⟩, hgy⟩ := hnot_below y
    obtain ⟨_, ⟨k, rfl⟩, _, _, hkg, _⟩ := hcof g
    have h1 := hcompat (h ^ k) g hkg.le
    have h2 : y ≤ ρ (h ^ k) x₀ := by simpa only [hfix k] using (ρ (h ^ k)).monotone hyx.le
    linarith

/-! ### 2b. Unconditional Separation of Distinct Boundary Components -/

private noncomputable def basePt (g : ℕ) : ℂ := (((g : ℝ) + 1 / 2 : ℝ) : ℂ)

private noncomputable def unitCircle (z : ℂ) (hz : z ≠ 0) : Circle :=
  ⟨z / ‖z‖, mem_sphere_zero_iff_norm.2 <| by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.2 hz)]⟩

private lemma continuous_stdZ (g b n : ℕ) :
    Continuous (fun p : StandardSurface g b n ↦ p.1.1.1) := by fun_prop

private lemma continuous_stdT (g b n : ℕ) :
    Continuous (fun p : StandardSurface g b n ↦ p.1.1.2) := by fun_prop

private lemma norm_eq_abs_re_of_im_zero {z : ℂ} (hz : z.im = 0) : ‖z‖ = |z.re| := by
  have h := Complex.norm_real z.re
  rw [Real.norm_eq_abs] at h
  convert h using 2
  exact Complex.ext (by simp) (by simp [hz])

private lemma handlebody_eq_prod_aux (g : ℕ) :
    TauCeti.handlebody g = TauCeti.planarSurface g ×ˢ Set.Icc (-1) 1 := by
  ext x; exact TauCeti.mem_handlebody

private lemma snd_eq_one_or_neg_one_of_mem_interior_planarSurface {g : ℕ} {p : closedSurface g}
    (hz : p.1.1 ∈ interior (TauCeti.planarSurface g)) : p.1.2 = 1 ∨ p.1.2 = -1 := by
  rcases p with ⟨q, hq⟩
  have hmem : q ∈ closure (TauCeti.handlebody g) \ interior (TauCeti.handlebody g) := hq
  rw [(TauCeti.isClosed_handlebody g).closure_eq, handlebody_eq_prod_aux,
    interior_prod_eq, interior_Icc] at hmem
  rcases hmem with ⟨⟨_, ht_lo, ht_hi⟩, hnot⟩
  by_contra h; push Not at h
  exact hnot ⟨hz, lt_of_le_of_ne ht_lo h.2.symm, lt_of_le_of_ne ht_hi h.1⟩

private lemma ball_basePt_subset_interior_planarSurface (g : ℕ) :
    Metric.ball (basePt g) (1 / 4) ⊆ interior (TauCeti.planarSurface g) := by
  refine interior_maximal (fun z hz ↦ ?_) Metric.isOpen_ball
  rw [Metric.mem_ball, Complex.dist_eq] at hz
  rw [TauCeti.mem_planarSurface]
  have hre : (g : ℝ) + 1 / 4 < z.re := by
    have h1 : |z.re - ((g : ℝ) + 1 / 2)| ≤ ‖z - basePt g‖ := by
      simpa [basePt] using Complex.abs_re_le_norm (z - basePt g)
    linarith [(abs_lt.mp (lt_of_le_of_lt h1 hz)).1]
  refine ⟨?_, fun k ↦ ?_⟩
  · have hnb : ‖basePt g‖ = (g : ℝ) + 1 / 2 := by
      rw [basePt, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have htri : ‖z‖ ≤ ‖z - basePt g‖ + ‖basePt g‖ := by
      simpa [sub_add_cancel] using norm_add_le (z - basePt g) (basePt g)
    linarith
  · have hk : (k.1 : ℝ) + 1 ≤ (g : ℝ) := by exact_mod_cast k.2
    have hle : |z.re - (2 * (k.1 : ℝ) + 1 - (g : ℝ))| ≤
        ‖z - ((2 * (k : ℝ) + 1 - (g : ℝ) : ℝ) : ℂ)‖ := by
      simpa using Complex.abs_re_le_norm (z - ((2 * (k : ℝ) + 1 - (g : ℝ) : ℝ) : ℂ))
    linarith [le_abs_self (z.re - (2 * (k.1 : ℝ) + 1 - (g : ℝ)))]

private lemma abs_slot_offset_add_two_mul_diskRadius_lt {b n k : ℕ} (hk : k < b + n) :
    |((2 * (k : ℝ) + 1) / (2 * ((b + n : ℕ) : ℝ)) - 1 / 2) / 4| +
      2 * diskRadius b n < 1 / 8 := by
  have hm0 : (0 : ℝ) < ((b + n : ℕ) : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hk
  have hk10 : (k : ℝ) + 1 ≤ ((b + n : ℕ) : ℝ) := by exact_mod_cast hk
  set m : ℝ := ((b + n : ℕ) : ℝ)
  have hlo : -(1 / 8 - 1 / (8 * m)) ≤ ((2 * (k : ℝ) + 1) / (2 * m) - 1 / 2) / 4 := by
    have h1 : 1 / (2 * m) ≤ (2 * (k : ℝ) + 1) / (2 * m) :=
      div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
    have h2 : (1 / (2 * m) - 1 / 2) / 4 = -(1 / 8 - 1 / (8 * m)) := by field_simp; ring
    linarith
  have hhi : ((2 * (k : ℝ) + 1) / (2 * m) - 1 / 2) / 4 ≤ 1 / 8 - 1 / (8 * m) := by
    have h1 : (2 * (k : ℝ) + 1) / (2 * m) ≤ (2 * m - 1) / (2 * m) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    have h2 : ((2 * m - 1) / (2 * m) - 1 / 2) / 4 = 1 / 8 - 1 / (8 * m) := by field_simp; ring
    linarith
  have habs := abs_le.mpr ⟨hlo, hhi⟩
  have h2r : 2 * diskRadius b n < 1 / (8 * m) := by
    rw [diskRadius_def, show 2 * (1 / (16 * (m + 1))) = 1 / (8 * (m + 1)) by field_simp; ring]
    exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
  linarith

private lemma norm_diskCenter_sub_basePt_add_two_mul_diskRadius_lt (g b n : ℕ) (i : Fin b) :
    ‖diskCenter g b n i - basePt g‖ + 2 * diskRadius b n < 1 / 8 := by
  rw [norm_eq_abs_re_of_im_zero (by simp [basePt])]
  have hre : (diskCenter g b n i - basePt g).re =
      ((2 * (i.1 : ℝ) + 1) / (2 * ((b + n : ℕ) : ℝ)) - 1 / 2) / 4 := by
    simp [basePt, PaperLib.Topology.SurfaceMappingClass.diskCenter_re]
  rw [hre]; exact abs_slot_offset_add_two_mul_diskRadius_lt (by omega)

private lemma norm_puncturePt_sub_basePt_add_two_mul_diskRadius_lt (g b n : ℕ) (j : Fin n) :
    ‖puncturePt g b n j - basePt g‖ + 2 * diskRadius b n < 1 / 8 := by
  rw [norm_eq_abs_re_of_im_zero (by simp [basePt])]
  have hre : (puncturePt g b n j - basePt g).re =
      ((2 * ((b + j.1 : ℕ) : ℝ) + 1) / (2 * ((b + n : ℕ) : ℝ)) - 1 / 2) / 4 := by
    simp [basePt, PaperLib.Topology.SurfaceMappingClass.puncturePt_re]
  rw [hre]; exact abs_slot_offset_add_two_mul_diskRadius_lt (by omega)

private lemma four_mul_lt_norm_sub_of_disjoint_closedBall {z₁ z₂ : ℂ} {r : ℝ}
    (hdisj : Disjoint (Metric.closedBall z₁ (2 * r)) (Metric.closedBall z₂ (2 * r))) :
    4 * r < ‖z₁ - z₂‖ := by
  by_contra hle; push Not at hle
  set mid : ℂ := (z₁ + z₂) / 2
  have h1 : mid ∈ Metric.closedBall z₁ (2 * r) := by
    rw [Metric.mem_closedBall, Complex.dist_eq,
      show mid - z₁ = -(z₁ - z₂) / 2 by ring, norm_div, norm_neg, Complex.norm_ofNat]; linarith
  have h2 : mid ∈ Metric.closedBall z₂ (2 * r) := by
    rw [Metric.mem_closedBall, Complex.dist_eq,
      show mid - z₂ = (z₁ - z₂) / 2 by ring, norm_div, Complex.norm_ofNat]; linarith
  exact Set.disjoint_left.mp hdisj h1 h2

private lemma not_isBoundaryParallelCollar_of_third_hole {g b n : ℕ} {i j : Fin b}
    (hji : j ≠ i) (z_k : ℂ) (hzk_im : z_k.im = 0)
    (hzk_ball : ‖z_k - basePt g‖ < 1 / 8)
    (hzk_ne : ∀ p : StandardSurface g b n, p.1.1.2 = 1 → p.1.1.1 ≠ z_k)
    (hzk_dj : 4 * diskRadius b n < ‖diskCenter g b n j - z_k‖)
    (hzk_di : 4 * diskRadius b n < ‖diskCenter g b n i - z_k‖) :
    ¬ IsBoundaryParallelCollar g b n i (boundaryCollar g b n j) := by
  rintro ⟨H, hH0, hH1⟩
  set r : ℝ := diskRadius b n
  have hr : 0 < r := diskRadius_pos b n
  set z_j : ℂ := diskCenter g b n j
  set z_i : ℂ := diskCenter g b n i
  have hzj_ball2 : ‖z_j - basePt g‖ + 2 * r < 1 / 8 :=
    norm_diskCenter_sub_basePt_add_two_mul_diskRadius_lt g b n j
  have hzi_ball2 : ‖z_i - basePt g‖ + 2 * r < 1 / 8 :=
    norm_diskCenter_sub_basePt_add_two_mul_diskRadius_lt g b n i
  have hzj_ball : ‖z_j - basePt g‖ < 1 / 8 := by linarith
  have hdidj : 4 * r < ‖z_i - z_j‖ :=
    four_mul_lt_norm_sub_of_disjoint_closedBall (disjoint_closedBall_diskCenter hji.symm)
  have hzj_ne : ∀ p : StandardSurface g b n, p.1.1.2 = 1 → p.1.1.1 ≠ z_j := fun p ht heq ↦
    ((mem_standardSurfaceSet_iff g b n p.1).mp p.2).1 j ⟨ht, heq ▸ Metric.mem_ball_self hr⟩
  let u : ℂ → ℝ := fun z ↦ max 0 (min 1 (16 * (‖z - basePt g‖ - 1 / 8)))
  have hu_cont : Continuous u := by fun_prop
  have hu_zero {z : ℂ} (hz : ‖z - basePt g‖ ≤ 1 / 8) : u z = 0 := by
    have h1 : 16 * (‖z - basePt g‖ - 1 / 8) ≤ 0 := by linarith
    dsimp only [u]; rw [min_eq_right (le_trans h1 zero_le_one), max_eq_left h1]
  have hu_one {z : ℂ} (hz : 3 / 16 ≤ ‖z - basePt g‖) : u z = 1 := by
    have h1 : (1 : ℝ) ≤ 16 * (‖z - basePt g‖ - 1 / 8) := by linarith
    dsimp only [u]; rw [min_eq_left h1, max_eq_right zero_le_one]
  let Fraw : ℂ → ℂ := fun z ↦ ((1 - u z : ℝ) : ℂ) * ((z - z_j) / (z - z_k)) + (u z : ℂ)
  let F : StandardSurface g b n → ℂ := fun p ↦
    if 0 < p.1.1.2 ∧ ‖p.1.1.1 - basePt g‖ < 3 / 16 then Fraw p.1.1.1 else 1
  have hFraw_cont {z : ℂ} (hzk : z ≠ z_k) : ContinuousAt Fraw z :=
    (((Complex.continuous_ofReal.comp (continuous_const.sub hu_cont)).continuousAt).mul
      (((continuous_id.sub continuous_const).continuousAt).div
        ((continuous_id.sub continuous_const).continuousAt) (sub_ne_zero.mpr hzk))).add
      ((Complex.continuous_ofReal.comp hu_cont).continuousAt)
  have hF_cont : Continuous F := by
    rw [continuous_iff_continuousAt]
    intro p
    by_cases hgt : 3 / 16 < ‖p.1.1.1 - basePt g‖
    · have hU : IsOpen {q : StandardSurface g b n | 3 / 16 < ‖q.1.1.1 - basePt g‖} :=
        isOpen_lt continuous_const ((continuous_stdZ g b n).sub continuous_const).norm
      have hEq : F =ᶠ[𝓝 p] fun _ ↦ (1 : ℂ) := by
        filter_upwards [hU.mem_nhds hgt] with q hq
        simp [F, not_lt.mpr (le_of_lt hq)]
      exact continuousAt_const.congr hEq.symm
    · have hmem : p.1.1.1 ∈ interior (TauCeti.planarSurface g) :=
        ball_basePt_subset_interior_planarSurface g
          (by rw [Metric.mem_ball, Complex.dist_eq]; linarith [not_lt.mp hgt])
      rcases snd_eq_one_or_neg_one_of_mem_interior_planarSurface hmem with ht1 | htm1
      · rcases lt_or_eq_of_le (not_lt.mp hgt) with hlt | heq
        · have hU : IsOpen {q : StandardSurface g b n |
              0 < q.1.1.2 ∧ ‖q.1.1.1 - basePt g‖ < 3 / 16} :=
            (isOpen_lt continuous_const (continuous_stdT g b n)).inter
              (isOpen_lt ((continuous_stdZ g b n).sub continuous_const).norm continuous_const)
          have hEq : F =ᶠ[𝓝 p] fun q ↦ Fraw q.1.1.1 := by
            filter_upwards [hU.mem_nhds ⟨by linarith, hlt⟩] with q hq
            simp [F, hq.1, hq.2]
          exact ((hFraw_cont (hzk_ne p ht1)).comp (f := fun q : StandardSurface g b n ↦ q.1.1.1)
            (continuous_stdZ g b n).continuousAt).congr hEq.symm
        · have hU : IsOpen {q : StandardSurface g b n |
              0 < q.1.1.2 ∧ 1 / 8 < ‖q.1.1.1 - basePt g‖} :=
            (isOpen_lt continuous_const (continuous_stdT g b n)).inter
              (isOpen_lt continuous_const ((continuous_stdZ g b n).sub continuous_const).norm)
          have hEq : F =ᶠ[𝓝 p] fun q ↦ Fraw q.1.1.1 := by
            filter_upwards [hU.mem_nhds ⟨by linarith, by linarith⟩] with q hq
            by_cases hlt' : ‖q.1.1.1 - basePt g‖ < 3 / 16
            · simp [F, hq.1, hlt']
            · simp [F, hlt', Fraw, hu_one (not_lt.mp hlt')]
          exact ((hFraw_cont fun h ↦ by rw [h] at heq; linarith).comp
            (f := fun q : StandardSurface g b n ↦ q.1.1.1)
            (continuous_stdZ g b n).continuousAt).congr hEq.symm
      · have hU : IsOpen {q : StandardSurface g b n | q.1.1.2 < 0} :=
          isOpen_lt (continuous_stdT g b n) continuous_const
        have hEq : F =ᶠ[𝓝 p] fun _ ↦ (1 : ℂ) := by
          filter_upwards [hU.mem_nhds (by change p.1.1.2 < 0; linarith)] with q hq
          simp [F, not_lt.mpr (le_of_lt hq)]
        exact continuousAt_const.congr hEq.symm
  have hF_ne : ∀ p : StandardSurface g b n, F p ≠ 0 := by
    intro p
    by_cases hc : 0 < p.1.1.2 ∧ ‖p.1.1.1 - basePt g‖ < 3 / 16
    · simp only [F, hc, and_self, ↓reduceIte, Fraw]
      have ht1 : p.1.1.2 = 1 := by
        have hmem : p.1.1.1 ∈ interior (TauCeti.planarSurface g) :=
          ball_basePt_subset_interior_planarSurface g
            (by rw [Metric.mem_ball, Complex.dist_eq]; linarith [hc.2])
        rcases snd_eq_one_or_neg_one_of_mem_interior_planarSurface hmem with h1 | hm1
        · exact h1
        · linarith
      have hne_j : p.1.1.1 ≠ z_j := hzj_ne p ht1
      have hne_k : p.1.1.1 ≠ z_k := hzk_ne p ht1
      by_cases hle : ‖p.1.1.1 - basePt g‖ ≤ 1 / 8
      · rw [hu_zero hle]
        simpa using div_ne_zero (sub_ne_zero.mpr hne_j) (sub_ne_zero.mpr hne_k)
      · have hgt : 1 / 8 < ‖p.1.1.1 - basePt g‖ := not_le.mp hle
        set z : ℂ := p.1.1.1; set m : ℂ := (z_j + z_k) / 2; set d : ℂ := (z_j - z_k) / 2
        have hre_div : 0 < ((z - z_j) / (z - z_k)).re := by
          rw [Complex.div_re, ← add_div]
          have hnum : (z - z_j).re * (z - z_k).re + (z - z_j).im * (z - z_k).im =
              ‖z - m‖ ^ 2 - ‖d‖ ^ 2 := by
            rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
            simp only [m, d, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
              Complex.div_ofNat_re, Complex.div_ofNat_im]; ring
          have hmd : ‖m - basePt g‖ + ‖d‖ < 1 / 8 := by
            set a : ℝ := (z_j - basePt g).re; set b' : ℝ := (z_k - basePt g).re
            have ha : |a| < 1 / 8 := lt_of_le_of_lt (Complex.abs_re_le_norm _) hzj_ball
            have hb' : |b'| < 1 / 8 := lt_of_le_of_lt (Complex.abs_re_le_norm _) hzk_ball
            rw [norm_eq_abs_re_of_im_zero (by simp [m, basePt, z_j, hzk_im]),
              norm_eq_abs_re_of_im_zero (by simp [d, z_j, hzk_im]),
              show (m - basePt g).re = (a + b') / 2 by simp [m, a, b', basePt]; ring,
              show d.re = (a - b') / 2 by simp [d, a, b', basePt]]
            rcases abs_lt.mp ha with ⟨_, _⟩; rcases abs_lt.mp hb' with ⟨_, _⟩
            rcases le_or_gt 0 ((a + b') / 2) with h1 | h1 <;>
              rcases le_or_gt 0 ((a - b') / 2) with h2 | h2
            · rw [abs_of_nonneg h1, abs_of_nonneg h2]; linarith
            · rw [abs_of_nonneg h1, abs_of_neg h2]; linarith
            · rw [abs_of_neg h1, abs_of_nonneg h2]; linarith
            · rw [abs_of_neg h1, abs_of_neg h2]; linarith
          have htri : ‖z - basePt g‖ ≤ ‖z - m‖ + ‖m - basePt g‖ := by
            simpa [sub_add_sub_cancel] using norm_add_le (z - m) (m - basePt g)
          rw [hnum]
          exact div_pos (by nlinarith [norm_nonneg d, norm_nonneg (z - m)])
            (Complex.normSq_pos.mpr (sub_ne_zero.mpr hne_k))
        intro hzero
        have hre0 := congrArg Complex.re hzero
        simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, Complex.zero_re] at hre0
        have hu0 : 0 ≤ u z := le_max_left _ _
        have hu1 : u z ≤ 1 := max_le zero_le_one (min_le_left _ _)
        rcases eq_or_lt_of_le hu0 with h0 | hpos
        · rw [← h0] at hre0; linarith
        · nlinarith
    · simp [F, hc]
  let G : C(unitInterval × unitInterval, ℂ) :=
    { toFun := fun st ↦ F (H (st.1, (st.2.1 : AddCircle (1 : ℝ))))
      continuous_toFun := hF_cont.comp (H.continuous.comp
        (continuous_fst.prodMk (QuotientAddGroup.continuous_mk.comp
          (continuous_subtype_val.comp continuous_snd)))) }
  have hG_ne : ∀ st, G st ≠ 0 := fun st ↦ hF_ne _
  have hG_loop : ∀ s : unitInterval, G (s, 0) = G (s, 1) := fun s ↦ by
    change F (H (s, ((0 : ℝ) : AddCircle (1 : ℝ)))) = F (H (s, ((1 : ℝ) : AddCircle (1 : ℝ))))
    rw [show ((0 : ℝ) : AddCircle (1 : ℝ)) = ((1 : ℝ) : AddCircle (1 : ℝ)) by
      rw [AddCircle.coe_period, AddCircle.coe_zero]]
  let mkLoop (s : unitInterval) : Path (unitCircle (G (s, 0)) (hG_ne (s, 0)))
      (unitCircle (G (s, 0)) (hG_ne (s, 0))) :=
    { toFun := fun t ↦ unitCircle (G (s, t)) (hG_ne (s, t))
      continuous_toFun := Continuous.subtype_mk
        ((G.continuous.comp (continuous_const.prodMk continuous_id)).div
          (Complex.continuous_ofReal.comp
            (G.continuous.comp (continuous_const.prodMk continuous_id)).norm)
          (fun t ↦ Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hG_ne _)))) _
      source' := rfl
      target' := Circle.ext (by simp [unitCircle, hG_loop s]) }
  have hdeg_eq : Circle.degree (mkLoop 0) = Circle.degree (mkLoop 1) :=
    Circle.degree_eq_of_homotopy_div_norm (mkLoop 0) (mkLoop 1) G hG_ne
      (fun _ ↦ rfl) (fun _ ↦ rfl) hG_loop
  have hG0 (t : unitInterval) :
      G (0, t) = ((((3 / 2 : ℝ) * r : ℝ) : ℂ) * (Circle.exp (2 * Real.pi * t.1) : ℂ)) /
        ((z_j - z_k) + (((3 / 2 : ℝ) * r : ℝ) : ℂ) * (Circle.exp (2 * Real.pi * t.1) : ℂ)) := by
    have hH0t := hH0 (t.1 : AddCircle (1 : ℝ))
    have hval := boundaryCollar_val_val g b n j
      ((t.1 : AddCircle (1 : ℝ)), ⟨1 / 2, by norm_num, by norm_num⟩)
    have hz0 : (H (0, (t.1 : AddCircle (1 : ℝ)))).1.1.1 =
        z_j + (((3 / 2 : ℝ) * r : ℝ) : ℂ) * (Circle.exp (2 * Real.pi * t.1) : ℂ) := by
      have hfst := congrArg Prod.fst hval
      rw [AddCircle.toCircle_apply_mk, div_one] at hfst
      rw [hH0t, hfst]; push_cast [r]; ring
    have ht0 : (H (0, (t.1 : AddCircle (1 : ℝ)))).1.1.2 = 1 := by
      rw [hH0t]; exact congrArg Prod.snd hval
    have hnorm0 : ‖(H (0, (t.1 : AddCircle (1 : ℝ)))).1.1.1 - basePt g‖ ≤ 1 / 8 := by
      have hnd : ‖(H (0, (t.1 : AddCircle (1 : ℝ)))).1.1.1 - z_j‖ = (3 / 2) * r := by
        rw [hz0, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (by positivity), Circle.norm_coe, mul_one]
      have htri : ‖(H (0, (t.1 : AddCircle (1 : ℝ)))).1.1.1 - basePt g‖ ≤
          ‖(H (0, (t.1 : AddCircle (1 : ℝ)))).1.1.1 - z_j‖ + ‖z_j - basePt g‖ := by
        simpa [sub_add_sub_cancel] using
          norm_add_le ((H (0, (t.1 : AddCircle (1 : ℝ)))).1.1.1 - z_j) (z_j - basePt g)
      linarith
    have hcond : 0 < (H (0, (t.1 : AddCircle (1 : ℝ)))).1.1.2 ∧
        ‖(H (0, (t.1 : AddCircle (1 : ℝ)))).1.1.1 - basePt g‖ < 3 / 16 :=
      ⟨by linarith, by linarith⟩
    change F (H (0, (t.1 : AddCircle (1 : ℝ)))) = _
    dsimp only [F]; simp only [hcond, and_self, ↓reduceIte]; dsimp only [Fraw]
    rw [hu_zero hnorm0, sub_zero, Complex.ofReal_one, one_mul, Complex.ofReal_zero, add_zero, hz0]
    congr 1 <;> ring
  have hdeg0 : Circle.degree (mkLoop 0) = 1 := by
    have hjk_ne : z_j - z_k ≠ 0 := fun h ↦ by rw [h, norm_zero] at hzk_dj; linarith
    let c₀ : Circle := unitCircle (z_j - z_k)⁻¹ (inv_ne_zero hjk_ne)
    let w₀ : unitInterval → ℂ := fun t ↦
      ((((3 / 2 : ℝ) * r : ℝ) : ℂ) * (Circle.exp (2 * Real.pi * t.1) : ℂ)) / (z_j - z_k)
    have hw₀_norm (t : unitInterval) :
        ((Circle.expLoop.mul (Path.refl c₀) t : Circle) : ℂ) = w₀ t / ‖w₀ t‖ := by
      have hpos : 0 < (3 / 2 : ℝ) * r := by positivity
      have hnw : ‖w₀ t‖ = ((3 / 2 : ℝ) * r) * ‖(z_j - z_k)⁻¹‖ := by
        change ‖((((3 / 2 : ℝ) * r : ℝ) : ℂ) * (Circle.exp (2 * Real.pi * t.1) : ℂ)) /
          (z_j - z_k)‖ = _
        rw [div_eq_mul_inv, norm_mul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hpos.le, Circle.norm_coe, mul_one]
      have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
      have hne2 : (‖(z_j - z_k)⁻¹‖ : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (inv_ne_zero hjk_ne))
      rw [Path.mul_apply, Circle.coe_mul, Circle.expLoop_apply, Path.refl_apply, hnw]
      change (Circle.exp (2 * Real.pi * t.1) : ℂ) * ((z_j - z_k)⁻¹ / ‖(z_j - z_k)⁻¹‖) =
        ((((3 / 2 : ℝ) * r : ℝ) : ℂ) * (Circle.exp (2 * Real.pi * t.1) : ℂ) / (z_j - z_k)) /
          ((((3 / 2 : ℝ) * r) * ‖(z_j - z_k)⁻¹‖ : ℝ) : ℂ)
      rw [Complex.ofReal_mul, div_eq_mul_inv (a := _ * _)]
      field_simp [hr', hne2, hjk_ne]; push_cast; ring
    have hleash0 (t : unitInterval) : ‖G (0, t) - w₀ t‖ < ‖w₀ t‖ := by
      set a : ℂ := (((3 / 2 : ℝ) * r : ℝ) : ℂ) * (Circle.exp (2 * Real.pi * t.1) : ℂ)
      set b' : ℂ := z_j - z_k
      have ha_norm : ‖a‖ = (3 / 2) * r := by
        rw [show a = _ from rfl, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (by positivity), Circle.norm_coe, mul_one]
      have hba_gt : (5 / 2) * r < ‖b' + a‖ := by
        have htri : ‖b'‖ ≤ ‖b' + a‖ + ‖a‖ := by
          simpa [add_sub_cancel_right] using norm_add_le (b' + a) (-a)
        linarith
      have hbn : 0 < ‖b'‖ := lt_trans (by positivity) hzk_dj
      have hba_pos : 0 < ‖b' + a‖ := lt_trans (by positivity) hba_gt
      have hba_ne : b' + a ≠ 0 := norm_ne_zero_iff.mp hba_pos.ne'
      have hG0_eq : G (0, t) = a / (b' + a) := hG0 t
      have hw_eq : w₀ t = a / b' := rfl
      have hsub : G (0, t) - w₀ t = -(a * a) / (b' * (b' + a)) := by
        rw [hG0_eq, hw_eq]; field_simp [hjk_ne, hba_ne]; ring
      rw [hsub, hw_eq, norm_div, norm_neg, norm_div, norm_mul a a, norm_mul b' (b' + a),
        div_lt_div_iff₀ (mul_pos hbn hba_pos) hbn, ha_norm]
      nlinarith [mul_pos hr hbn]
    have hEq := Circle.degree_eq_of_norm_sub_lt (mkLoop 0) (Circle.expLoop.mul (Path.refl c₀))
      (fun _ ↦ rfl) hw₀_norm hleash0
    rw [hEq, Circle.degree_mul, Circle.degree_expLoop, Circle.degree_refl, add_zero]
  have hdeg1 : Circle.degree (mkLoop 1) = 0 := by
    have hij_ne : z_i - z_j ≠ 0 := fun h ↦ by rw [h, norm_zero] at hdidj; linarith
    have hik_ne : z_i - z_k ≠ 0 := fun h ↦ by rw [h, norm_zero] at hzk_di; linarith
    set c₁ : ℂ := (z_i - z_j) / (z_i - z_k)
    let u₁ : Circle := unitCircle c₁ (div_ne_zero hij_ne hik_ne)
    have hleash1 (t : unitInterval) : ‖G (1, t) - c₁‖ < ‖c₁‖ := by
      have hmem := hH1 (t.1 : AddCircle (1 : ℝ))
      rw [mem_standardBoundaryComponent_iff, Metric.mem_sphere, Complex.dist_eq] at hmem
      set z : ℂ := (H (1, (t.1 : AddCircle (1 : ℝ)))).1.1.1
      have hzn : ‖z - z_i‖ = r := hmem.2
      have hz_ball : ‖z - basePt g‖ ≤ 1 / 8 := by
        have htri : ‖z - basePt g‖ ≤ ‖z - z_i‖ + ‖z_i - basePt g‖ := by
          simpa [sub_add_sub_cancel] using norm_add_le (z - z_i) (z_i - basePt g)
        linarith
      have hcond : 0 < (H (1, (t.1 : AddCircle (1 : ℝ)))).1.1.2 ∧ ‖z - basePt g‖ < 3 / 16 :=
        ⟨by linarith [hmem.1], by linarith⟩
      have hG1t : G (1, t) = (z - z_j) / (z - z_k) := by
        change F (H (1, (t.1 : AddCircle (1 : ℝ)))) = _
        simp [F, hcond, Fraw, hu_zero hz_ball, z]
      set δ : ℂ := z - z_i; set A : ℂ := z_i - z_j; set B : ℂ := z_i - z_k
      have hBδ_ge : ‖B‖ - r ≤ ‖B + δ‖ := by
        have htri : ‖B‖ ≤ ‖B + δ‖ + ‖δ‖ := by
          simpa [add_sub_cancel_right] using norm_add_le (B + δ) (-δ)
        linarith
      have hBδ_ne : B + δ ≠ 0 := fun h ↦ by rw [h, norm_zero] at hBδ_ge; linarith
      have hsub : G (1, t) - c₁ = δ * (B - A) / ((B + δ) * B) := by
        rw [hG1t, show z - z_j = A + δ by simp [A, δ], show z - z_k = B + δ by simp [B, δ]]
        change (A + δ) / (B + δ) - A / B = _; field_simp [hBδ_ne, hik_ne]; ring
      rw [hsub, norm_div, norm_mul, norm_mul]
      change ‖δ‖ * ‖B - A‖ / (‖B + δ‖ * ‖B‖) < ‖A / B‖
      rw [norm_div, div_lt_div_iff₀ (by positivity) (by positivity)]
      have hBA : ‖B - A‖ ≤ ‖B‖ + ‖A‖ := by
        simpa [sub_eq_add_neg, norm_neg] using norm_add_le B (-A)
      have hmul1 : ‖δ‖ * ‖B - A‖ ≤ r * (‖B‖ + ‖A‖) := by
        rw [hzn]; exact mul_le_mul_of_nonneg_left hBA hr.le
      have hmul2 : ‖A‖ * (‖B‖ - r) ≤ ‖A‖ * ‖B + δ‖ :=
        mul_le_mul_of_nonneg_left hBδ_ge (norm_nonneg A)
      have hfinal : ‖δ‖ * ‖B - A‖ < ‖A‖ * ‖B + δ‖ :=
        lt_of_le_of_lt hmul1 (lt_of_lt_of_le (by nlinarith) hmul2)
      nlinarith [norm_nonneg B, show 0 < ‖B‖ from lt_trans (by positivity) hzk_di]
    rw [Circle.degree_eq_of_norm_sub_lt (mkLoop 1) (Path.refl u₁) (fun _ ↦ rfl) (fun _ ↦ rfl)
      hleash1, Circle.degree_refl]
  omega

private lemma not_isBoundaryParallelCollar_two_zero {g : ℕ} (hg : 1 ≤ g) {i j : Fin 2}
    (hji : j ≠ i) : ¬ IsBoundaryParallelCollar g 2 0 i (boundaryCollar g 2 0 j) := by
  rintro ⟨H, hH0, hH1⟩
  have hr_eq : diskRadius 2 0 = 1 / 48 := by rw [diskRadius_def]; norm_num
  have hcj_im : (diskCenter g 2 0 j).im = 0 := diskCenter_im g 2 0 j
  have hci_im : (diskCenter g 2 0 i).im = 0 := diskCenter_im g 2 0 i
  have hcj_re_bounds : (diskCenter g 2 0 j).re = (g : ℝ) + 7 / 16 ∨
      (diskCenter g 2 0 j).re = (g : ℝ) + 9 / 16 := by
    have hre := PaperLib.Topology.SurfaceMappingClass.diskCenter_re g 2 0 j
    fin_cases j <;> [left; right] <;>
      (simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_add, Nat.cast_ofNat] at hre; linarith)
  have hci_re_sep : (diskCenter g 2 0 i).re = (diskCenter g 2 0 j).re + 1 / 8 ∨
      (diskCenter g 2 0 i).re = (diskCenter g 2 0 j).re - 1 / 8 := by
    have hrej := PaperLib.Topology.SurfaceMappingClass.diskCenter_re g 2 0 j
    have hrei := PaperLib.Topology.SurfaceMappingClass.diskCenter_re g 2 0 i
    fin_cases i <;> fin_cases j
    · exact absurd rfl hji
    · right; simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_add, Nat.cast_ofNat] at hrej hrei
      linarith
    · left; simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_add, Nat.cast_ofNat] at hrej hrei
      linarith
    · exact absurd rfl hji
  set h₀ : ℂ := (((g : ℝ) - 1 : ℝ) : ℂ)
  have hdist_h₀ : ∀ p : StandardSurface g 2 0, 2⁻¹ ≤ ‖p.1.1.1 - h₀‖ := by
    rintro ⟨⟨q, hq⟩, _⟩
    have hmem : q.1 ∈ TauCeti.planarSurface g := by
      have hp : q ∈ closure (TauCeti.handlebody g) := hq.1
      rw [(TauCeti.isClosed_handlebody g).closure_eq, handlebody_eq_prod_aux] at hp
      exact hp.1
    have hk := (TauCeti.mem_planarSurface.mp hmem).2 ⟨g - 1, by omega⟩
    have hcast : (2 * ((g - 1 : ℕ) : ℝ) + 1 - (g : ℝ)) = (g : ℝ) - 1 := by
      rw [Nat.cast_sub hg, Nat.cast_one]; ring
    simpa [h₀, hcast] using hk
  let L : C(unitInterval × unitInterval, StandardSurface g 2 0) :=
    H.comp ⟨fun st ↦ (st.1, (st.2.1 : AddCircle (1 : ℝ))),
      continuous_fst.prodMk (QuotientAddGroup.continuous_mk.comp
        (continuous_subtype_val.comp continuous_snd))⟩
  have hL_loop (s : unitInterval) : L (s, 0) = L (s, 1) := by
    change H (s, ((0 : ℝ) : AddCircle (1 : ℝ))) = H (s, ((1 : ℝ) : AddCircle (1 : ℝ)))
    rw [show ((0 : ℝ) : AddCircle (1 : ℝ)) = ((1 : ℝ) : AddCircle (1 : ℝ)) by
      rw [AddCircle.coe_period, AddCircle.coe_zero]]
  have hL_ne (st : unitInterval × unitInterval) : (L st).1.1.1 - h₀ ≠ 0 := fun heq ↦ by
    have h := hdist_h₀ (L st); rw [heq, norm_zero] at h; norm_num at h
  let dir : C(unitInterval × unitInterval, Circle) :=
    { toFun := fun st ↦ unitCircle ((L st).1.1.1 - h₀) (hL_ne st)
      continuous_toFun := Continuous.subtype_mk
        ((((continuous_stdZ g 2 0).comp L.continuous).sub continuous_const).div
          (Complex.continuous_ofReal.comp
            (((continuous_stdZ g 2 0).comp L.continuous).sub continuous_const).norm)
          (fun st ↦ Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hL_ne st)))) _ }
  have hL0_z (t : unitInterval) :
      (L (0, t)).1.1.1 = diskCenter g 2 0 j +
        ((1 / 32 : ℝ) : ℂ) * (Circle.exp (2 * Real.pi * t.1) : ℂ) := by
    change (H (0, (t.1 : AddCircle (1 : ℝ)))).1.1.1 = _
    have hfst := congrArg Prod.fst (boundaryCollar_val_val g 2 0 j
      ((t.1 : AddCircle (1 : ℝ)), ⟨1 / 2, by norm_num, by norm_num⟩))
    rw [AddCircle.toCircle_apply_mk, div_one] at hfst
    rw [hH0, hfst]; norm_num [hr_eq]
  have hL0_t (t : unitInterval) : (L (0, t)).1.1.2 = 1 := by
    change (H (0, (t.1 : AddCircle (1 : ℝ)))).1.1.2 = 1
    rw [hH0]
    exact congrArg Prod.snd (boundaryCollar_val_val g 2 0 j
      ((t.1 : AddCircle (1 : ℝ)), ⟨1 / 2, by norm_num, by norm_num⟩))
  have hL0_re_pos (t : unitInterval) : 0 < ((L (0, t)).1.1.1 - h₀).re := by
    rw [hL0_z t]
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, h₀, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
    have hcos : -1 ≤ Real.cos (2 * Real.pi * t.1) := Real.neg_one_le_cos _
    rcases hcj_re_bounds with h | h <;> linarith
  let θ₀ : C(unitInterval, ℝ) :=
    { toFun := fun t ↦ Complex.arg ((L (0, t)).1.1.1 - h₀)
      continuous_toFun := by
        rw [continuous_iff_continuousAt]; intro t
        refine (Complex.continuousAt_arg ?_).comp
          (f := fun s : unitInterval ↦ (L (0, s)).1.1.1 - h₀)
          ((((continuous_stdZ g 2 0).comp (L.continuous.comp
            (continuous_const.prodMk continuous_id))).sub continuous_const).continuousAt)
        exact Complex.mem_slitPlane_iff.mpr (Or.inl (hL0_re_pos t)) }
  have hθ₀_lifts (t : unitInterval) : dir (0, t) = Circle.exp (θ₀ t) := by
    apply Circle.ext
    change ((L (0, t)).1.1.1 - h₀) / ‖(L (0, t)).1.1.1 - h₀‖ =
      Complex.exp (Complex.arg ((L (0, t)).1.1.1 - h₀) * Complex.I)
    have hne : (‖(L (0, t)).1.1.1 - h₀‖ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hL_ne (0, t)))
    exact (div_eq_iff hne).mpr (by rw [mul_comm, Complex.norm_mul_exp_arg_mul_I])
  let Θ : C(unitInterval × unitInterval, ℝ) :=
    Circle.isCoveringMap_exp.liftHomotopy dir θ₀ hθ₀_lifts
  have hΘ_lifts (st : unitInterval × unitInterval) : Circle.exp (Θ st) = dir st :=
    congr_fun (Circle.isCoveringMap_exp.liftHomotopy_lifts dir θ₀ hθ₀_lifts) st
  have hΘ_zero (t : unitInterval) : Θ (0, t) = θ₀ t :=
    Circle.isCoveringMap_exp.liftHomotopy_zero dir θ₀ hθ₀_lifts t
  have hθ₀_ends : θ₀ 0 = 0 ∧ θ₀ 1 = 0 := by
    have hcalc (t : unitInterval) (ht : t = 0 ∨ t = 1) : θ₀ t = 0 := by
      have him : ((L (0, t)).1.1.1 - h₀).im = 0 := by
        rw [hL0_z t]
        rcases ht with rfl | rfl <;> simp [h₀]
      exact Complex.arg_eq_zero_iff.mpr ⟨(hL0_re_pos t).le, him⟩
    exact ⟨hcalc 0 (Or.inl rfl), hcalc 1 (Or.inr rfl)⟩
  have hΘ_loop (s : unitInterval) : Θ (s, 1) = Θ (s, 0) := by
    have hdir (a : unitInterval) : dir (a, 1) = dir (a, 0) := by
      apply Circle.ext
      change ((L (a, 1)).1.1.1 - h₀) / _ = ((L (a, 0)).1.1.1 - h₀) / _
      rw [hL_loop a]
    have hconst := Circle.isCoveringMap_exp.const_of_comp
      (g := fun s : unitInterval ↦ Θ (s, 1) - Θ (s, 0)) (by fun_prop)
      (fun a b ↦ by simp only [Circle.exp_sub, hΘ_lifts, hdir, div_self']) s 0
    have h0 : Θ (0, 1) - Θ (0, 0) = 0 := by
      rw [hΘ_zero, hΘ_zero, hθ₀_ends.1, hθ₀_ends.2, sub_self]
    linarith
  let w : C(unitInterval × unitInterval, ℂ) :=
    { toFun := fun st ↦
        (Real.sqrt ‖(L st).1.1.1 - h₀‖ : ℂ) * Complex.exp ((Θ st / 2 : ℝ) * Complex.I)
      continuous_toFun := by fun_prop }
  have hw_sq (st : unitInterval × unitInterval) : w st ^ 2 = (L st).1.1.1 - h₀ := by
    change ((Real.sqrt ‖(L st).1.1.1 - h₀‖ : ℂ) * Complex.exp ((Θ st / 2 : ℝ) * Complex.I)) ^ 2 = _
    rw [mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt (norm_nonneg _),
      show Complex.exp ((Θ st / 2 : ℝ) * Complex.I) ^ 2 = Complex.exp ((Θ st : ℝ) * Complex.I) by
        rw [sq, ← Complex.exp_add]; congr 1; push_cast; ring]
    have hl : Complex.exp ((Θ st : ℝ) * Complex.I) =
        ((L st).1.1.1 - h₀) / ‖(L st).1.1.1 - h₀‖ := by
      have hval := congrArg Subtype.val (hΘ_lifts st)
      rw [Circle.coe_exp] at hval; exact hval
    rw [hl, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hL_ne st)))]
  have hw_loop (s : unitInterval) : w (s, 0) = w (s, 1) := by simp [w, hL_loop s, hΘ_loop s]
  set w₀ : ℝ := 1 / 192
  let sRect : ℂ → ℝ := fun z ↦
    max (max (((g : ℝ) - 13 / 8) - z.re) (z.re - (diskCenter g 2 0 j).re))
        (max (-(5 / 8) - z.im) (z.im - 5 / 8))
  have hsRect_cont : Continuous sRect := by fun_prop
  let v : ℂ → ℝ := fun z ↦ max 0 (min 1 ((sRect z + w₀) / (2 * w₀)))
  have hv_cont : Continuous v := by fun_prop
  have hv_zero {z : ℂ} (hz : sRect z ≤ -w₀) : v z = 0 := by
    have h1 : (sRect z + w₀) / (2 * w₀) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num [w₀])
    dsimp only [v]; rw [min_eq_right (le_trans h1 zero_le_one), max_eq_left h1]
  have hv_one {z : ℂ} (hz : w₀ ≤ sRect z) : v z = 1 := by
    have h1 : (1 : ℝ) ≤ (sRect z + w₀) / (2 * w₀) := by
      rw [le_div_iff₀ (by norm_num [w₀] : (0 : ℝ) < 2 * w₀)]; linarith
    dsimp only [v]; rw [min_eq_left h1, max_eq_right zero_le_one]
  have hstrip_interior :
      {z : ℂ | |sRect z| ≤ w₀} ⊆ interior (TauCeti.planarSurface g) := by
    let O : Set ℂ := {z : ℂ | |sRect z| < 1 / 64}
    refine Set.Subset.trans
      (fun z (hz : |sRect z| ≤ w₀) ↦ show |sRect z| < 1 / 64 by norm_num [w₀] at hz ⊢; linarith)
      (interior_maximal (fun z hz ↦ ?_) (isOpen_lt hsRect_cont.abs continuous_const))
    rcases abs_lt.mp (show |sRect z| < 1 / 64 from hz) with ⟨hs_lo, hs_hi⟩
    have h1 : ((g : ℝ) - 13 / 8) - z.re < 1 / 64 :=
      lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hs_hi
    have h2 : z.re - (diskCenter g 2 0 j).re < 1 / 64 :=
      lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hs_hi
    have h3 : -(5 / 8) - z.im < 1 / 64 :=
      lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hs_hi
    have h4 : z.im - 5 / 8 < 1 / 64 :=
      lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hs_hi
    have hcj_le : (diskCenter g 2 0 j).re ≤ (g : ℝ) + 9 / 16 := by
      rcases hcj_re_bounds with h | h <;> linarith
    have hcj_ge : (g : ℝ) + 7 / 16 ≤ (diskCenter g 2 0 j).re := by
      rcases hcj_re_bounds with h | h <;> linarith
    have hg1 : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
    rw [TauCeti.mem_planarSurface]
    refine ⟨?_, fun k ↦ ?_⟩
    · have hnorm_sq : ‖z‖ ^ 2 ≤ ((g : ℝ) + 1) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        have hy_abs : |z.im| < 41 / 64 := abs_lt.mpr ⟨by linarith, by linarith⟩
        have hy_sq : z.im * z.im ≤ (41 / 64 : ℝ) ^ 2 := by
          have := sq_abs z.im; nlinarith [abs_nonneg z.im]
        have hx_sq : z.re * z.re ≤ ((g : ℝ) + 37 / 64) ^ 2 := by nlinarith
        nlinarith
      nlinarith [norm_nonneg z]
    · by_cases hk : k.1 = g - 1
      · have hcast : (2 * (k.1 : ℝ) + 1 - (g : ℝ)) = (g : ℝ) - 1 := by
          rw [hk, Nat.cast_sub hg, Nat.cast_one]; ring
        rw [hcast]
        have hcase : -(1 / 64 : ℝ) < ((g : ℝ) - 13 / 8) - z.re ∨
            -(1 / 64 : ℝ) < z.re - (diskCenter g 2 0 j).re ∨
            -(1 / 64 : ℝ) < -(5 / 8) - z.im ∨ -(1 / 64 : ℝ) < z.im - 5 / 8 := by
          by_contra hall; push Not at hall
          have : sRect z ≤ -(1 / 64 : ℝ) :=
            max_le (max_le hall.1 hall.2.1) (max_le hall.2.2.1 hall.2.2.2)
          linarith
        have hre_le : |z.re - ((g : ℝ) - 1)| ≤ ‖z - (((g : ℝ) - 1 : ℝ) : ℂ)‖ := by
          simpa using Complex.abs_re_le_norm (z - (((g : ℝ) - 1 : ℝ) : ℂ))
        have him_le : |z.im| ≤ ‖z - (((g : ℝ) - 1 : ℝ) : ℂ)‖ := by
          simpa using Complex.abs_im_le_norm (z - (((g : ℝ) - 1 : ℝ) : ℂ))
        rcases hcase with hc | hc | hc | hc
        · linarith [neg_le_abs (z.re - ((g : ℝ) - 1))]
        · linarith [le_abs_self (z.re - ((g : ℝ) - 1))]
        · linarith [neg_le_abs z.im]
        · linarith [le_abs_self z.im]
      · have hk_le : (k.1 : ℝ) + 2 ≤ (g : ℝ) := by exact_mod_cast (by omega : k.1 + 2 ≤ g)
        have hre_le : |z.re - (2 * (k.1 : ℝ) + 1 - (g : ℝ))| ≤
            ‖z - ((2 * (k : ℝ) + 1 - (g : ℝ) : ℝ) : ℂ)‖ := by
          simpa using Complex.abs_re_le_norm (z - ((2 * (k : ℝ) + 1 - (g : ℝ) : ℝ) : ℂ))
        linarith [le_abs_self (z.re - (2 * (k.1 : ℝ) + 1 - (g : ℝ)))]
  let Ffun : unitInterval × unitInterval → Circle := fun st ↦
    if 0 < (L st).1.1.2 ∧ 0 < (w st).im then Circle.exp (2 * Real.pi * v (L st).1.1.1) else 1
  have hF_cont : Continuous Ffun := by
    rw [continuous_iff_continuousAt]; intro st
    set z : ℂ := (L st).1.1.1
    rcases lt_or_ge (sRect z) (-w₀) with hlo | hge_lo
    · have hU : IsOpen {q : unitInterval × unitInterval | sRect (L q).1.1.1 < -w₀} :=
        isOpen_lt (hsRect_cont.comp ((continuous_stdZ g 2 0).comp L.continuous)) continuous_const
      have hEq : Ffun =ᶠ[𝓝 st] fun _ ↦ (1 : Circle) := by
        filter_upwards [hU.mem_nhds hlo] with q hq
        simp [Ffun, hv_zero (le_of_lt hq)]
      exact continuousAt_const.congr hEq.symm
    · rcases lt_or_ge w₀ (sRect z) with hhi | hle_hi
      · have hU : IsOpen {q : unitInterval × unitInterval | w₀ < sRect (L q).1.1.1} :=
          isOpen_lt continuous_const (hsRect_cont.comp ((continuous_stdZ g 2 0).comp L.continuous))
        have hEq : Ffun =ᶠ[𝓝 st] fun _ ↦ (1 : Circle) := by
          filter_upwards [hU.mem_nhds hhi] with q hq
          simp [Ffun, hv_one (le_of_lt hq)]
        exact continuousAt_const.congr hEq.symm
      · have habs : |sRect z| ≤ w₀ := abs_le.mpr ⟨hge_lo, hle_hi⟩
        rcases snd_eq_one_or_neg_one_of_mem_interior_planarSurface (hstrip_interior habs) with
          ht1 | htm1
        · have hwim_ne : (w st).im ≠ 0 := by
            intro him0
            have hsq := hw_sq st
            have hz_im : z.im = 0 := by
              have h := congrArg Complex.im hsq; simp [sq, him0, h₀] at h; exact h.symm
            have hz_re : (g : ℝ) - 1 ≤ z.re := by
              have h := congrArg Complex.re hsq; simp [sq, him0, h₀] at h
              nlinarith [sq_nonneg (w st).re]
            have hcj_ge : (g : ℝ) + 7 / 16 ≤ (diskCenter g 2 0 j).re := by
              rcases hcj_re_bounds with h | h <;> linarith
            have hs_eq : sRect z = z.re - (diskCenter g 2 0 j).re := by
              have hright : max (-(5 / 8) - z.im) (z.im - 5 / 8) = -(5 / 8) := by
                rw [hz_im]; norm_num
              have hval : -w₀ ≤ z.re - (diskCenter g 2 0 j).re := by
                by_contra hlt
                have hlt' : z.re - (diskCenter g 2 0 j).re < -w₀ := not_le.mp hlt
                have hs_lt : sRect z < -w₀ := by
                  dsimp only [sRect]; rw [hright]
                  exact max_lt (max_lt (by norm_num [w₀]; linarith) hlt')
                    (by norm_num [w₀])
                linarith
              dsimp only [sRect]
              rw [hright,
                show max (((g : ℝ) - 13 / 8) - z.re) (z.re - (diskCenter g 2 0 j).re) =
                  z.re - (diskCenter g 2 0 j).re from
                  max_eq_right (by norm_num [w₀] at hval; linarith),
                max_eq_left (by norm_num [w₀] at hval; linarith)]
            have hball : z ∈ Metric.ball (diskCenter g 2 0 j) (diskRadius 2 0) := by
              rw [Metric.mem_ball, Complex.dist_eq, hr_eq,
                norm_eq_abs_re_of_im_zero (by simp [hz_im]), Complex.sub_re, ← hs_eq]
              norm_num [w₀] at habs ⊢; linarith
            exact ((mem_standardSurfaceSet_iff g 2 0 (L st).1).mp (L st).2).1 j ⟨ht1, hball⟩
          rcases lt_or_gt_of_ne hwim_ne with hw_neg | hw_pos
          · have hU : IsOpen {q : unitInterval × unitInterval | (w q).im < 0} :=
              isOpen_lt (Complex.continuous_im.comp w.continuous) continuous_const
            have hEq : Ffun =ᶠ[𝓝 st] fun _ ↦ (1 : Circle) := by
              filter_upwards [hU.mem_nhds hw_neg] with q hq
              simp [Ffun, not_lt.mpr (le_of_lt hq)]
            exact continuousAt_const.congr hEq.symm
          · have hU : IsOpen {q : unitInterval × unitInterval |
                0 < (L q).1.1.2 ∧ 0 < (w q).im} :=
              (isOpen_lt continuous_const ((continuous_stdT g 2 0).comp L.continuous)).inter
                (isOpen_lt continuous_const (Complex.continuous_im.comp w.continuous))
            have hEq : Ffun =ᶠ[𝓝 st] fun q ↦ Circle.exp (2 * Real.pi * v (L q).1.1.1) := by
              filter_upwards [hU.mem_nhds ⟨by linarith, hw_pos⟩] with q hq
              simp [Ffun, hq.1, hq.2]
            exact (Circle.exp.continuous.comp (continuous_const.mul
              (hv_cont.comp ((continuous_stdZ g 2 0).comp L.continuous)))).continuousAt.congr
              hEq.symm
        · have hU : IsOpen {q : unitInterval × unitInterval | (L q).1.1.2 < 0} :=
            isOpen_lt ((continuous_stdT g 2 0).comp L.continuous) continuous_const
          have hEq : Ffun =ᶠ[𝓝 st] fun _ ↦ (1 : Circle) := by
            filter_upwards [hU.mem_nhds (by change (L st).1.1.2 < 0; linarith)] with q hq
            simp [Ffun, not_lt.mpr (le_of_lt hq)]
          exact continuousAt_const.congr hEq.symm
  let F : C(unitInterval × unitInterval, Circle) := ⟨Ffun, hF_cont⟩
  have hF_loop (s : unitInterval) : F (s, 0) = F (s, 1) := by
    simp [F, Ffun, hL_loop s, hw_loop s]
  let γ₀ : Path (F (0, 0)) (F (0, 0)) :=
    { toFun := fun t ↦ F (0, t)
      continuous_toFun := F.continuous.comp (continuous_const.prodMk continuous_id)
      source' := rfl, target' := (hF_loop 0).symm }
  let γ₁ : Path (F (1, 0)) (F (1, 0)) :=
    { toFun := fun t ↦ F (1, t)
      continuous_toFun := F.continuous.comp (continuous_const.prodMk continuous_id)
      source' := rfl, target' := (hF_loop 1).symm }
  have hdeg_eq : Circle.degree γ₀ = Circle.degree γ₁ :=
    Circle.degree_eq_of_homotopy γ₀ γ₁ F (fun _ ↦ rfl) (fun _ ↦ rfl) hF_loop
  have hF1 (t : unitInterval) : F (1, t) = 1 := by
    have hmem := hH1 (t.1 : AddCircle (1 : ℝ))
    rw [mem_standardBoundaryComponent_iff, Metric.mem_sphere, Complex.dist_eq, hr_eq] at hmem
    set z : ℂ := (L (1, t)).1.1.1
    have hz_re_dist : |z.re - (diskCenter g 2 0 i).re| ≤ 1 / 48 := by
      simpa [z, L, hmem.2] using Complex.abs_re_le_norm (z - diskCenter g 2 0 i)
    have hz_im_dist : |z.im| ≤ 1 / 48 := by
      simpa [z, L, hci_im, hmem.2] using Complex.abs_im_le_norm (z - diskCenter g 2 0 i)
    rcases abs_le.mp hz_re_dist with ⟨_, _⟩; rcases abs_le.mp hz_im_dist with ⟨_, _⟩
    have hcj_ge : (g : ℝ) + 7 / 16 ≤ (diskCenter g 2 0 j).re := by
      rcases hcj_re_bounds with h | h <;> linarith
    rcases hci_re_sep with hsep | hsep
    · have hs : w₀ ≤ sRect z := le_trans (by norm_num [w₀]; linarith)
        (le_trans (le_max_right _ _) (le_max_left _ _))
      simp [F, Ffun, z, hv_one hs]
    · have hs : sRect z ≤ -w₀ := max_le
        (max_le (by norm_num [w₀]; linarith) (by norm_num [w₀]; linarith))
        (max_le (by norm_num [w₀]; linarith) (by norm_num [w₀]; linarith))
      simp [F, Ffun, z, hv_zero hs]
  have hdeg1 : Circle.degree γ₁ = 0 := by
    rw [Circle.degree_congr γ₁ (Path.refl 1) hF1, Circle.degree_refl]
  have hsRect_L0 (t : unitInterval) :
      sRect (L (0, t)).1.1.1 = (1 / 32 : ℝ) * Real.cos (2 * Real.pi * t.1) := by
    have hcj_ge : (g : ℝ) + 7 / 16 ≤ (diskCenter g 2 0 j).re := by
      rcases hcj_re_bounds with h | h <;> linarith
    have hz_re : (L (0, t)).1.1.1.re =
        (diskCenter g 2 0 j).re + (1 / 32 : ℝ) * Real.cos (2 * Real.pi * t.1) := by
      rw [hL0_z t, Circle.coe_exp, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re]
    have hz_im : (L (0, t)).1.1.1.im = (1 / 32 : ℝ) * Real.sin (2 * Real.pi * t.1) := by
      rw [hL0_z t, Circle.coe_exp, Complex.add_im, hcj_im, zero_add, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.exp_ofReal_mul_I_im]
    have hcos_lo := Real.neg_one_le_cos (2 * Real.pi * t.1)
    have hsin_lo := Real.neg_one_le_sin (2 * Real.pi * t.1)
    have hsin_hi := Real.sin_le_one (2 * Real.pi * t.1)
    dsimp only [sRect]; rw [hz_re, hz_im, add_sub_cancel_left]
    rw [show max (((g : ℝ) - 13 / 8) - ((diskCenter g 2 0 j).re +
        1 / 32 * Real.cos (2 * Real.pi * t.1))) (1 / 32 * Real.cos (2 * Real.pi * t.1)) =
        1 / 32 * Real.cos (2 * Real.pi * t.1) from max_eq_right (by linarith),
      max_eq_left (max_le (by linarith) (by linarith))]
  have hw0_im_pos_iff (t : unitInterval) : 0 < (w (0, t)).im ↔ 0 < t.1 ∧ t.1 < 1 / 2 := by
    have him : (w (0, t)).im =
        Real.sqrt ‖(L (0, t)).1.1.1 - h₀‖ * Real.sin (θ₀ t / 2) := by
      change ((Real.sqrt ‖(L (0, t)).1.1.1 - h₀‖ : ℂ) *
        Complex.exp ((Θ (0, t) / 2 : ℝ) * Complex.I)).im = _
      rw [hΘ_zero, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        Complex.exp_ofReal_mul_I_im]
    have hsqrt_pos : 0 < Real.sqrt ‖(L (0, t)).1.1.1 - h₀‖ :=
      Real.sqrt_pos.mpr (norm_pos_iff.mpr (hL_ne (0, t)))
    have harg_lo : -(Real.pi / 2) < θ₀ t :=
      Complex.neg_pi_div_two_lt_arg_iff.mpr (Or.inl (hL0_re_pos t))
    have harg_hi : θ₀ t < Real.pi / 2 :=
      Complex.arg_lt_pi_div_two_iff.mpr (Or.inl (hL0_re_pos t))
    have hsin_half_pos : 0 < Real.sin (θ₀ t / 2) ↔ 0 < θ₀ t := by
      constructor
      · intro h; by_contra hle; push Not at hle
        have := Real.sin_nonpos_of_nonpos_of_neg_pi_le (x := θ₀ t / 2) (by linarith) (by linarith)
        linarith
      · intro h; exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have harg_pos : 0 < θ₀ t ↔ 0 < ((L (0, t)).1.1.1 - h₀).im := by
      have h := Complex.sin_arg ((L (0, t)).1.1.1 - h₀)
      have hnp : 0 < ‖(L (0, t)).1.1.1 - h₀‖ := norm_pos_iff.mpr (hL_ne (0, t))
      constructor
      · intro hp
        have hs : 0 < Real.sin (θ₀ t) := Real.sin_pos_of_pos_of_lt_pi hp (by linarith)
        rwa [show θ₀ t = Complex.arg ((L (0, t)).1.1.1 - h₀) from rfl, h,
          div_pos_iff_of_pos_right hnp] at hs
      · intro hp
        have hs : 0 < Real.sin (θ₀ t) := by
          rw [show θ₀ t = Complex.arg ((L (0, t)).1.1.1 - h₀) from rfl, h]; exact div_pos hp hnp
        by_contra hle; push Not at hle
        linarith [Real.sin_nonpos_of_nonpos_of_neg_pi_le hle (by linarith)]
    have hz_im_eq : ((L (0, t)).1.1.1 - h₀).im = (1 / 32 : ℝ) * Real.sin (2 * Real.pi * t.1) := by
      rw [Complex.sub_im, show h₀.im = 0 by simp [h₀], sub_zero, hL0_z t, Circle.coe_exp,
        Complex.add_im, hcj_im, zero_add, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero, Complex.exp_ofReal_mul_I_im]
    rw [him, mul_pos_iff_of_pos_left hsqrt_pos, hsin_half_pos, harg_pos, hz_im_eq,
      mul_pos_iff_of_pos_left (by norm_num : (0 : ℝ) < 1 / 32)]
    constructor
    · intro hsin
      refine ⟨lt_of_le_of_ne t.2.1 (fun h ↦ by rw [← h] at hsin; simp at hsin), ?_⟩
      by_contra hge; push Not at hge
      have hle : Real.sin (2 * Real.pi * t.1) ≤ 0 := by
        have hsub : Real.sin (2 * Real.pi * t.1) = -Real.sin (2 * Real.pi * t.1 - Real.pi) := by
          rw [Real.sin_sub_pi, neg_neg]
        rw [hsub]
        exact neg_nonpos.mpr (Real.sin_nonneg_of_nonneg_of_le_pi
          (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos, t.2.2]))
      linarith
    · rintro ⟨h0, hlt⟩
      exact Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  let α : unitInterval → ℝ := fun t ↦
    if t.1 ≤ 1 / 2 then 2 * Real.pi * v (L (0, t)).1.1.1 else 0
  have hα_cont : Continuous α := by
    have hhalf : v (L (0, ⟨1 / 2, by norm_num, by norm_num⟩)).1.1.1 = 0 := by
      refine hv_zero ?_
      rw [hsRect_L0, show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring, Real.cos_pi]; norm_num [w₀]
    refine Continuous.if_le (continuous_const.mul (hv_cont.comp
      ((continuous_stdZ g 2 0).comp (L.continuous.comp (continuous_const.prodMk continuous_id)))))
      continuous_const continuous_subtype_val continuous_const fun t ht ↦ ?_
    have hteq : t = ⟨1 / 2, by norm_num, by norm_num⟩ := Subtype.ext ht
    rw [hteq, hhalf, mul_zero]
  have hα_lifts (t : unitInterval) : Circle.exp (α t) = γ₀ t := by
    change Circle.exp (α t) = Ffun (0, t); dsimp only [α, Ffun]
    rcases eq_or_lt_of_le t.2.1 with ht0 | ht0
    · have h0 : t.1 = 0 := ht0.symm
      have hv1 : v (L (0, t)).1.1.1 = 1 := hv_one (by rw [hsRect_L0, h0]; norm_num [w₀])
      have hnot : ¬ (0 < (L (0, t)).1.1.2 ∧ 0 < (w (0, t)).im) :=
        fun h ↦ by have := (hw0_im_pos_iff t).mp h.2; linarith
      have hle : t.1 ≤ 1 / 2 := by linarith
      simp only [hle, hnot, ↓reduceIte, hv1, mul_one, Circle.exp_two_pi]
    · by_cases hlt : t.1 < 1 / 2
      · have hle : t.1 ≤ 1 / 2 := le_of_lt hlt
        have hpos : 0 < (L (0, t)).1.1.2 ∧ 0 < (w (0, t)).im :=
          ⟨by linarith [hL0_t t], (hw0_im_pos_iff t).mpr ⟨ht0, hlt⟩⟩
        simp only [hle, hpos, and_self, ↓reduceIte]
      · have hnot : ¬ (0 < (L (0, t)).1.1.2 ∧ 0 < (w (0, t)).im) :=
          fun h ↦ by have := (hw0_im_pos_iff t).mp h.2; linarith
        rcases eq_or_lt_of_le (not_lt.mp hlt) with heq | hgt
        · have hv0 : v (L (0, t)).1.1.1 = 0 := hv_zero (by
            rw [hsRect_L0, ← heq, show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring, Real.cos_pi]
            norm_num [w₀])
          have hle : t.1 ≤ 1 / 2 := le_of_eq heq.symm
          simp only [hle, hnot, ↓reduceIte, hv0, mul_zero, Circle.exp_zero]
        · have hnle : ¬ (t.1 ≤ 1 / 2) := not_le.mpr hgt
          simp only [hnle, hnot, ↓reduceIte, Circle.exp_zero]
  have hα_diff : α 1 - α 0 = (-1 : ℤ) * (2 * Real.pi) := by
    have h1 : α 1 = 0 := by dsimp only [α]; norm_num
    have h0 : α 0 = 2 * Real.pi := by
      have hv1 : v (L (0, 0)).1.1.1 = 1 := hv_one (by rw [hsRect_L0]; norm_num [w₀])
      have hle0 : ((0 : unitInterval) : ℝ) ≤ 1 / 2 := by norm_num
      dsimp only [α]; simp only [hle0, ↓reduceIte, hv1, mul_one]
    rw [h1, h0]; norm_num
  have hdeg0 : Circle.degree γ₀ = -1 := Circle.degree_eq_of_sub_eq γ₀ hα_cont hα_lifts hα_diff
  omega

/-- Distinct boundary collars `boundaryCollar g b n j` (`j ≠ i`) are not boundary-parallel to
component `i` on a hyperbolic bordered surface (proved unconditionally under standard Lean
axioms). -/
theorem not_isBoundaryParallelCollar_boundaryCollar_of_ne (g b n : ℕ) (hb : 0 < b)
    (hhyp : 2 < 2 * g + b + n) {i j : Fin b} (hji : j ≠ i) :
    ¬ IsBoundaryParallelCollar g b n i (boundaryCollar g b n j) := by
  have hb2 : 2 ≤ b := by
    by_contra hlt; exact hji (Fin.ext (by omega))
  by_cases h3 : 3 ≤ b + n
  · by_cases hn : 0 < n
    · let k : Fin n := ⟨0, hn⟩
      refine not_isBoundaryParallelCollar_of_third_hole hji (puncturePt g b n k)
        (puncturePt_im g b n k) ?_
        (fun p ht heq ↦ ((mem_standardSurfaceSet_iff g b n p.1).mp p.2).2 k (Prod.ext heq ht))
        (four_mul_lt_norm_sub_of_disjoint_closedBall
          (disjoint_closedBall_diskCenter_puncturePt g b n j k))
        (four_mul_lt_norm_sub_of_disjoint_closedBall
          (disjoint_closedBall_diskCenter_puncturePt g b n i k))
      linarith [norm_puncturePt_sub_basePt_add_two_mul_diskRadius_lt g b n k, diskRadius_pos b n]
    · have hb3 : 3 ≤ b := by omega
      have hji_val : j.1 ≠ i.1 := fun h ↦ hji (Fin.ext h)
      have hk_ex : ∃ k : Fin b, k ≠ i ∧ k ≠ j := by
        by_cases h0 : (0 : ℕ) ≠ i.1 ∧ (0 : ℕ) ≠ j.1
        · exact ⟨⟨0, by omega⟩, fun h ↦ h0.1 (congrArg Fin.val h),
            fun h ↦ h0.2 (congrArg Fin.val h)⟩
        · by_cases h1 : (1 : ℕ) ≠ i.1 ∧ (1 : ℕ) ≠ j.1
          · exact ⟨⟨1, by omega⟩, fun h ↦ h1.1 (congrArg Fin.val h),
              fun h ↦ h1.2 (congrArg Fin.val h)⟩
          · simp only [not_and_or, not_ne_iff] at h0 h1
            refine ⟨⟨2, by omega⟩, fun h ↦ ?_, fun h ↦ ?_⟩ <;>
              (have hv := congrArg Fin.val h; dsimp only at hv;
               rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> omega)
      obtain ⟨k, hki, hkj⟩ := hk_ex
      refine not_isBoundaryParallelCollar_of_third_hole hji (diskCenter g b n k)
        (diskCenter_im g b n k) ?_
        (fun p ht heq ↦ ((mem_standardSurfaceSet_iff g b n p.1).mp p.2).1 k
          ⟨ht, heq ▸ Metric.mem_ball_self (diskRadius_pos b n)⟩)
        (four_mul_lt_norm_sub_of_disjoint_closedBall (disjoint_closedBall_diskCenter hkj.symm))
        (four_mul_lt_norm_sub_of_disjoint_closedBall (disjoint_closedBall_diskCenter hki.symm))
      linarith [norm_diskCenter_sub_basePt_add_two_mul_diskRadius_lt g b n k, diskRadius_pos b n]
  · have hb_eq : b = 2 := by omega
    have hn_eq : n = 0 := by omega
    subst hb_eq; subst hn_eq
    exact not_isBoundaryParallelCollar_two_zero (by omega) hji

/-- Specification predicate for the standard boundary action at component `i`. -/
def IsStandardBoundaryAction (g b n : ℕ) (i : Fin b)
    (ρ : BorderedMappingClassGroup g b n →* Units CircleDeg1Lift) : Prop :=
  Function.Injective ρ ∧
  ρ (boundaryTwist g b n i) = CircleDeg1Lift.intShiftHom (Multiplicative.ofAdd 1) ∧
  (∀ (ι : C(CompactAnnulus, StandardSurface g b n))
      (hι : IsAnnularCollar (standardBoundary g b n) ι),
    ¬ IsBoundaryParallelCollar g b n i ι →
    ∃ x : ℝ, ((ρ (hι.dehnTwistClass 1) : CircleDeg1Lift) : ℝ → ℝ) x = x) ∧
  (∀ j : Fin b, j ≠ i → ¬ IsBoundaryParallelCollar g b n i (boundaryCollar g b n j)) ∧
  (∀ h : BorderedMappingClassGroup g b n,
    ∃ q : ℚ, CircleDeg1Lift.unitTranslationNumber (ρ h) = q)

/-- Characterization of `IsStandardBoundaryAction`. -/
@[grind =] theorem isStandardBoundaryAction_iff (g b n : ℕ) (i : Fin b)
    (ρ : BorderedMappingClassGroup g b n →* Units CircleDeg1Lift) :
    IsStandardBoundaryAction g b n i ρ ↔
      (Function.Injective ρ ∧
      ρ (boundaryTwist g b n i) = CircleDeg1Lift.intShiftHom (Multiplicative.ofAdd 1) ∧
      (∀ (ι : C(CompactAnnulus, StandardSurface g b n))
          (hι : IsAnnularCollar (standardBoundary g b n) ι),
        ¬ IsBoundaryParallelCollar g b n i ι →
        ∃ x : ℝ, ((ρ (hι.dehnTwistClass 1) : CircleDeg1Lift) : ℝ → ℝ) x = x) ∧
      (∀ j : Fin b, j ≠ i → ¬ IsBoundaryParallelCollar g b n i (boundaryCollar g b n j)) ∧
      (∀ h : BorderedMappingClassGroup g b n,
        ∃ q : ℚ, CircleDeg1Lift.unitTranslationNumber (ρ h) = q)) := Iff.rfl

end PaperLib.TopologicalSpace

/-! ### 3. Consolidated Megatheorem: Standard Boundary Action and Capping Pullback -/

namespace PaperLib.Topology.SurfaceMappingClass

/-- A homomorphism `ρ : Mod(Σ_g^1) →* Units CircleDeg1Lift` is a *capping-equivariant lift of a
faithful Nielsen circle action* if it descends along `cappingOrientedHom g` to an injective
orientation-preserving circle action `ρbar : Mod^+(Σ_{g,1}) ↪ Homeo_+(S¹)` and its image is the
full preimage of `Set.range ρbar` under `CircleDeg1Lift.toUnitAddCircleHomeo`. -/
def IsCappingLiftAction (g : ℕ)
    (ρ : TopologicalSpace.BorderedMappingClassGroup g 1 0 →* Units CircleDeg1Lift) : Prop :=
  ∃ ρbar : TopologicalSpace.orientedPuncturedMod g →* (UnitAddCircle ≃ₜ UnitAddCircle),
    Function.Injective ρbar ∧
    (∀ y, Dynamics.IsOrientationPreservingCircleHomeo (ρbar y)) ∧
    (∀ x, CircleDeg1Lift.toUnitAddCircleHomeo (ρ x) =
      ρbar (TopologicalSpace.cappingOrientedHom g x)) ∧
    (∀ F : Units CircleDeg1Lift,
      (∃ y, CircleDeg1Lift.toUnitAddCircleHomeo F = ρbar y) → F ∈ Set.range ρ)

/-- Definitional unfolding of `IsCappingLiftAction`. -/
theorem isCappingLiftAction_def (g : ℕ)
    (ρ : TopologicalSpace.BorderedMappingClassGroup g 1 0 →* Units CircleDeg1Lift) :
    IsCappingLiftAction g ρ =
      ∃ ρbar : TopologicalSpace.orientedPuncturedMod g →* (UnitAddCircle ≃ₜ UnitAddCircle),
        Function.Injective ρbar ∧
        (∀ y, Dynamics.IsOrientationPreservingCircleHomeo (ρbar y)) ∧
        (∀ x, CircleDeg1Lift.toUnitAddCircleHomeo (ρ x) =
          ρbar (TopologicalSpace.cappingOrientedHom g x)) ∧
        (∀ F : Units CircleDeg1Lift,
          (∃ y, CircleDeg1Lift.toUnitAddCircleHomeo F = ρbar y) → F ∈ Set.range ρ) := by rfl

/-- Characterization of `IsCappingLiftAction`. -/
@[grind =] theorem isCappingLiftAction_iff (g : ℕ)
    (ρ : TopologicalSpace.BorderedMappingClassGroup g 1 0 →* Units CircleDeg1Lift) :
    IsCappingLiftAction g ρ ↔
      ∃ ρbar : TopologicalSpace.orientedPuncturedMod g →* (UnitAddCircle ≃ₜ UnitAddCircle),
        Function.Injective ρbar ∧
        (∀ y, Dynamics.IsOrientationPreservingCircleHomeo (ρbar y)) ∧
        (∀ x, CircleDeg1Lift.toUnitAddCircleHomeo (ρ x) =
          ρbar (TopologicalSpace.cappingOrientedHom g x)) ∧
        (∀ F : Units CircleDeg1Lift,
          (∃ y, CircleDeg1Lift.toUnitAddCircleHomeo F = ρbar y) → F ∈ Set.range ρ) := Iff.rfl

/-- Sharpness check (under standard Lean axioms) for `2 < 2 * g + b + n`: no subsingleton group
(such as `RelMappingClassGroup D² ∂D²`, modeling `g = 0, b = 1, n = 0` where `2g + b + n = 1`)
admits a homomorphism into `Units CircleDeg1Lift` sending any element to unit integer translation
`CircleDeg1Lift.intShiftHom (Multiplicative.ofAdd 1)`. -/
theorem not_exists_intShift_hom_of_subsingleton {G : Type*} [Group G] [Subsingleton G] (x : G) :
    ¬ ∃ ρ : G →* Units CircleDeg1Lift,
      ρ x = CircleDeg1Lift.intShiftHom (Multiplicative.ofAdd 1) := by
  rintro ⟨ρ, hx⟩
  rw [Subsingleton.elim x 1, map_one] at hx
  have h01 : (Multiplicative.ofAdd (0 : ℤ)) = Multiplicative.ofAdd (1 : ℤ) :=
    CircleDeg1Lift.injective_intShiftHom (by simpa using hx)
  exact zero_ne_one (Multiplicative.ofAdd.injective h01)

/-- **Standard Boundary Action and Capping Pullback Theorem for Bordered Hyperbolic Surfaces**:
for every hyperbolic bordered surface $\Sigma_{g,n}^b$ with $b > 0$ and $2g + b + n > 2$
($\chi(\Sigma_{g,n}^b) < 0$) and every boundary component $C_i$ (`i : Fin b`), there exists a
faithful homomorphism $\rho \colon \mathrm{Mod}(\Sigma_{g,n}^b) \hookrightarrow
\widetilde{\mathrm{Homeo}}_+(S^1)$ (`Units CircleDeg1Lift`) sending $T_{C_i}$ to unit integer
translation `CircleDeg1Lift.intShiftHom (Multiplicative.ofAdd 1)`, fixing a real point on every
Dehn twist along an admissible annular collar not boundary-parallel to $C_i$, having rational
translation numbers on all elements, with finitely generated $\mathrm{Mod}(\Sigma_{g,n}^b)$,
admitting a homomorphism into $\mathbb{Z}$ nontrivial on both a non-boundary-parallel twist and
$T_{C_i}$ when $(g, b) = (0, 1)$ with $n > 2$ or $(g, b) = (1, 1)$, and—in the once-bordered
closed-interior case $(b, n) = (1, 0)$ ($g \ge 1$)—realizing $\rho$ as the capping-equivariant
pullback `IsCappingLiftAction g` of Nielsen's faithful orientation-preserving circle action
$\bar{\rho} \colon \mathrm{Mod}^+(\Sigma_{g,1}) \hookrightarrow \mathrm{Homeo}_+(S^1)$.

Justification: foundational mapping-class-group pillar requiring >5,000 lines of hyperbolic
surface metrics, laminations, universal-cover compactifications, and Humphries generation.

**References:**
- J. Nielsen, *Untersuchungen zur Topologie der geschlossenen zweiseitigen Flächen*,
  Acta Math. **50** (1927), 189–358, DOI `10.1007/BF02421324`.
- C. Rourke and B. Wiest, *Order automatic mapping class groups*,
  Pacific J. Math. **194** (2000), no. 1, 209–227, Theorem 1.1 and Section 2,
  DOI `10.2140/pjm.2000.194.209`.
- A. V. Malyutin, *Twist number of (closed) braids*, Algebra i Analiz **16** (2004), no. 5,
  59–91; English transl., St. Petersburg Math. J. **16** (2005), no. 5, 791–813,
  DOI `10.1090/S1061-0022-05-00879-4`.
- K. Honda, W. H. Kazez, and G. Matić, *Right-veering diffeomorphisms of compact surfaces with
  boundary*, Invent. Math. **169** (2007), no. 2, 427–449, Section 2,
  DOI `10.1007/s00222-007-0051-4`.
- T. Ito and K. Kawamuro, *Essential open book foliations and fractional Dehn twist coefficient*,
  Geom. Dedicata **187** (2017), 17–67, DOI `10.1007/s10711-016-0188-7`.
- M. Korkmaz, *Low-dimensional homology groups of mapping class groups: a survey*,
  Turkish J. Math. **26** (2002), no. 1, 101–114.
- B. Farb and D. Margalit, *A Primer on Mapping Class Groups*, Princeton Mathematical Series 49,
  Princeton University Press, 2012, Proposition 3.19, Theorem 4.6, Chapters 4, 5, 8 (Theorem 8.1),
  and 9, ISBN `978-0-691-14794-9`, DOI `10.1515/9781400839049`. -/
megatheorem exists_standardBoundaryAction_capping (g b n : ℕ) (hb : 0 < b)
    (hhyp : 2 < 2 * g + b + n) (i : Fin b) :
    ∃ ρ : TopologicalSpace.BorderedMappingClassGroup g b n →* Units CircleDeg1Lift,
      PaperLib.TopologicalSpace.IsStandardBoundaryAction g b n i ρ ∧
      Group.FG (TopologicalSpace.BorderedMappingClassGroup g b n) ∧
      (b = 1 → g ≤ 1 → (g = 0 → 2 < n) →
        ∃ (ι : C(TopologicalSpace.CompactAnnulus, TopologicalSpace.StandardSurface g b n))
          (hι : TopologicalSpace.IsAnnularCollar (TopologicalSpace.standardBoundary g b n) ι)
          (φ : TopologicalSpace.BorderedMappingClassGroup g b n →* Multiplicative ℤ),
          ¬ PaperLib.TopologicalSpace.IsBoundaryParallelCollar g b n i ι ∧
          φ (hι.dehnTwistClass 1) ≠ 1 ∧
          φ (TopologicalSpace.boundaryTwist g b n i) ≠ 1) ∧
      (∀ (hb1 : b = 1) (hn0 : n = 0), IsCappingLiftAction g (hb1 ▸ hn0 ▸ ρ))

/-- For every genus `1 ≤ g`, the orientation-preserving once-punctured mapping class group
`orientedPuncturedMod g` admits a faithful orientation-preserving circle action (Nielsen 1927). -/
@[megatheorem_corollary] theorem exists_nielsenCircleAction_orientedPuncturedMod (g : ℕ)
    (hg : 1 ≤ g) :
    ∃ ρbar : TopologicalSpace.orientedPuncturedMod g →* (UnitAddCircle ≃ₜ UnitAddCircle),
      Function.Injective ρbar ∧
      ∀ y, Dynamics.IsOrientationPreservingCircleHomeo (ρbar y) := by
  obtain ⟨_, -, -, -, hcap⟩ :=
    exists_standardBoundaryAction_capping g 1 0 (by omega) (by omega) 0
  obtain ⟨ρbar, hinj, hop, -, -⟩ := hcap rfl rfl
  exact ⟨ρbar, hinj, hop⟩

end PaperLib.Topology.SurfaceMappingClass

namespace PaperLib.TopologicalSpace

/-- **Standard Boundary Action Theorem for Bordered Hyperbolic Surfaces** (derived from
`PaperLib.Topology.SurfaceMappingClass.exists_standardBoundaryAction_capping` and the
unconditional boundary-separation theorem `not_isBoundaryParallelCollar_boundaryCollar_of_ne`). -/
@[megatheorem_corollary] theorem exists_standardBoundaryAction (g b n : ℕ) (hb : 0 < b)
    (hhyp : 2 < 2 * g + b + n) (i : Fin b) :
    ∃ ρ : BorderedMappingClassGroup g b n →* Units CircleDeg1Lift,
      Function.Injective ρ ∧
      ρ (boundaryTwist g b n i) = CircleDeg1Lift.intShiftHom (Multiplicative.ofAdd 1) ∧
      (∀ (ι : C(CompactAnnulus, StandardSurface g b n))
          (hι : IsAnnularCollar (standardBoundary g b n) ι),
        ¬ IsBoundaryParallelCollar g b n i ι →
        ∃ x : ℝ, ((ρ (hι.dehnTwistClass 1) : CircleDeg1Lift) : ℝ → ℝ) x = x) ∧
      (∀ j : Fin b, j ≠ i → ¬ IsBoundaryParallelCollar g b n i (boundaryCollar g b n j)) ∧
      (∀ h : BorderedMappingClassGroup g b n,
        ∃ q : ℚ, CircleDeg1Lift.unitTranslationNumber (ρ h) = q) ∧
      Group.FG (BorderedMappingClassGroup g b n) ∧
      (((g = 0 ∧ b = 1 ∧ 2 < n) ∨ (g = 1 ∧ b = 1)) →
        ∃ (ι : C(CompactAnnulus, StandardSurface g b n))
          (hι : IsAnnularCollar (standardBoundary g b n) ι)
          (φ : BorderedMappingClassGroup g b n →* Multiplicative ℤ),
          ¬ IsBoundaryParallelCollar g b n i ι ∧
          φ (hι.dehnTwistClass 1) ≠ 1 ∧
          φ (boundaryTwist g b n i) ≠ 1) := by
  obtain ⟨ρ, ⟨h1, h2, h3, h4, h5⟩, hfg, hlow, -⟩ :=
    PaperLib.Topology.SurfaceMappingClass.exists_standardBoundaryAction_capping g b n hb hhyp i
  refine ⟨ρ, h1, h2, h3, h4, h5, hfg, fun hcond ↦ ?_⟩
  rcases hcond with ⟨rfl, rfl, hn⟩ | ⟨rfl, rfl⟩
  · exact hlow rfl (by omega) fun _ ↦ hn
  · exact hlow rfl (by omega) fun h0 ↦ by cases h0

/-! ### 4. Ergonomic Interface and `@[megatheorem_corollary]` Consequences -/

/-- Chosen standard boundary action at the `i`-th boundary component (via `Classical.epsilon`;
guaranteed to satisfy `IsStandardBoundaryAction` when `0 < b` and `2 < 2 * g + b + n`). -/
noncomputable def standardBoundaryAction (g b n : ℕ) (i : Fin b) :
    BorderedMappingClassGroup g b n →* Units CircleDeg1Lift :=
  Classical.epsilon (IsStandardBoundaryAction g b n i)

/-- Fractional Dehn twist coefficient (FDTC) at component `i` of `StandardSurface g b n`. -/
noncomputable def fdtc (g b n : ℕ) (i : Fin b) (h : BorderedMappingClassGroup g b n) : ℝ :=
  CircleDeg1Lift.unitTranslationNumber (standardBoundaryAction g b n i h)

/-- Definitional unfolding of `fdtc`. -/
theorem fdtc_def (g b n : ℕ) (i : Fin b) (h : BorderedMappingClassGroup g b n) :
    fdtc g b n i h =
      CircleDeg1Lift.unitTranslationNumber (standardBoundaryAction g b n i h) := by rfl

/-- `fdtc g b n i` is a homogeneous quasimorphism on `BorderedMappingClassGroup g b n`. -/
theorem isHomogeneousQuasimorphism_fdtc (g b n : ℕ) (i : Fin b) :
    Group.IsHomogeneousQuasimorphism (fdtc g b n i) :=
  CircleDeg1Lift.isHomogeneousQuasimorphism_translationNumber.comp_monoidHom
    (standardBoundaryAction g b n i)

/-- Uniform unit defect bound `|fdtc (h₁ * h₂) - fdtc h₁ - fdtc h₂| ≤ 1`. -/
theorem abs_fdtc_mul_sub_le_one (g b n : ℕ) (i : Fin b)
    (h₁ h₂ : BorderedMappingClassGroup g b n) :
    |fdtc g b n i (h₁ * h₂) - fdtc g b n i h₁ - fdtc g b n i h₂| ≤ 1 := by
  simpa only [fdtc_def, map_mul, CircleDeg1Lift.unitTranslationNumber_apply] using
    CircleDeg1Lift.abs_translationNumber_mul_sub_le_one
      (standardBoundaryAction g b n i h₁) (standardBoundaryAction g b n i h₂)

/-- The identity mapping class has fractional Dehn twist coefficient `0`. -/
theorem fdtc_one (g b n : ℕ) (i : Fin b) : fdtc g b n i 1 = 0 :=
  (isHomogeneousQuasimorphism_fdtc g b n i).2.map_one

/-- Power homogeneity `fdtc (h ^ k) = k * fdtc h` for every `k : ℤ`. -/
theorem fdtc_zpow (g b n : ℕ) (i : Fin b) (h : BorderedMappingClassGroup g b n)
    (k : ℤ) : fdtc g b n i (h ^ k) = (k : ℝ) * fdtc g b n i h :=
  (isHomogeneousQuasimorphism_fdtc g b n i).2 h k

/-- Conjugation invariance `fdtc (u * h * u⁻¹) = fdtc h`. -/
theorem fdtc_conj (g b n : ℕ) (i : Fin b) (u h : BorderedMappingClassGroup g b n) :
    fdtc g b n i (u * h * u⁻¹) = fdtc g b n i h :=
  (isHomogeneousQuasimorphism_fdtc g b n i).map_conj u h

/-- Additivity of `fdtc` on commuting mapping classes. -/
theorem fdtc_mul_of_commute (g b n : ℕ) (i : Fin b)
    {h₁ h₂ : BorderedMappingClassGroup g b n} (hcomm : Commute h₁ h₂) :
    fdtc g b n i (h₁ * h₂) = fdtc g b n i h₁ + fdtc g b n i h₂ :=
  (isHomogeneousQuasimorphism_fdtc g b n i).map_mul_of_commute hcomm

section HyperbolicBordered

variable (g b n : ℕ) (hb : 0 < b) (hhyp : 2 < 2 * g + b + n)
include hb hhyp

/-- On every hyperbolic bordered surface (`0 < b`, `2 < 2 * g + b + n`), `standardBoundaryAction`
satisfies `IsStandardBoundaryAction`. -/
@[megatheorem_corollary] theorem isStandardBoundaryAction_standardBoundaryAction (i : Fin b) :
    IsStandardBoundaryAction g b n i (standardBoundaryAction g b n i) := by
  obtain ⟨ρ, h1, h2, h3, h4, h5, -, -⟩ := exists_standardBoundaryAction g b n hb hhyp i
  exact Classical.epsilon_spec (p := IsStandardBoundaryAction g b n i) ⟨ρ, h1, h2, h3, h4, h5⟩

/-- `standardBoundaryAction g b n i` is injective on hyperbolic bordered surfaces. -/
@[megatheorem_corollary] theorem standardBoundaryAction_injective (i : Fin b) :
    Function.Injective (standardBoundaryAction g b n i) :=
  (isStandardBoundaryAction_standardBoundaryAction g b n hb hhyp i).1

/-- `standardBoundaryAction` sends `boundaryTwist g b n i` to unit integer translation. -/
@[megatheorem_corollary] theorem standardBoundaryAction_boundaryTwist (i : Fin b) :
    standardBoundaryAction g b n i (boundaryTwist g b n i) =
      CircleDeg1Lift.intShiftHom (Multiplicative.ofAdd 1) :=
  (isStandardBoundaryAction_standardBoundaryAction g b n hb hhyp i).2.1

/-- Every Dehn twist along an admissible collar `ι` not boundary-parallel to component `i` fixes
a point of `ℝ` under `standardBoundaryAction g b n i`. -/
@[megatheorem_corollary] theorem exists_fixedPt_standardBoundaryAction_dehnTwist (i : Fin b)
    {ι : C(CompactAnnulus, StandardSurface g b n)}
    (hι : IsAnnularCollar (standardBoundary g b n) ι)
    (hnbp : ¬ IsBoundaryParallelCollar g b n i ι) :
    ∃ x : ℝ,
      ((standardBoundaryAction g b n i (hι.dehnTwistClass 1) : CircleDeg1Lift) :
        ℝ → ℝ) x = x :=
  (isStandardBoundaryAction_standardBoundaryAction g b n hb hhyp i).2.2.1 ι hι hnbp

/-- The boundary Dehn twist around component `i` has FDTC `1` at component `i`. -/
@[megatheorem_corollary] theorem fdtc_boundaryTwist (i : Fin b) :
    fdtc g b n i (boundaryTwist g b n i) = 1 := by
  rw [fdtc_def, standardBoundaryAction_boundaryTwist g b n hb hhyp i,
    CircleDeg1Lift.unitTranslationNumber_intShiftHom]; norm_num

/-- Every Dehn twist along an admissible collar `ι` not boundary-parallel to component `i` has
FDTC `0` at component `i`. -/
@[megatheorem_corollary] theorem fdtc_eq_zero_of_not_isBoundaryParallelCollar (i : Fin b)
    {ι : C(CompactAnnulus, StandardSurface g b n)}
    (hι : IsAnnularCollar (standardBoundary g b n) ι)
    (hnbp : ¬ IsBoundaryParallelCollar g b n i ι) :
    fdtc g b n i (hι.dehnTwistClass 1) = 0 := by
  obtain ⟨x, hx⟩ := exists_fixedPt_standardBoundaryAction_dehnTwist g b n hb hhyp i hι hnbp
  simpa [fdtc_def] using (CircleDeg1Lift.unitTranslationNumber_eq_int_iff
    (standardBoundaryAction g b n i (hι.dehnTwistClass 1)) 0).mpr
    ⟨x, by simpa only [Int.cast_zero, add_zero] using hx⟩

/-- Every distinct boundary twist `boundaryTwist g b n j` (`j ≠ i`) has FDTC `0` at component `i`.
-/
@[megatheorem_corollary] theorem fdtc_other_boundaryTwist_eq_zero {i j : Fin b} (hji : j ≠ i) :
    fdtc g b n i (boundaryTwist g b n j) = 0 :=
  boundaryTwist_def g b n j ▸ fdtc_eq_zero_of_not_isBoundaryParallelCollar g b n hb hhyp i
    (isAnnularCollar_boundaryCollar g b n j)
    (not_isBoundaryParallelCollar_boundaryCollar_of_ne g b n hb hhyp hji)

/-- Every fractional Dehn twist coefficient `fdtc g b n i h` is rational. -/
@[megatheorem_corollary] theorem exists_rat_fdtc (i : Fin b)
    (h : BorderedMappingClassGroup g b n) : ∃ q : ℚ, fdtc g b n i h = q :=
  (isStandardBoundaryAction_standardBoundaryAction g b n hb hhyp i).2.2.2.2 h

/-- Every hyperbolic bordered mapping class group (`0 < b`, `2 < 2 * g + b + n`) is finitely
generated. -/
@[megatheorem_corollary] theorem fg_borderedMappingClassGroup_hyperbolic :
    Group.FG (BorderedMappingClassGroup g b n) :=
  (exists_standardBoundaryAction g b n hb hhyp ⟨0, hb⟩).choose_spec.2.2.2.2.2.1

/-- Every hyperbolic bordered mapping class group (`0 < b`, `2 < 2 * g + b + n`) is countable. -/
@[megatheorem_corollary] theorem countable_borderedMappingClassGroup_hyperbolic :
    Countable (BorderedMappingClassGroup g b n) := by
  have _ := fg_borderedMappingClassGroup_hyperbolic g b n hb hhyp; exact Group.countable_of_fg

/-- Every hyperbolic bordered mapping class group (`0 < b`, `2 < 2 * g + b + n`) is
left-orderable via `standardBoundaryAction` composed with `Units CircleDeg1Lift →* (ℝ ≃o ℝ)`. -/
@[megatheorem_corollary] theorem isLeftOrderable_borderedMappingClassGroup :
    Group.IsLeftOrderable (BorderedMappingClassGroup g b n) :=
  Group.isLeftOrderable_orderIso_real.of_injective
    (CircleDeg1Lift.toOrderIso.comp (standardBoundaryAction g b n ⟨0, hb⟩))
    (toOrderIso_injective.comp (standardBoundaryAction_injective g b n hb hhyp ⟨0, hb⟩))

/-- In the low-genus cases `(g = 0 ∧ b = 1 ∧ 2 < n) ∨ (g = 1 ∧ b = 1)`, there exist a
non-boundary-parallel annular collar `ι` and a homomorphism
`φ : BorderedMappingClassGroup g b n →* Multiplicative ℤ` nontrivial on both `hι.dehnTwistClass 1`
and `boundaryTwist g b n i`. -/
@[megatheorem_corollary] theorem exists_low_genus_abelianization_twist (i : Fin b)
    (hlow : (g = 0 ∧ b = 1 ∧ 2 < n) ∨ (g = 1 ∧ b = 1)) :
    ∃ (ι : C(CompactAnnulus, StandardSurface g b n))
      (hι : IsAnnularCollar (standardBoundary g b n) ι)
      (φ : BorderedMappingClassGroup g b n →* Multiplicative ℤ),
      ¬ IsBoundaryParallelCollar g b n i ι ∧
      φ (hι.dehnTwistClass 1) ≠ 1 ∧
      φ (boundaryTwist g b n i) ≠ 1 :=
  (exists_standardBoundaryAction g b n hb hhyp i).choose_spec.2.2.2.2.2.2 hlow

/-- In any linear order on `BorderedMappingClassGroup g b n` compatible at `x₀ : ℝ` with
`standardBoundaryAction g b n i`, `boundaryTwist g b n i` is cofinal. -/
@[megatheorem_corollary] theorem isCofinal_boundaryTwist_of_orderCompatible (i : Fin b)
    [LinearOrder (BorderedMappingClassGroup g b n)] (x₀ : ℝ)
    (hcompat : ∀ g₁ g₂ : BorderedMappingClassGroup g b n, g₁ ≤ g₂ →
      ((standardBoundaryAction g b n i g₁ : CircleDeg1Lift) : ℝ → ℝ) x₀ ≤
        ((standardBoundaryAction g b n i g₂ : CircleDeg1Lift) : ℝ → ℝ) x₀) :
    Group.IsCofinal (boundaryTwist g b n i) := by
  intro h
  set y : ℝ := ((standardBoundaryAction g b n i h : CircleDeg1Lift) : ℝ → ℝ) x₀
  set k : ℤ := ⌊y - x₀⌋ - 1; set m : ℤ := ⌈y - x₀⌉ + 1
  have hpow (r : ℤ) : ((standardBoundaryAction g b n i
      (boundaryTwist g b n i ^ r) : CircleDeg1Lift) : ℝ → ℝ) x₀ = (r : ℝ) + x₀ := by
    rw [map_zpow, standardBoundaryAction_boundaryTwist g b n hb hhyp i, ← map_zpow,
      show (Multiplicative.ofAdd (1 : ℤ)) ^ r = Multiplicative.ofAdd r by
        rw [← ofAdd_zsmul, smul_eq_mul, mul_one], CircleDeg1Lift.intShiftHom_apply]
  refine ⟨boundaryTwist g b n i ^ k, ⟨k, rfl⟩, boundaryTwist g b n i ^ m, ⟨m, rfl⟩, ?_, ?_⟩
  · refine lt_of_not_ge fun hle ↦ ?_
    have h1 := hcompat h (boundaryTwist g b n i ^ k) hle; rw [hpow k] at h1
    linarith [Int.floor_le (y - x₀), show (k : ℝ) = (⌊y - x₀⌋ : ℝ) - 1 by simp [k]]
  · refine lt_of_not_ge fun hle ↦ ?_
    have h1 := hcompat (boundaryTwist g b n i ^ m) h hle; rw [hpow m] at h1
    linarith [Int.le_ceil (y - x₀), show (m : ℝ) = (⌈y - x₀⌉ : ℝ) + 1 by simp [m]]

/-- In any linear order on `BorderedMappingClassGroup g b n` compatible at `x₀ : ℝ` with
`standardBoundaryAction g b n i`, every Dehn twist along a collar `ι` not
boundary-parallel to component `i` is not cofinal. -/
@[megatheorem_corollary] theorem not_isCofinal_dehnTwistClass_of_orderCompatible (i : Fin b)
    [LinearOrder (BorderedMappingClassGroup g b n)] (x₀ : ℝ)
    (hcompat : ∀ g₁ g₂ : BorderedMappingClassGroup g b n, g₁ ≤ g₂ →
      ((standardBoundaryAction g b n i g₁ : CircleDeg1Lift) : ℝ → ℝ) x₀ ≤
        ((standardBoundaryAction g b n i g₂ : CircleDeg1Lift) : ℝ → ℝ) x₀)
    {ι : C(CompactAnnulus, StandardSurface g b n)}
    (hι : IsAnnularCollar (standardBoundary g b n) ι)
    (hnbp : ¬ IsBoundaryParallelCollar g b n i ι) :
    ¬ Group.IsCofinal (hι.dehnTwistClass 1) := by
  obtain ⟨y, hy⟩ := exists_fixedPt_standardBoundaryAction_dehnTwist g b n hb hhyp i hι hnbp
  refine not_isCofinal_of_exists_fixedPt_orderCompatible
    (CircleDeg1Lift.toOrderIso.comp (standardBoundaryAction g b n i)) x₀
    (fun z ↦ ⟨boundaryTwist g b n i, ?_⟩) hcompat hy
  change ((standardBoundaryAction g b n i (boundaryTwist g b n i) :
    CircleDeg1Lift) : ℝ → ℝ) z ≠ z
  rw [standardBoundaryAction_boundaryTwist g b n hb hhyp i, CircleDeg1Lift.intShiftHom_apply]
  norm_num

/-- In any linear order on `BorderedMappingClassGroup g b n` compatible at `x₀ : ℝ` with
`standardBoundaryAction g b n i`, every boundary twist `boundaryTwist g b n j` (`j ≠ i`)
is not cofinal. -/
@[megatheorem_corollary] theorem not_isCofinal_other_boundaryTwist_of_orderCompatible
    {i j : Fin b} (hji : j ≠ i) [LinearOrder (BorderedMappingClassGroup g b n)] (x₀ : ℝ)
    (hcompat : ∀ g₁ g₂ : BorderedMappingClassGroup g b n, g₁ ≤ g₂ →
      ((standardBoundaryAction g b n i g₁ : CircleDeg1Lift) : ℝ → ℝ) x₀ ≤
        ((standardBoundaryAction g b n i g₂ : CircleDeg1Lift) : ℝ → ℝ) x₀) :
    ¬ Group.IsCofinal (boundaryTwist g b n j) :=
  boundaryTwist_def g b n j ▸ not_isCofinal_dehnTwistClass_of_orderCompatible g b n hb hhyp i
    x₀ hcompat (isAnnularCollar_boundaryCollar g b n j)
    (not_isBoundaryParallelCollar_boundaryCollar_of_ne g b n hb hhyp hji)

end HyperbolicBordered

/-- Standard boundary action on the once-bordered surface $\Sigma_g^1$. -/
noncomputable abbrev standardActionOne (g : ℕ) :
    BorderedMappingClassGroup g 1 0 →* Units CircleDeg1Lift :=
  standardBoundaryAction g 1 0 0

/-- Fractional Dehn twist coefficient on the once-bordered surface $\Sigma_g^1$. -/
noncomputable abbrev fdtcOne (g : ℕ) (h : BorderedMappingClassGroup g 1 0) : ℝ :=
  fdtc g 1 0 0 h

end PaperLib.TopologicalSpace
