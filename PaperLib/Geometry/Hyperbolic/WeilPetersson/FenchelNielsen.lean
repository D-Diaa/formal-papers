module

public import PaperLib.Geometry.Hyperbolic.FermiQuadrilateral
public import PaperLib.Geometry.Hyperbolic.WeilPetersson.Defs

import Mathlib.Analysis.SpecialFunctions.Arcosh
import TauCeti.Analysis.Complex.UpperHalfPlane.Displacement
import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo
import TauCeti.Topology.Algebra.Matrix.ProjectiveSpecialLinearGroup

/-!
# Fenchel–Nielsen Transversal Invariance, Fricke Continuity, and Subsurface Area Partition

Standard-Lean-axiom foundations for canonical Weil–Petersson measure theory, moduli-space metric
invariants, and geodesic subsurface decompositions:

1. **Countability of surface and mapping class groups and orbit-transversal measure independence**:
   `Orientable g n`, `MappingClassGroup g`, and `BorderedMappingClassGroup g n` are countable, and
   pushforwards of invariant measures modulo countable group actions are independent of the choice
   of measurable orbit transversal (`orbitTransversal_map_eq`), even in the presence of nontrivial
   stabilizers such as the genus-`2` hyperelliptic involution.
2. **Fixed-pants Fenchel–Nielsen twist uniqueness**: any homeomorphism `h : ℝ ≃ₜ ℝ` intertwining
   unit-period Dehn-twist shifts `t ↦ t + ℓ` (`ℓ > 0`) and the Kerckhoff–Buser cosine-length law is
   a pure translation `t ↦ t + (t₂ - t₁)` (`fnTwistHomeomorph_eq_add`), preserving `volume`.
3. **Quotient hyperbolic surface measure and embedded ball volume**: canonical Borel measure
   `quotientSurfaceMeasure X` of total mass `4π(g - 1)` (`quotientSurfaceMeasure_univ_eq`) and
   embedded hyperbolic ball measure `4π sinh²(c₀ / 2)` (`quotientSurfaceMeasure_ball_eq`).
4. **Complementary geodesic subsurface area**: two distinct geodesic subsurfaces sharing their
   boundary multicurve partition `X` modulo a null union of simple closed geodesics, yielding
   `subsurfaceArea Y₁ + subsurfaceArea Y₂ = 4 * π * (g - 1)`
   (`subsurfaceArea_add_eq_of_boundaryMulticurve_eq`).
5. **Closed trace formula and global continuity of `pslTranslationLength`**: exact identity
   `pslTranslationLength q = 2 * arcosh (max (|tr A| / 2) 1)` on `PSL(2, ℝ)` and global continuity
   (`pslTranslationLength_eq_two_mul_arcosh`, `continuous_pslTranslationLength`).
-/

public section

noncomputable section

open Bundle Filter Function MeasureTheory Metric MulAction Set TopologicalSpace Topology
  UpperHalfPlane Matrix.ProjectiveSpecialLinearGroup Matrix.SpecialLinearGroup
  TauCeti.SurfaceGroup TauCeti.UpperHalfPlane
open TauCeti (dirichletDomain freeLocus mem_dirichletDomain mem_freeLocus pslS pslS_inv)
open scoped ContDiff ENNReal InnerProductSpace Manifold MatrixGroups Pointwise

namespace WeilPetersson

private abbrev i₀ : ℍ := UpperHalfPlane.I

/-! ### 1. Countability of Surface/Mapping-Class Groups and Orbit-Transversal Independence -/

scoped instance instFiniteOrientableGenerator (g n : ℕ) : Finite (OrientableGenerator g n) :=
  Finite.of_equiv _ (OrientableGenerator.equivSum g n).symm

scoped instance instCountableOrientable (g n : ℕ) : Countable (Orientable g n) := by
  have : Countable (OrientableGenerator g n) := Finite.to_countable
  have : Countable (FreeGroup (OrientableGenerator g n)) :=
    Function.Surjective.countable Quot.exists_rep
  exact Function.Surjective.countable Quot.exists_rep

scoped instance instCountableMulAutOrientable (g n : ℕ) : Countable (MulAut (Orientable g n)) := by
  have : Countable (Orientable g n →* Orientable g n) :=
    Countable.of_equiv _ (Orientable.homEquiv (G := Orientable g n)).symm
  exact Function.Injective.countable MulEquiv.toMonoidHom_injective

instance instCountableMappingClassGroup (g : ℕ) : Countable (MappingClassGroup g) :=
  Function.Surjective.countable Quot.exists_rep

instance instCountableBorderedMappingClassGroup (g n : ℕ) :
    Countable (BorderedMappingClassGroup g n) :=
  Function.Surjective.countable Quot.exists_rep

/-- Pushforward of a `G`-invariant measure along `α → orbitRel.Quotient G α` restricted to a
measurable orbit transversal `D` is independent of `D` for every countable group `G` (allowing
arbitrary point stabilizers). -/
theorem orbitTransversal_map_eq {G α : Type*} [Group G] [Countable G] [MeasurableSpace α]
    [MulAction G α] [MeasurableSpace (orbitRel.Quotient G α)]
    (hmeas_smul : ∀ g : G, Measurable (g • · : α → α))
    (hmeas_mk : Measurable (Quotient.mk (orbitRel G α)))
    (μ : Measure α) [SMulInvariantMeasure G α μ]
    {D₁ D₂ : Set α} (hD₁ : IsMeasurableOrbitTransversal (G := G) D₁)
    (hD₂ : IsMeasurableOrbitTransversal (G := G) D₂) :
    (μ.restrict D₁).map (Quotient.mk (orbitRel G α)) =
      (μ.restrict D₂).map (Quotient.mk (orbitRel G α)) := by
  obtain ⟨eG, heG⟩ := exists_surjective_nat G
  ext S hS
  rw [Measure.map_apply hmeas_mk hS, Measure.map_apply hmeas_mk hS,
    Measure.restrict_apply (hmeas_mk hS), Measure.restrict_apply (hmeas_mk hS)]
  set E : Set α := Quotient.mk (orbitRel G α) ⁻¹' S
  have hE_meas : MeasurableSet E := hmeas_mk hS
  have hE_inv (g : G) (x : α) : g • x ∈ E ↔ x ∈ E := by
    simp only [E, mem_preimage,
      show Quotient.mk (orbitRel G α) (g • x) = Quotient.mk (orbitRel G α) x from
        Quotient.sound ⟨g, rfl⟩]
  let A : ℕ → Set α := fun n ↦
    {x | x ∈ E ∧ x ∈ D₁ ∧ eG n • x ∈ D₂ ∧ ∀ m < n, eG m • x ∉ D₂}
  have hA_meas (n : ℕ) : MeasurableSet (A n) := by
    have hfin : A n = E ∩ (D₁ ∩ ((eG n • ·) ⁻¹' D₂ ∩
        ⋂ m ∈ Finset.range n, (eG m • ·) ⁻¹' D₂ᶜ)) := by
      ext x
      simp only [A, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_iInter, Finset.mem_range,
        mem_compl_iff]
    rw [hfin]
    exact hE_meas.inter (hD₁.1.inter ((hmeas_smul (eG n) hD₂.1).inter
      (Finset.measurableSet_biInter _ fun m _ ↦ hmeas_smul (eG m) hD₂.1.compl)))
  have hA_disj : Pairwise (Disjoint on A) := fun m n hmn ↦ disjoint_left.mpr fun x hxm hxn ↦ by
    rcases lt_or_gt_of_ne hmn with hlt | hgt
    · exact hxn.2.2.2 m hlt hxm.2.2.1
    · exact hxm.2.2.2 n hgt hxn.2.2.1
  have hA_union : (⋃ n : ℕ, A n) = E ∩ D₁ := by
    ext x; simp only [mem_iUnion, mem_inter_iff]
    refine ⟨fun ⟨_, hx⟩ ↦ ⟨hx.1, hx.2.1⟩, fun ⟨hxE, hxD₁⟩ ↦ ?_⟩
    have hex : ∃ n : ℕ, eG n • x ∈ D₂ := by
      obtain ⟨y, ⟨hyD₂, hxy⟩, -⟩ := hD₂.2 x
      obtain ⟨g, hgx⟩ := hxy
      dsimp only at hgx
      obtain ⟨n, hn⟩ := heG g
      exact ⟨n, by rw [hn, hgx]; exact hyD₂⟩
    classical
    exact ⟨Nat.find hex, hxE, hxD₁, Nat.find_spec hex, fun m hm ↦ Nat.find_min hex hm⟩
  let B : ℕ → Set α := fun n ↦ ((eG n)⁻¹ • ·) ⁻¹' A n
  have hB_meas (n : ℕ) : MeasurableSet (B n) := hmeas_smul (eG n)⁻¹ (hA_meas n)
  have hB_vol (n : ℕ) : μ (B n) = μ (A n) := measure_preimage_smul μ (eG n)⁻¹ (A n)
  have hB_disj : Pairwise (Disjoint on B) := fun m n hmn ↦ disjoint_left.mpr fun y hym hyn ↦ by
    change (eG m)⁻¹ • y ∈ A m at hym
    change (eG n)⁻¹ • y ∈ A n at hyn
    have horb : orbitRel G α ((eG m)⁻¹ • y) ((eG n)⁻¹ • y) :=
      ⟨(eG m)⁻¹ * eG n, by simp [mul_smul]⟩
    obtain ⟨z, -, hz_uniq⟩ := hD₁.2 ((eG n)⁻¹ • y)
    have heq : (eG m)⁻¹ • y = (eG n)⁻¹ • y :=
      (hz_uniq _ ⟨hym.2.1, horb⟩).trans (hz_uniq _ ⟨hyn.2.1, (orbitRel G α).refl _⟩).symm
    exact disjoint_left.mp (hA_disj hmn) hym (heq ▸ hyn)
  have hB_union : (⋃ n : ℕ, B n) = E ∩ D₂ := by
    ext y; simp only [mem_iUnion, mem_inter_iff]
    refine ⟨fun ⟨n, hyn⟩ ↦ ?_, fun ⟨hyE, hyD₂⟩ ↦ ?_⟩
    · change (eG n)⁻¹ • y ∈ A n at hyn
      refine ⟨(hE_inv (eG n)⁻¹ y).mp hyn.1, ?_⟩
      simpa using hyn.2.2.1
    · obtain ⟨x, ⟨hxD₁, hxy⟩, -⟩ := hD₁.2 y
      obtain ⟨g, hgy⟩ := hxy
      have hy_gx : y = g⁻¹ • x := by rw [← hgy, inv_smul_smul]
      have hxE : x ∈ E := hgy ▸ (hE_inv g y).mpr hyE
      have hx_mem : x ∈ ⋃ n, A n := hA_union.symm ▸ ⟨hxE, hxD₁⟩
      obtain ⟨n, hxn⟩ := mem_iUnion.mp hx_mem
      obtain ⟨z, -, hz_uniq⟩ := hD₂.2 x
      have hy_eq : eG n • x = y :=
        (hz_uniq _ ⟨hxn.2.2.1, ⟨eG n, rfl⟩⟩).trans (hz_uniq _ ⟨hyD₂, ⟨g⁻¹, hy_gx.symm⟩⟩).symm
      exact ⟨n, by change (eG n)⁻¹ • y ∈ A n; rw [← hy_eq, inv_smul_smul]; exact hxn⟩
  rw [← hA_union, ← hB_union, measure_iUnion hA_disj hA_meas, measure_iUnion hB_disj hB_meas]
  exact tsum_congr fun n ↦ (hB_vol n).symm

/-- The cardinality of the `G`-stabilizer of `Quotient.out (Quotient.mk (orbitRel G α) y)` agrees
with `Nat.card (MulAction.stabilizer G y)`. -/
theorem natCard_stabilizer_orbitRel_out {G α : Type*} [Group G] [MulAction G α] (y : α) :
    Nat.card (MulAction.stabilizer G (Quotient.out (Quotient.mk (orbitRel G α) y))) =
      Nat.card (MulAction.stabilizer G y) := by
  obtain ⟨g, hg⟩ := Quotient.exact (Quotient.out_eq (Quotient.mk (orbitRel G α) y))
  dsimp only at hg
  refine Nat.card_congr ⟨fun k ↦ ⟨g⁻¹ * k.1 * g, ?_⟩, fun k ↦ ⟨g * k.1 * g⁻¹, ?_⟩,
    fun _ ↦ Subtype.ext (by group), fun _ ↦ Subtype.ext (by group)⟩
  · rw [mem_stabilizer_iff, mul_smul, mul_smul, hg, k.2, ← hg, inv_smul_smul]
  · rw [mem_stabilizer_iff, mul_smul, mul_smul, ← hg, inv_smul_smul, k.2]

/-- `orbifoldOrbitPushforward` of a `G`-invariant measure is independent of the choice of
measurable orbit transversal `D`. -/
theorem orbifoldOrbitPushforward_transversal_eq {G α : Type*} [Group G] [Countable G]
    [MeasurableSpace α] [MulAction G α] [MeasurableSpace (orbitRel.Quotient G α)]
    (hmeas_smul : ∀ g : G, Measurable (g • · : α → α))
    (hmeas_mk : Measurable (Quotient.mk (orbitRel G α)))
    (μ : Measure α) [SMulInvariantMeasure G α μ]
    {D₁ D₂ : Set α} (hD₁ : IsMeasurableOrbitTransversal (G := G) D₁)
    (hD₂ : IsMeasurableOrbitTransversal (G := G) D₂) :
    orbifoldOrbitPushforward (G := G) μ D₁ = orbifoldOrbitPushforward (G := G) μ D₂ :=
  congrArg (fun ν ↦ ν.withDensity fun q ↦
      (Nat.card (MulAction.stabilizer G (Quotient.out q)) : ℝ≥0∞)⁻¹)
    (orbitTransversal_map_eq hmeas_smul hmeas_mk μ hD₁ hD₂)

/-! ### 2. Fixed-Pants Fenchel–Nielsen Twist Uniqueness -/

/-- Any self-homeomorphism `h : ℝ ≃ₜ ℝ` intertwining unit-speed Dehn-twist translation `t ↦ t + ℓ`
(`ℓ > 0`) and a Kerckhoff–Buser cosine-length identity (`c > 0`, `A₁, A₂ > 0`) is the pure
translation `h t = t + (t₂ - t₁)` with `A₂ = A₁` and `B₂ = B₁`. -/
theorem fnTwistHomeomorph_eq_add {c ℓ A₁ A₂ B₁ B₂ t₁ t₂ : ℝ}
    (hc : 0 < c) (hℓ : 0 < ℓ) (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) (h : ℝ ≃ₜ ℝ)
    (hshift : ∀ t : ℝ, h (t + ℓ) = h t + ℓ)
    (hcos : ∀ t : ℝ,
      A₂ * Real.cosh (c * (h t - t₂)) + B₂ = A₁ * Real.cosh (c * (t - t₁)) + B₁) :
    A₂ = A₁ ∧ B₂ = B₁ ∧ ∀ t : ℝ, h t = t + (t₂ - t₁) := by
  obtain ⟨s₀, hs₀⟩ := h.surjective t₂
  have hmin₁ : A₂ + B₂ ≤ A₁ + B₁ := by
    have h0 := hcos t₁
    rw [sub_self, mul_zero, Real.cosh_zero, mul_one] at h0
    nlinarith [Real.one_le_cosh (c * (h t₁ - t₂))]
  have hmin₂ : A₁ + B₁ ≤ A₂ + B₂ := by
    have h0 := hcos s₀
    rw [hs₀, sub_self, mul_zero, Real.cosh_zero, mul_one] at h0
    nlinarith [Real.one_le_cosh (c * (s₀ - t₁))]
  have hsum : A₂ + B₂ = A₁ + B₁ := le_antisymm hmin₁ hmin₂
  have hht₁ : h t₁ = t₂ := by
    have h0 := hcos t₁
    rw [sub_self, mul_zero, Real.cosh_zero, mul_one] at h0
    have hc1 : Real.cosh (c * (h t₁ - t₂)) = 1 := by nlinarith
    have habs : Real.cosh |c * (h t₁ - t₂)| = Real.cosh 0 := by
      rw [Real.cosh_abs, hc1, Real.cosh_zero]
    have hz : c * (h t₁ - t₂) = 0 :=
      abs_eq_zero.mp (Real.cosh_strictMonoOn.injOn (abs_nonneg _) le_rfl habs)
    linarith [(mul_eq_zero.mp hz).resolve_left hc.ne']
  have hA : A₂ = A₁ := by
    have h1 := hcos (t₁ + ℓ)
    rw [hshift t₁, hht₁, add_sub_cancel_left, add_sub_cancel_left] at h1
    have hgt : 1 < Real.cosh (c * ℓ) := Real.one_lt_cosh.mpr (mul_pos hc hℓ).ne'
    nlinarith
  have hB : B₂ = B₁ := by linarith
  refine ⟨hA, hB, ?_⟩
  have habs_eq (t : ℝ) : |h t - t₂| = |t - t₁| := by
    have ht := hcos t
    rw [hA, hB, add_left_inj, mul_eq_mul_left_iff] at ht
    have hce : Real.cosh |c * (h t - t₂)| = Real.cosh |c * (t - t₁)| := by
      rw [Real.cosh_abs, Real.cosh_abs, ht.resolve_right hA₁.ne']
    have hca : |c * (h t - t₂)| = |c * (t - t₁)| :=
      Real.cosh_strictMonoOn.injOn (abs_nonneg _) (abs_nonneg _) hce
    rwa [abs_mul, abs_mul, abs_of_pos hc, mul_right_inj' hc.ne'] at hca
  have hpos_ray (t : ℝ) (ht : t₁ < t) : h t = t + (t₂ - t₁) := by
    have hne : ∀ s ∈ Ioi t₁, h s - t₂ ≠ 0 := fun s hs h0 ↦ by
      have ha := habs_eq s
      rw [h0, abs_zero, eq_comm, abs_eq_zero] at ha
      linarith [mem_Ioi.mp hs]
    have hpt : h (t₁ + ℓ) - t₂ = ℓ := by rw [hshift t₁, hht₁]; ring
    have hpos : 0 < h t - t₂ := by
      by_contra hle; push Not at hle
      let g_ray : ℝ → ℝ := fun s ↦ h s - t₂
      have h0mem : (0 : ℝ) ∈ g_ray '' uIcc t (t₁ + ℓ) :=
        intermediate_value_uIcc (h.continuous.sub continuous_const).continuousOn
          (mem_uIcc_of_le hle (by change 0 ≤ h (t₁ + ℓ) - t₂; rw [hpt]; exact hℓ.le))
      obtain ⟨s, hs, hs0⟩ := h0mem
      rcases Set.mem_uIcc.mp hs with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
        exact hne s (mem_Ioi.mpr (by linarith)) hs0
    have ha := habs_eq t
    rw [abs_of_pos hpos, abs_of_pos (sub_pos.mpr ht)] at ha
    linarith
  have hshift_nat (t : ℝ) (k : ℕ) : h (t + (k : ℝ) * ℓ) = h t + (k : ℝ) * ℓ := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, hshift, ih, add_assoc]
  intro t
  obtain ⟨k, hk⟩ := exists_nat_gt ((t₁ - t) / ℓ)
  have htk : t₁ < t + (k : ℝ) * ℓ := by
    have := (div_lt_iff₀ hℓ).mp hk
    linarith
  have heq := hpos_ray (t + (k : ℝ) * ℓ) htk
  rw [hshift_nat] at heq
  linarith

/-- Corollary: `fnTwistHomeomorph_eq_add` implies that `h` preserves 1D Lebesgue `volume`. -/
theorem fnTwistHomeomorph_measurePreserving {c ℓ A₁ A₂ B₁ B₂ t₁ t₂ : ℝ}
    (hc : 0 < c) (hℓ : 0 < ℓ) (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) (h : ℝ ≃ₜ ℝ)
    (hshift : ∀ t : ℝ, h (t + ℓ) = h t + ℓ)
    (hcos : ∀ t : ℝ,
      A₂ * Real.cosh (c * (h t - t₂)) + B₂ = A₁ * Real.cosh (c * (t - t₁)) + B₁) :
    Measure.map h (volume : Measure ℝ) = volume := by
  obtain ⟨-, -, hfun⟩ := fnTwistHomeomorph_eq_add hc hℓ hA₁ hA₂ h hshift hcos
  have heq : (h : ℝ → ℝ) = (· + (t₂ - t₁)) := funext hfun
  rw [heq]
  exact (measurePreserving_add_right volume (t₂ - t₁)).map_eq

/-- Coordinate twist-scaling bijection `(ℓ, τ) ↦ (ℓ, update τ i (a * τ i))` on
`fnPositiveOctant`. -/
@[expose] def fnCoordRescaleTwist {g n : ℕ} (i : Fin (fnDim g n)) (a : ℝ)
    (p : fnPositiveOctant g n) : fnPositiveOctant g n :=
  ⟨(p.1.1, Function.update p.1.2 i (a * p.1.2 i)), p.2⟩

private lemma abs_le_one_of_cosh_rescale {c A₁ A₂ B₁ B₂ t₁ t₂ a : ℝ}
    (hc : 0 < c) (hA₂ : 0 < A₂)
    (h : ∀ t : ℝ, A₂ * Real.cosh (c * (a * t - t₂)) + B₂ =
      A₁ * Real.cosh (c * (t - t₁)) + B₁) :
    |a| ≤ 1 := by
  by_contra hgt; push Not at hgt
  have hgap : 0 < c * (|a| - 1) := mul_pos hc (sub_pos.mpr hgt)
  set K₂ : ℝ := A₂ / 2 * Real.exp (-c * |t₂|)
  have hK₂ : 0 < K₂ := mul_pos (half_pos hA₂) (Real.exp_pos _)
  set M : ℝ := (|A₁| * Real.exp (c * |t₁|) + |B₁| + |B₂| + 1) / K₂
  have hM : 0 < M := div_pos (by positivity) hK₂
  set t : ℝ := max 1 (Real.log M / (c * (|a| - 1)) + 1)
  have ht0 : 0 ≤ t := le_trans zero_le_one (le_max_left _ _)
  have hM_lt : M < Real.exp (c * (|a| - 1) * t) := by
    rw [← Real.exp_log hM]; refine Real.exp_lt_exp.mpr ?_
    have := (div_lt_iff₀ hgap).mp (show Real.log M / (c * (|a| - 1)) < t by
      linarith [le_max_right 1 (Real.log M / (c * (|a| - 1)) + 1)])
    linarith
  have hhalf : ∀ x : ℝ, Real.exp |x| / 2 ≤ Real.cosh x := fun x ↦ by
    rw [Real.cosh_eq]
    rcases le_total 0 x with hx | hx <;> [rw [abs_of_nonneg hx]; rw [abs_of_nonpos hx]] <;>
      linarith [Real.exp_pos (-x), Real.exp_pos x]
  have hup : ∀ x : ℝ, Real.cosh x ≤ Real.exp |x| := fun x ↦ by
    rw [Real.cosh_eq]
    linarith [Real.exp_le_exp.mpr (le_abs_self x), Real.exp_le_exp.mpr (neg_le_abs x)]
  have hLHS : K₂ * Real.exp (c * |a| * t) + B₂ ≤ A₂ * Real.cosh (c * (a * t - t₂)) + B₂ := by
    have habs : c * |a| * t - c * |t₂| ≤ |c * (a * t - t₂)| := by
      rw [abs_mul, abs_of_pos hc]
      have htri := abs_sub_abs_le_abs_sub (a * t) t₂
      rw [abs_mul, abs_of_nonneg ht0] at htri; nlinarith
    have hmul := mul_le_mul_of_nonneg_left
      ((div_le_div_of_nonneg_right (Real.exp_le_exp.mpr habs) zero_le_two).trans (hhalf _)) hA₂.le
    have heq : A₂ * (Real.exp (c * |a| * t - c * |t₂|) / 2) = K₂ * Real.exp (c * |a| * t) := by
      dsimp only [K₂]; rw [sub_eq_add_neg, Real.exp_add, ← neg_mul]; ring
    linarith
  have hct : (1 : ℝ) ≤ Real.exp (c * t) := Real.one_le_exp (mul_nonneg hc.le ht0)
  have hRHS : A₁ * Real.cosh (c * (t - t₁)) + B₁ ≤
      (|A₁| * Real.exp (c * |t₁|) + |B₁|) * Real.exp (c * t) := by
    have habs : |c * (t - t₁)| ≤ c * t + c * |t₁| := by
      rw [abs_mul, abs_of_pos hc]; have htri := abs_sub t t₁
      rw [abs_of_nonneg ht0] at htri; nlinarith
    have h1 : A₁ * Real.cosh (c * (t - t₁)) ≤ |A₁| * Real.exp (c * |t₁|) * Real.exp (c * t) := by
      calc A₁ * Real.cosh (c * (t - t₁))
          ≤ |A₁| * Real.cosh (c * (t - t₁)) :=
            mul_le_mul_of_nonneg_right (le_abs_self A₁) (Real.cosh_pos _).le
        _ ≤ |A₁| * Real.exp (c * t + c * |t₁|) :=
            mul_le_mul_of_nonneg_left ((hup _).trans (Real.exp_le_exp.mpr habs)) (abs_nonneg A₁)
        _ = |A₁| * Real.exp (c * |t₁|) * Real.exp (c * t) := by rw [Real.exp_add]; ring
    linarith [(le_abs_self B₁).trans (le_mul_of_one_le_right (abs_nonneg B₁) hct)]
  have hB₂ : -B₂ ≤ |B₂| * Real.exp (c * t) :=
    (neg_le_abs B₂).trans (le_mul_of_one_le_right (abs_nonneg B₂) hct)
  have hle : K₂ * Real.exp (c * |a| * t) ≤
      (|A₁| * Real.exp (c * |t₁|) + |B₁| + |B₂|) * Real.exp (c * t) := by linarith [h t]
  rw [show Real.exp (c * |a| * t) = Real.exp (c * (|a| - 1) * t) * Real.exp (c * t) by
    rw [← Real.exp_add]; congr 1; ring, ← mul_assoc] at hle
  have hle' := le_of_mul_le_mul_right hle (Real.exp_pos _)
  linarith [(div_lt_iff₀ hK₂).mp hM_lt]

/-- **Hyperbolic cosine frequency rigidity**: if two Kerckhoff–Buser hyperbolic cosine laws with
the same positive frequency `c > 0` agree under twist rescaling `t ↦ a * t`, then
`a = 1 ∨ a = -1` (excluding twist-doubling `τ ↦ 2 τ` and twist-halving `τ ↦ τ / 2`). -/
theorem eq_one_or_neg_one_of_cosh_rescale {c A₁ A₂ B₁ B₂ t₁ t₂ a : ℝ}
    (hc : 0 < c) (hA₁ : 0 < A₁) (hA₂ : 0 < A₂)
    (h : ∀ t : ℝ, A₂ * Real.cosh (c * (a * t - t₂)) + B₂ =
      A₁ * Real.cosh (c * (t - t₁)) + B₁) :
    a = 1 ∨ a = -1 := by
  have ha_ne : a ≠ 0 := by
    intro ha0
    have h0 := h t₁; have h1 := h (t₁ + 1)
    rw [ha0, zero_mul, sub_self, mul_zero, Real.cosh_zero, mul_one] at h0
    rw [ha0, zero_mul, add_sub_cancel_left, mul_one] at h1
    nlinarith [Real.one_lt_cosh.mpr hc.ne']
  have hle1 : |a| ≤ 1 := abs_le_one_of_cosh_rescale hc hA₂ h
  have hle2 : |a⁻¹| ≤ 1 := abs_le_one_of_cosh_rescale hc hA₁ fun t ↦ by
    have := (h (a⁻¹ * t)).symm; rwa [mul_inv_cancel_left₀ ha_ne] at this
  rw [abs_inv] at hle2
  have hge1 : 1 ≤ |a| := (inv_le_one_iff₀.mp hle2).resolve_left (not_le_of_gt (abs_pos.mpr ha_ne))
  exact (abs_eq zero_le_one).mp (le_antisymm hle1 hge1)

private lemma hasGeometricIntersectionCount_unique {g n : ℕ} {L : Fin n → ℝ}
    {Y : BorderedTeichmullerSpace g n L} {η₁ η₂ : EssentialCurve g n} {k₁ k₂ : ℕ}
    (h₁ : HasGeometricIntersectionCount Y η₁ η₂ k₁)
    (h₂ : HasGeometricIntersectionCount Y η₁ η₂ k₂) : k₁ = k₂ := by
  induction Y using Quotient.inductionOn with | h S =>
  induction η₁ using Quotient.inductionOn with | h x₁ =>
  induction η₂ using Quotient.inductionOn with | h x₂ =>
  exact h₁.2.symm.trans h₂.2

/-- **Fenchel–Nielsen twist-scaling rigidity**: if rescaling the `i`-th twist coordinate by `a`
maps `e₁` to `e₂` and a transverse curve `β` with pinned geometric intersection count `k ∈ {1, 2}`
satisfies the Kerckhoff–Buser hyperbolic cosine law in both charts with frequency `k / 2`, then
`a = 1 ∨ a = -1` (excluding twist-doubling `τ_i ↦ 2 τ_i` and twist-halving `τ_i ↦ τ_i / 2`). -/
theorem eq_one_or_neg_one_of_fnCoordRescaleTwist_cosh {g n : ℕ} {L : Fin n → ℝ}
    {e₁ e₂ : fnPositiveOctant g n → BorderedTeichmullerSpace g n L}
    (i : Fin (fnDim g n)) {a : ℝ}
    (hrel : ∀ p : fnPositiveOctant g n, e₂ (fnCoordRescaleTwist i a p) = e₁ p)
    {β γ_i : EssentialCurve g n} {c₁ c₂ : ℝ}
    {A₁ B₁ t0₁ A₂ B₂ t0₂ : (Fin (fnDim g n) → ℝ) → ℝ}
    (hc₁ : (c₁ = 1 / 2 ∧ ∀ p, HasGeometricIntersectionCount (e₁ p) β γ_i 1) ∨
      (c₁ = 1 ∧ ∀ p, HasGeometricIntersectionCount (e₁ p) β γ_i 2))
    (hc₂ : (c₂ = 1 / 2 ∧ ∀ p, HasGeometricIntersectionCount (e₂ p) β γ_i 1) ∨
      (c₂ = 1 ∧ ∀ p, HasGeometricIntersectionCount (e₂ p) β γ_i 2))
    (hA₁ : ∀ ℓ, (∀ j, 0 < ℓ j) → 0 < A₁ ℓ) (hA₂ : ∀ ℓ, (∀ j, 0 < ℓ j) → 0 < A₂ ℓ)
    (hcos₁ : ∀ p : fnPositiveOctant g n,
      Real.cosh (curveLength (e₁ p) β / 2) =
        A₁ p.1.1 * Real.cosh (c₁ * (p.1.2 i - t0₁ p.1.1)) + B₁ p.1.1)
    (hcos₂ : ∀ p : fnPositiveOctant g n,
      Real.cosh (curveLength (e₂ p) β / 2) =
        A₂ p.1.1 * Real.cosh (c₂ * (p.1.2 i - t0₂ p.1.1)) + B₂ p.1.1) :
    a = 1 ∨ a = -1 := by
  let ℓ₀ : Fin (fnDim g n) → ℝ := fun _ ↦ 1
  have hℓ₀ : ∀ j, 0 < ℓ₀ j := fun _ ↦ zero_lt_one
  let p₀ : fnPositiveOctant g n := ⟨(ℓ₀, fun _ ↦ 0), hℓ₀⟩
  have hceq : c₁ = c₂ ∧ 0 < c₁ := by
    rcases hc₁ with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ <;> rcases hc₂ with ⟨rfl, h2⟩ | ⟨rfl, h2⟩
    · exact ⟨rfl, by norm_num⟩
    · exact absurd (hasGeometricIntersectionCount_unique (h1 p₀)
        (hrel p₀ ▸ h2 (fnCoordRescaleTwist i a p₀))) (by decide)
    · exact absurd (hasGeometricIntersectionCount_unique (h1 p₀)
        (hrel p₀ ▸ h2 (fnCoordRescaleTwist i a p₀))) (by decide)
    · exact ⟨rfl, zero_lt_one⟩
  refine eq_one_or_neg_one_of_cosh_rescale (B₁ := B₁ ℓ₀) (B₂ := B₂ ℓ₀)
    (t₁ := t0₁ ℓ₀) (t₂ := t0₂ ℓ₀) hceq.2 (hA₁ ℓ₀ hℓ₀) (hA₂ ℓ₀ hℓ₀) fun t ↦ ?_
  let pt : fnPositiveOctant g n := ⟨(ℓ₀, Function.update (fun _ ↦ 0) i t), hℓ₀⟩
  have h2 := hcos₂ (fnCoordRescaleTwist i a pt)
  rw [hrel pt] at h2
  simpa [pt, fnCoordRescaleTwist, hceq.1] using h2.symm.trans (hcos₁ pt)

/-! ### 3. Quotient Surface Borel Measure and Embedded Hyperbolic Ball Volume -/

instance instDiscreteTopologyModuliGroup {g : ℕ} (X : ModuliSpace g) :
    DiscreteTopology (moduliGroup X) := (moduliIsClosed X).discrete

instance instIsCancelSMulModuliGroup {g : ℕ} (X : ModuliSpace g) :
    IsCancelSMul (moduliGroup X) ℍ := (moduliIsClosed X).cancelSMul

instance instCompactSpaceQuotientSurfaceModuliGroup {g : ℕ} (X : ModuliSpace g) :
    CompactSpace (QuotientSurface (moduliGroup X)) := (moduliIsClosed X).compactQuotient

instance instT2SpaceQuotientSurfaceModuliGroup {g : ℕ} (X : ModuliSpace g) :
    T2Space (QuotientSurface (moduliGroup X)) :=
  (TauCeti.WithMetric.homeomorph (quotientPoincareMetric (moduliIsClosed X))).t2Space

instance instMeasurableSpaceQuotientSurface (Γ : Subgroup PSL(2, ℝ)) :
    MeasurableSpace (QuotientSurface Γ) :=
  Quotient.instMeasurableSpace (s := orbitRel Γ ℍ)

instance instOpensMeasurableSpaceQuotientSurface (Γ : Subgroup PSL(2, ℝ)) :
    OpensMeasurableSpace (QuotientSurface Γ) :=
  ⟨MeasurableSpace.generateFrom_le fun _ hU ↦
    (IsOpen.preimage (continuous_quotient_mk' : Continuous (QuotientSurface.mk Γ))
      hU).measurableSet⟩

/-- Canonical hyperbolic area measure on `QuotientSurface (moduliGroup X)`, pushed forward from
`dirichletDomain (moduliGroup X) I` in `ℍ`. -/
@[expose] def quotientSurfaceMeasure {g : ℕ} (X : ModuliSpace g) :
    Measure (QuotientSurface (moduliGroup X)) :=
  ((volume : Measure ℍ).restrict (dirichletDomain (moduliGroup X) UpperHalfPlane.I)).map
    (QuotientSurface.mk (moduliGroup X))

/-- Total Gauss–Bonnet volume `quotientSurfaceMeasure X Set.univ = 4π(g - 1)`. -/
theorem quotientSurfaceMeasure_univ_eq {g : ℕ} (X : ModuliSpace g) :
    quotientSurfaceMeasure X Set.univ = ENNReal.ofReal (4 * Real.pi * ((g : ℝ) - 1)) := by
  let Γ := moduliGroup X
  have hΓ := moduliIsClosed X
  have hmeas : Measurable (QuotientSurface.mk Γ) := fun _ hs ↦ hs
  have hfree : i₀ ∈ freeLocus Γ ℍ :=
    (mem_freeLocus Γ ℍ (x := i₀)).mpr ((isCancelSMul_iff_stabilizer_eq_bot.mp hΓ.cancelSMul) i₀)
  have hF := Subgroup.isFundamentalDomain_dirichletDomain Γ hfree
  rw [quotientSurfaceMeasure, Measure.map_apply hmeas MeasurableSet.univ, preimage_univ,
    Measure.restrict_apply_univ, ← hF.covolume_eq_volume, hΓ.covolume_eq]

instance instIsFiniteMeasureQuotientSurfaceMeasure {g : ℕ} (X : ModuliSpace g) :
    IsFiniteMeasure (quotientSurfaceMeasure X) :=
  ⟨by rw [quotientSurfaceMeasure_univ_eq]; exact ENNReal.ofReal_lt_top⟩

/-- Every embedded metric ball of radius `0 ≤ c₀ ≤ injRad X` on `QuotientSurface (moduliGroup X)`
has exact hyperbolic measure `4π sinh²(c₀ / 2)`. -/
theorem quotientSurfaceMeasure_ball_eq {g : ℕ} (X : ModuliSpace g)
    (x : QuotientSurface (moduliGroup X)) {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (hle : c₀ ≤ injRad X) :
    quotientSurfaceMeasure X (Metric.ball x c₀) =
      ENNReal.ofReal (4 * Real.pi * Real.sinh (c₀ / 2) ^ 2) := by
  let Γ := moduliGroup X
  have hΓ := moduliIsClosed X
  obtain ⟨z₀, hz₀⟩ := Quotient.mk_surjective (s := orbitRel Γ ℍ) x
  have hx_eq : x = QuotientSurface.mk Γ z₀ := hz₀.symm
  subst hx_eq
  have hmeas : Measurable (QuotientSurface.mk Γ) := fun _ hs ↦ hs
  have hball_eq : QuotientSurface.mk Γ '' Metric.ball z₀ c₀ =
      Metric.ball (QuotientSurface.mk Γ z₀) c₀ :=
    PaperLib.MulAction.image_quotientMk_ball (G := Γ) z₀ c₀
  have hfree : i₀ ∈ freeLocus Γ ℍ :=
    (mem_freeLocus Γ ℍ (x := i₀)).mpr ((isCancelSMul_iff_stabilizer_eq_bot.mp hΓ.cancelSMul) i₀)
  have hF := Subgroup.isFundamentalDomain_dirichletDomain Γ hfree
  have hpre : QuotientSurface.mk Γ ⁻¹' Metric.ball (QuotientSurface.mk Γ z₀) c₀ =
      ⋃ γ : Γ, γ • Metric.ball z₀ c₀ := by
    rw [← hball_eq]
    ext w; simp only [mem_preimage, mem_image, mem_iUnion]
    refine ⟨fun ⟨u, hu, heq⟩ ↦ ?_, fun ⟨γ, hw⟩ ↦ ?_⟩
    · obtain ⟨γ, rfl⟩ := Quotient.exact heq.symm
      exact ⟨γ, smul_mem_smul_set hu⟩
    · obtain ⟨u, hu, rfl⟩ := mem_smul_set.mp hw
      exact ⟨u, hu, Quotient.sound ⟨γ⁻¹, by simp⟩⟩
  have hball_pre_meas :
      MeasurableSet (QuotientSurface.mk Γ ⁻¹' Metric.ball (QuotientSurface.mk Γ z₀) c₀) := by
    rw [hpre]
    refine MeasurableSet.iUnion fun γ ↦ ?_
    have hs : γ • Metric.ball z₀ c₀ = (γ⁻¹ • ·) ⁻¹' Metric.ball z₀ c₀ := by ext w; simp
    rw [hs]
    exact measurableSet_ball.preimage (continuous_const_smul γ.1⁻¹).measurable
  have hball_meas : MeasurableSet (Metric.ball (QuotientSurface.mk Γ z₀) c₀) := hball_pre_meas
  have hsys : 2 * c₀ ≤ systole X := by
    rw [injRad_eq_half_systole] at hle; linarith
  have hdisj : Pairwise fun γ₁ γ₂ : Γ ↦
      Disjoint (γ₁ • Metric.ball z₀ c₀ ∩ dirichletDomain Γ i₀)
        (γ₂ • Metric.ball z₀ c₀ ∩ dirichletDomain Γ i₀) := by
    intro γ₁ γ₂ hne
    refine disjoint_left.mpr fun w ⟨hw₁, _⟩ ⟨hw₂, _⟩ ↦ ?_
    obtain ⟨u₁, hu₁, rfl⟩ := mem_smul_set.mp hw₁
    obtain ⟨u₂, hu₂, heq⟩ := mem_smul_set.mp hw₂
    have hγ_ne : γ₂⁻¹ * γ₁ ≠ 1 := fun h1 ↦ hne (inv_mul_eq_one.mp h1).symm
    have htr := (systole_le_pslTranslationLength X hγ_ne).trans
      (pslTranslationLength_le_dist _ u₁)
    have hsm : ((γ₂⁻¹ * γ₁ : Γ) : PSL(2, ℝ)) • u₁ = u₂ := by
      change (γ₂⁻¹ * γ₁) • u₁ = u₂
      rw [mul_smul, inv_smul_eq_iff, heq]
    rw [hsm] at htr
    linarith [mem_ball.mp hu₁, mem_ball.mp hu₂, dist_triangle_right u₂ u₁ z₀]
  have hsmul_meas (γ : Γ) :
      MeasurableSet (γ • Metric.ball z₀ c₀ ∩ dirichletDomain Γ i₀) := by
    have hs : γ • Metric.ball z₀ c₀ = (γ⁻¹ • ·) ⁻¹' Metric.ball z₀ c₀ := by
      ext w; simp
    rw [hs]
    exact (measurableSet_ball.preimage (continuous_const_smul γ.1⁻¹).measurable).inter
      (TauCeti.isClosed_dirichletDomain Γ i₀).measurableSet
  rw [quotientSurfaceMeasure, Measure.map_apply hmeas hball_meas,
    Measure.restrict_apply hball_pre_meas, hpre, iUnion_inter,
    measure_iUnion hdisj hsmul_meas,
    ← hF.measure_eq_tsum (Metric.ball z₀ c₀), UpperHalfPlane.volume_ball_eq z₀ hc₀]
  congr 1
  have hch : Real.cosh c₀ - 1 = 2 * Real.sinh (c₀ / 2) ^ 2 := by
    have h2 : c₀ = 2 * (c₀ / 2) := by ring
    conv_lhs => rw [h2, Real.cosh_two_mul]
    linarith [Real.cosh_sq_sub_sinh_sq (c₀ / 2)]
  rw [hch]; ring

/-! ### 4. Complementary Geodesic Subsurface Area Identity -/

private lemma volume_pslAxis_eq_zero {γ : PSL(2, ℝ)} {σ : PSL(2, ℝ)} {s : ℝ}
    (hs : 0 < s) (hγ : γ = σ * ↑(dilation s) * σ⁻¹) :
    (volume : Measure ℍ) (pslAxis γ) = 0 := by
  rw [hγ, pslAxis_conj_dilation σ hs.ne']
  have hcov : range (geodesicLine σ) ⊆
      ⋃ n : ℕ, σ • fermiSubgraph (-(n : ℝ)) (n : ℝ) (fun _ ↦ 0) := by
    rintro _ ⟨t, rfl⟩
    obtain ⟨n, hn⟩ := exists_nat_ge |t|
    refine mem_iUnion.mpr ⟨n, fermiCoord t 0, ?_,
      by simp [geodesicLine_def, fermiCoord_zero_right]⟩
    rw [mem_fermiSubgraph_iff, fermiCoordInv_fermiCoord]
    exact ⟨⟨by linarith [neg_abs_le t], (le_abs_self t).trans hn⟩, ⟨le_rfl, le_rfl⟩⟩
  refine measure_mono_null hcov (measure_iUnion_null fun n ↦ ?_)
  have hsmul : σ • fermiSubgraph (-(n : ℝ)) (n : ℝ) (fun _ ↦ 0) =
      (σ⁻¹ • ·) ⁻¹' fermiSubgraph (-(n : ℝ)) (n : ℝ) (fun _ ↦ 0) := by
    ext z; simp [mem_smul_set_iff_inv_smul_mem]
  rw [hsmul, measure_preimage_smul,
    UpperHalfPlane.volume_fermiSubgraph (by linarith [Nat.cast_nonneg (α := ℝ) n])
      continuousOn_const fun _ _ ↦ le_rfl]
  simp

private lemma isClosed_pslAxis {σ : PSL(2, ℝ)} : IsClosed (range (geodesicLine σ)) := by
  rw [show range (geodesicLine σ) = σ • range (geodesicLine 1) by
    rw [smul_range_geodesicLine, mul_one], range_geodesicLine_one]
  exact (Homeomorph.smul σ).isClosed_image.mpr (isClosed_eq UpperHalfPlane.continuous_re
    continuous_const)

private lemma isCompact_unorientedGeodesicImage {g : ℕ} {X : ModuliSpace g}
    (γ : UnorientedPrimitiveGeodesic X) : IsCompact (unorientedGeodesicImage γ) := by
  induction γ using Quotient.inductionOn with | h p =>
  induction p using Quotient.inductionOn with | h a =>
  obtain ⟨σ, s, hs, heq⟩ := exists_eq_conj_dilation_of_isClosedFuchsianGroup (moduliIsClosed X)
    a.2.1
  change IsCompact (QuotientSurface.mk (moduliGroup X) '' pslAxis a.1.1)
  rw [heq, pslAxis_conj_dilation σ hs.ne']
  have himg : QuotientSurface.mk (moduliGroup X) '' range (geodesicLine σ) =
      (QuotientSurface.mk (moduliGroup X) ∘ geodesicLine σ) '' Icc 0 s := by
    ext q; simp only [mem_image, mem_range, exists_exists_eq_and, comp_apply, mem_Icc]
    refine ⟨fun ⟨t, hqt⟩ ↦ ?_, fun ⟨t, _, hqt⟩ ↦ ⟨t, hqt⟩⟩
    set k : ℤ := Int.floor (t / s)
    refine ⟨t - k * s, ⟨sub_nonneg.mpr ((le_div_iff₀ hs).mp (Int.floor_le _)),
      sub_le_iff_le_add.mpr ?_⟩, ?_⟩
    · have hlt := (div_lt_iff₀ hs).mp (Int.lt_floor_add_one (t / s))
      linarith
    · rw [← hqt]; symm
      refine Quotient.sound ⟨a.1 ^ k, ?_⟩
      have hpow : (a.1 ^ k : moduliGroup X).1 = σ * ↑(dilation (k * s)) * σ⁻¹ := by
        rw [Subgroup.coe_zpow, heq, ← MulAut.conj_apply, ← map_zpow, MulAut.conj_apply,
          ← QuotientGroup.mk_zpow, dilation_zpow]
      change (a.1 ^ k : moduliGroup X).1 • geodesicLine σ (t - k * s) = geodesicLine σ t
      rw [hpow, smul_geodesicLine, mul_assoc, inv_mul_cancel, mul_one, geodesicLine_mul_dilation]
      congr 1; ring
  rw [himg]
  exact isCompact_Icc.image (continuous_quotient_mk'.comp
    (isometry_geodesicLine σ).continuous)

private lemma geodesicSubsurface_boundary_props {g : ℕ} {X : ModuliSpace g}
    (Y : GeodesicSubsurface X) :
    IsOpen Y.carrier ∧ Y.carrier.Nonempty ∧ IsPreconnected Y.carrier ∧
      (∀ γ ∈ Y.boundaryMulticurve, IsSimpleUnoriented γ) ∧
      (∀ γ₁ ∈ Y.boundaryMulticurve, ∀ γ₂ ∈ Y.boundaryMulticurve, γ₁ ≠ γ₂ →
        Disjoint (unorientedGeodesicImage γ₁) (unorientedGeodesicImage γ₂)) ∧
      Disjoint Y.carrier (⋃ γ ∈ Y.boundaryMulticurve, unorientedGeodesicImage γ) ∧
      frontier Y.carrier = (⋃ γ ∈ Y.boundaryMulticurve, unorientedGeodesicImage γ) ∧
      volume (dirichletDomain (moduliGroup X) i₀ ∩
        QuotientSurface.mk (moduliGroup X) ⁻¹' Y.carrier) =
        ENNReal.ofReal (subsurfaceArea Y) :=
  ⟨Y.isSubsurface.1, Y.isSubsurface.2.1, Y.isSubsurface.2.2.1,
    fun _ hγ ↦ Y.isSimple_boundary hγ, fun _ h₁ _ h₂ hne ↦ Y.disjoint_boundary h₁ h₂ hne,
    Y.disjoint_carrier_boundary, Y.frontier_carrier_eq, Y.volume_carrier_eq⟩

private lemma isOpen_subsurface_union_boundary {g : ℕ} {X : ModuliSpace g}
    {U₁ U₂ : Set (QuotientSurface (moduliGroup X))}
    {B : Finset (UnorientedPrimitiveGeodesic X)}
    (hU₁_open : IsOpen U₁) (hU₂_open : IsOpen U₂) (hdisj : Disjoint U₁ U₂)
    (hB_simp : ∀ γ ∈ B, IsSimpleUnoriented γ)
    (hB_disj : ∀ γ₁ ∈ B, ∀ γ₂ ∈ B, γ₁ ≠ γ₂ →
      Disjoint (unorientedGeodesicImage γ₁) (unorientedGeodesicImage γ₂))
    (hU₁_disj : Disjoint U₁ (⋃ γ ∈ B, unorientedGeodesicImage γ))
    (hU₂_disj : Disjoint U₂ (⋃ γ ∈ B, unorientedGeodesicImage γ))
    (hU₁_front : frontier U₁ = ⋃ γ ∈ B, unorientedGeodesicImage γ)
    (hU₂_front : frontier U₂ = ⋃ γ ∈ B, unorientedGeodesicImage γ) :
    IsOpen (U₁ ∪ U₂ ∪ ⋃ γ ∈ B, unorientedGeodesicImage γ) := by
  let Γ := moduliGroup X
  have hΓ := moduliIsClosed X
  let proj := QuotientSurface.mk Γ
  let B_img : Set (QuotientSurface Γ) := ⋃ γ ∈ B, unorientedGeodesicImage γ
  have hU₁_clos : closure U₁ = U₁ ∪ B_img := by
    dsimp only [B_img]; rw [← hU₁_front, closure_eq_self_union_frontier]
  have hU₂_clos : closure U₂ = U₂ ∪ B_img := by
    dsimp only [B_img]; rw [← hU₂_front, closure_eq_self_union_frontier]
  have hproj_qmap : IsOpenQuotientMap proj := isOpenQuotientMap_quotientMk
  have hproj_open : IsOpenMap proj := hproj_qmap.isOpenMap
  rw [← hproj_qmap.isQuotientMap.isOpen_preimage, Metric.isOpen_iff]
  classical
  intro z₀ hz₀
  rcases hz₀ with (hz₁ | hz₂) | hzB
  · obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp (hU₁_open.preimage continuous_quotient_mk') z₀ hz₁
    exact ⟨ε, hε, fun w hw ↦ Or.inl (Or.inl (hb hw))⟩
  · obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp (hU₂_open.preimage continuous_quotient_mk') z₀ hz₂
    exact ⟨ε, hε, fun w hw ↦ Or.inl (Or.inr (hb hw))⟩
  · obtain ⟨γ₀, hγ₀B, hzγ₀⟩ := mem_iUnion₂.mp hzB
    have h_other_closed : IsClosed (⋃ γ ∈ B.erase γ₀, unorientedGeodesicImage γ) :=
      (B.erase γ₀).finite_toSet.isClosed_biUnion fun γ _ ↦
        (isCompact_unorientedGeodesicImage γ).isClosed
    have hz_not_other : proj z₀ ∉ ⋃ γ ∈ B.erase γ₀, unorientedGeodesicImage γ := by
      intro hm; obtain ⟨γ', hγ'e, hzγ'⟩ := mem_iUnion₂.mp hm
      exact disjoint_left.mp (hB_disj γ₀ hγ₀B γ' (Finset.mem_of_mem_erase hγ'e)
        (Finset.ne_of_mem_erase hγ'e).symm) hzγ₀ hzγ'
    obtain ⟨p₀, hp₀⟩ := Quotient.mk_surjective γ₀
    obtain ⟨a₀, ha₀⟩ := Quotient.mk_surjective p₀
    have hz_img : proj z₀ ∈ proj '' pslAxis a₀.1.1 := by
      have hz' := hzγ₀; rw [← hp₀, ← ha₀] at hz'; exact hz'
    obtain ⟨w₀, hw₀, hwz₀⟩ := hz_img
    obtain ⟨δ₀, hδ₀w⟩ := Quotient.exact hwz₀.symm
    have hz₀_eq : z₀ = δ₀ • w₀ := hδ₀w.symm
    subst hz₀_eq
    set g₀ : Γ := δ₀ * a₀.1 * δ₀⁻¹
    have hg₀_ne : g₀ ≠ 1 := fun h1 ↦ a₀.2.1 (by
      simpa [g₀, mul_assoc] using congrArg (fun u : Γ ↦ δ₀⁻¹ * u * δ₀) h1)
    have hz_ax : δ₀ • w₀ ∈ pslAxis g₀.1 := by
      simp only [g₀, Subgroup.coe_mul, Subgroup.coe_inv, pslAxis_conj]
      exact smul_mem_smul_set hw₀
    have hg₀_simp : ∀ δ : Γ, δ.1 • pslAxis g₀.1 = pslAxis g₀.1 ∨
        Disjoint (δ.1 • pslAxis g₀.1) (pslAxis g₀.1) := by
      have hs0 := hB_simp γ₀ hγ₀B
      rw [← hp₀, ← ha₀] at hs0
      change ∀ δ : Γ, δ.1 • pslAxis a₀.1.1 = pslAxis a₀.1.1 ∨
        Disjoint (δ.1 • pslAxis a₀.1.1) (pslAxis a₀.1.1) at hs0
      intro δ
      refine (hs0 (δ₀⁻¹ * δ * δ₀)).imp (fun heq ↦ ?_) (fun hd ↦ ?_)
      · simp only [g₀, Subgroup.coe_mul, Subgroup.coe_inv, pslAxis_conj, mul_smul] at heq ⊢
        have h1 := congrArg (δ₀.1 • ·) heq
        rwa [smul_inv_smul] at h1
      · refine disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
        simp only [g₀, Subgroup.coe_mul, Subgroup.coe_inv, pslAxis_conj] at hx₁ hx₂
        obtain ⟨_, ⟨u, hu, rfl⟩, rfl⟩ := hx₁
        exact disjoint_left.mp hd
          (mem_smul_set.mpr ⟨u, hu, by simp [Subgroup.coe_mul, mul_smul]⟩)
          (mem_smul_set_iff_inv_smul_mem.mp hx₂)
    obtain ⟨σ, s, hs, hg₀_eq⟩ := exists_eq_conj_dilation_of_isClosedFuchsianGroup hΓ hg₀_ne
    have hax_eq : pslAxis g₀.1 = range (geodesicLine σ) :=
      hg₀_eq ▸ pslAxis_conj_dilation σ hs.ne'
    set seg : Set ℍ := geodesicLine σ '' Icc 0 s
    have hseg_comp : IsCompact seg := isCompact_Icc.image (isometry_geodesicLine σ).continuous
    have hfin_tr : {β : Γ | ((β • ·) '' seg ∩ closedBall (δ₀ • w₀) 1).Nonempty}.Finite :=
      ProperlyDiscontinuousSMul.finite_disjoint_inter_image hseg_comp
        (isCompact_closedBall (δ₀ • w₀) 1)
    have hcover_ax (w : ℍ) (hw : w ∈ pslAxis g₀.1) : ∃ k : ℤ, (g₀ ^ k : Γ)⁻¹ • w ∈ seg := by
      obtain ⟨t, rfl⟩ := hax_eq ▸ hw
      set k : ℤ := Int.floor (t / s)
      refine ⟨k, t - k * s, ⟨sub_nonneg.mpr ((le_div_iff₀ hs).mp (Int.floor_le _)),
        sub_le_iff_le_add.mpr (by
          have hlt := (div_lt_iff₀ hs).mp (Int.lt_floor_add_one (t / s)); linarith)⟩, ?_⟩
      have hpow : ((g₀ ^ k)⁻¹ : Γ).1 = σ * ↑(dilation (-(k * s))) * σ⁻¹ := by
        rw [Subgroup.coe_inv, Subgroup.coe_zpow, hg₀_eq, ← MulAut.conj_apply, ← map_zpow,
          ← map_inv, MulAut.conj_apply, ← QuotientGroup.mk_zpow, ← QuotientGroup.mk_inv,
          dilation_zpow, dilation_inv]
      symm
      change ((g₀ ^ k)⁻¹ : Γ).1 • geodesicLine σ t = geodesicLine σ (t - k * s)
      rw [hpow, smul_geodesicLine, mul_assoc, inv_mul_cancel, mul_one, geodesicLine_mul_dilation]
      congr 1; ring
    set F_bad : Set Γ := {β ∈ {β : Γ | ((β • ·) '' seg ∩ closedBall (δ₀ • w₀) 1).Nonempty} |
      β.1 • pslAxis g₀.1 ≠ pslAxis g₀.1}
    have hF_bad_fin : F_bad.Finite := hfin_tr.subset fun _ h ↦ h.1
    have hbad_closed : IsClosed (⋃ β ∈ F_bad, β.1 • pslAxis g₀.1) :=
      hF_bad_fin.isClosed_biUnion fun β _ ↦ by
        rw [hax_eq, smul_range_geodesicLine]; exact isClosed_pslAxis
    have hz_not_bad : δ₀ • w₀ ∉ ⋃ β ∈ F_bad, β.1 • pslAxis g₀.1 := by
      intro hm; obtain ⟨β, hβ, hzβ⟩ := mem_iUnion₂.mp hm
      rcases hg₀_simp β with heq | hdj
      · exact hβ.2 heq
      · exact disjoint_left.mp hdj hzβ hz_ax
    have hopen_clean : IsOpen ((proj ⁻¹' (⋃ γ ∈ B.erase γ₀, unorientedGeodesicImage γ)ᶜ) ∩
        (⋃ β ∈ F_bad, β.1 • pslAxis g₀.1)ᶜ ∩ ball (δ₀ • w₀) 1) :=
      ((h_other_closed.isOpen_compl.preimage continuous_quotient_mk').inter
        hbad_closed.isOpen_compl).inter isOpen_ball
    have hz_clean : δ₀ • w₀ ∈ (proj ⁻¹' (⋃ γ ∈ B.erase γ₀, unorientedGeodesicImage γ)ᶜ) ∩
        (⋃ β ∈ F_bad, β.1 • pslAxis g₀.1)ᶜ ∩ ball (δ₀ • w₀) 1 :=
      ⟨⟨hz_not_other, hz_not_bad⟩, mem_ball_self zero_lt_one⟩
    let Φ : ℝ × ℝ ≃ₜ ℍ := UpperHalfPlane.fermiCoordHomeomorph.trans (Homeomorph.smul σ)
    obtain ⟨t₀, ht₀⟩ := hax_eq ▸ hz_ax
    have hΦ0 : Φ (t₀, 0) = δ₀ • w₀ := by
      simpa [Φ, UpperHalfPlane.fermiCoord_zero_right, geodesicLine_def] using ht₀
    obtain ⟨r, hr, hrect_sub⟩ := Metric.isOpen_iff.mp (hopen_clean.preimage Φ.continuous)
      (t₀, 0) (by simpa [hΦ0] using hz_clean)
    set R_box : Set (ℝ × ℝ) := Ioo (t₀ - r / 2) (t₀ + r / 2) ×ˢ Ioo (-(r / 2)) (r / 2)
    set H_pos : Set ℍ := Φ '' (Ioo (t₀ - r / 2) (t₀ + r / 2) ×ˢ Ioo 0 (r / 2))
    set H_neg : Set ℍ := Φ '' (Ioo (t₀ - r / 2) (t₀ + r / 2) ×ˢ Ioo (-(r / 2)) 0)
    have hbox_ball : R_box ⊆ ball (t₀, (0 : ℝ)) r := fun p hp ↦ by
      rw [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero]
      exact ⟨abs_sub_lt_iff.mpr ⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩,
        abs_lt.mpr ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩
    have hΦbox_clean : Φ '' R_box ⊆ (proj ⁻¹' (⋃ γ ∈ B.erase γ₀, unorientedGeodesicImage γ)ᶜ) ∩
        (⋃ β ∈ F_bad, β.1 • pslAxis g₀.1)ᶜ ∩ ball (δ₀ • w₀) 1 := by
      rintro _ ⟨p, hp, rfl⟩; exact hrect_sub (hbox_ball hp)
    have hB_on_box (p : ℝ × ℝ) (hp : p ∈ R_box) :
        proj (Φ p) ∈ B_img ↔ p.2 = 0 := by
      have hcl := hΦbox_clean ⟨p, hp, rfl⟩
      refine ⟨fun hm ↦ ?_, fun hp2 ↦ ?_⟩
      · obtain ⟨γ', hγ'B, hprojγ'⟩ := mem_iUnion₂.mp hm
        by_cases hγ'eq : γ' = γ₀
        · subst γ'
          have hmem_ax : Φ p ∈ ⋃ δ : Γ, δ.1 • pslAxis g₀.1 := by
            have h1 : proj (Φ p) ∈ proj '' pslAxis g₀.1 := by
              have heq_img : unorientedGeodesicImage γ₀ = proj '' pslAxis g₀.1 := by
                rw [← hp₀, ← ha₀]; change proj '' pslAxis a₀.1.1 = proj '' pslAxis g₀.1
                simp only [g₀, Subgroup.coe_mul, Subgroup.coe_inv, pslAxis_conj]
                ext q; exact ⟨fun ⟨z, hz, hzq⟩ ↦ ⟨δ₀.1 • z, smul_mem_smul_set hz,
                  (Quotient.sound (s := orbitRel Γ ℍ) ⟨δ₀, rfl⟩).trans hzq⟩,
                  fun ⟨_, ⟨z, hz, rfl⟩, hzq⟩ ↦ ⟨z, hz,
                    (Quotient.sound (s := orbitRel Γ ℍ)
                      ⟨δ₀⁻¹, by change δ₀.1⁻¹ • δ₀.1 • z = z; simp⟩).trans hzq⟩⟩
              exact heq_img ▸ hprojγ'
            obtain ⟨z, hz, hzq⟩ := h1
            obtain ⟨δ, hδz⟩ := Quotient.exact hzq.symm
            exact mem_iUnion.mpr ⟨δ, z, hz, hδz⟩
          obtain ⟨δ, hδ⟩ := mem_iUnion.mp hmem_ax
          have h_in_ax : Φ p ∈ pslAxis g₀.1 := by
            by_contra hnot_ax
            obtain ⟨z', hz', hδz'⟩ := mem_smul_set.mp hδ
            obtain ⟨k, hk⟩ := hcover_ax z' hz'
            set β : Γ := δ * g₀ ^ k
            have hβ_seg : Φ p ∈ (β • ·) '' seg := ⟨(g₀ ^ k)⁻¹ • z', hk, by
              change (δ * g₀ ^ k).1 • ((g₀ ^ k)⁻¹ : Γ).1 • z' = Φ p
              rw [Subgroup.coe_mul, Subgroup.coe_inv, mul_smul, smul_inv_smul, hδz']⟩
            have hβ_ax : β.1 • pslAxis g₀.1 = δ.1 • pslAxis g₀.1 := by
              have hg₀k : (g₀ ^ k : Γ).1 • pslAxis g₀.1 = pslAxis g₀.1 := by
                rw [hax_eq, Subgroup.coe_zpow, hg₀_eq, ← MulAut.conj_apply, ← map_zpow,
                  MulAut.conj_apply, ← QuotientGroup.mk_zpow, dilation_zpow,
                  smul_range_geodesicLine, mul_assoc, inv_mul_cancel, mul_one,
                  range_geodesicLine_mul_dilation]
              rw [Subgroup.coe_mul, mul_smul, hg₀k]
            have hβ_bad : β ∈ F_bad := ⟨⟨Φ p, hβ_seg, ball_subset_closedBall hcl.2⟩,
              fun heq ↦ hnot_ax (heq ▸ hβ_ax ▸ hδ)⟩
            exact hcl.1.2 (mem_iUnion₂.mpr ⟨β, hβ_bad, hβ_ax ▸ hδ⟩)
          rw [hax_eq] at h_in_ax
          obtain ⟨t', ht'⟩ := h_in_ax
          have hpeq : (t', (0 : ℝ)) = p := Φ.injective (by
            simpa [Φ, UpperHalfPlane.fermiCoord_zero_right, geodesicLine_def] using ht')
          exact (congrArg Prod.snd hpeq).symm
        · exact False.elim (hcl.1.1 (mem_iUnion₂.mpr ⟨γ', Finset.mem_erase.mpr ⟨hγ'eq, hγ'B⟩,
            hprojγ'⟩))
      · refine mem_iUnion₂.mpr ⟨γ₀, hγ₀B, ?_⟩
        rw [← hp₀, ← ha₀]; change proj (Φ p) ∈ proj '' pslAxis a₀.1.1
        have hmem : Φ p ∈ pslAxis g₀.1 := by
          rw [hax_eq]; refine ⟨p.1, ?_⟩
          rcases p with ⟨pt, pu⟩; dsimp only at hp2; subst hp2
          simp [Φ, UpperHalfPlane.fermiCoord_zero_right, geodesicLine_def]
        simp only [g₀, Subgroup.coe_mul, Subgroup.coe_inv, pslAxis_conj] at hmem
        obtain ⟨z', hz', hdz'⟩ := mem_smul_set.mp hmem
        exact ⟨z', hz', hdz' ▸ Quotient.sound ⟨δ₀⁻¹, by change δ₀.1⁻¹ • δ₀.1 • z' = z'; simp⟩⟩
    have hH_dichot (H : Set ℍ) (hH_conn : IsPreconnected H) (hH_sub : H ⊆ Φ '' R_box)
        (hH_noB : ∀ z ∈ H, proj z ∉ B_img) (U : Set (QuotientSurface Γ)) (hUo : IsOpen U)
        (hUcl : closure U = U ∪ B_img) (hHM : (H ∩ proj ⁻¹' U).Nonempty) : H ⊆ proj ⁻¹' U := by
      by_contra hns
      obtain ⟨z₂, hz₂H, hz₂U⟩ := not_subset.mp hns
      obtain ⟨z₁, hz₁H, hz₁U⟩ := hHM
      have hcov : H ⊆ proj ⁻¹' U ∪ proj ⁻¹' (closure U)ᶜ := fun z hz ↦ by
        by_cases hzu : z ∈ proj ⁻¹' U
        · exact Or.inl hzu
        · refine Or.inr fun hzc ↦ ?_
          rcases hUcl ▸ hzc with h | hB_z
          · exact hzu h
          · exact hH_noB z hz hB_z
      rcases hH_conn (proj ⁻¹' U) (proj ⁻¹' (closure U)ᶜ)
        (hUo.preimage continuous_quotient_mk')
        (isClosed_closure.isOpen_compl.preimage continuous_quotient_mk') hcov
        ⟨z₁, hz₁H, hz₁U⟩ ⟨z₂, hz₂H, fun hzc ↦ by
          rcases hUcl ▸ hzc with h | hB_z
          · exact hz₂U h
          · exact hH_noB z₂ hz₂H hB_z⟩ with ⟨w, -, hwU, hwnc⟩
      exact hwnc (subset_closure hwU)
    have hHpos_conn : IsPreconnected H_pos :=
      (isPreconnected_Ioo.prod isPreconnected_Ioo).image _ Φ.continuous.continuousOn
    have hHneg_conn : IsPreconnected H_neg :=
      (isPreconnected_Ioo.prod isPreconnected_Ioo).image _ Φ.continuous.continuousOn
    have hHpos_ne : H_pos.Nonempty :=
      ⟨Φ (t₀, r / 4), (t₀, r / 4), ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, rfl⟩
    have hHneg_ne : H_neg.Nonempty :=
      ⟨Φ (t₀, -(r / 4)), (t₀, -(r / 4)),
        ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, rfl⟩
    have hIoo_pos : Ioo (t₀ - r / 2) (t₀ + r / 2) ×ˢ Ioo 0 (r / 2) ⊆ R_box :=
      prod_mono Subset.rfl fun _ (hu : _ ∈ Ioo 0 (r / 2)) ↦
        show _ ∈ Ioo (-(r / 2)) (r / 2) from ⟨by linarith [hu.1], hu.2⟩
    have hIoo_neg : Ioo (t₀ - r / 2) (t₀ + r / 2) ×ˢ Ioo (-(r / 2)) 0 ⊆ R_box :=
      prod_mono Subset.rfl fun _ (hu : _ ∈ Ioo (-(r / 2)) 0) ↦
        show _ ∈ Ioo (-(r / 2)) (r / 2) from ⟨hu.1, by linarith [hu.2]⟩
    have hHpos_sub : H_pos ⊆ Φ '' R_box := image_mono hIoo_pos
    have hHneg_sub : H_neg ⊆ Φ '' R_box := image_mono hIoo_neg
    have hHpos_noB : ∀ z ∈ H_pos, proj z ∉ B_img := by
      rintro _ ⟨p, hp, rfl⟩ hB_p
      have hp0 := (hB_on_box p (hIoo_pos hp)).mp hB_p
      linarith [hp.2.1]
    have hHneg_noB : ∀ z ∈ H_neg, proj z ∉ B_img := by
      rintro _ ⟨p, hp, rfl⟩ hB_p
      have hp0 := (hB_on_box p (hIoo_neg hp)).mp hB_p
      linarith [hp.2.2]
    have hbox_open : IsOpen (Φ '' R_box) :=
      Φ.isOpenMap _ (isOpen_Ioo.prod isOpen_Ioo)
    have hz_in_box : δ₀ • w₀ ∈ Φ '' R_box :=
      ⟨(t₀, 0), ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, hΦ0⟩
    have h_meet (U : Set (QuotientSurface Γ)) (hU_fr : frontier U = B_img)
        (hU_dB : Disjoint U B_img) :
        (H_pos ∩ proj ⁻¹' U).Nonempty ∨ (H_neg ∩ proj ⁻¹' U).Nonempty := by
      have hprojz_cl : proj (δ₀ • w₀) ∈ closure U :=
        frontier_subset_closure (hU_fr.symm ▸ hzB)
      obtain ⟨q, hq_img, hqU⟩ := mem_closure_iff.mp hprojz_cl (proj '' (Φ '' R_box))
        (hproj_open _ hbox_open) ⟨δ₀ • w₀, hz_in_box, rfl⟩
      obtain ⟨w, ⟨p, hp, rfl⟩, rfl⟩ := hq_img
      have hp2_ne : p.2 ≠ 0 := fun hp0 ↦
        disjoint_left.mp hU_dB hqU ((hB_on_box p hp).mpr hp0)
      rcases lt_or_gt_of_ne hp2_ne with hneg | hpos
      · exact Or.inr ⟨Φ p, ⟨p, ⟨hp.1, ⟨hp.2.1, hneg⟩⟩, rfl⟩, hqU⟩
      · exact Or.inl ⟨Φ p, ⟨p, ⟨hp.1, ⟨hpos, hp.2.2⟩⟩, rfl⟩, hqU⟩
    have h1_side : H_pos ⊆ proj ⁻¹' U₁ ∨ H_neg ⊆ proj ⁻¹' U₁ :=
      (h_meet U₁ hU₁_front hU₁_disj).imp
        (hH_dichot H_pos hHpos_conn hHpos_sub hHpos_noB _ hU₁_open hU₁_clos)
        (hH_dichot H_neg hHneg_conn hHneg_sub hHneg_noB _ hU₁_open hU₁_clos)
    have h2_side : H_pos ⊆ proj ⁻¹' U₂ ∨ H_neg ⊆ proj ⁻¹' U₂ :=
      (h_meet U₂ hU₂_front hU₂_disj).imp
        (hH_dichot H_pos hHpos_conn hHpos_sub hHpos_noB _ hU₂_open hU₂_clos)
        (hH_dichot H_neg hHneg_conn hHneg_sub hHneg_noB _ hU₂_open hU₂_clos)
    have hboth : H_pos ∪ H_neg ⊆ proj ⁻¹' U₁ ∪ proj ⁻¹' U₂ := by
      rcases h1_side with h1p | h1n <;> rcases h2_side with h2p | h2n
      · obtain ⟨w, hw⟩ := hHpos_ne
        exact False.elim (disjoint_left.mp hdisj (h1p hw) (h2p hw))
      · exact union_subset_union h1p h2n
      · rw [union_comm (proj ⁻¹' U₁)]; exact union_subset_union h2p h1n
      · obtain ⟨w, hw⟩ := hHneg_ne
        exact False.elim (disjoint_left.mp hdisj (h1n hw) (h2n hw))
    obtain ⟨ε₀, hε₀, hball_box⟩ := Metric.isOpen_iff.mp hbox_open (δ₀ • w₀) hz_in_box
    refine ⟨ε₀, hε₀, fun w hw ↦ ?_⟩
    obtain ⟨p, hp, rfl⟩ := hball_box hw
    rcases lt_trichotomy p.2 0 with hneg | hp0 | hpos
    · rcases hboth (Or.inr ⟨p, ⟨hp.1, ⟨hp.2.1, hneg⟩⟩, rfl⟩) with h1 | h2
      · exact Or.inl (Or.inl h1)
      · exact Or.inl (Or.inr h2)
    · exact Or.inr ((hB_on_box p hp).mpr hp0)
    · rcases hboth (Or.inl ⟨p, ⟨hp.1, ⟨hpos, hp.2.2⟩⟩, rfl⟩) with h1 | h2
      · exact Or.inl (Or.inl h1)
      · exact Or.inl (Or.inr h2)

/-- Two distinct geodesic subsurfaces `Y₁ ≠ Y₂` of `X` sharing `boundaryMulticurve` have disjoint
open carriers and satisfy the exact Gauss–Bonnet partition identity
`subsurfaceArea Y₁ + subsurfaceArea Y₂ = 4 * π * (g - 1)`. -/
theorem subsurfaceArea_add_eq_of_boundaryMulticurve_eq {g : ℕ} {X : ModuliSpace g}
    {Y₁ Y₂ : GeodesicSubsurface X} (hne : Y₁ ≠ Y₂)
    (hB : Y₁.boundaryMulticurve = Y₂.boundaryMulticurve) :
    Disjoint Y₁.carrier Y₂.carrier ∧
      subsurfaceArea Y₁ + subsurfaceArea Y₂ = 4 * Real.pi * ((g : ℝ) - 1) := by
  let Γ := moduliGroup X
  have hΓ := moduliIsClosed X
  let proj := QuotientSurface.mk Γ
  set B := Y₁.boundaryMulticurve
  set B_img : Set (QuotientSurface Γ) := ⋃ γ ∈ B, unorientedGeodesicImage γ
  obtain ⟨hU₁_open, hU₁_ne, hU₁_conn, hB_simp, hB_disj, hU₁_disj, hU₁_front, hU₁_vol⟩ :=
    geodesicSubsurface_boundary_props Y₁
  obtain ⟨hU₂_open, _, hU₂_conn, _, _, hU₂_disj0, hU₂_front0, hU₂_vol⟩ :=
    geodesicSubsurface_boundary_props Y₂
  have hU₂_disj : Disjoint Y₂.carrier B_img := by
    dsimp only [B_img]; rw [hB]; exact hU₂_disj0
  have hU₂_front : frontier Y₂.carrier = B_img := by
    dsimp only [B_img]; rw [hB]; exact hU₂_front0
  have hU₁_clos : closure Y₁.carrier = Y₁.carrier ∪ B_img := by
    dsimp only [B_img, B]; rw [← hU₁_front, closure_eq_self_union_frontier]
  have hU₂_clos : closure Y₂.carrier = Y₂.carrier ∪ B_img := by
    rw [← hU₂_front, closure_eq_self_union_frontier]
  have hdisj : Disjoint Y₁.carrier Y₂.carrier := by
    by_contra hnot
    obtain ⟨x₀, hx₁, hx₂⟩ := not_disjoint_iff.mp hnot
    have hsub₁ : Y₁.carrier ⊆ Y₂.carrier := by
      by_contra hns
      obtain ⟨y₁, hy₁, hy₂⟩ := not_subset.mp hns
      have hcov : Y₁.carrier ⊆ Y₂.carrier ∪ (closure Y₂.carrier)ᶜ := fun z hz ↦ by
        by_cases hz₂ : z ∈ Y₂.carrier
        · exact Or.inl hz₂
        · refine Or.inr fun hzc ↦ ?_
          rcases hU₂_clos ▸ hzc with h | hB_z
          · exact hz₂ h
          · exact disjoint_left.mp hU₁_disj hz hB_z
      rcases hU₁_conn Y₂.carrier (closure Y₂.carrier)ᶜ hU₂_open isClosed_closure.isOpen_compl hcov
        ⟨x₀, hx₁, hx₂⟩ ⟨y₁, hy₁, fun hzc ↦ by
          rcases hU₂_clos ▸ hzc with h | hB_y
          · exact hy₂ h
          · exact disjoint_left.mp hU₁_disj hy₁ hB_y⟩ with ⟨z, -, hz₂, hnc⟩
      exact hnc (subset_closure hz₂)
    have hsub₂ : Y₂.carrier ⊆ Y₁.carrier := by
      by_contra hns
      obtain ⟨y₂, hy₂, hy₁⟩ := not_subset.mp hns
      have hcov : Y₂.carrier ⊆ Y₁.carrier ∪ (closure Y₁.carrier)ᶜ := fun z hz ↦ by
        by_cases hz₁ : z ∈ Y₁.carrier
        · exact Or.inl hz₁
        · refine Or.inr fun hzc ↦ ?_
          rcases hU₁_clos ▸ hzc with h | hB_z
          · exact hz₁ h
          · exact disjoint_left.mp hU₂_disj hz hB_z
      rcases hU₂_conn Y₁.carrier (closure Y₁.carrier)ᶜ hU₁_open isClosed_closure.isOpen_compl hcov
        ⟨x₀, hx₂, hx₁⟩ ⟨y₂, hy₂, fun hzc ↦ by
          rcases hU₁_clos ▸ hzc with h | hB_y
          · exact hy₁ h
          · exact disjoint_left.mp hU₂_disj hy₂ hB_y⟩ with ⟨z, -, hz₁, hnc⟩
      exact hnc (subset_closure hz₁)
    exact hne (GeodesicSubsurface.ext (Subset.antisymm hsub₁ hsub₂))
  set S_cov : Set (QuotientSurface Γ) := Y₁.carrier ∪ Y₂.carrier ∪ B_img
  have hS_closed : IsClosed S_cov := by
    have heq : S_cov = closure Y₁.carrier ∪ closure Y₂.carrier := by
      dsimp only [S_cov]; rw [hU₁_clos, hU₂_clos]; ext x; simp only [mem_union]; tauto
    rw [heq]; exact isClosed_closure.union isClosed_closure
  have hS_open : IsOpen S_cov :=
    isOpen_subsurface_union_boundary hU₁_open hU₂_open hdisj hB_simp hB_disj hU₁_disj hU₂_disj
      hU₁_front hU₂_front
  have hS_univ : S_cov = Set.univ :=
    IsClopen.eq_univ ⟨hS_closed, hS_open⟩ (hU₁_ne.mono fun _ hx ↦ Or.inl (Or.inl hx))
  -- Nullness of `proj ⁻¹' B_img` and Gauss–Bonnet area sum on `dirichletDomain Γ i₀`.
  have hB_null : (volume : Measure ℍ) (proj ⁻¹' B_img) = 0 := by
    dsimp only [B_img]; rw [preimage_iUnion₂]
    refine (measure_biUnion_null_iff B.finite_toSet.countable).mpr fun γ _ ↦ ?_
    induction γ using Quotient.inductionOn with | h p =>
    induction p using Quotient.inductionOn with | h a =>
    obtain ⟨σ, s, hs, heq⟩ := exists_eq_conj_dilation_of_isClosedFuchsianGroup hΓ a.2.1
    have hpre : proj ⁻¹' unorientedGeodesicImage (Quotient.mk _ (Quotient.mk _ a)) =
        ⋃ δ : Γ, (δ⁻¹ • ·) ⁻¹' pslAxis a.1.1 := by
      ext z; simp only [mem_preimage, mem_iUnion]
      change (∃ w ∈ pslAxis a.1.1, proj w = proj z) ↔ _
      refine ⟨fun ⟨w, hw, hwz⟩ ↦ ?_, fun ⟨δ, hδ⟩ ↦ ?_⟩
      · obtain ⟨δ, hδz⟩ := Quotient.exact hwz
        change δ.1 • z = w at hδz
        exact ⟨δ⁻¹, by
          change ((δ⁻¹ : Γ) : PSL(2, ℝ))⁻¹ • z ∈ pslAxis a.1.1
          rw [Subgroup.coe_inv, inv_inv, hδz]
          exact hw⟩
      · exact ⟨δ⁻¹ • z, hδ, Quotient.sound (s := orbitRel Γ ℍ) ⟨δ⁻¹, rfl⟩⟩
    rw [hpre]
    exact measure_iUnion_null fun δ ↦ by
      rw [measure_preimage_smul]; exact volume_pslAxis_eq_zero hs heq
  have hfree : i₀ ∈ freeLocus Γ ℍ :=
    (mem_freeLocus Γ ℍ (x := i₀)).mpr ((isCancelSMul_iff_stabilizer_eq_bot.mp hΓ.cancelSMul) i₀)
  have hF := Subgroup.isFundamentalDomain_dirichletDomain Γ hfree
  set D := dirichletDomain Γ i₀
  have hD_part : D = (D ∩ proj ⁻¹' Y₁.carrier) ∪ (D ∩ proj ⁻¹' Y₂.carrier) ∪
      (D ∩ proj ⁻¹' B_img) := by
    have huniv : proj ⁻¹' S_cov = Set.univ := by rw [hS_univ, preimage_univ]
    ext z; constructor
    · intro hz
      have hzs : z ∈ proj ⁻¹' S_cov := huniv ▸ mem_univ z
      rcases hzs with (h1 | h2) | h3
      · exact Or.inl (Or.inl ⟨hz, h1⟩)
      · exact Or.inl (Or.inr ⟨hz, h2⟩)
      · exact Or.inr ⟨hz, h3⟩
    · rintro ((⟨hz, -⟩ | ⟨hz, -⟩) | ⟨hz, -⟩) <;> exact hz
  have hvol_D : volume D =
      ENNReal.ofReal (subsurfaceArea Y₁ + subsurfaceArea Y₂) := by
    have hm1 : MeasurableSet (D ∩ proj ⁻¹' Y₁.carrier) :=
      (TauCeti.isClosed_dirichletDomain Γ i₀).measurableSet.inter
        (hU₁_open.preimage continuous_quotient_mk').measurableSet
    have hm2 : MeasurableSet (D ∩ proj ⁻¹' Y₂.carrier) :=
      (TauCeti.isClosed_dirichletDomain Γ i₀).measurableSet.inter
        (hU₂_open.preimage continuous_quotient_mk').measurableSet
    have hd12 : Disjoint (D ∩ proj ⁻¹' Y₁.carrier) (D ∩ proj ⁻¹' Y₂.carrier) :=
      disjoint_left.mpr fun z ⟨_, hz₁⟩ ⟨_, hz₂⟩ ↦ disjoint_left.mp hdisj hz₁ hz₂
    have hnull_D : volume (D ∩ proj ⁻¹' B_img) = 0 :=
      measure_mono_null inter_subset_right hB_null
    calc volume D
        = volume ((D ∩ proj ⁻¹' Y₁.carrier ∪ D ∩ proj ⁻¹' Y₂.carrier) ∪ D ∩ proj ⁻¹' B_img) :=
          congrArg volume hD_part
      _ = volume (D ∩ proj ⁻¹' Y₁.carrier ∪ D ∩ proj ⁻¹' Y₂.carrier) :=
          le_antisymm ((measure_union_le _ _).trans_eq (by rw [hnull_D, add_zero]))
            (measure_mono subset_union_left)
      _ = volume (D ∩ proj ⁻¹' Y₁.carrier) + volume (D ∩ proj ⁻¹' Y₂.carrier) :=
          measure_union hd12 hm2
      _ = ENNReal.ofReal (subsurfaceArea Y₁) + ENNReal.ofReal (subsurfaceArea Y₂) := by
          rw [hU₁_vol, hU₂_vol]
      _ = ENNReal.ofReal (subsurfaceArea Y₁ + subsurfaceArea Y₂) := by
          have ha₁ : 0 ≤ subsurfaceArea Y₁ := by
            have := Y₁.euler_pos
            change 0 ≤ 2 * Real.pi * (2 * (Y₁.subGenus : ℝ) - 2 + (Y₁.numBoundary : ℝ))
            have : (1 : ℝ) ≤ 2 * (Y₁.subGenus : ℝ) - 2 + (Y₁.numBoundary : ℝ) := by
              exact_mod_cast this
            nlinarith [Real.pi_pos]
          have ha₂ : 0 ≤ subsurfaceArea Y₂ := by
            have := Y₂.euler_pos
            change 0 ≤ 2 * Real.pi * (2 * (Y₂.subGenus : ℝ) - 2 + (Y₂.numBoundary : ℝ))
            have : (1 : ℝ) ≤ 2 * (Y₂.subGenus : ℝ) - 2 + (Y₂.numBoundary : ℝ) := by
              exact_mod_cast this
            nlinarith [Real.pi_pos]
          exact (ENNReal.ofReal_add ha₁ ha₂).symm
  have hcov_eq : ENNReal.ofReal (4 * Real.pi * ((g : ℝ) - 1)) =
      ENNReal.ofReal (subsurfaceArea Y₁ + subsurfaceArea Y₂) := by
    rw [← hΓ.covolume_eq, hF.covolume_eq_volume, hvol_D]
  have hg2 : 2 ≤ g := isClosedFuchsianGroup_two_le hΓ
  have h4pi_pos : 0 ≤ 4 * Real.pi * ((g : ℝ) - 1) := by
    have : (2 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg2
    nlinarith [Real.pi_pos]
  have hsum_nonneg : 0 ≤ subsurfaceArea Y₁ + subsurfaceArea Y₂ := by
    have h1 := Y₁.euler_pos; have h2 := Y₂.euler_pos
    change 0 ≤ 2 * Real.pi * (2 * (Y₁.subGenus : ℝ) - 2 + (Y₁.numBoundary : ℝ)) +
      2 * Real.pi * (2 * (Y₂.subGenus : ℝ) - 2 + (Y₂.numBoundary : ℝ))
    have hr1 : (1 : ℝ) ≤ 2 * (Y₁.subGenus : ℝ) - 2 + (Y₁.numBoundary : ℝ) := by exact_mod_cast h1
    have hr2 : (1 : ℝ) ≤ 2 * (Y₂.subGenus : ℝ) - 2 + (Y₂.numBoundary : ℝ) := by exact_mod_cast h2
    nlinarith [Real.pi_pos]
  refine ⟨hdisj, ?_⟩
  exact ((ENNReal.ofReal_eq_ofReal_iff h4pi_pos hsum_nonneg).mp hcov_eq).symm

/-- Corollary: `4π(g - 1) ≤ subsurfaceArea Y₁ + subsurfaceArea Y₂` for distinct geodesic
subsurfaces sharing `boundaryMulticurve`. -/
theorem four_pi_mul_sub_one_le_subsurfaceArea_add_of_boundaryMulticurve_eq {g : ℕ}
    {X : ModuliSpace g} {Y₁ Y₂ : GeodesicSubsurface X} (hne : Y₁ ≠ Y₂)
    (hB : Y₁.boundaryMulticurve = Y₂.boundaryMulticurve) :
    4 * Real.pi * ((g : ℝ) - 1) ≤ subsurfaceArea Y₁ + subsurfaceArea Y₂ :=
  (subsurfaceArea_add_eq_of_boundaryMulticurve_eq hne hB).2.ge

/-! ### 5. Closed Trace Formula and Global Continuity of `pslTranslationLength` -/

/-- Absolute trace `|tr A|` descended from `SL(2, ℝ)` to `PSL(2, ℝ)`. -/
def pslAbsTrace (q : PSL(2, ℝ)) : ℝ :=
  Quotient.liftOn' q (fun A : SL(2, ℝ) ↦ |A 0 0 + A 1 1|) fun A B h ↦ by
    rw [QuotientGroup.leftRel_apply,
      Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one] at h
    rcases h with h1 | h1
    · have hBA : B = A := by calc B = A * (A⁻¹ * B) := by group
        _ = A * 1 := by rw [h1]
        _ = A := mul_one A
      rw [hBA]
    · have hBA : B = -A := by calc B = A * (A⁻¹ * B) := by group
        _ = A * (-1) := by rw [h1]
        _ = -A := by simp
      rw [hBA]
      have h0 : (-A : SL(2, ℝ)) 0 0 = -A 0 0 := rfl
      have h1' : (-A : SL(2, ℝ)) 1 1 = -A 1 1 := rfl
      rw [h0, h1', ← neg_add, abs_neg]

@[simp] private lemma pslAbsTrace_mk (A : SL(2, ℝ)) :
    pslAbsTrace (A : PSL(2, ℝ)) = |A 0 0 + A 1 1| := rfl

private lemma continuous_pslAbsTrace : Continuous pslAbsTrace := by
  rw [← QuotientGroup.isOpenQuotientMap_mk.continuous_comp_iff]
  have hval : Continuous (fun A : SL(2, ℝ) ↦ (A : Matrix (Fin 2) (Fin 2) ℝ)) :=
    continuous_iff_le_induced.mpr le_rfl
  change Continuous fun A : SL(2, ℝ) ↦ |A 0 0 + A 1 1|
  exact continuous_abs.comp (((continuous_apply_apply 0 0).comp hval).add
    ((continuous_apply_apply 1 1).comp hval))

/-- Closed trace formula `pslTranslationLength q = 2 * arcosh (max (|tr A| / 2) 1)` on
`PSL(2, ℝ)`. -/
theorem pslTranslationLength_eq_two_mul_arcosh (q : PSL(2, ℝ)) :
    pslTranslationLength q = 2 * Real.arcosh (max (pslAbsTrace q / 2) 1) := by
  induction q using QuotientGroup.induction_on with | H A =>
  have htr_def : pslAbsTrace (A : PSL(2, ℝ)) = |(A : Matrix (Fin 2) (Fin 2) ℝ).trace| := by
    rw [pslAbsTrace_mk, Matrix.trace_fin_two]
  rw [htr_def]
  rcases lt_trichotomy |(A : Matrix (Fin 2) (Fin 2) ℝ).trace| 2 with hlt | heq | hgt
  · have hmax : max (|(A : Matrix (Fin 2) (Fin 2) ℝ).trace| / 2) 1 = 1 :=
      max_eq_right (by linarith)
    rw [hmax, Real.arcosh_zero, mul_zero]
    let gA : GL (Fin 2) ℝ := mapGL ℝ A
    have hell : gA.IsElliptic := (Matrix.isElliptic_iff_abs_trace_lt_two A.det_coe).2 hlt
    let w : ℍ := fixedPt gA hell
    have hw : (A : PSL(2, ℝ)) • w = w :=
      pslMk_smul A w ▸ (gl_smul_eq_self_iff_eq_fixedPt (by simp [gA]) hell).2 rfl
    exact le_antisymm ((pslTranslationLength_le_dist _ w).trans_eq (by rw [hw, dist_self]))
      (pslTranslationLength_nonneg _)
  · have hmax : max (|(A : Matrix (Fin 2) (Fin 2) ℝ).trace| / 2) 1 = 1 :=
      max_eq_right (by linarith)
    rw [hmax, Real.arcosh_zero, mul_zero]
    have hsq : (A : Matrix (Fin 2) (Fin 2) ℝ).trace ^ 2 = 4 := by rw [← sq_abs, heq]; norm_num
    rcases eq_one_or_isParabolic_of_trace_sq_eq_four hsq with h1 | hp
    · rw [h1, pslTranslationLength_one]
    · exact pslTranslationLength_of_isParabolic hp
  · obtain ⟨σ, s, hs, heq_conj⟩ := exists_eq_conj_dilation_of_two_lt_abs_trace hgt
    rw [heq_conj, pslTranslationLength_conj, pslTranslationLength_dilation]
    obtain ⟨X, rfl⟩ := QuotientGroup.mk_surjective σ
    have hrel : (A : PSL(2, ℝ)) = ((X * dilation s * X⁻¹ : SL(2, ℝ)) : PSL(2, ℝ)) := by
      simpa using heq_conj
    have htr_eq : |(A : Matrix (Fin 2) (Fin 2) ℝ).trace| = 2 * Real.cosh (s / 2) := by
      let M := Matrix (Fin 2) (Fin 2) ℝ
      let Y : SL(2, ℝ) := X * dilation s * X⁻¹
      have hp := congrArg pslAbsTrace hrel
      have hYA : pslAbsTrace (Y : PSL(2, ℝ)) = |(↑Y : M).trace| := by
        rw [pslAbsTrace_mk, Matrix.trace_fin_two]
      rw [htr_def, hYA] at hp
      have hY_coe : (↑Y : M) = (↑X : M) * (↑(dilation s) : M) * (↑(X⁻¹) : M) := by
        simp only [Y, Matrix.SpecialLinearGroup.coe_mul]
      have hXi : (↑(X⁻¹) : M) * (↑X : M) = 1 := by
        rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
      rw [hp, hY_coe, Matrix.trace_mul_cycle, hXi, Matrix.one_mul,
        trace_dilation, abs_of_pos (by positivity), Real.cosh_eq]
      ring
    rw [htr_eq, mul_div_cancel_left₀ _ two_ne_zero,
      max_eq_left (Real.one_le_cosh (s / 2)), ← Real.cosh_abs (s / 2),
      Real.arcosh_cosh (abs_nonneg _), abs_div, abs_two]
    ring

/-- `pslTranslationLength : PSL(2, ℝ) → ℝ` is globally continuous. -/
theorem continuous_pslTranslationLength : Continuous pslTranslationLength := by
  rw [funext pslTranslationLength_eq_two_mul_arcosh]
  exact continuous_const.mul <| Real.continuousOn_arcosh.comp_continuous
    ((continuous_pslAbsTrace.div_const 2).max continuous_const)
    fun q ↦ le_max_right (pslAbsTrace q / 2) 1

/-- Concrete non-vacuity witness for `fnTwistHomeomorph_eq_add` on `h = Homeomorph.addRight 3`. -/
theorem witness_fnTwistHomeomorph_addRight :
    let h : ℝ ≃ₜ ℝ := Homeomorph.addRight 3
    (∀ t : ℝ, h (t + 2) = h t + 2) ∧ ∀ t : ℝ, h t = t + (4 - 1) :=
  ⟨fun t ↦ by change (t + 2) + 3 = (t + 3) + 2; ring,
    fun t ↦ by change t + 3 = t + (4 - 1); ring⟩

/-- Concrete genus-`2` witness for `quotientSurfaceMeasure_univ_eq` (`Area(X) = 4π`). -/
theorem witness_quotientSurfaceMeasure_genus_two :
    let X := standardModuliPoint (g := 2) (by decide)
    quotientSurfaceMeasure X Set.univ = ENNReal.ofReal (4 * Real.pi) := by
  let X := standardModuliPoint (g := 2) (by decide)
  change quotientSurfaceMeasure X Set.univ = ENNReal.ofReal (4 * Real.pi)
  rw [quotientSurfaceMeasure_univ_eq X]
  congr 1; norm_num


/-! ### 6. Mapping-Class-Group Multicurve Orbits and Symmetry Fibers -/

private lemma isPrimitiveIn_map_mulEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    {x : G} (hx : IsPrimitiveIn x) : IsPrimitiveIn (e x) :=
  ⟨fun h1 ↦ hx.1 (e.injective (h1.trans (map_one e).symm)),
   fun δ k hk hp ↦ hx.2 (e.symm δ) k hk <| e.injective <| by
    rw [hp, map_pow, e.apply_symm_apply]⟩

private lemma isPrimitiveIn_inv_gen {G : Type*} [Group G] {x : G} (hx : IsPrimitiveIn x) :
    IsPrimitiveIn x⁻¹ :=
  ⟨inv_ne_one.mpr hx.1, fun δ k hk heq ↦
    hx.2 δ⁻¹ k hk (by rw [inv_pow, ← inv_inv x, heq])⟩

/-- Unoriented conjugacy setoid on primitive elements of `Orientable g 0`. -/
@[expose] def primOrientableSetoid (g : ℕ) :
    Setoid {x : Orientable g 0 // IsPrimitiveIn x} where
  r x y := ∃ h : Orientable g 0, y.1 = h * x.1 * h⁻¹ ∨ y.1 = h * x.1⁻¹ * h⁻¹
  iseqv := ⟨fun _ ↦ ⟨1, Or.inl (by simp)⟩,
    fun ⟨h, hh⟩ ↦ ⟨h⁻¹, hh.imp (fun e ↦ by rw [e]; group) (fun e ↦ by rw [e]; group)⟩,
    fun ⟨h₁, hh₁⟩ ⟨h₂, hh₂⟩ ↦ ⟨h₂ * h₁, by
      rcases hh₁ with e₁ | e₁ <;> rcases hh₂ with e₂ | e₂ <;>
        [left; right; right; left] <;> (rw [e₂, e₁]; group)⟩⟩

/-- Unoriented primitive essential curve classes on the closed orientable surface `Σ_g`. -/
@[expose] def PrimitiveEssentialCurve (g : ℕ) : Type :=
  Quotient (primOrientableSetoid g)

/-- Inclusion of `PrimitiveEssentialCurve g` into `EssentialCurve g 0`. -/
def PrimitiveEssentialCurve.toEssentialCurve {g : ℕ} :
    PrimitiveEssentialCurve g → EssentialCurve g 0 :=
  Quotient.lift (fun x ↦ Quotient.mk (unorientedConjSetoid g 0)
    ⟨x.1, x.2.1, fun ⟨i, _⟩ ↦ Fin.elim0 i⟩)
    fun _ _ ⟨h, hh⟩ ↦ Quotient.sound ⟨h, hh⟩

instance instMulActionMCGPrimitiveEssentialCurve (g : ℕ) :
    MulAction (MappingClassGroup g) (PrimitiveEssentialCurve g) where
  smul q η := Quotient.liftOn₂' q η
    (fun (ψ : orientableAutSubgroup g) (x : {z : Orientable g 0 // IsPrimitiveIn z}) ↦
      Quotient.mk (primOrientableSetoid g)
        ⟨ψ.1 x.1, by exact isPrimitiveIn_map_mulEquiv ψ.1 x.2⟩)
    fun ψ₁ x₁ ψ₂ x₂ hq hx ↦ by
      obtain ⟨u, hu⟩ := (QuotientGroup.leftRel_apply (s := innerAutSubgroup g)).mp hq
      obtain ⟨h, hh⟩ := hx
      have hconj : ψ₂.1 x₂.1 = ψ₁.1 u * ψ₁.1 x₂.1 * (ψ₁.1 u)⁻¹ := by
        have h1 := MulEquiv.congr_fun hu x₂.1
        change (MulAut.conj u) x₂.1 = ψ₁.1.symm (ψ₂.1 x₂.1) at h1
        have h2 : ψ₂.1 x₂.1 = ψ₁.1 (u * x₂.1 * u⁻¹) := by
          simpa [MulAut.conj_apply] using (congrArg ψ₁.1 h1).symm
        rw [h2, map_mul, map_mul, map_inv]
      refine @Quotient.sound _ (primOrientableSetoid g) _ _ ⟨ψ₁.1 u * ψ₁.1 h, ?_⟩
      rcases hh with e | e
      · exact Or.inl (by change ψ₂.1 x₂.1 = _; rw [hconj, e]; simp [mul_assoc])
      · exact Or.inr (by change ψ₂.1 x₂.1 = _; rw [hconj, e]; simp [mul_assoc])
  one_smul η := Quotient.inductionOn η fun x ↦
    @Quotient.sound _ (primOrientableSetoid g) x x ⟨1, Or.inl (by simp)⟩
  mul_smul q₁ q₂ η := Quotient.inductionOn₃' q₁ q₂ η fun _ _ _ ↦ rfl

/-- Canonical bijection between topological `PrimitiveEssentialCurve g` and geometric
`UnorientedPrimitiveGeodesic X` induced by the marking `(moduliMarkedRep X).marking`. -/
def essentialEquivUnorientedPrimitive {g : ℕ} (X : ModuliSpace g) :
    PrimitiveEssentialCurve g ≃ UnorientedPrimitiveGeodesic X :=
  let φ : Orientable g 0 ≃* moduliGroup X := (moduliMarkedRep X).marking
  let pSetoid := Setoid.comap Subtype.val (conjSetoid (moduliGroup X))
  { toFun := Quotient.lift
      (fun x ↦ Quotient.mk (unorientedPrimitiveSetoid X)
        (Quotient.mk pSetoid ⟨φ x.1, isPrimitiveIn_map_mulEquiv φ x.2⟩))
      fun a b ⟨h, hh⟩ ↦ by
        rcases hh with e | e
        · refine @Quotient.sound _ (unorientedPrimitiveSetoid X) _ _
            (Or.inl (@Quotient.sound _ pSetoid _ _ ⟨φ h, ?_⟩))
          change φ b.1 = φ h * φ a.1 * (φ h)⁻¹
          rw [e, map_mul, map_mul, map_inv]
        · refine @Quotient.sound _ (unorientedPrimitiveSetoid X) _ _ (Or.inr ?_)
          change Quotient.mk pSetoid _ = PrimitiveGeodesic.rev (Quotient.mk pSetoid _)
          rw [PrimitiveGeodesic.rev_mk _ (isPrimitiveIn_inv_gen (isPrimitiveIn_map_mulEquiv φ b.2))]
          refine @Quotient.sound _ pSetoid _ _ ⟨φ h, ?_⟩
          change (φ b.1)⁻¹ = φ h * φ a.1 * (φ h)⁻¹
          have hb_inv : b.1⁻¹ = h * a.1 * h⁻¹ := by rw [e]; group
          rw [← map_inv, hb_inv, map_mul, map_mul, map_inv]
    invFun := Quotient.lift
      (Quotient.lift
        (fun y ↦ Quotient.mk (primOrientableSetoid g)
          ⟨φ.symm y.1, isPrimitiveIn_map_mulEquiv φ.symm y.2⟩)
        fun y₁ y₂ ⟨h, hh⟩ ↦ @Quotient.sound _ (primOrientableSetoid g) _ _ ⟨φ.symm h, Or.inl <| by
          have hy : (y₂.1 : moduliGroup X) = h * y₁.1 * h⁻¹ := hh
          change φ.symm y₂.1 = φ.symm h * φ.symm y₁.1 * (φ.symm h)⁻¹
          rw [hy, map_mul, map_mul, map_inv]⟩)
      fun γ₁ γ₂ hrel ↦ by
        rcases hrel with rfl | rfl
        · rfl
        · induction γ₂ using Quotient.inductionOn with | h y =>
          rw [PrimitiveGeodesic.rev_mk y (isPrimitiveIn_inv_gen y.2)]
          refine @Quotient.sound _ (primOrientableSetoid g) _ _ ⟨1, Or.inr ?_⟩
          change φ.symm y.1 = 1 * (φ.symm y.1⁻¹)⁻¹ * 1⁻¹
          rw [map_inv, inv_inv, one_mul, inv_one, mul_one]
    left_inv := fun η ↦ Quotient.inductionOn η fun x ↦
      @Quotient.sound _ (primOrientableSetoid g) _ _
        ⟨1, Or.inl (by change x.1 = 1 * φ.symm (φ x.1) * 1⁻¹; simp)⟩
    right_inv := fun δ ↦ Quotient.inductionOn δ fun γ ↦
      Quotient.inductionOn γ fun y ↦
        @Quotient.sound _ (unorientedPrimitiveSetoid X) _ _
          (Or.inl (@Quotient.sound _ pSetoid _ _
            ⟨1, by change y.1 = 1 * φ (φ.symm y.1) * 1⁻¹; simp⟩)) }

/-- Ordered `Mod_g`-orbit on `X` of a topological `r`-tuple `γ₀` of primitive curves. -/
@[expose] def orderedGeodesicOrbit {g r : ℕ} (γ₀ : Fin r → PrimitiveEssentialCurve g)
    (X : ModuliSpace g) : Set (Fin r → UnorientedPrimitiveGeodesic X) :=
  Set.range fun q : MappingClassGroup g ↦
    fun i : Fin r ↦ essentialEquivUnorientedPrimitive X (q • γ₀ i)

/-- Unordered `Mod_g`-orbit on `X` of `γ₀` as `r`-element multicurve subsets. -/
@[expose] def unorderedGeodesicOrbit {g r : ℕ} (γ₀ : Fin r → PrimitiveEssentialCurve g)
    (X : ModuliSpace g) : Set (Set (UnorientedPrimitiveGeodesic X)) :=
  Set.range '' orderedGeodesicOrbit γ₀ X

/-- Permutation symmetry group `Sym(γ₀) = Stab_{Mod_g}(γ₀) / ⋂_i Stab_{Mod_g}(γ₀ i)` inside
`Equiv.Perm (Fin r)`. -/
@[expose] def multicurvePermSym {g r : ℕ}
    (γ₀ : Fin r → PrimitiveEssentialCurve g) : Set (Equiv.Perm (Fin r)) :=
  {τ : Equiv.Perm (Fin r) | ∃ q : MappingClassGroup g, ∀ i, q • γ₀ i = γ₀ (τ i)}

/-- Every topological multicurve symmetry set `multicurvePermSym γ₀` is finite and nonempty
(`1 ≤ ncard`). -/
theorem one_le_ncard_multicurvePermSym {g r : ℕ} (γ₀ : Fin r → PrimitiveEssentialCurve g) :
    1 ≤ (multicurvePermSym γ₀).ncard := by
  have h1 : (1 : Equiv.Perm (Fin r)) ∈ multicurvePermSym γ₀ := ⟨1, fun i ↦ one_smul _ (γ₀ i)⟩
  exact Nat.succ_le_of_lt ((Set.ncard_pos (Set.toFinite _)).mpr ⟨1, h1⟩)

/-- Exact symmetry-fiber identity relating ordered and unordered `Mod_g`-orbit sums:
for an injective topological multicurve `γ₀ : Fin r → PrimitiveEssentialCurve g` and any weight
`w : Set (UnorientedPrimitiveGeodesic X) → ℝ` finitely supported on the unordered orbit,
`∑' c : orderedGeodesicOrbit γ₀ X, w (Set.range c.1) =
  (multicurvePermSym γ₀).ncard * ∑' B : unorderedGeodesicOrbit γ₀ X, w B.1`. -/
theorem ncard_multicurvePermSym_mul_tsum_unorderedGeodesicOrbit {g r : ℕ}
    {γ₀ : Fin r → PrimitiveEssentialCurve g} (h_inj : Injective γ₀)
    (X : ModuliSpace g) {w : Set (UnorientedPrimitiveGeodesic X) → ℝ}
    (hfin_B : {B : unorderedGeodesicOrbit γ₀ X | w B.1 ≠ 0}.Finite) :
    (∑' c : orderedGeodesicOrbit γ₀ X, w (Set.range c.1)) =
      ((multicurvePermSym γ₀).ncard : ℝ) * ∑' B : unorderedGeodesicOrbit γ₀ X, w B.1 := by
  classical
  set eX := essentialEquivUnorientedPrimitive X
  let proj : orderedGeodesicOrbit γ₀ X → unorderedGeodesicOrbit γ₀ X :=
    fun c ↦ ⟨Set.range c.1, c.1, c.2, rfl⟩
  have hfib_card : ∀ B : unorderedGeodesicOrbit γ₀ X,
      ∃ e_fib : multicurvePermSym γ₀ ≃ {c : orderedGeodesicOrbit γ₀ X // proj c = B}, True := by
    intro ⟨B_val, c₀, ⟨q₀, hq₀⟩, hB_eq⟩
    have hc₀_inj : Injective c₀ := by
      rw [← hq₀]
      exact eX.injective.comp ((MulAction.injective q₀).comp h_inj)
    let toFib : multicurvePermSym γ₀ →
        {c : orderedGeodesicOrbit γ₀ X // proj c = ⟨B_val, c₀, ⟨q₀, hq₀⟩, hB_eq⟩} :=
      fun ⟨τ, hτ⟩ ↦
        ⟨⟨c₀ ∘ τ, q₀ * hτ.choose, funext fun i ↦ by
          change eX ((q₀ * hτ.choose) • γ₀ i) = c₀ (τ i)
          rw [mul_smul, hτ.choose_spec i, ← hq₀]⟩,
         Subtype.ext <| by
          change Set.range (c₀ ∘ τ) = B_val
          rw [← hB_eq]
          ext δ
          simp only [Set.mem_range, Function.comp_apply]
          exact ⟨fun ⟨i, hi⟩ ↦ ⟨τ i, hi⟩, fun ⟨j, hj⟩ ↦ ⟨τ.symm j, by simpa using hj⟩⟩⟩
    have hto_inj : Injective toFib := by
      rintro ⟨τ₁, h₁⟩ ⟨τ₂, h₂⟩ heq
      have hcomp : c₀ ∘ τ₁ = c₀ ∘ τ₂ := congrArg (fun u ↦ u.1.1) heq
      exact Subtype.ext (Equiv.ext fun i ↦ hc₀_inj (congrFun hcomp i))
    have hto_surj : Surjective toFib := by
      rintro ⟨⟨c, q₁, hq₁⟩, hproj⟩
      have himg : Set.range c = Set.range c₀ :=
        (congrArg Subtype.val hproj).trans hB_eq.symm
      have hex (i : Fin r) : ∃ j : Fin r, c₀ j = c i := by
        have hmem : c i ∈ Set.range c₀ := himg ▸ Set.mem_range_self i
        exact hmem
      let f : Fin r → Fin r := fun i ↦ (hex i).choose
      have hf_eq (i : Fin r) : c₀ (f i) = c i := (hex i).choose_spec
      have hc_inj : Injective c := by
        rw [← hq₁]
        exact eX.injective.comp ((MulAction.injective q₁).comp h_inj)
      have hf_inj : Injective f := fun i₁ i₂ hij ↦
        hc_inj ((hf_eq i₁).symm.trans ((congrArg c₀ hij).trans (hf_eq i₂)))
      let τ : Equiv.Perm (Fin r) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
      have hτ_eq (i : Fin r) : c₀ (τ i) = c i := hf_eq i
      have hτ_sym : τ ∈ multicurvePermSym γ₀ := ⟨q₀⁻¹ * q₁, fun i ↦ by
        have heX : eX (q₀ • γ₀ (τ i)) = eX (q₁ • γ₀ i) := by
          have h0 : eX (q₀ • γ₀ (τ i)) = c₀ (τ i) := congrFun hq₀ (τ i)
          have h1 : eX (q₁ • γ₀ i) = c i := congrFun hq₁ i
          exact h0.trans ((hτ_eq i).trans h1.symm)
        rw [mul_smul, inv_smul_eq_iff, eX.injective heX]⟩
      refine ⟨⟨τ, hτ_sym⟩, ?_⟩
      apply Subtype.ext; apply Subtype.ext
      funext i; exact hτ_eq i
    exact ⟨Equiv.ofBijective toFib ⟨hto_inj, hto_surj⟩, trivial⟩
  have hfib_fin (B : unorderedGeodesicOrbit γ₀ X) : {c | proj c = B}.Finite := by
    obtain ⟨e_fib, -⟩ := hfib_card B
    exact Finite.of_equiv (multicurvePermSym γ₀) e_fib
  have hfin_c : {c : orderedGeodesicOrbit γ₀ X | w (Set.range c.1) ≠ 0}.Finite := by
    refine (hfin_B.biUnion fun B _ ↦ hfib_fin B).subset fun c hc ↦ ?_
    exact Set.mem_biUnion (show proj c ∈ {B | w B.1 ≠ 0} from hc) rfl
  let SB : Finset (unorderedGeodesicOrbit γ₀ X) := hfin_B.toFinset
  let Sc : Finset (orderedGeodesicOrbit γ₀ X) :=
    SB.biUnion fun B ↦ (hfib_fin B).toFinset
  have htsum_B : (∑' B : unorderedGeodesicOrbit γ₀ X, w B.1) = ∑ B ∈ SB, w B.1 :=
    tsum_eq_sum fun B hB ↦ by
      by_contra hne; exact hB (hfin_B.mem_toFinset.mpr hne)
  have htsum_c : (∑' c : orderedGeodesicOrbit γ₀ X, w (Set.range c.1)) =
      ∑ c ∈ Sc, w (Set.range c.1) :=
    tsum_eq_sum fun c hc ↦ by
      by_contra hne
      apply hc
      exact Finset.mem_biUnion.mpr ⟨proj c, hfin_B.mem_toFinset.mpr hne,
        (hfib_fin (proj c)).mem_toFinset.mpr rfl⟩
  rw [htsum_c, htsum_B, Finset.sum_biUnion (fun B₁ _ B₂ _ hne ↦ Finset.disjoint_left.mpr
    fun c hc₁ hc₂ ↦ hne (((hfib_fin B₁).mem_toFinset.mp hc₁).symm.trans
      ((hfib_fin B₂).mem_toFinset.mp hc₂))), Finset.mul_sum]
  refine Finset.sum_congr rfl fun B _ ↦ ?_
  have hconst : ∑ c ∈ (hfib_fin B).toFinset, w (Set.range c.1) =
      ∑ _ ∈ (hfib_fin B).toFinset, w B.1 :=
    Finset.sum_congr rfl fun c hc ↦ by
      have hp : proj c = B := (hfib_fin B).mem_toFinset.mp hc
      exact congrArg (fun u ↦ w u.1) hp
  obtain ⟨e_fib, -⟩ := hfib_card B
  have hcard : (hfib_fin B).toFinset.card = (multicurvePermSym γ₀).ncard := by
    rw [← Set.ncard_coe_finset, (hfib_fin B).coe_toFinset]
    change Nat.card {c : orderedGeodesicOrbit γ₀ X // proj c = B} =
      Nat.card (multicurvePermSym γ₀)
    exact Nat.card_congr e_fib.symm
  rw [hconst, Finset.sum_const, nsmul_eq_mul, hcard]

/-- Unoriented separating simple closed geodesic predicate on `UnorientedPrimitiveGeodesic X`. -/
@[expose] def IsSeparatingSimpleUnoriented {g : ℕ} {X : ModuliSpace g}
    (δ : UnorientedPrimitiveGeodesic X) : Prop :=
  Quotient.liftOn δ IsSeparatingSimple fun a b h ↦ propext <| h.elim
    (fun e ↦ by rw [e])
    (fun e ↦ by
      rw [e]
      change (IsSimple b.rev ∧ ¬ IsPreconnected (_ \ geodesicImage b.rev)) ↔
        (IsSimple b ∧ ¬ IsPreconnected (_ \ geodesicImage b))
      rw [isSimple_rev, geodesicImage_rev])

/-- Unoriented non-separating simple closed geodesic predicate on
`UnorientedPrimitiveGeodesic X`. -/
@[expose] def IsNonseparatingSimpleUnoriented {g : ℕ} {X : ModuliSpace g}
    (δ : UnorientedPrimitiveGeodesic X) : Prop :=
  Quotient.liftOn δ IsNonseparatingSimple fun a b h ↦ propext <| h.elim
    (fun e ↦ by rw [e])
    (fun e ↦ by
      rw [e]
      change (IsSimple b.rev ∧ IsPreconnected (_ \ geodesicImage b.rev)) ↔
        (IsSimple b ∧ IsPreconnected (_ \ geodesicImage b))
      rw [isSimple_rev, geodesicImage_rev])

/-- Only finitely many unoriented primitive closed geodesics on `X` have length `≤ L`. -/
theorem finite_unorientedPrimitive_length_le {g : ℕ} (X : ModuliSpace g) (L : ℝ) :
    {δ : UnorientedPrimitiveGeodesic X | unorientedPrimitiveLength δ ≤ L}.Finite := by
  let mk1 : UnorientedPrimitiveGeodesic X → UnorientedClosedGeodesic X := fun δ ↦ ⟨δ, 1, le_rfl⟩
  have hinj : Injective mk1 := fun _ _ h ↦ congrArg UnorientedClosedGeodesic.primitive h
  refine ((finite_unorientedClosedGeodesic_length_le X L).preimage hinj.injOn).subset
    fun δ (hδ : unorientedPrimitiveLength δ ≤ L) ↦ ?_
  change ((1 : ℕ) : ℝ) * unorientedPrimitiveLength δ ≤ L
  simpa using hδ

/-- Orientation double-cover identity relating oriented and unoriented primitive geodesic sums. -/
theorem tsum_oriented_eq_two_mul_tsum_unoriented {g : ℕ} (X : ModuliSpace g)
    {P : PrimitiveGeodesic X → Prop} (hP_rev : ∀ γ, P γ.rev ↔ P γ)
    {P_un : UnorientedPrimitiveGeodesic X → Prop}
    (hP_lift : ∀ γ, P_un (Quotient.mk (unorientedPrimitiveSetoid X) γ) ↔ P γ)
    {F : ℝ → ℝ} {L₀ : ℝ} (hF_supp : Function.support F ⊆ Set.Ioo 0 L₀) :
    (∑' γ : {γ : PrimitiveGeodesic X // P γ}, F (geodesicLength γ.1)) =
      2 * ∑' δ : {δ : UnorientedPrimitiveGeodesic X // P_un δ},
        F (unorientedPrimitiveLength δ.1) := by
  classical
  have hfin_all := finite_unorientedPrimitive_length_le X L₀
  have hfin_un : {δ : {δ : UnorientedPrimitiveGeodesic X // P_un δ} |
      F (unorientedPrimitiveLength δ.1) ≠ 0}.Finite := by
    refine (hfin_all.preimage (Subtype.val_injective.injOn)).subset fun δ hne ↦ ?_
    exact (hF_supp (Function.mem_support.mpr hne)).2.le
  let qmap : {γ : PrimitiveGeodesic X // P γ} → {δ : UnorientedPrimitiveGeodesic X // P_un δ} :=
    fun γ ↦ ⟨Quotient.mk (unorientedPrimitiveSetoid X) γ.1, (hP_lift γ.1).mpr γ.2⟩
  let pairSet (δ : {δ : UnorientedPrimitiveGeodesic X // P_un δ}) :
      Finset {γ : PrimitiveGeodesic X // P γ} :=
    have h_out : P (Quotient.out δ.1) := by
      have := δ.2; rwa [← Quotient.out_eq δ.1, hP_lift] at this
    {⟨Quotient.out δ.1, h_out⟩, ⟨(Quotient.out δ.1).rev, (hP_rev _).mpr h_out⟩}
  have hmem_pair (γ : {γ : PrimitiveGeodesic X // P γ}) (δ : {δ // P_un δ}) :
      γ ∈ pairSet δ ↔ qmap γ = δ := by
    dsimp only [pairSet, qmap]
    rw [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl)
      · exact Subtype.ext (Quotient.out_eq δ.1)
      · refine Subtype.ext ?_
        have h1 : Quotient.mk (unorientedPrimitiveSetoid X) (Quotient.out δ.1).rev =
            Quotient.mk (unorientedPrimitiveSetoid X) (Quotient.out δ.1) :=
          Quotient.sound (Or.inr rfl)
        exact h1.trans (Quotient.out_eq δ.1)
    · intro hq
      have hmk : Quotient.mk (unorientedPrimitiveSetoid X) γ.1 =
          Quotient.mk (unorientedPrimitiveSetoid X) (Quotient.out δ.1) :=
        (congrArg Subtype.val hq).trans (Quotient.out_eq δ.1).symm
      rcases Quotient.exact hmk with heq | hrev
      · exact Or.inl (Subtype.ext heq)
      · exact Or.inr (Subtype.ext hrev)
  have hcard_pair (δ : {δ : UnorientedPrimitiveGeodesic X // P_un δ}) :
      (pairSet δ).card = 2 := by
    dsimp only [pairSet]
    refine Finset.card_pair fun heq ↦ ?_
    exact PrimitiveGeodesic.rev_ne_self (Quotient.out δ.1) (congrArg Subtype.val heq).symm
  let S_un := hfin_un.toFinset
  let S_or := S_un.biUnion pairSet
  have htsum_un : (∑' δ : {δ // P_un δ}, F (unorientedPrimitiveLength δ.1)) =
      ∑ δ ∈ S_un, F (unorientedPrimitiveLength δ.1) :=
    tsum_eq_sum fun δ hδ ↦ by by_contra hne; exact hδ (hfin_un.mem_toFinset.mpr hne)
  have htsum_or : (∑' γ : {γ // P γ}, F (geodesicLength γ.1)) =
      ∑ γ ∈ S_or, F (geodesicLength γ.1) :=
    tsum_eq_sum fun γ hγ ↦ by
      by_contra hne
      apply hγ
      have hne_q : F (unorientedPrimitiveLength (qmap γ).1) ≠ 0 := hne
      exact Finset.mem_biUnion.mpr ⟨qmap γ, hfin_un.mem_toFinset.mpr hne_q,
        (hmem_pair γ (qmap γ)).mpr rfl⟩
  rw [htsum_or, htsum_un, Finset.sum_biUnion (fun δ₁ _ δ₂ _ hne ↦ Finset.disjoint_left.mpr
    fun γ h₁ h₂ ↦ hne (((hmem_pair γ δ₁).mp h₁).symm.trans ((hmem_pair γ δ₂).mp h₂))),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun δ _ ↦ ?_
  have hconst : ∑ γ ∈ pairSet δ, F (geodesicLength γ.1) =
      ∑ _ ∈ pairSet δ, F (unorientedPrimitiveLength δ.1) :=
    Finset.sum_congr rfl fun γ hγ ↦ by
      have hq : qmap γ = δ := (hmem_pair γ δ).mp hγ
      have hlen : geodesicLength γ.1 = unorientedPrimitiveLength (qmap γ).1 := rfl
      rw [hlen, hq]
  rw [hconst, Finset.sum_const, hcard_pair δ, nsmul_eq_mul]
  norm_num


end WeilPetersson
