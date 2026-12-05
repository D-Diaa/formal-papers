module

public import PaperLib.AlgebraicGeometry.PerverseSheaves.AbelianHeart.Basic
public import PaperLib.AlgebraicGeometry.PerverseSheaves.AbelianHeart.Cohomology
public import PaperLib.AlgebraicGeometry.PerverseSheaves.AbelianHeart.Functoriality
public import PaperLib.AlgebraicGeometry.Stability.AbelianSlope

/-!
# Bounded `t`-Structures, Abelian Harder–Narasimhan Chains, and Heart `K₀` Isomorphism

Bounded `t`-structures (`TStructure.IsBounded`), quotient criteria and phase Hom-orthogonality for
abelian stability functions (`AbelianStabilityFunction`), abelian Harder–Narasimhan chains
(`AbelianHarderNarasimhanChain`), and the homological Euler-characteristic Grothendieck group
isomorphism `K₀(t.heart) ≃+ K₀(D)` (`TStructure.heartK0Equiv`).

## Main declarations

- `CategoryTheory.instObjectPropertyEssentiallySmallOfEssentiallySmall`,
  `CategoryTheory.Triangulated.TStructure.IsBounded`,
  `CategoryTheory.Triangulated.TStructure.isBounded_iff_forall`,
  `CategoryTheory.Triangulated.TStructure.not_isBounded_derivedCategory_rat`,
  `CategoryTheory.Triangulated.Slicing.instIsBoundedTStructure`.
- `CategoryTheory.isZSemistable_iff_epi`, `CategoryTheory.isZStable_iff_epi`,
  `CategoryTheory.IsZSemistable.hom_eq_zero`, `CategoryTheory.IsZStable.isIso_of_ne_zero`,
  `CategoryTheory.AbelianHarderNarasimhanChain`,
  `CategoryTheory.AbelianStabilityFunction.HasHarderNarasimhan`,
  `CategoryTheory.AbelianStabilityFunction.topPhase`,
  `CategoryTheory.AbelianStabilityFunction.botPhase`.
- `CategoryTheory.Triangulated.TStructure.of_heart_shortExact`,
  `CategoryTheory.Triangulated.TStructure.heartToTriangulatedK0`,
  `CategoryTheory.Triangulated.TStructure.sum_negOnePow_of_heartCohomology_of_distTriang`,
  `CategoryTheory.Triangulated.TStructure.triangulatedToHeartK0`,
  `CategoryTheory.Triangulated.TStructure.heartK0Equiv`,
  `CategoryTheory.Triangulated.TStructure.of_eq_sum_heartCohomology`.
-/

public section

namespace CategoryTheory
open Category Limits Preadditive Pretriangulated Triangulated ZeroObject
open TauCeti (AbelianK0 TriangulatedK0)
universe w w' v u v' u'

/-! ### Bounded `t`-structures and inherited essential smallness -/

/-- Every object property on an essentially small category is essentially small. -/
instance instObjectPropertyEssentiallySmallOfEssentiallySmall {C : Type u} [Category.{v} C]
    [EssentiallySmall.{w} C] (P : ObjectProperty C) : ObjectProperty.EssentiallySmall.{w} P :=
  ObjectProperty.EssentiallySmall.of_le le_top

namespace Triangulated
section BoundedTStructure
variable {D : Type u} [Category.{v} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

namespace TStructure
/-- A `t`-structure `t` on `D` is bounded if `t.bounded = ⊤`. -/
@[mk_iff] class IsBounded (t : TStructure D) : Prop where
  /-- Every object of `D` belongs to `t.bounded`. -/
  bounded_eq_top : t.bounded = ⊤

/-- Characterization of `TStructure.IsBounded` via degree bounds `t.IsGE X a` and `t.IsLE X b`. -/
@[grind =] theorem isBounded_iff_forall (t : TStructure D) :
    t.IsBounded ↔ ∀ X : D, ∃ a b : ℤ, t.IsGE X a ∧ t.IsLE X b := by
  rw [isBounded_iff, eq_top_iff]
  exact ⟨fun h X ↦ let ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := h X trivial; ⟨a, b, ha, hb⟩,
    fun h X _ ↦ let ⟨a, b, ha, hb⟩ := h X; ⟨⟨a, ha⟩, ⟨b, hb⟩⟩⟩

/-- Under `[t.IsBounded]`, every object `X : D` admits bounds `t.IsGE X a` and `t.IsLE X b`. -/
theorem exists_isGE_and_isLE (t : TStructure D) [t.IsBounded] (X : D) :
    ∃ a b : ℤ, t.IsGE X a ∧ t.IsLE X b := (t.isBounded_iff_forall).mp ‹_› X

/-- Every bounded `t`-structure on a triangulated category is non-degenerate. -/
theorem IsBounded.isNonDegenerate [IsTriangulated D] (t : TStructure D) [t.IsBounded] :
    t.IsNonDegenerate := t.isNonDegenerate_of_bounded_eq_top IsBounded.bounded_eq_top

/-- On `t.bounded.FullSubcategory`, the induced `t`-structure `t.onBounded` is bounded. -/
instance instIsBoundedOnBounded [IsTriangulated D] (t : TStructure D) : t.onBounded.IsBounded :=
  (isBounded_iff_forall _).mpr fun ⟨X, ⟨a, ha⟩, ⟨b, hb⟩⟩ ↦
    ⟨a, b, (t.bounded.tStructure_isGE_iff t ⟨X, _⟩ a).mpr ha,
      (t.bounded.tStructure_isLE_iff t ⟨X, _⟩ b).mpr hb⟩

/-- `DerivedCategory.TStructure.t` on `DerivedCategory (ModuleCat.{0} ℚ)` is not bounded. -/
theorem not_isBounded_derivedCategory_rat :
    let _ : HasDerivedCategory.{1} (ModuleCat.{0} ℚ) := HasDerivedCategory.standard _
    ¬ (DerivedCategory.TStructure.t : TStructure (DerivedCategory (ModuleCat.{0} ℚ))).IsBounded :=
  by
  let _ : HasDerivedCategory.{1} (ModuleCat.{0} ℚ) := HasDerivedCategory.standard _
  let t : TStructure (DerivedCategory (ModuleCat.{0} ℚ)) := DerivedCategory.TStructure.t
  change ¬ t.IsBounded; intro hb
  let K : CochainComplex (ModuleCat.{0} ℚ) ℤ :=
    { X := fun _ ↦ ModuleCat.of ℚ ℚ, d := fun _ _ ↦ 0, shape := fun _ _ _ ↦ rfl,
      d_comp_d' := fun _ _ _ _ _ ↦ zero_comp }
  obtain ⟨_, b, _, hb'⟩ := (t.isBounded_iff_forall).mp hb (DerivedCategory.Q.obj K)
  have hZH := ((DerivedCategory.isLE_iff _ b).mp hb' (b + 1) (by omega)).of_iso
    (((DerivedCategory.homologyFunctorFactors (ModuleCat.{0} ℚ) (b + 1)).app K).symm)
  have hScEx := (K.exactAt_iff' b (b + 1) (b + 1 + 1) (by simp) (by simp)).mp
    ((HomologicalComplex.exactAt_iff_isZero_homology K (b + 1)).mpr hZH)
  exact not_subsingleton (ModuleCat.of ℚ ℚ)
    (ModuleCat.isZero_iff_subsingleton.mp (hScEx.isZero_of_both_zeros rfl rfl))
end TStructure

namespace Slicing
/-- For any slicing `P` on a triangulated category `D`, `P.tStructure φ₀` is bounded. -/
instance instIsBoundedTStructure [IsTriangulated D] (P : Slicing D) (φ₀ : ℝ) :
    (P.tStructure φ₀).IsBounded := by
  rw [TStructure.isBounded_iff_forall]; intro X; let T := (P.exists_harderNarasimhan X).some
  by_cases hX : IsZero X
  · exact ⟨0, 0,
      ((P.tStructure φ₀).ge_iff_isGE X 0).mp ((P.tStructure φ₀).ge 0 |>.prop_of_isZero hX),
      ((P.tStructure φ₀).le_iff_isLE X 0).mp ((P.tStructure φ₀).le 0 |>.prop_of_isZero hX)⟩
  · have hm : 0 < T.length := (P.tower_length_pos_iff T).mpr hX
    let top := T.phase ⟨0, hm⟩; let bot := T.phase ⟨T.length - 1, Nat.sub_lt hm zero_lt_one⟩
    have ha : top ≤ φ₀ + 1 - (⌊φ₀ + 1 - top⌋ : ℤ) := by linarith [Int.floor_le (φ₀ + 1 - top)]
    have hb : φ₀ - ((⌊φ₀ - bot⌋ + 1 : ℤ) : ℝ) < bot := by
      push_cast; linarith [Int.lt_floor_add_one (φ₀ - bot)]
    exact ⟨⌊φ₀ + 1 - top⌋, ⌊φ₀ - bot⌋ + 1,
      ((P.tStructure φ₀).ge_iff_isGE X _).mp ⟨T, fun i ↦
        (T.phase_strictAnti.antitone (Fin.mk_le_mk.mpr (Nat.zero_le i.1))).trans ha⟩,
      ((P.tStructure φ₀).le_iff_isLE X _).mp ⟨T, fun i ↦ hb.trans_le
        (T.phase_strictAnti.antitone (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt i.2)))⟩⟩
end Slicing
end BoundedTStructure
end Triangulated

/-! ### Abelian Harder–Narasimhan chains, quotient duality, and phase orthogonality -/

section AbelianPhaseCalculus
variable {A : Type u} [Category.{v} A] [Abelian A] [EssentiallySmall.{w} A]

/-- Epimorphism characterization of `Z`-semistability. -/
theorem isZSemistable_iff_epi {Z : AbelianStabilityFunction A} {E : A} :
    IsZSemistable Z E ↔ ¬ IsZero E ∧ ∀ ⦃Q : A⦄ (p : E ⟶ Q) [Epi p], ¬ IsZero Q →
      (Z.charge (AbelianK0.of E)).bridgelandPhase ≤
        (Z.charge (AbelianK0.of Q)).bridgelandPhase := by
  rw [isZSemistable_iff]
  refine and_congr_right fun _ ↦ ⟨fun hsub Q p _ hQ ↦ ?_, fun hquot F i _ hF ↦ ?_⟩
  · by_cases hK : IsZero (kernel p)
    · have : Mono p := Preadditive.mono_of_kernel_zero (hK.eq_of_src (kernel.ι p) 0)
      have : IsIso p := isIso_of_mono_of_epi p; rw [AbelianK0.of_congr (asIso p)]
    · have hle := hsub (kernel.ι p) hK; rw [AbelianK0.of_eq_of_kernel_add p, map_add] at hle ⊢
      exact (Complex.bridgelandPhase_add_le_iff (Z.charge_mem_upperHalfPlane hK)
        (Z.charge_mem_upperHalfPlane hQ)).mpr ((Complex.bridgelandPhase_le_add_iff
          (Z.charge_mem_upperHalfPlane hK) (Z.charge_mem_upperHalfPlane hQ)).mp hle)
  · by_cases hQ : IsZero (cokernel i)
    · have : Epi i := Preadditive.epi_of_cokernel_zero (hQ.eq_of_tgt (cokernel.π i) 0)
      have : IsIso i := isIso_of_mono_of_epi i; rw [AbelianK0.of_congr (asIso i)]
    · have hle := hquot (cokernel.π i) hQ; rw [AbelianK0.of_eq_add_of_cokernel i, map_add] at hle ⊢
      exact (Complex.bridgelandPhase_le_add_iff (Z.charge_mem_upperHalfPlane hF)
        (Z.charge_mem_upperHalfPlane hQ)).mpr ((Complex.bridgelandPhase_add_le_iff
          (Z.charge_mem_upperHalfPlane hF) (Z.charge_mem_upperHalfPlane hQ)).mp hle)

/-- Epimorphism characterization of `Z`-stability. -/
theorem isZStable_iff_epi {Z : AbelianStabilityFunction A} {E : A} :
    IsZStable Z E ↔ ¬ IsZero E ∧ ∀ ⦃Q : A⦄ (p : E ⟶ Q) [Epi p], ¬ IsZero Q → ¬ IsIso p →
      (Z.charge (AbelianK0.of E)).bridgelandPhase <
        (Z.charge (AbelianK0.of Q)).bridgelandPhase := by
  rw [isZStable_iff]
  refine and_congr_right fun _ ↦ ⟨fun hsub Q p _ hQ hp ↦ ?_, fun hquot F i _ hF hi ↦ ?_⟩
  · have hK : ¬ IsZero (kernel p) := fun hZ ↦ hp (@isIso_of_mono_of_epi _ _ _ _ _ p
      (Preadditive.mono_of_kernel_zero (hZ.eq_of_src (kernel.ι p) 0)) inferInstance)
    have hKiso : ¬ IsIso (kernel.ι p) := fun _ ↦
      hQ ((IsZero.iff_id_eq_zero Q).mpr ((cancel_epi p).mp (by simp [eq_zero_of_epi_kernel p])))
    have hlt := hsub (kernel.ι p) hK hKiso; rw [AbelianK0.of_eq_of_kernel_add p, map_add] at hlt ⊢
    exact (Complex.bridgelandPhase_add_lt_iff (Z.charge_mem_upperHalfPlane hK)
      (Z.charge_mem_upperHalfPlane hQ)).mpr ((Complex.bridgelandPhase_lt_add_iff
        (Z.charge_mem_upperHalfPlane hK) (Z.charge_mem_upperHalfPlane hQ)).mp hlt)
  · have hQ : ¬ IsZero (cokernel i) := fun hZ ↦ hi (@isIso_of_mono_of_epi _ _ _ _ _ i inferInstance
      (Preadditive.epi_of_cokernel_zero (hZ.eq_of_tgt (cokernel.π i) 0)))
    have hQiso : ¬ IsIso (cokernel.π i) := fun _ ↦
      hF ((IsZero.iff_id_eq_zero F).mpr ((cancel_mono i).mp (by simp [eq_zero_of_mono_cokernel i])))
    have hlt := hquot (cokernel.π i) hQ hQiso
    rw [AbelianK0.of_eq_add_of_cokernel i, map_add] at hlt ⊢
    exact (Complex.bridgelandPhase_lt_add_iff (Z.charge_mem_upperHalfPlane hF)
      (Z.charge_mem_upperHalfPlane hQ)).mpr ((Complex.bridgelandPhase_add_lt_iff
        (Z.charge_mem_upperHalfPlane hF) (Z.charge_mem_upperHalfPlane hQ)).mp hlt)

/-- Phase Hom-vanishing: if `φ(Z([Y])) < φ(Z([X]))`, every morphism `f : X ⟶ Y` vanishes. -/
theorem IsZSemistable.hom_eq_zero {Z : AbelianStabilityFunction A} {X Y : A}
    (hX : IsZSemistable Z X) (hY : IsZSemistable Z Y)
    (hφ : (Z.charge (AbelianK0.of Y)).bridgelandPhase <
      (Z.charge (AbelianK0.of X)).bridgelandPhase) (f : X ⟶ Y) : f = 0 := by
  by_contra hf
  have hI : ¬ IsZero (Limits.image f) := fun h0 ↦
    hf (by rw [← Limits.image.fac f, h0.eq_of_src (Limits.image.ι f) 0, comp_zero])
  linarith [(isZSemistable_iff_epi.mp hX).2 (Limits.factorThruImage f) hI,
    (isZSemistable_iff.mp hY).2 (Limits.image.ι f) hI]

/-- Equal-phase Schur rigidity for `Z`-stable objects: nonzero morphisms are isomorphisms. -/
theorem IsZStable.isIso_of_ne_zero {Z : AbelianStabilityFunction A} {X Y : A} (hX : IsZStable Z X)
    (hY : IsZStable Z Y) (hφ : (Z.charge (AbelianK0.of X)).bridgelandPhase =
      (Z.charge (AbelianK0.of Y)).bridgelandPhase) {f : X ⟶ Y} (hf : f ≠ 0) : IsIso f := by
  have hI : ¬ IsZero (Limits.image f) := fun h0 ↦
    hf (by rw [← Limits.image.fac f, h0.eq_of_src (Limits.image.ι f) 0, comp_zero])
  have hXI := (isZSemistable_iff_epi.mp hX.isZSemistable).2 (Limits.factorThruImage f) hI
  have hIY := (isZSemistable_iff.mp hY.isZSemistable).2 (Limits.image.ι f) hI
  have : IsIso (Limits.factorThruImage f) := by
    by_contra hne; linarith [(isZStable_iff_epi.mp hX).2 (Limits.factorThruImage f) hI hne]
  have : IsIso (Limits.image.ι f) := by
    by_contra hnm; linarith [(isZStable_iff.mp hY).2 (Limits.image.ι f) hI hnm]
  rw [← Limits.image.fac f]; exact IsIso.comp_isIso

/-- An abelian Harder–Narasimhan chain of `E : A` with respect to `Z`. -/
structure AbelianHarderNarasimhanChain (Z : AbelianStabilityFunction A) (E : A) where
  /-- Number of semistable graded factors in the chain. -/
  length : ℕ
  /-- Filtration subobjects `E₀, E₁, …, E_length`. -/
  obj : Fin (length + 1) → A
  /-- Semistable graded quotients `A₀, …, A_{length - 1}`. -/
  grade : Fin length → A
  /-- The initial filtration object `obj 0` is zero. -/
  isZero_zero : IsZero (obj 0)
  /-- Chosen isomorphism `obj (Fin.last length) ≅ E`. -/
  isoLast : obj (Fin.last length) ≅ E
  /-- Inclusion morphism `obj i.castSucc ⟶ obj i.succ`. -/
  mor₁ (i : Fin length) : obj i.castSucc ⟶ obj i.succ
  /-- Quotient morphism `obj i.succ ⟶ grade i`. -/
  mor₂ (i : Fin length) : obj i.succ ⟶ grade i
  /-- Vanishing composition `mor₁ i ≫ mor₂ i = 0`. -/
  zero_comp_step (i : Fin length) : mor₁ i ≫ mor₂ i = 0
  /-- Each step `0 → obj i.castSucc → obj i.succ → grade i → 0` is short exact. -/
  shortExact (i : Fin length) : (ShortComplex.mk (mor₁ i) (mor₂ i) (zero_comp_step i)).ShortExact
  /-- Each graded factor `grade i` is `Z`-semistable. -/
  grade_semistable (i : Fin length) : IsZSemistable Z (grade i)
  /-- The Bridgeland phases `φ(Z([grade i]))` strictly decrease with `i`. -/
  phase_strictAnti :
    StrictAnti fun i : Fin length ↦ (Z.charge (AbelianK0.of (grade i))).bridgelandPhase

namespace AbelianHarderNarasimhanChain
omit [EssentiallySmall.{w} A] in
private lemma zero_step_shortExact (X : A) :
    (ShortComplex.mk (0 : (0 : A) ⟶ X) (𝟙 X) zero_comp).ShortExact :=
  ShortComplex.Splitting.shortExact
    { r := 0, s := 𝟙 X, f_r := (Limits.isZero_zero A).eq_of_src _ _, s_g := id_comp _,
      id := by change (0 : X ⟶ 0) ≫ (0 : 0 ⟶ X) + 𝟙 X ≫ 𝟙 X = 𝟙 X; simp }

/-- Empty Harder–Narasimhan chain of a zero object `E : A`. -/
noncomputable def ofIsZero (Z : AbelianStabilityFunction A) {E : A} (hE : IsZero E) :
    AbelianHarderNarasimhanChain Z E :=
  { length := 0, obj := fun _ ↦ 0, grade := Fin.elim0, isZero_zero := Limits.isZero_zero A,
    isoLast := (Limits.isZero_zero A).iso hE, mor₁ := fun i ↦ Fin.elim0 i,
    mor₂ := fun i ↦ Fin.elim0 i, zero_comp_step := fun i ↦ Fin.elim0 i,
    shortExact := fun i ↦ Fin.elim0 i, grade_semistable := fun i ↦ Fin.elim0 i,
    phase_strictAnti := fun i ↦ Fin.elim0 i }

/-- Length-`1` Harder–Narasimhan chain of a `Z`-semistable object `E : A`. -/
noncomputable def single {Z : AbelianStabilityFunction A} {E : A} (hE : IsZSemistable Z E) :
    AbelianHarderNarasimhanChain Z E :=
  { length := 1, obj := ![0, E], grade := ![E], isZero_zero := Limits.isZero_zero A,
    isoLast := Iso.refl E, mor₁ := fun ⟨0, _⟩ ↦ 0, mor₂ := fun ⟨0, _⟩ ↦ 𝟙 E,
    zero_comp_step := fun ⟨0, _⟩ ↦ zero_comp, shortExact := fun ⟨0, _⟩ ↦ zero_step_shortExact E,
    grade_semistable := fun ⟨0, _⟩ ↦ hE, phase_strictAnti := fun _ _ hij ↦ by omega }

/-- Length-`2` Harder–Narasimhan chain from `0 → X₁ → E → X₃ → 0` with `φ(X₃) < φ(X₁)`. -/
noncomputable def twoStep {Z : AbelianStabilityFunction A} {X₁ E X₃ : A} {f : X₁ ⟶ E}
    {g : E ⟶ X₃} {h0 : f ≫ g = 0} (hSES : (ShortComplex.mk f g h0).ShortExact)
    (h₁ : IsZSemistable Z X₁) (h₃ : IsZSemistable Z X₃)
    (hφ : (Z.charge (AbelianK0.of X₃)).bridgelandPhase <
      (Z.charge (AbelianK0.of X₁)).bridgelandPhase) : AbelianHarderNarasimhanChain Z E where
  length := 2; obj := ![0, X₁, E]; grade := ![X₁, X₃]
  isZero_zero := Limits.isZero_zero A; isoLast := Iso.refl E
  mor₁ | ⟨0, _⟩ => 0 | ⟨1, _⟩ => f
  mor₂ | ⟨0, _⟩ => 𝟙 X₁ | ⟨1, _⟩ => g
  zero_comp_step | ⟨0, _⟩ => zero_comp | ⟨1, _⟩ => h0
  shortExact | ⟨0, _⟩ => zero_step_shortExact X₁ | ⟨1, _⟩ => hSES
  grade_semistable | ⟨0, _⟩ => h₁ | ⟨1, _⟩ => h₃
  phase_strictAnti i j hij := by fin_cases i <;> fin_cases j <;> simp [hφ] at hij ⊢

/-- Each graded factor of an abelian Harder–Narasimhan chain is nonzero. -/
theorem not_isZero_grade {Z : AbelianStabilityFunction A} {E : A}
    (C : AbelianHarderNarasimhanChain Z E) (i : Fin C.length) : ¬ IsZero (C.grade i) :=
  (isZSemistable_iff.mp (C.grade_semistable i)).1

private lemma exists_mono_from_first {Z : AbelianStabilityFunction A} {E : A}
    (C : AbelianHarderNarasimhanChain Z E) (hm : 0 < C.length) :
    ∃ ι : C.grade ⟨0, hm⟩ ⟶ E, Mono ι ∧ ι ≠ 0 := by
  have : IsIso (C.mor₂ ⟨0, hm⟩) := (C.shortExact ⟨0, hm⟩).isIso_g_iff.mpr C.isZero_zero
  let e₀ : C.grade ⟨0, hm⟩ ≅ C.obj ⟨1, Nat.succ_lt_succ hm⟩ := (asIso (C.mor₂ ⟨0, hm⟩)).symm
  have hstep : ∀ (k : ℕ) (hk : k ≤ C.length), 1 ≤ k →
      ∃ ι : C.grade ⟨0, hm⟩ ⟶ C.obj ⟨k, Nat.lt_succ_of_le hk⟩, Mono ι := by
    intro k; induction k with
    | zero => intro _ hk1; omega
    | succ k ih =>
      intro hk hk1; rcases eq_or_lt_of_le hk1 with _ | _
      · obtain rfl : k = 0 := by omega
        exact ⟨e₀.hom, inferInstance⟩
      · obtain ⟨ι', _⟩ := ih (Nat.le_of_succ_le hk) (by omega)
        have := (C.shortExact ⟨k, hk⟩).mono_f; exact ⟨ι' ≫ C.mor₁ ⟨k, hk⟩, mono_comp _ _⟩
  obtain ⟨ι₁, _⟩ := hstep C.length le_rfl hm
  refine ⟨ι₁ ≫ C.isoLast.hom, mono_comp _ _, fun h0 ↦ C.not_isZero_grade ⟨0, hm⟩ ?_⟩
  exact (IsZero.iff_id_eq_zero _).mpr
    ((@cancel_mono _ _ _ _ _ (ι₁ ≫ C.isoLast.hom) (mono_comp _ _) _ _).mp (by simp [h0]))

private lemma exists_epi_to_last {Z : AbelianStabilityFunction A} {E : A}
    (C : AbelianHarderNarasimhanChain Z E) (hm : 0 < C.length) :
    ∃ π : E ⟶ C.grade ⟨C.length - 1, Nat.sub_lt hm zero_lt_one⟩, Epi π ∧ π ≠ 0 := by
  let lastIdx : Fin C.length := ⟨C.length - 1, Nat.sub_lt hm zero_lt_one⟩
  have hsucc : C.obj (Fin.last C.length) = C.obj lastIdx.succ :=
    congr_arg C.obj (Fin.ext (by dsimp [lastIdx]; omega))
  have := (C.shortExact lastIdx).epi_g
  let π : E ⟶ C.grade lastIdx := C.isoLast.inv ≫ eqToHom hsucc ≫ C.mor₂ lastIdx
  refine ⟨π, epi_comp _ _, fun h0 ↦ C.not_isZero_grade lastIdx ?_⟩
  exact (IsZero.iff_id_eq_zero _).mpr
    ((@cancel_epi _ _ _ _ _ π (epi_comp _ _) _ _).mp (by simp [h0]))

/-- An abelian Harder–Narasimhan chain of `E` has positive length if and only if `¬ IsZero E`. -/
theorem chain_length_pos_iff {Z : AbelianStabilityFunction A} {E : A}
    (C : AbelianHarderNarasimhanChain Z E) : 0 < C.length ↔ ¬ IsZero E :=
  ⟨fun hm hE ↦ let ⟨ι, _, hι⟩ := C.exists_mono_from_first hm; hι (hE.eq_of_tgt ι 0),
    fun hE ↦ Nat.pos_of_ne_zero fun h0 ↦
      hE (((Fin.ext h0 : Fin.last C.length = 0) ▸ C.isZero_zero).of_iso C.isoLast.symm)⟩

private lemma hom_eq_zero_of_semistable_gt_chain {Z : AbelianStabilityFunction A} {X E : A}
    (hX : IsZSemistable Z X) (C : AbelianHarderNarasimhanChain Z E)
    (hgt : ∀ j : Fin C.length, (Z.charge (AbelianK0.of (C.grade j))).bridgelandPhase <
      (Z.charge (AbelianK0.of X)).bridgelandPhase) (f : X ⟶ E) : f = 0 := by
  suffices ∀ (k : ℕ) (hk : k ≤ C.length) (g : X ⟶ C.obj ⟨k, Nat.lt_succ_of_le hk⟩), g = 0 by
    rw [← cancel_mono C.isoLast.inv, zero_comp]; exact this C.length le_rfl (f ≫ C.isoLast.inv)
  intro k; induction k with
  | zero => intro _ g; exact C.isZero_zero.eq_of_tgt g 0
  | succ k ih =>
    intro hk g; let idx : Fin C.length := ⟨k, hk⟩
    have hg₂ := hX.hom_eq_zero (C.grade_semistable idx) (hgt idx) (g ≫ C.mor₂ idx)
    let fk := (C.shortExact idx).fIsKernel; let l := fk.lift (KernelFork.ofι g hg₂)
    have hg' : l ≫ C.mor₁ idx = g := fk.fac (KernelFork.ofι g hg₂) WalkingParallelPair.zero
    rw [← hg', ih (Nat.le_of_succ_le hk) l, zero_comp]

private lemma hom_eq_zero_of_chain_gt_semistable {Z : AbelianStabilityFunction A} {E Y : A}
    (C : AbelianHarderNarasimhanChain Z E) (hY : IsZSemistable Z Y)
    (hgt : ∀ i : Fin C.length, (Z.charge (AbelianK0.of Y)).bridgelandPhase <
      (Z.charge (AbelianK0.of (C.grade i))).bridgelandPhase) (f : E ⟶ Y) : f = 0 := by
  suffices ∀ (k : ℕ) (hk : k ≤ C.length) (g : C.obj ⟨k, Nat.lt_succ_of_le hk⟩ ⟶ Y), g = 0 by
    rw [← cancel_epi C.isoLast.hom, comp_zero]; exact this C.length le_rfl (C.isoLast.hom ≫ f)
  intro k; induction k with
  | zero => intro _ g; exact C.isZero_zero.eq_of_src g 0
  | succ k ih =>
    intro hk g; let idx : Fin C.length := ⟨k, hk⟩
    have hg₁ := ih (Nat.le_of_succ_le hk) (C.mor₁ idx ≫ g)
    let ck := (C.shortExact idx).gIsCokernel; let d := ck.desc (CokernelCofork.ofπ g hg₁)
    have hg' : C.mor₂ idx ≫ d = g := ck.fac (CokernelCofork.ofπ g hg₁) WalkingParallelPair.one
    rw [← hg', (C.grade_semistable idx).hom_eq_zero hY (hgt idx) d, comp_zero]
end AbelianHarderNarasimhanChain

namespace AbelianStabilityFunction
/-- `Z` has the Harder–Narasimhan property if every object admits a Harder–Narasimhan chain. -/
def HasHarderNarasimhan (Z : AbelianStabilityFunction A) : Prop :=
  ∀ E : A, Nonempty (AbelianHarderNarasimhanChain Z E)

/-- Definitional expansion of `AbelianStabilityFunction.HasHarderNarasimhan`. -/
theorem hasHarderNarasimhan_def (Z : AbelianStabilityFunction A) :
    Z.HasHarderNarasimhan = ∀ E : A, Nonempty (AbelianHarderNarasimhanChain Z E) := (rfl)

/-- Characterization of `AbelianStabilityFunction.HasHarderNarasimhan`. -/
@[grind =] theorem hasHarderNarasimhan_iff {Z : AbelianStabilityFunction A} :
    Z.HasHarderNarasimhan ↔ ∀ E : A, Nonempty (AbelianHarderNarasimhanChain Z E) := Iff.rfl

/-- Uniqueness of the initial (maximal) Harder–Narasimhan phase of a nonzero object `E : A`. -/
theorem abelianTopPhase_eq (Z : AbelianStabilityFunction A) {E : A}
    (C₁ C₂ : AbelianHarderNarasimhanChain Z E) (hE : ¬ IsZero E) :
    (Z.charge (AbelianK0.of (C₁.grade ⟨0, C₁.chain_length_pos_iff.mpr hE⟩))).bridgelandPhase =
      (Z.charge (AbelianK0.of (C₂.grade ⟨0, C₂.chain_length_pos_iff.mpr hE⟩))).bridgelandPhase := by
  have hle : ∀ C C' : AbelianHarderNarasimhanChain Z E,
      (Z.charge (AbelianK0.of (C.grade ⟨0, C.chain_length_pos_iff.mpr hE⟩))).bridgelandPhase ≤
      (Z.charge (AbelianK0.of (C'.grade ⟨0, C'.chain_length_pos_iff.mpr hE⟩))).bridgelandPhase :=
    fun C C' ↦ by
      let hm := C.chain_length_pos_iff.mpr hE; by_contra hlt; push Not at hlt
      obtain ⟨ι, _, hι⟩ := C.exists_mono_from_first hm
      exact hι (C'.hom_eq_zero_of_semistable_gt_chain (C.grade_semistable ⟨0, hm⟩) (fun j ↦
        (C'.phase_strictAnti.antitone (Fin.mk_le_mk.mpr (Nat.zero_le j.1))).trans_lt hlt) ι)
  exact le_antisymm (hle C₁ C₂) (hle C₂ C₁)

/-- Uniqueness of the terminal (minimal) Harder–Narasimhan phase of a nonzero object `E : A`. -/
theorem abelianBotPhase_eq (Z : AbelianStabilityFunction A) {E : A}
    (C₁ C₂ : AbelianHarderNarasimhanChain Z E) (hE : ¬ IsZero E) :
    (Z.charge (AbelianK0.of (C₁.grade
      ⟨C₁.length - 1, Nat.sub_lt (C₁.chain_length_pos_iff.mpr hE) zero_lt_one⟩))).bridgelandPhase =
    (Z.charge (AbelianK0.of (C₂.grade
      ⟨C₂.length - 1, Nat.sub_lt (C₂.chain_length_pos_iff.mpr hE) zero_lt_one⟩))).bridgelandPhase :=
  by
  have hle : ∀ C C' : AbelianHarderNarasimhanChain Z E,
      (Z.charge (AbelianK0.of (C'.grade
        ⟨C'.length - 1, Nat.sub_lt (C'.chain_length_pos_iff.mpr hE) zero_lt_one⟩))).bridgelandPhase
      ≤ (Z.charge (AbelianK0.of (C.grade
        ⟨C.length - 1, Nat.sub_lt (C.chain_length_pos_iff.mpr hE) zero_lt_one⟩))).bridgelandPhase :=
    fun C C' ↦ by
      let hm := C.chain_length_pos_iff.mpr hE; by_contra hlt; push Not at hlt
      obtain ⟨π, _, hπ⟩ := C.exists_epi_to_last hm
      exact hπ (C'.hom_eq_zero_of_chain_gt_semistable
        (C.grade_semistable ⟨C.length - 1, Nat.sub_lt hm zero_lt_one⟩)
        (fun j ↦ hlt.trans_le
          (C'.phase_strictAnti.antitone (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt j.2)))) π)
  exact le_antisymm (hle C₂ C₁) (hle C₁ C₂)

/-- Canonical maximal (initial) Harder–Narasimhan phase `φ⁺_Z(E)` of a nonzero object `E : A`. -/
noncomputable def topPhase (Z : AbelianStabilityFunction A) (hHN : Z.HasHarderNarasimhan)
    (E : A) (hE : ¬ IsZero E) : ℝ :=
  let C := (hHN E).some
  (Z.charge (AbelianK0.of (C.grade ⟨0, C.chain_length_pos_iff.mpr hE⟩))).bridgelandPhase

/-- Canonical minimal (terminal) Harder–Narasimhan phase `φ⁻_Z(E)` of a nonzero object `E : A`. -/
noncomputable def botPhase (Z : AbelianStabilityFunction A) (hHN : Z.HasHarderNarasimhan)
    (E : A) (hE : ¬ IsZero E) : ℝ :=
  let C := (hHN E).some
  (Z.charge (AbelianK0.of (C.grade
    ⟨C.length - 1, Nat.sub_lt (C.chain_length_pos_iff.mpr hE) zero_lt_one⟩))).bridgelandPhase

/-- `Z.topPhase hHN E hE` agrees with the initial phase of any Harder–Narasimhan chain of `E`. -/
theorem topPhase_eq_chain_phase (Z : AbelianStabilityFunction A) (hHN : Z.HasHarderNarasimhan)
    {E : A} (hE : ¬ IsZero E) (C : AbelianHarderNarasimhanChain Z E) :
    Z.topPhase hHN E hE =
      (Z.charge (AbelianK0.of (C.grade ⟨0, C.chain_length_pos_iff.mpr hE⟩))).bridgelandPhase :=
  Z.abelianTopPhase_eq (hHN E).some C hE

/-- `Z.botPhase hHN E hE` agrees with the terminal phase of any Harder–Narasimhan chain of `E`. -/
theorem botPhase_eq_chain_phase (Z : AbelianStabilityFunction A) (hHN : Z.HasHarderNarasimhan)
    {E : A} (hE : ¬ IsZero E) (C : AbelianHarderNarasimhanChain Z E) :
    Z.botPhase hHN E hE = (Z.charge (AbelianK0.of (C.grade
      ⟨C.length - 1, Nat.sub_lt (C.chain_length_pos_iff.mpr hE) zero_lt_one⟩))).bridgelandPhase :=
  Z.abelianBotPhase_eq (hHN E).some C hE

/-- For every nonzero object `E : A`, `Z.botPhase hHN E hE ≤ Z.topPhase hHN E hE`. -/
theorem botPhase_le_topPhase (Z : AbelianStabilityFunction A) (hHN : Z.HasHarderNarasimhan)
    (E : A) (hE : ¬ IsZero E) : Z.botPhase hHN E hE ≤ Z.topPhase hHN E hE :=
  (hHN E).some.phase_strictAnti.antitone (Fin.mk_le_mk.mpr (Nat.zero_le _))
end AbelianStabilityFunction
end AbelianPhaseCalculus

/-! ### Grothendieck group isomorphism for bounded `t`-structures -/

namespace Triangulated.TStructure
section HeartK0Equiv
variable {D : Type u} [Category.{v} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [IsTriangulated D] (t : TStructure D)

private lemma isZero_heartCohomology_outside_Icc (X : D) (a b : ℤ) (ha : t.IsGE X a)
    (hb : t.IsLE X b) {n : ℤ} (hn : n ∉ Finset.Icc a b) :
    IsZero ((t.heartCohomology n).obj X) := by
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hn; rcases hn with hlt | hgt
  · have : t.IsGE (X⟦n⟧) (a - n) := t.isGE_shift X a n (a - n) (by lia)
    have : t.IsGE (X⟦n⟧) 1 := t.isGE_of_ge (X⟦n⟧) 1 (a - n) (by lia)
    exact t.isZero_heartCohomology₀_obj_of_isGE (X⟦n⟧)
  · have : t.IsLE (X⟦n⟧) (b - n) := t.isLE_shift X b n (b - n) (by lia)
    have : t.IsLE (X⟦n⟧) (-1) := t.isLE_of_le (X⟦n⟧) (b - n) (-1) (by lia)
    exact t.isZero_heartCohomology₀_obj_of_isLE (X⟦n⟧)

private lemma exists_finset_isZero_heartCohomology [t.IsBounded] (X : D) :
    ∃ s : Finset ℤ, ∀ n ∉ s, IsZero ((t.heartCohomology n).obj X) :=
  let ⟨a, b, ha, hb⟩ := t.exists_isGE_and_isLE X
  ⟨Finset.Icc a b, fun _ hn ↦ isZero_heartCohomology_outside_Icc t X a b ha hb hn⟩

/-- Canonical isomorphism identifying `(t.truncGE b).obj X` (`[t.IsLE X b]`)
with `(ι_t(H^b_t(τ_{≥ b} X)))⟦-b⟧`. -/
noncomputable def truncGEIsoHeartShift (X : D) (b : ℤ) [t.IsLE X b] :
    (t.truncGE b).obj X ≅
      (t.heart.ι.obj ((t.heartCohomology b).obj ((t.truncGE b).obj X)))⟦-b⟧ := by
  have : t.IsGE (((t.truncGE b).obj X)⟦b⟧) 0 := t.isGE_shift _ b b 0 (by lia)
  have hH : t.heart (((t.truncGE b).obj X)⟦b⟧) :=
    (t.mem_heart_iff _).mpr ⟨t.isLE_shift _ b b 0 (by lia), inferInstance⟩
  exact (shiftEquiv D b).unitIso.app _ ≪≫
    (shiftFunctor D (-b)).mapIso (t.heart.ι.mapIso (t.ιCompHeartCohomology₀Iso.symm.app ⟨_, hH⟩))

variable [EssentiallySmall.{w} D]
/-- Every short exact sequence in `t.heart.FullSubcategory` gives `[ι X₂] = [ι X₁] + [ι X₃]`. -/
theorem of_heart_shortExact {S : ShortComplex t.heart.FullSubcategory} (hS : S.ShortExact) :
    (TriangulatedK0.of (t.heart.ι.obj S.X₂) : TriangulatedK0 D) =
      TriangulatedK0.of (t.heart.ι.obj S.X₁) + TriangulatedK0.of (t.heart.ι.obj S.X₃) :=
  let ⟨_, hT⟩ := (t.heart_shortExact_iff_exists_distTriang S).mp hS
  TriangulatedK0.of_distTriang hT

/-- Canonical group homomorphism `K₀(t.heart) →+ K₀(D)` sending `[A] ↦ [ι_t(A)]`. -/
noncomputable def heartToTriangulatedK0 : AbelianK0 t.heart.FullSubcategory →+ TriangulatedK0 D :=
  AbelianK0.lift
    { obj := fun A ↦ TriangulatedK0.of (t.heart.ι.obj A)
      map_shortExact := fun _ hS ↦ t.of_heart_shortExact hS }

/-- Evaluation of `t.heartToTriangulatedK0` on a heart object class `AbelianK0.of A`. -/
@[simp, grind =] theorem heartToTriangulatedK0_of (A : t.heart.FullSubcategory) :
    t.heartToTriangulatedK0 (AbelianK0.of A) = TriangulatedK0.of A.obj :=
  AbelianK0.lift_of _ A

private lemma sum_negOnePow_of_heartCohomology_eq_of_isZero (X : D) {s s' : Finset ℤ}
    (hs : ∀ n ∉ s, IsZero ((t.heartCohomology n).obj X))
    (hs' : ∀ n ∉ s', IsZero ((t.heartCohomology n).obj X)) :
    ∑ n ∈ s, (n.negOnePow : ℤ) •
        (AbelianK0.of ((t.heartCohomology n).obj X) : AbelianK0 t.heart.FullSubcategory) =
      ∑ n ∈ s', (n.negOnePow : ℤ) • AbelianK0.of ((t.heartCohomology n).obj X) := by
  simpa only [TauCeti.finiteEulerSum_def] using TauCeti.finiteEulerSum_eq_of_eq_zero
    (fun n ↦ (AbelianK0.of ((t.heartCohomology n).obj X) : _))
    (fun n _ hn ↦ AbelianK0.of_eq_zero_of_isZero (hs n hn))
    (fun n _ hn ↦ AbelianK0.of_eq_zero_of_isZero (hs' n hn))

/-- Additivity of the alternating `t`-cohomology Euler characteristic on distinguished triangles. -/
theorem sum_negOnePow_of_heartCohomology_of_distTriang {T : Triangle D} (hT : T ∈ distTriang D)
    {s : Finset ℤ} (h₁ : ∀ n ∉ s, IsZero ((t.heartCohomology n).obj T.obj₁))
    (h₃ : ∀ n ∉ s, IsZero ((t.heartCohomology n).obj T.obj₃)) :
    ∑ n ∈ s, (n.negOnePow : ℤ) •
        (AbelianK0.of ((t.heartCohomology n).obj T.obj₂) : AbelianK0 t.heart.FullSubcategory) =
      ∑ n ∈ s, (n.negOnePow : ℤ) • AbelianK0.of ((t.heartCohomology n).obj T.obj₁) +
        ∑ n ∈ s, (n.negOnePow : ℤ) • AbelianK0.of ((t.heartCohomology n).obj T.obj₃) := by
  have hEx : ∀ {S : ShortComplex t.heart.FullSubcategory}, S.Exact →
      (AbelianK0.of (kernel S.g) : AbelianK0 t.heart.FullSubcategory) +
        AbelianK0.of (kernel S.f) = AbelianK0.of S.X₁ := fun hS ↦ by
    rw [AbelianK0.of_kernel_add_of_kernel,
      AbelianK0.of_eq_zero_of_isZero (ShortComplex.exact_iff_isZero_homology _ |>.mp hS), zero_add]
  have h₂ : ∀ n ∉ s, IsZero ((t.heartCohomology n).obj T.obj₂) := fun n hn ↦
    (t.heartCohomology_exact₂ T hT n).isZero_of_both_isZero (h₁ n hn) (h₃ n hn)
  obtain ⟨M, hM⟩ := s.bddBelow; obtain ⟨N, hN⟩ := s.bddAbove
  have hI : ∀ n ∉ Finset.Icc (M - 1) (max N (M - 1)), n ∉ s := fun n hn h ↦ hn <|
    Finset.mem_Icc.mpr ⟨by linarith [hM h], le_max_of_le_left (hN h)⟩
  have hk : ∀ n ∉ s, IsZero (kernel ((t.heartCohomology n).map T.mor₁)) := fun n hn ↦
    IsZero.of_mono (kernel.ι _) (h₁ n hn)
  rw [sum_negOnePow_of_heartCohomology_eq_of_isZero t T.obj₁ h₁ fun n hn ↦ h₁ n (hI n hn),
    sum_negOnePow_of_heartCohomology_eq_of_isZero t T.obj₂ h₂ fun n hn ↦ h₂ n (hI n hn),
    sum_negOnePow_of_heartCohomology_eq_of_isZero t T.obj₃ h₃ fun n hn ↦ h₃ n (hI n hn),
    ← Finset.sum_add_distrib]
  have key : ∀ n : ℤ,
      (n.negOnePow : ℤ) • (AbelianK0.of ((t.heartCohomology n).obj T.obj₁) : _) +
        (n.negOnePow : ℤ) • AbelianK0.of ((t.heartCohomology n).obj T.obj₃) =
      (n.negOnePow : ℤ) • AbelianK0.of ((t.heartCohomology n).obj T.obj₂) +
        (n.negOnePow : ℤ) • (AbelianK0.of (kernel ((t.heartCohomology n).map T.mor₁)) +
          AbelianK0.of (kernel ((t.heartCohomology (n + 1)).map T.mor₁))) := fun n ↦ by
    have e₁ := hEx (t.heartCohomology_exact₂ T hT n)
    have e₂ := hEx (t.heartCohomology_exact₃ T hT n (n + 1) rfl)
    have e₃ := hEx (t.heartCohomology_exact₁ T hT n (n + 1) rfl)
    change _ + _ = AbelianK0.of ((t.heartCohomology n).obj T.obj₁) at e₁
    change _ + _ = AbelianK0.of ((t.heartCohomology n).obj T.obj₂) at e₂
    change _ + _ = AbelianK0.of ((t.heartCohomology n).obj T.obj₃) at e₃
    rw [← smul_add, ← smul_add, ← e₁, ← e₂, ← e₃]; congr 1; abel
  rw [Finset.sum_congr rfl fun n _ ↦ key n, Finset.sum_add_distrib]; simp_rw [smul_add]
  rw [TauCeti.sum_Icc_negOnePow_smul_add
      (fun n ↦ AbelianK0.of (kernel ((t.heartCohomology n).map T.mor₁))) _ _ (by omega),
    AbelianK0.of_eq_zero_of_isZero (hk _ fun h ↦ by linarith [hM h]),
    AbelianK0.of_eq_zero_of_isZero (hk _ fun h ↦ by linarith [hN h, le_max_left N (M - 1)])]; simp

variable [t.IsBounded]
private noncomputable def heartCohomologyEulerChar :
    TriangulatedK0.AdditiveInvariant D (AbelianK0 t.heart.FullSubcategory) where
  obj X := ∑ n ∈ (exists_finset_isZero_heartCohomology t X).choose,
    (n.negOnePow : ℤ) • AbelianK0.of ((t.heartCohomology n).obj X)
  map_distTriang T hT := by
    obtain ⟨s₁, hs₁⟩ := exists_finset_isZero_heartCohomology t T.obj₁
    obtain ⟨s₂, hs₂⟩ := exists_finset_isZero_heartCohomology t T.obj₂
    obtain ⟨s₃, hs₃⟩ := exists_finset_isZero_heartCohomology t T.obj₃
    let s := s₁ ∪ s₂ ∪ s₃
    have h₁ : ∀ n ∉ s, _ := fun n hn ↦ hs₁ n fun hm ↦ hn (by grind)
    have h₂ : ∀ n ∉ s, _ := fun n hn ↦ hs₂ n fun hm ↦ hn (by grind)
    have h₃ : ∀ n ∉ s, _ := fun n hn ↦ hs₃ n fun hm ↦ hn (by grind)
    rw [sum_negOnePow_of_heartCohomology_eq_of_isZero t T.obj₁
        (exists_finset_isZero_heartCohomology t T.obj₁).choose_spec h₁,
      sum_negOnePow_of_heartCohomology_eq_of_isZero t T.obj₂
        (exists_finset_isZero_heartCohomology t T.obj₂).choose_spec h₂,
      sum_negOnePow_of_heartCohomology_eq_of_isZero t T.obj₃
        (exists_finset_isZero_heartCohomology t T.obj₃).choose_spec h₃]
    exact t.sum_negOnePow_of_heartCohomology_of_distTriang hT h₁ h₃

/-- Alternating `t`-cohomology Euler characteristic homomorphism `K₀(D) →+ K₀(t.heart)`. -/
noncomputable def triangulatedToHeartK0 : TriangulatedK0 D →+ AbelianK0 t.heart.FullSubcategory :=
  TriangulatedK0.lift (heartCohomologyEulerChar t)

/-- On any finite support `s`, `triangulatedToHeartK0 [X] = ∑ n ∈ s, (-1)^n [H^n_t X]`. -/
theorem triangulatedToHeartK0_of (X : D) {s : Finset ℤ}
    (hs : ∀ n ∉ s, IsZero ((t.heartCohomology n).obj X)) :
    t.triangulatedToHeartK0 (TriangulatedK0.of X) =
      ∑ n ∈ s, (n.negOnePow : ℤ) • AbelianK0.of ((t.heartCohomology n).obj X) := by
  rw [triangulatedToHeartK0, TriangulatedK0.lift_of]
  exact sum_negOnePow_of_heartCohomology_eq_of_isZero t X
    (exists_finset_isZero_heartCohomology t X).choose_spec hs

/-- Evaluation of `t.triangulatedToHeartK0` on the class of a heart object `A.obj`. -/
@[simp, grind =] theorem triangulatedToHeartK0_of_ι (A : t.heart.FullSubcategory) :
    t.triangulatedToHeartK0 (TriangulatedK0.of A.obj) = AbelianK0.of A := by
  obtain ⟨hle, hge⟩ := (t.mem_heart_iff A.obj).mp A.2
  rw [t.triangulatedToHeartK0_of A.obj (s := {0}) (fun n hn ↦
    isZero_heartCohomology_outside_Icc t A.obj 0 0 hge hle
      (by simp [Finset.mem_singleton.not.mp hn])),
    Finset.sum_singleton, Int.negOnePow_zero, Units.val_one, one_smul]
  exact AbelianK0.of_congr (t.heartCohomology₀.mapIso
    ((shiftFunctorZero D ℤ).app (t.heart.ι.obj A)) ≪≫ t.ιCompHeartCohomology₀Iso.app A)

private lemma heartToTriangulatedK0_comp_triangulatedToHeartK0 :
    t.heartToTriangulatedK0.comp t.triangulatedToHeartK0 = AddMonoidHom.id (TriangulatedK0 D) := by
  refine TriangulatedK0.hom_ext fun X ↦ ?_
  suffices ∀ (k : ℕ) (Y : D) (a b : ℤ) [t.IsGE Y a] [t.IsLE Y b], (b + 1 - a).toNat ≤ k →
      t.heartToTriangulatedK0 (t.triangulatedToHeartK0 (TriangulatedK0.of Y)) =
        TriangulatedK0.of Y by
    obtain ⟨a, b, ha, hb⟩ := t.exists_isGE_and_isLE X
    simpa using @this (b + 1 - a).toNat X a b ha hb le_rfl
  intro k; induction k with
  | zero =>
    intro Y a b _ _ hk; simp [TriangulatedK0.of_eq_zero_of_isZero (t.isZero Y b a (by lia))]
  | succ k ih =>
    intro Y a b _ _ hk; by_cases hba : b < a
    · simp [TriangulatedK0.of_eq_zero_of_isZero (t.isZero Y b a hba)]
    · have hrel : (TriangulatedK0.of Y : TriangulatedK0 D) =
          TriangulatedK0.of ((t.truncLT b).obj Y) + TriangulatedK0.of ((t.truncGE b).obj Y) :=
        TriangulatedK0.of_distTriang (t.triangleLTGE_distinguished b Y)
      have hlt_eq := @ih ((t.truncLT b).obj Y) a (b - 1) inferInstance
        (t.isLE_truncLT_obj Y b (b - 1) (by lia)) (by omega)
      have hge_class : (TriangulatedK0.of ((t.truncGE b).obj Y) : TriangulatedK0 D) =
          ((-b).negOnePow : ℤ) • TriangulatedK0.of
            ((t.heartCohomology b).obj ((t.truncGE b).obj Y)).obj := by
        rw [TriangulatedK0.of_congr (truncGEIsoHeartShift t Y b), TriangulatedK0.of_shift]; rfl
      rw [hrel, map_add, map_add, hlt_eq, hge_class, map_zsmul, map_zsmul,
        triangulatedToHeartK0_of_ι, heartToTriangulatedK0_of]

/-- **Grothendieck Group Isomorphism for Bounded `t`-Structures**: `K₀(t.heart) ≃+ K₀(D)`. -/
noncomputable def heartK0Equiv : AbelianK0 t.heart.FullSubcategory ≃+ TriangulatedK0 D :=
  AddMonoidHom.toAddEquiv t.heartToTriangulatedK0 t.triangulatedToHeartK0
    (AbelianK0.hom_ext fun A ↦ by rw [AddMonoidHom.comp_apply, heartToTriangulatedK0_of,
      triangulatedToHeartK0_of_ι, AddMonoidHom.id_apply])
    (heartToTriangulatedK0_comp_triangulatedToHeartK0 t)

/-- The underlying additive homomorphism of `t.heartK0Equiv` is `t.heartToTriangulatedK0`. -/
@[simp, grind =] theorem heartK0Equiv_toAddMonoidHom :
    (t.heartK0Equiv : AbelianK0 t.heart.FullSubcategory →+ TriangulatedK0 D) =
      t.heartToTriangulatedK0 := by ext A; rfl

/-- The underlying additive homomorphism of `t.heartK0Equiv.symm` is `t.triangulatedToHeartK0`. -/
@[simp, grind =] theorem heartK0Equiv_symm_toAddMonoidHom :
    (t.heartK0Equiv.symm : TriangulatedK0 D →+ AbelianK0 t.heart.FullSubcategory) =
      t.triangulatedToHeartK0 := by ext X; rfl

/-- Evaluation of `t.heartK0Equiv` on a heart object class `AbelianK0.of A`. -/
@[simp, grind =] theorem heartK0Equiv_of (A : t.heart.FullSubcategory) :
    t.heartK0Equiv (AbelianK0.of A) = TriangulatedK0.of A.obj :=
  (DFunLike.congr_fun t.heartK0Equiv_toAddMonoidHom (AbelianK0.of A)).trans
    (t.heartToTriangulatedK0_of A)

/-- Evaluation of `t.heartK0Equiv.symm` on the class of a heart object `A.obj`. -/
@[simp, grind =] theorem heartK0Equiv_symm_of_ι (A : t.heart.FullSubcategory) :
    t.heartK0Equiv.symm (TriangulatedK0.of A.obj) = AbelianK0.of A :=
  t.triangulatedToHeartK0_of_ι A

/-- Evaluation of `t.heartK0Equiv.symm` on `[X]` over any finite cohomological support `s`. -/
theorem heartK0Equiv_symm_of (X : D) {s : Finset ℤ}
    (hs : ∀ n ∉ s, IsZero ((t.heartCohomology n).obj X)) :
    t.heartK0Equiv.symm (TriangulatedK0.of X) =
      ∑ n ∈ s, (n.negOnePow : ℤ) • AbelianK0.of ((t.heartCohomology n).obj X) :=
  t.triangulatedToHeartK0_of X hs

/-- In `TriangulatedK0 D`, `[X] = ∑ n ∈ s, (-1)^n [ι_t(H^n_t(X))]`. -/
theorem of_eq_sum_heartCohomology (X : D) {s : Finset ℤ}
    (hs : ∀ n ∉ s, IsZero ((t.heartCohomology n).obj X)) :
    (TriangulatedK0.of X : TriangulatedK0 D) = ∑ n ∈ s, (n.negOnePow : ℤ) •
      TriangulatedK0.of (t.heart.ι.obj ((t.heartCohomology n).obj X)) := by
  rw [← t.heartK0Equiv.apply_symm_apply (TriangulatedK0.of X), t.heartK0Equiv_symm_of X hs,
    map_sum]; simp
end HeartK0Equiv
end Triangulated.TStructure

end CategoryTheory
