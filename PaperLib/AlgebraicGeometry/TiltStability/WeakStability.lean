module

public import PaperLib.AlgebraicGeometry.Stability.BridgelandStability.HeartEquivalence

/-!
# Weak Bridgeland Stability Functions and the Weak Heart–Slicing Correspondence

Weak abelian stability functions, weak Bridgeland pre-stability conditions, the round-trip weak
heart–slicing correspondence on essentially small triangulated categories.

## Main declarations

- `Complex.MemWeakUpperHalfPlane`, `Complex.weakPhase`: weak upper half-plane and see-saw laws.
- `CategoryTheory.WeakAbelianStabilityFunction`, `CategoryTheory.IsWeakZSemistable`,
  `CategoryTheory.WeakAbelianHarderNarasimhanChain`, `HasHarderNarasimhan`: weak abelian stability.
- `CategoryTheory.Triangulated.WeakBridgelandPreStability`, `heartWeakStabilityFunction`,
  `TStructure.slicingOfHeartWeakStability`, `ofHeartWeakStability`: weak heart correspondence.
-/

public section
open scoped ENNReal
namespace Complex
/-! ### Weak upper half-plane and weak Bridgeland phase -/
/-- The weak upper half-plane `ℍ_w = {z ∈ ℂ | 0 < z.im ∨ (z.im = 0 ∧ z.re ≤ 0)} = ℍ ∪ {0}`. -/
def MemWeakUpperHalfPlane (z : ℂ) : Prop := 0 < z.im ∨ (z.im = 0 ∧ z.re ≤ 0)

theorem memWeakUpperHalfPlane_def (z : ℂ) :
    z.MemWeakUpperHalfPlane = (0 < z.im ∨ (z.im = 0 ∧ z.re ≤ 0)) := (rfl)

@[simp, grind =] theorem memWeakUpperHalfPlane_iff {z : ℂ} :
    z.MemWeakUpperHalfPlane ↔ 0 < z.im ∨ (z.im = 0 ∧ z.re ≤ 0) := Iff.rfl
section WeakUpperHalfPlane
variable {z w z₁ z₃ : ℂ}
theorem memWeakUpperHalfPlane_iff_eq_zero_or_memSemiClosedUpperHalfPlane :
    z.MemWeakUpperHalfPlane ↔ z = 0 ∨ z.MemSemiClosedUpperHalfPlane := by
  rw [memWeakUpperHalfPlane_iff, memSemiClosedUpperHalfPlane_iff]
  refine ⟨fun h ↦ h.elim (Or.inr ∘ Or.inl) fun ⟨hi, hr⟩ ↦ (eq_or_lt_of_le hr).elim
      (fun h0 ↦ Or.inl (Complex.ext h0 hi)) (Or.inr ∘ Or.inr ∘ And.intro hi),
    fun h ↦ by rcases h with rfl | hi | ⟨hi, hr⟩ <;> [simp; exact .inl hi; exact .inr ⟨hi, hr.le⟩]⟩

theorem MemSemiClosedUpperHalfPlane.memWeakUpperHalfPlane (hz : z.MemSemiClosedUpperHalfPlane) :
    z.MemWeakUpperHalfPlane :=
  memWeakUpperHalfPlane_iff_eq_zero_or_memSemiClosedUpperHalfPlane.mpr (Or.inr hz)

theorem MemWeakUpperHalfPlane.add (hz : z.MemWeakUpperHalfPlane) (hw : w.MemWeakUpperHalfPlane) :
    (z + w).MemWeakUpperHalfPlane := by
  rw [memWeakUpperHalfPlane_iff, add_im, add_re]
  rcases hz with _ | ⟨_, _⟩ <;> rcases hw with _ | ⟨_, _⟩ <;>
    first | exact Or.inl (by linarith) | exact Or.inr ⟨by linarith, by linarith⟩

theorem MemWeakUpperHalfPlane.ofReal_mul {c : ℝ} (hc : 0 ≤ c) (hz : z.MemWeakUpperHalfPlane) :
    ((c : ℂ) * z).MemWeakUpperHalfPlane := by
  rcases eq_or_lt_of_le hc with rfl | hcpos; · simp
  rw [memWeakUpperHalfPlane_iff, re_ofReal_mul, im_ofReal_mul]
  exact hz.elim (Or.inl ∘ mul_pos hcpos)
    fun ⟨h0, hr⟩ ↦ Or.inr ⟨by simp [h0], mul_nonpos_of_nonneg_of_nonpos hc hr⟩

theorem memWeakUpperHalfPlane_zero : (0 : ℂ).MemWeakUpperHalfPlane := by simp

theorem memWeakUpperHalfPlane_I : Complex.I.MemWeakUpperHalfPlane := by simp

theorem memWeakUpperHalfPlane_neg_one : (-1 : ℂ).MemWeakUpperHalfPlane := by simp

theorem not_memWeakUpperHalfPlane_one : ¬ (1 : ℂ).MemWeakUpperHalfPlane := by simp

theorem not_memWeakUpperHalfPlane_neg_I : ¬ (-Complex.I).MemWeakUpperHalfPlane := by simp

/-- Normalized weak phase `φ_w(z) ∈ (0, 1]` on `ℍ_w` (`1` at `0`, `z.bridgelandPhase` otherwise). -/
noncomputable def weakPhase (z : ℂ) : ℝ :=
  @ite ℝ (z = 0) (Classical.propDecidable _) 1 z.bridgelandPhase

theorem weakPhase_def (z : ℂ) :
    z.weakPhase = @ite ℝ (z = 0) (Classical.propDecidable _) 1 z.bridgelandPhase := (rfl)

@[simp, grind =] theorem weakPhase_zero : (0 : ℂ).weakPhase = 1 := by rw [weakPhase_def]; simp

@[simp, grind =] theorem weakPhase_of_ne_zero (hz : z ≠ 0) :
    z.weakPhase = z.bridgelandPhase := by rw [weakPhase_def]; simp [hz]

theorem weakPhase_of_memSemiClosedUpperHalfPlane (hz : z.MemSemiClosedUpperHalfPlane) :
    z.weakPhase = z.bridgelandPhase := weakPhase_of_ne_zero hz.ne_zero

theorem weakPhase_mem_Ioc (hz : z.MemWeakUpperHalfPlane) : z.weakPhase ∈ Set.Ioc 0 1 := by
  rcases memWeakUpperHalfPlane_iff_eq_zero_or_memSemiClosedUpperHalfPlane.mp hz with rfl | hH
  exacts [by simp, by rwa [weakPhase_of_memSemiClosedUpperHalfPlane hH,
    ← memSemiClosedUpperHalfPlane_iff_bridgelandPhase_mem_Ioc]]

theorem weakPhase_eq_one_iff (hz : z.MemWeakUpperHalfPlane) : z.weakPhase = 1 ↔ z.im = 0 := by
  rcases memWeakUpperHalfPlane_iff_eq_zero_or_memSemiClosedUpperHalfPlane.mp hz with rfl | hH
  · simp
  rw [weakPhase_of_memSemiClosedUpperHalfPlane hH, bridgelandPhase_def,
    div_eq_one_iff_eq Real.pi_ne_zero, arg_eq_pi_iff]
  rcases memSemiClosedUpperHalfPlane_iff.mp hH with him | ⟨him, hre⟩
  exacts [⟨And.right, fun h ↦ (him.ne' h).elim⟩, ⟨And.right, fun _ ↦ ⟨hre, him⟩⟩]

theorem weakPhase_ofReal_mul {c : ℝ} (hc : 0 < c) (z : ℂ) :
    ((c : ℂ) * z).weakPhase = z.weakPhase := by
  by_cases hz : z = 0; · simp [hz]
  rw [weakPhase_of_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hc.ne') hz),
    weakPhase_of_ne_zero hz, bridgelandPhase_ofReal_mul hc]

theorem weakPhase_le_iff (hz : z.MemWeakUpperHalfPlane) (hw : w.MemWeakUpperHalfPlane) :
    z.weakPhase ≤ w.weakPhase ↔ (z = 0 → w.im = 0) ∧ z.im * w.re ≤ w.im * z.re := by
  rcases memWeakUpperHalfPlane_iff_eq_zero_or_memSemiClosedUpperHalfPlane.mp hz with rfl | hzH <;>
    rcases memWeakUpperHalfPlane_iff_eq_zero_or_memSemiClosedUpperHalfPlane.mp hw with rfl | hwH
  · simp
  · simp [← weakPhase_eq_one_iff hw, le_antisymm_iff, (weakPhase_mem_Ioc hw).2]
  · simp [hzH.ne_zero, (memSemiClosedUpperHalfPlane_iff_bridgelandPhase_mem_Ioc.mp hzH).2]
  · simp [weakPhase_of_memSemiClosedUpperHalfPlane hwH, hzH.ne_zero, bridgelandPhase_le_iff hzH hwH]

theorem weakPhase_lt_iff (hz : z.MemWeakUpperHalfPlane) (hw : w.MemWeakUpperHalfPlane) :
    z.weakPhase < w.weakPhase ↔ (w = 0 ∧ 0 < z.im) ∨ z.im * w.re < w.im * z.re := by
  rw [← not_le, weakPhase_le_iff hw hz, not_and_or, not_le]
  rcases memWeakUpperHalfPlane_iff_eq_zero_or_memSemiClosedUpperHalfPlane.mp hz with rfl | hzH <;>
    rcases memWeakUpperHalfPlane_iff_eq_zero_or_memSemiClosedUpperHalfPlane.mp hw with rfl | hwH <;>
    try simp [hwH.ne_zero]
  exacts [by simp, by
    rcases memSemiClosedUpperHalfPlane_iff.mp hzH with h | ⟨h, _⟩ <;> [simp [h, h.ne']; simp [h]]]

theorem weakPhase_le_add_iff (hz₁ : z₁.MemWeakUpperHalfPlane) (hz₃ : z₃.MemWeakUpperHalfPlane) :
    z₁.weakPhase ≤ (z₁ + z₃).weakPhase ↔ z₁.weakPhase ≤ z₃.weakPhase := by
  rcases memWeakUpperHalfPlane_iff_eq_zero_or_memSemiClosedUpperHalfPlane.mp hz₁ with rfl | h₁ <;>
    rcases memWeakUpperHalfPlane_iff_eq_zero_or_memSemiClosedUpperHalfPlane.mp hz₃ with rfl | h₃ <;>
    try simp [(weakPhase_mem_Ioc hz₁).2]
  rw [weakPhase_of_memSemiClosedUpperHalfPlane h₁, weakPhase_of_memSemiClosedUpperHalfPlane h₃,
    weakPhase_of_memSemiClosedUpperHalfPlane (h₁.add h₃), bridgelandPhase_le_add_iff h₁ h₃]

theorem weakPhase_add_le_of_le (hz₁ : z₁.MemWeakUpperHalfPlane) (hz₃ : z₃.MemWeakUpperHalfPlane)
    (h : z₁.weakPhase ≤ z₃.weakPhase) : (z₁ + z₃).weakPhase ≤ z₃.weakPhase := by
  rcases memWeakUpperHalfPlane_iff_eq_zero_or_memSemiClosedUpperHalfPlane.mp hz₁ with rfl | h₁ <;>
    rcases memWeakUpperHalfPlane_iff_eq_zero_or_memSemiClosedUpperHalfPlane.mp hz₃ with rfl | h₃ <;>
    try simp [(weakPhase_mem_Ioc hz₁).2]
  rw [weakPhase_of_memSemiClosedUpperHalfPlane h₁, weakPhase_of_memSemiClosedUpperHalfPlane h₃] at h
  rw [weakPhase_of_memSemiClosedUpperHalfPlane (h₁.add h₃), weakPhase_of_memSemiClosedUpperHalfPlane
    h₃, bridgelandPhase_add_le_iff h₁ h₃]; exact h

theorem weakPhase_add_le_iff (hz₁ : z₁.MemSemiClosedUpperHalfPlane)
    (hz₃ : z₃.MemWeakUpperHalfPlane) :
    (z₁ + z₃).weakPhase ≤ z₃.weakPhase ↔ z₁.weakPhase ≤ z₃.weakPhase := by
  rcases memWeakUpperHalfPlane_iff_eq_zero_or_memSemiClosedUpperHalfPlane.mp hz₃ with rfl | h₃
  · simp [(weakPhase_mem_Ioc hz₁.memWeakUpperHalfPlane).2]
  · rw [weakPhase_of_memSemiClosedUpperHalfPlane hz₁, weakPhase_of_memSemiClosedUpperHalfPlane h₃,
      weakPhase_of_memSemiClosedUpperHalfPlane (hz₁.add h₃), bridgelandPhase_add_le_iff hz₁ h₃]

theorem weakPhase_add_lt_iff (hz₁ : z₁.MemWeakUpperHalfPlane) (hz₃ : z₃.MemWeakUpperHalfPlane) :
    (z₁ + z₃).weakPhase < z₃.weakPhase ↔ z₁.weakPhase < z₃.weakPhase := by
  rw [← not_le, add_comm z₁ z₃, weakPhase_le_add_iff hz₃ hz₁, not_le]

theorem weakPhase_lt_add_iff (hz₁ : z₁.MemWeakUpperHalfPlane)
    (hz₃ : z₃.MemSemiClosedUpperHalfPlane) :
    z₁.weakPhase < (z₁ + z₃).weakPhase ↔ z₁.weakPhase < z₃.weakPhase := by
  rw [← not_le, add_comm z₁ z₃, weakPhase_add_le_iff hz₃ hz₁, not_le]
end WeakUpperHalfPlane
end Complex
namespace CategoryTheory
open Category Limits Preadditive Pretriangulated Triangulated ZeroObject
open TauCeti (AbelianK0 TriangulatedK0)
universe w v u
/-! ### Weak abelian stability functions and Harder–Narasimhan chains -/
private lemma zero_step_shortExact {A : Type u} [Category.{v} A] [Abelian A] (X : A) :
    (ShortComplex.mk (0 : (0 : A) ⟶ X) (𝟙 X) zero_comp).ShortExact :=
  ShortComplex.Splitting.shortExact
    { r := 0, s := 𝟙 X, f_r := (Limits.isZero_zero A).eq_of_src _ _, s_g := id_comp _
      id := by change (0 : X ⟶ 0) ≫ (0 : 0 ⟶ X) + 𝟙 X ≫ 𝟙 X = 𝟙 X; simp }
section WeakAbelianStability
variable {A : Type u} [Category.{v} A] [Abelian A] [EssentiallySmall.{w} A]
variable (A) in
/-- A weak Bridgeland stability function `Z : K₀(A) →+ ℂ` taking values in `ℍ_w`. -/
@[ext] structure WeakAbelianStabilityFunction where
  /-- Underlying central charge homomorphism `K₀(A) →+ ℂ`. -/
  charge : AbelianK0 A →+ ℂ
  /-- Every object of `A` maps into `ℍ_w`. -/
  charge_mem_weakUpperHalfPlane (E : A) : (charge (AbelianK0.of E)).MemWeakUpperHalfPlane
namespace WeakAbelianStabilityFunction
theorem ext_of {Z₁ Z₂ : WeakAbelianStabilityFunction A}
    (h : ∀ X : A, Z₁.charge (AbelianK0.of X) = Z₂.charge (AbelianK0.of X)) : Z₁ = Z₂ :=
  WeakAbelianStabilityFunction.ext (AbelianK0.hom_ext h)

/-- View any Bridgeland `AbelianStabilityFunction A` as a `WeakAbelianStabilityFunction A`. -/
def ofAbelianStabilityFunction (Z : AbelianStabilityFunction A) :
    WeakAbelianStabilityFunction A where
  charge := Z.charge
  charge_mem_weakUpperHalfPlane E := by
    by_cases hE : IsZero E
    · rw [AbelianK0.of_eq_zero_of_isZero hE, map_zero]; exact Complex.memWeakUpperHalfPlane_zero
    · exact (Z.charge_mem_upperHalfPlane hE).memWeakUpperHalfPlane

@[simp, grind =] theorem ofAbelianStabilityFunction_charge (Z : AbelianStabilityFunction A) :
    (ofAbelianStabilityFunction Z).charge = Z.charge := (rfl)

/-- The weak phase `φ_Z(E) ∈ (0, 1]` of `E : A` (equal to `1` when `Z([E]) = 0`). -/
noncomputable def phase (Z : WeakAbelianStabilityFunction A) (E : A) : ℝ :=
  (Z.charge (AbelianK0.of E)).weakPhase

theorem phase_def (Z : WeakAbelianStabilityFunction A) (E : A) :
    Z.phase E = (Z.charge (AbelianK0.of E)).weakPhase := (rfl)

theorem phase_mem_Ioc (Z : WeakAbelianStabilityFunction A) (E : A) : Z.phase E ∈ Set.Ioc 0 1 :=
  Complex.weakPhase_mem_Ioc (Z.charge_mem_weakUpperHalfPlane E)

theorem phase_congr (Z : WeakAbelianStabilityFunction A) {E E' : A} (e : E ≅ E') :
    Z.phase E = Z.phase E' := by rw [phase_def, phase_def, AbelianK0.of_congr e]

theorem phase_eq_one_of_charge_eq_zero (Z : WeakAbelianStabilityFunction A) {E : A}
    (h0 : Z.charge (AbelianK0.of E) = 0) : Z.phase E = 1 := by
  rw [phase_def, h0, Complex.weakPhase_zero]

theorem phase_eq_one_iff (Z : WeakAbelianStabilityFunction A) (E : A) :
    Z.phase E = 1 ↔ (Z.charge (AbelianK0.of E)).im = 0 :=
  Complex.weakPhase_eq_one_iff (Z.charge_mem_weakUpperHalfPlane E)

theorem phase_ofAbelianStabilityFunction {Z : AbelianStabilityFunction A} {E : A}
    (hE : ¬ IsZero E) :
    (ofAbelianStabilityFunction Z).phase E = (Z.charge (AbelianK0.of E)).bridgelandPhase :=
  Complex.weakPhase_of_memSemiClosedUpperHalfPlane (Z.charge_mem_upperHalfPlane hE)
end WeakAbelianStabilityFunction
/-- `E : A` is weak `Z`-semistable if `¬ IsZero E` and `Z.phase F ≤ Z.phase E` on subobjects. -/
def IsWeakZSemistable (Z : WeakAbelianStabilityFunction A) (E : A) : Prop :=
  ¬ IsZero E ∧ ∀ ⦃F : A⦄ (i : F ⟶ E) [Mono i], ¬ IsZero F → Z.phase F ≤ Z.phase E

theorem isWeakZSemistable_def (Z : WeakAbelianStabilityFunction A) (E : A) :
    IsWeakZSemistable Z E =
      (¬ IsZero E ∧ ∀ ⦃F : A⦄ (i : F ⟶ E) [Mono i], ¬ IsZero F → Z.phase F ≤ Z.phase E) := (rfl)
section WeakSemistableAPI
variable {Z : WeakAbelianStabilityFunction A} {E E' Q X Y : A}
@[simp, grind =] theorem isWeakZSemistable_iff : IsWeakZSemistable Z E ↔
    ¬ IsZero E ∧ ∀ ⦃F : A⦄ (i : F ⟶ E) [Mono i], ¬ IsZero F → Z.phase F ≤ Z.phase E := Iff.rfl

theorem IsWeakZSemistable.of_iso (hE : IsWeakZSemistable Z E) (e : E ≅ E') :
    IsWeakZSemistable Z E' :=
  ⟨fun h0 ↦ hE.1 (h0.of_iso e), fun _ i _ hF ↦ by rw [← Z.phase_congr e]; exact hE.2 (i ≫ e.inv) hF⟩

theorem isWeakZSemistable_congr (e : E ≅ E') : IsWeakZSemistable Z E ↔ IsWeakZSemistable Z E' :=
  ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

theorem IsWeakZSemistable.of_charge_eq_zero (hE : ¬ IsZero E)
    (h0 : Z.charge (AbelianK0.of E) = 0) : IsWeakZSemistable Z E :=
  ⟨hE, fun F _ _ _ ↦ (Z.phase_mem_Ioc F).2.trans_eq (Z.phase_eq_one_of_charge_eq_zero h0).symm⟩

theorem IsWeakZSemistable.phase_le_of_epi (hE : IsWeakZSemistable Z E) (p : E ⟶ Q) [Epi p] :
    Z.phase E ≤ Z.phase Q := by
  by_cases hK : IsZero (kernel p)
  · have : Mono p := Preadditive.mono_of_kernel_zero (hK.eq_of_src (kernel.ι p) 0)
    have : IsIso p := isIso_of_mono_of_epi p; exact (Z.phase_congr (asIso p)).le
  · have hle := hE.2 (kernel.ι p) hK
    simp only [WeakAbelianStabilityFunction.phase_def, AbelianK0.of_eq_of_kernel_add p, map_add]
      at hle ⊢
    exact Complex.weakPhase_add_le_of_le (Z.charge_mem_weakUpperHalfPlane _)
      (Z.charge_mem_weakUpperHalfPlane _) ((Complex.weakPhase_le_add_iff
        (Z.charge_mem_weakUpperHalfPlane _) (Z.charge_mem_weakUpperHalfPlane _)).mp hle)

theorem isWeakZSemistable_iff_epi : IsWeakZSemistable Z E ↔ ¬ IsZero E ∧ ∀ ⦃Q : A⦄ (p : E ⟶ Q)
    [Epi p], ¬ IsZero Q → ¬ IsZero (kernel p) → Z.phase (kernel p) ≤ Z.phase Q := by
  refine and_congr_right fun _ ↦ ⟨fun hsub Q p _ _ hK ↦ ?_, fun hquot F i _ hF ↦ ?_⟩
  · have hle := hsub (kernel.ι p) hK
    simp only [WeakAbelianStabilityFunction.phase_def, AbelianK0.of_eq_of_kernel_add p, map_add]
      at hle
    exact (Complex.weakPhase_le_add_iff (Z.charge_mem_weakUpperHalfPlane _)
      (Z.charge_mem_weakUpperHalfPlane _)).mp hle
  · by_cases hQ : IsZero (cokernel i)
    · have : Epi i := Preadditive.epi_of_cokernel_zero (hQ.eq_of_tgt (cokernel.π i) 0)
      have : IsIso i := isIso_of_mono_of_epi i; exact (Z.phase_congr (asIso i)).le
    · have hS : (ShortComplex.mk i (cokernel.π i) (cokernel.condition i)).ShortExact :=
        ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel i) inferInstance inferInstance
      let eK : kernel (cokernel.π i) ≅ F :=
        (hS.fIsKernel.conePointUniqueUpToIso (limit.isLimit _)).symm
      have hle := hquot (cokernel.π i) hQ fun hZ ↦ hF (hZ.of_iso eK.symm)
      rw [Z.phase_congr eK] at hle
      simp only [WeakAbelianStabilityFunction.phase_def, AbelianK0.of_eq_add_of_cokernel i, map_add]
      exact (Complex.weakPhase_le_add_iff (Z.charge_mem_weakUpperHalfPlane _)
        (Z.charge_mem_weakUpperHalfPlane _)).mpr hle

theorem IsWeakZSemistable.hom_eq_zero (hX : IsWeakZSemistable Z X) (hY : IsWeakZSemistable Z Y)
    (hφ : Z.phase Y < Z.phase X) (f : X ⟶ Y) : f = 0 := by
  by_contra hf
  have hI : ¬ IsZero (Limits.image f) := fun h0 ↦
    hf (by rw [← Limits.image.fac f, h0.eq_of_src (Limits.image.ι f) 0, comp_zero])
  linarith [hX.phase_le_of_epi (Limits.factorThruImage f), hY.2 (Limits.image.ι f) hI]
end WeakSemistableAPI
theorem isWeakZSemistable_ofAbelianStabilityFunction_iff {Z : AbelianStabilityFunction A} {E : A} :
    IsWeakZSemistable (WeakAbelianStabilityFunction.ofAbelianStabilityFunction Z) E ↔
      IsZSemistable Z E := by
  rw [isWeakZSemistable_iff, isZSemistable_iff]
  exact and_congr_right fun hE ↦ forall₄_congr fun _ _ _ hF ↦ by
    rw [WeakAbelianStabilityFunction.phase_ofAbelianStabilityFunction hF,
      WeakAbelianStabilityFunction.phase_ofAbelianStabilityFunction hE]

/-- A weak abelian Harder–Narasimhan chain of `E : A` with respect to `Z`. -/
structure WeakAbelianHarderNarasimhanChain (Z : WeakAbelianStabilityFunction A) (E : A) where
  /-- Number of weak semistable graded factors. -/
  length : ℕ
  /-- Filtration subobjects `E₀, …, E_length`. -/
  obj : Fin (length + 1) → A
  /-- Weak semistable graded quotients `A₀, …, A_{length - 1}`. -/
  grade : Fin length → A
  isZero_zero : IsZero (obj 0)
  /-- Chosen isomorphism `obj (Fin.last length) ≅ E`. -/
  isoLast : obj (Fin.last length) ≅ E
  /-- Inclusion morphism `obj i.castSucc ⟶ obj i.succ`. -/
  mor₁ (i : Fin length) : obj i.castSucc ⟶ obj i.succ
  /-- Quotient morphism `obj i.succ ⟶ grade i`. -/
  mor₂ (i : Fin length) : obj i.succ ⟶ grade i
  zero_comp_step (i : Fin length) : mor₁ i ≫ mor₂ i = 0
  shortExact (i : Fin length) : (ShortComplex.mk (mor₁ i) (mor₂ i) (zero_comp_step i)).ShortExact
  grade_semistable (i : Fin length) : IsWeakZSemistable Z (grade i)
  phase_strictAnti : StrictAnti fun i : Fin length ↦ Z.phase (grade i)
namespace WeakAbelianHarderNarasimhanChain
/-- Empty weak Harder–Narasimhan chain of a zero object `E : A`. -/
noncomputable def ofIsZero (Z : WeakAbelianStabilityFunction A) {E : A} (hE : IsZero E) :
    WeakAbelianHarderNarasimhanChain Z E :=
  ⟨0, fun _ ↦ 0, Fin.elim0, Limits.isZero_zero A, (Limits.isZero_zero A).iso hE,
    fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
    fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩

/-- Length-`1` weak Harder–Narasimhan chain of a weak `Z`-semistable object `E : A`. -/
noncomputable def single {Z : WeakAbelianStabilityFunction A} {E : A} (hE : IsWeakZSemistable Z E) :
    WeakAbelianHarderNarasimhanChain Z E :=
  ⟨1, ![0, E], ![E], Limits.isZero_zero A, Iso.refl E, fun ⟨0, _⟩ ↦ 0, fun ⟨0, _⟩ ↦ 𝟙 E,
    fun ⟨0, _⟩ ↦ zero_comp, fun ⟨0, _⟩ ↦ zero_step_shortExact E, fun ⟨0, _⟩ ↦ hE,
    fun _ _ hij ↦ by omega⟩

/-- Length-`2` weak Harder–Narasimhan chain from `0 → X₁ → E → X₃ → 0` with `φ(X₃) < φ(X₁)`. -/
noncomputable def twoStep {Z : WeakAbelianStabilityFunction A} {X₁ E X₃ : A} {f : X₁ ⟶ E}
    {g : E ⟶ X₃} {h0 : f ≫ g = 0} (hSES : (ShortComplex.mk f g h0).ShortExact)
    (h₁ : IsWeakZSemistable Z X₁) (h₃ : IsWeakZSemistable Z X₃)
    (hφ : Z.phase X₃ < Z.phase X₁) : WeakAbelianHarderNarasimhanChain Z E :=
  ⟨2, ![0, X₁, E], ![X₁, X₃], Limits.isZero_zero A, Iso.refl E,
    fun | ⟨0, _⟩ => 0 | ⟨1, _⟩ => f, fun | ⟨0, _⟩ => 𝟙 X₁ | ⟨1, _⟩ => g,
    fun | ⟨0, _⟩ => zero_comp | ⟨1, _⟩ => h0,
    fun | ⟨0, _⟩ => zero_step_shortExact X₁ | ⟨1, _⟩ => hSES,
    fun | ⟨0, _⟩ => h₁ | ⟨1, _⟩ => h₃,
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [hφ] at hij ⊢⟩

theorem not_isZero_grade {Z : WeakAbelianStabilityFunction A} {E : A}
    (C : WeakAbelianHarderNarasimhanChain Z E) (i : Fin C.length) : ¬ IsZero (C.grade i) :=
  (isWeakZSemistable_iff.mp (C.grade_semistable i)).1
end WeakAbelianHarderNarasimhanChain
namespace WeakAbelianStabilityFunction
/-- `Z` has the Harder–Narasimhan property if every object admits a weak Harder–Narasimhan chain. -/
def HasHarderNarasimhan (Z : WeakAbelianStabilityFunction A) : Prop :=
  ∀ E : A, Nonempty (WeakAbelianHarderNarasimhanChain Z E)

theorem hasHarderNarasimhan_def (Z : WeakAbelianStabilityFunction A) :
    Z.HasHarderNarasimhan = ∀ E : A, Nonempty (WeakAbelianHarderNarasimhanChain Z E) := (rfl)

@[simp, grind =] theorem hasHarderNarasimhan_iff {Z : WeakAbelianStabilityFunction A} :
    Z.HasHarderNarasimhan ↔ ∀ E : A, Nonempty (WeakAbelianHarderNarasimhanChain Z E) := Iff.rfl

theorem hasHarderNarasimhan_ofAbelianStabilityFunction_iff {Z : AbelianStabilityFunction A} :
    (ofAbelianStabilityFunction Z).HasHarderNarasimhan ↔ Z.HasHarderNarasimhan := by
  rw [hasHarderNarasimhan_iff, AbelianStabilityFunction.hasHarderNarasimhan_iff]
  exact forall_congr' fun _ ↦ ⟨fun ⟨C⟩ ↦ ⟨⟨C.length, C.obj, C.grade, C.isZero_zero, C.isoLast,
      C.mor₁, C.mor₂, C.zero_comp_step, C.shortExact,
      fun i ↦ isWeakZSemistable_ofAbelianStabilityFunction_iff.mp (C.grade_semistable i),
      fun i j hij ↦ by
        have h : (ofAbelianStabilityFunction Z).phase (C.grade j) <
          (ofAbelianStabilityFunction Z).phase (C.grade i) := C.phase_strictAnti hij
        rwa [phase_ofAbelianStabilityFunction (C.not_isZero_grade j),
          phase_ofAbelianStabilityFunction (C.not_isZero_grade i)] at h⟩⟩,
    fun ⟨C⟩ ↦ ⟨⟨C.length, C.obj, C.grade, C.isZero_zero, C.isoLast, C.mor₁, C.mor₂,
      C.zero_comp_step, C.shortExact,
      fun i ↦ isWeakZSemistable_ofAbelianStabilityFunction_iff.mpr (C.grade_semistable i),
      fun i j hij ↦ by
        dsimp only; rw [phase_ofAbelianStabilityFunction (C.not_isZero_grade i),
          phase_ofAbelianStabilityFunction (C.not_isZero_grade j)]
        exact C.phase_strictAnti hij⟩⟩⟩
end WeakAbelianStabilityFunction
end WeakAbelianStability
/-! ### Weak Bridgeland pre-stability conditions and weak heart–slicing correspondence -/
namespace Triangulated
section WeakPreStabilityDefs
variable {D : Type u} [Category.{v} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [EssentiallySmall.{w} D]
variable (D) in
/-- A weak Bridgeland pre-stability condition `σ = (charge, slicing)`: nonzero `E ∈ slice φ` have
`charge [E] = m * exp(π * φ * I)` (`m ≥ 0`), with `charge [E] = 0` only at `φ ∈ ℤ`. -/
@[ext] structure WeakBridgelandPreStability where
  /-- Underlying central charge homomorphism `K₀(D) →+ ℂ`. -/
  charge : TriangulatedK0 D →+ ℂ
  /-- Underlying Bridgeland slicing of `D`. -/
  slicing : Slicing D
  exists_nonneg_charge_eq (φ : ℝ) ⦃E : D⦄ :
    slicing.slice φ E → ¬ IsZero E → ∃ m : ℝ, 0 ≤ m ∧
      charge (TriangulatedK0.of E) = (m : ℂ) * Complex.exp (Real.pi * φ * Complex.I)
  exists_int_of_charge_eq_zero (φ : ℝ) ⦃E : D⦄ :
    slicing.slice φ E → ¬ IsZero E → charge (TriangulatedK0.of E) = 0 → ∃ k : ℤ, φ = k
namespace WeakBridgelandPreStability
/-- View any `BridgelandPreStability D` as a `WeakBridgelandPreStability D`. -/
def ofBridgelandPreStability (σ : BridgelandPreStability D) : WeakBridgelandPreStability D where
  charge := σ.charge; slicing := σ.slicing
  exists_nonneg_charge_eq φ _ hslice hE :=
    let ⟨m, hm, hZ⟩ := σ.exists_pos_charge_eq φ hslice hE; ⟨m, hm.le, hZ⟩
  exists_int_of_charge_eq_zero φ _ hslice hE h0 := by
    obtain ⟨m, hm, hZ⟩ := σ.exists_pos_charge_eq φ hslice hE; rw [h0] at hZ
    exact ((mul_ne_zero (Complex.ofReal_ne_zero.mpr hm.ne') (Complex.exp_ne_zero _)) hZ.symm).elim

@[simp, grind =] theorem ofBridgelandPreStability_charge (σ : BridgelandPreStability D) :
    (ofBridgelandPreStability σ).charge = σ.charge := (rfl)

@[simp, grind =] theorem ofBridgelandPreStability_slicing (σ : BridgelandPreStability D) :
    (ofBridgelandPreStability σ).slicing = σ.slicing := (rfl)

theorem charge_mem_weakUpperHalfPlane_of_slice (σ : WeakBridgelandPreStability D) {φ : ℝ}
    (hφ : φ ∈ Set.Ioc 0 1) {E : D} (hslice : σ.slicing.slice φ E) (hE : ¬ IsZero E) :
    (σ.charge (TriangulatedK0.of E)).MemWeakUpperHalfPlane := by
  obtain ⟨m, hm, hZ⟩ := σ.exists_nonneg_charge_eq φ hslice hE
  rcases eq_or_lt_of_le hm with rfl | hmpos; · simp [hZ]
  rw [hZ, show (Real.pi * φ : ℂ) * Complex.I = ((φ * Real.pi : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact (Complex.memSemiClosedUpperHalfPlane_mul_exp_pi_mul_I hmpos hφ).memWeakUpperHalfPlane

theorem weakPhase_charge_of_slice (σ : WeakBridgelandPreStability D) {φ : ℝ}
    (hφ : φ ∈ Set.Ioc 0 1) {E : D} (hslice : σ.slicing.slice φ E) (hE : ¬ IsZero E) :
    (σ.charge (TriangulatedK0.of E)).weakPhase = φ := by
  by_cases h0 : σ.charge (TriangulatedK0.of E) = 0
  · obtain ⟨k, rfl⟩ := σ.exists_int_of_charge_eq_zero φ hslice hE h0
    have : (0 : ℤ) < k := by exact_mod_cast hφ.1
    have : k ≤ 1 := by exact_mod_cast hφ.2
    rw [h0, Complex.weakPhase_zero, show k = 1 by omega, Int.cast_one]
  · obtain ⟨m, hm, hZ⟩ := σ.exists_nonneg_charge_eq φ hslice hE
    have hmpos : 0 < m := lt_of_le_of_ne hm fun hm0 ↦ h0 (by simp [hZ, ← hm0])
    rw [Complex.weakPhase_of_ne_zero h0, hZ,
      show (Real.pi * φ : ℂ) * Complex.I = ((φ * Real.pi : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.bridgelandPhase_mul_exp_pi_mul_I hmpos hφ

private lemma exists_tower_phase_mem_Ioc (σ : WeakBridgelandPreStability D) {E : D}
    (hIoc : σ.slicing.sliceIoc 0 1 E) (hE : ¬ IsZero E) :
    ∃ T : HarderNarasimhanTower σ.slicing.slice E,
      0 < T.length ∧ ∀ i : Fin T.length, T.phase i ∈ Set.Ioc 0 1 :=
  let ⟨⟨T₁, hT₁⟩, ⟨T₂, hT₂⟩⟩ := hIoc
  ⟨T₁, (σ.slicing.tower_length_pos_iff T₁).mpr hE, fun i ↦ ⟨hT₁ i,
    (T₁.phase_strictAnti.antitone (Fin.mk_le_mk.mpr (Nat.zero_le i.1))).trans
      ((σ.slicing.topPhase_eq T₁ T₂ hE).le.trans
        (hT₂ ⟨0, (σ.slicing.tower_length_pos_iff T₂).mpr hE⟩))⟩⟩

private lemma sum_mem_weakUpperHalfPlane_and_phase_le :
    ∀ (m : ℕ) (z : Fin m → ℂ), (∀ i, (z i).MemWeakUpperHalfPlane) →
      (StrictAnti fun i ↦ (z i).weakPhase) → ∀ (hm : 0 < m),
        (∑ i, z i).MemWeakUpperHalfPlane ∧ (∑ i, z i).weakPhase ≤ (z ⟨0, hm⟩).weakPhase ∧
          (1 < m → (∑ i, z i).weakPhase < (z ⟨0, hm⟩).weakPhase) := by
  intro m; induction m with
  | zero => intro _ _ _ hm; omega
  | succ n ih =>
    intro z hz hanti hm; rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨by simpa using hz 0, by simp, fun h1 ↦ by omega⟩
    · obtain ⟨hsum', hle', _⟩ := ih (fun j ↦ z j.succ) (fun j ↦ hz j.succ)
        (fun _ _ hij ↦ hanti (Fin.succ_lt_succ_iff.mpr hij)) hn
      have hlt : (z 0 + ∑ j : Fin n, z j.succ).weakPhase < (z 0).weakPhase := by
        rw [add_comm]; exact (Complex.weakPhase_add_lt_iff hsum' (hz 0)).mpr
          (hle'.trans_lt (hanti (Fin.mk_lt_mk.mpr zero_lt_one)))
      rw [Fin.sum_univ_succ]; exact ⟨(hz 0).add hsum', hlt.le, fun _ ↦ hlt⟩

private lemma tower_charge_sum_spec (σ : WeakBridgelandPreStability D) {E : D}
    (T : HarderNarasimhanTower σ.slicing.slice E) (hm : 0 < T.length)
    (hT : ∀ i : Fin T.length, T.phase i ∈ Set.Ioc 0 1) :
    (σ.charge (TriangulatedK0.of E)).MemWeakUpperHalfPlane ∧
      (σ.charge (TriangulatedK0.of E)).weakPhase ≤ T.phase ⟨0, hm⟩ ∧
      (1 < T.length → (σ.charge (TriangulatedK0.of E)).weakPhase < T.phase ⟨0, hm⟩) := by
  have hspec := sum_mem_weakUpperHalfPlane_and_phase_le T.length
    (fun i ↦ σ.charge (TriangulatedK0.of (T.grade i)))
    (fun i ↦ σ.charge_mem_weakUpperHalfPlane_of_slice (hT i) (T.grade_mem i) (T.not_isZero_grade i))
    (fun i j hij ↦ by
      dsimp only; rw [σ.weakPhase_charge_of_slice (hT i) (T.grade_mem i) (T.not_isZero_grade i),
        σ.weakPhase_charge_of_slice (hT j) (T.grade_mem j) (T.not_isZero_grade j)]
      exact T.phase_strictAnti hij) hm
  rwa [← map_sum, ← BridgelandPreStability.triangulatedK0_of_tower T,
    σ.weakPhase_charge_of_slice (hT ⟨0, hm⟩) (T.grade_mem ⟨0, hm⟩) (T.not_isZero_grade ⟨0, hm⟩)]
    at hspec

theorem charge_mem_weakUpperHalfPlane_of_sliceIoc (σ : WeakBridgelandPreStability D) {E : D}
    (hIoc : σ.slicing.sliceIoc 0 1 E) :
    (σ.charge (TriangulatedK0.of E)).MemWeakUpperHalfPlane := by
  by_cases hE : IsZero E
  · rw [TriangulatedK0.of_eq_zero_of_isZero hE, map_zero]; exact Complex.memWeakUpperHalfPlane_zero
  · obtain ⟨T, hm, hT⟩ := σ.exists_tower_phase_mem_Ioc hIoc hE
    exact (σ.tower_charge_sum_spec T hm hT).1
end WeakBridgelandPreStability
end WeakPreStabilityDefs
section WeakHeartCorrespondence
variable {D : Type u} [Category.{v} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
/-- Propagate an extension-closed object property `Q` containing `0` along a Harder–Narasimhan
tower once `Q` holds on every graded factor. -/
theorem tower_prop_of_ext {slice : ℝ → ObjectProperty D} {Q : ObjectProperty D}
    [Q.IsClosedUnderIsomorphisms] [Q.ContainsZero]
    (hext : ∀ {T : Triangle D}, T ∈ distTriang D → Q T.obj₁ → Q T.obj₃ → Q T.obj₂)
    {E : D} (T : HarderNarasimhanTower slice E) (hg : ∀ i : Fin T.length, Q (T.grade i)) : Q E := by
  suffices ∀ (k : ℕ) (hk : k ≤ T.length), Q (T.obj ⟨k, Nat.lt_succ_of_le hk⟩) from
    Q.prop_of_iso T.isoLast (this T.length le_rfl)
  intro k; induction k with
  | zero => intro _; exact Q.prop_of_isZero T.isZero_zero
  | succ k ih => intro hk; exact hext (T.distinguished ⟨k, hk⟩) (ih (Nat.le_of_succ_le hk)) (hg _)

private noncomputable def shiftTowerBy {slice : ℝ → ObjectProperty D}
    (hshift : ∀ (n : ℤ) (φ : ℝ) (X : D), slice (φ + n) (X⟦n⟧) ↔ slice φ X)
    {E : D} (T : HarderNarasimhanTower slice E) (n : ℤ) : HarderNarasimhanTower slice (E⟦n⟧) :=
  ⟨T.length, fun i ↦ (T.obj i)⟦n⟧, fun i ↦ (T.grade i)⟦n⟧, fun i ↦ T.phase i + n,
    (shiftFunctor D n).map_isZero T.isZero_zero, (shiftFunctor D n).mapIso T.isoLast,
    fun _ _ hij ↦ by dsimp only; linarith [T.phase_strictAnti hij],
    fun i ↦ (hshift n _ _).mpr (T.grade_mem i), fun i hZ ↦ T.not_isZero_grade i
      (((shiftFunctor D (-n)).map_isZero hZ).of_iso ((shiftEquiv D n).unitIso.app _)),
    fun i ↦ n.negOnePow • (T.mor₁ i)⟦n⟧', fun i ↦ n.negOnePow • (T.mor₂ i)⟦n⟧',
    fun i ↦ n.negOnePow • (T.mor₃ i)⟦n⟧' ≫ (shiftFunctorComm D 1 n).hom.app _,
    fun i ↦ Triangle.shift_distinguished _ (T.distinguished i) n⟩

private noncomputable def snocTower {slice : ℝ → ObjectProperty D} {E E' A : D}
    (T : HarderNarasimhanTower slice E) {ψ : ℝ} (hψ : ∀ i : Fin T.length, ψ < T.phase i)
    (hA : slice ψ A) (hA0 : ¬ IsZero A) {u : E ⟶ E'} {v : E' ⟶ A} {w : A ⟶ E⟦(1 : ℤ)⟧}
    (hΔ : Triangle.mk u v w ∈ distTriang D) : HarderNarasimhanTower slice E' :=
  let objFn (i : Fin (T.length + 1 + 1)) : D :=
    if hi : i.1 ≤ T.length then T.obj ⟨i.1, Nat.lt_succ_of_le hi⟩ else E'
  let gradeFn (i : Fin (T.length + 1)) : D := if hi : i.1 < T.length then T.grade ⟨i.1, hi⟩ else A
  have hc_lt {i : Fin (T.length + 1)} (hi : i.1 < T.length) :
      objFn i.castSucc = T.obj (⟨i.1, hi⟩ : Fin T.length).castSucc := dite_eq_left hi.le
  have hs_lt {i : Fin (T.length + 1)} (hi : i.1 < T.length) :
      objFn i.succ = T.obj (⟨i.1, hi⟩ : Fin T.length).succ := dite_eq_left (Nat.succ_le_of_lt hi)
  have hc_ge {i : Fin (T.length + 1)} (_ : ¬ i.1 < T.length) :
      objFn i.castSucc = T.obj (Fin.last T.length) :=
    (dite_eq_left (Nat.le_of_lt_succ i.2)).trans (congr_arg T.obj (Fin.ext (by dsimp; omega)))
  have hs_ge {i : Fin (T.length + 1)} (_ : ¬ i.1 < T.length) : objFn i.succ = E' :=
    dite_eq_right (by dsimp; omega)
  have hg_lt {i : Fin (T.length + 1)} (hi : i.1 < T.length) : gradeFn i = T.grade ⟨i.1, hi⟩ :=
    dite_eq_left hi
  have hg_ge {i : Fin (T.length + 1)} (hi : ¬ i.1 < T.length) : gradeFn i = A := dite_eq_right hi
  ⟨T.length + 1, objFn, gradeFn, fun i ↦ if hi : i.1 < T.length then T.phase ⟨i.1, hi⟩ else ψ,
    by simpa [objFn] using T.isZero_zero,
    eqToIso (dite_eq_right (Nat.not_le_of_gt (Nat.lt_succ_self T.length))),
    fun i j hij ↦ by
      by_cases hj : j.1 < T.length
      · simpa [Nat.lt_trans hij hj, hj] using T.phase_strictAnti (Fin.mk_lt_mk.mpr hij)
      · simpa [Nat.lt_of_lt_of_le hij (Nat.le_of_lt_succ j.2), hj] using hψ ⟨i.1, by omega⟩,
    fun i ↦ by dsimp [gradeFn]; split_ifs with hi; exacts [T.grade_mem _, hA],
    fun i ↦ by dsimp [gradeFn]; split_ifs with hi; exacts [T.not_isZero_grade _, hA0],
    fun i ↦ if hi : i.1 < T.length then eqToHom (hc_lt hi) ≫ T.mor₁ _ ≫ eqToHom (hs_lt hi).symm
      else eqToHom (hc_ge hi) ≫ T.isoLast.hom ≫ u ≫ eqToHom (hs_ge hi).symm,
    fun i ↦ if hi : i.1 < T.length then eqToHom (hs_lt hi) ≫ T.mor₂ _ ≫ eqToHom (hg_lt hi).symm
      else eqToHom (hs_ge hi) ≫ v ≫ eqToHom (hg_ge hi).symm,
    fun i ↦ if hi : i.1 < T.length then
        eqToHom (hg_lt hi) ≫ T.mor₃ _ ≫ (eqToHom (hc_lt hi).symm)⟦(1 : ℤ)⟧'
      else eqToHom (hg_ge hi) ≫ w ≫ (T.isoLast.inv ≫ eqToHom (hc_ge hi).symm)⟦(1 : ℤ)⟧',
    fun i ↦ by
      by_cases hi : i.1 < T.length <;> simp only [hi, ↓reduceDIte]
      · exact isomorphic_distinguished _ (T.distinguished ⟨i.1, hi⟩) _
          (Triangle.isoMk _ _ (eqToIso (hc_lt hi)) (eqToIso (hs_lt hi)) (eqToIso (hg_lt hi))
            (by simp) (by simp) (by dsimp; rw [assoc, assoc, ← Functor.map_comp]; simp))
      · exact isomorphic_distinguished _ hΔ _
          (Triangle.isoMk _ _ (eqToIso (hc_ge hi) ≪≫ T.isoLast) (eqToIso (hs_ge hi))
            (eqToIso (hg_ge hi)) (by simp) (by simp)
            (by dsimp; rw [assoc, assoc, ← Functor.map_comp]; simp))⟩
variable [IsTriangulated D]
private lemma exists_concat_tower {slice : ℝ → ObjectProperty D}
    [∀ φ, (slice φ).IsClosedUnderIsomorphisms] :
    ∀ (m : ℕ) {X Y Z : D} {u : X ⟶ Y} {v : Y ⟶ Z} {w : Z ⟶ X⟦(1 : ℤ)⟧},
      Triangle.mk u v w ∈ distTriang D → (TX : HarderNarasimhanTower slice X) →
      (TZ : HarderNarasimhanTower slice Z) → TZ.length = m →
      (∀ (j : Fin TZ.length) (i : Fin TX.length), TZ.phase j < TX.phase i) →
      ∃ TY : HarderNarasimhanTower slice Y, ∀ r : Fin TY.length,
        (∃ i : Fin TX.length, TY.phase r = TX.phase i) ∨
        (∃ j : Fin TZ.length, TY.phase r = TZ.phase j) := by
  intro m; induction m with
  | zero =>
    intro _ _ _ u _ _ hΔ TX TZ hlen _
    have : IsIso u := (Triangle.isZero₃_iff_isIso₁ _ hΔ).mp
      (((Fin.ext hlen : Fin.last TZ.length = 0) ▸ TZ.isZero_zero).of_iso TZ.isoLast.symm)
    exact ⟨{ TX with isoLast := TX.isoLast ≪≫ asIso u }, fun r ↦ Or.inl ⟨r, rfl⟩⟩
  | succ m ih =>
    intro _ _ _ _ v _ hΔ TX TZ hlen hsep; have hm : 0 < TZ.length := by omega
    have : IsIso (TZ.mor₂ ⟨0, hm⟩) :=
      (Triangle.isZero₁_iff_isIso₂ _ (TZ.distinguished ⟨0, hm⟩)).mp TZ.isZero_zero
    let e₀ := asIso (TZ.mor₂ ⟨0, hm⟩)
    obtain ⟨Q, _, gQ, _, TQ, hlenQ, hΔQ, hphQ⟩ := TZ.exists_split_triangle 1 hm
    obtain ⟨M, _, _, hTM⟩ := distinguished_cocone_triangle₁ (v ≫ gQ)
    let TM := snocTower TX (fun i ↦ hsep ⟨0, hm⟩ i)
      ((slice _).prop_of_iso e₀.symm (TZ.grade_mem ⟨0, hm⟩))
      (fun hZ ↦ TZ.not_isZero_grade ⟨0, hm⟩ (hZ.of_iso e₀.symm))
      (Triangulated.someOctahedron' rfl hΔ hΔQ hTM).mem
    have hTM_lt {r : Fin TM.length} (hr : r.1 < TX.length) : TM.phase r = TX.phase ⟨r.1, hr⟩ :=
      dite_eq_left hr
    have hTM_ge {r : Fin TM.length} (hr : ¬ r.1 < TX.length) : TM.phase r = TZ.phase ⟨0, hm⟩ :=
      dite_eq_right hr
    obtain ⟨TY, hTY⟩ := ih hTM TM TQ (by omega) fun j r ↦ by
      rw [hphQ j]; by_cases hr : r.1 < TX.length
      · rw [hTM_lt hr]; exact hsep ⟨1 + j.1, by omega⟩ ⟨r.1, hr⟩
      · rw [hTM_ge hr]; exact TZ.phase_strictAnti (Fin.mk_lt_mk.mpr (by omega))
    refine ⟨TY, fun r ↦ (hTY r).elim (fun ⟨rM, hrM⟩ ↦ ?_)
      fun ⟨jQ, hjQ⟩ ↦ Or.inr ⟨⟨1 + jQ.1, by omega⟩, hjQ.trans (hphQ jQ)⟩⟩
    by_cases hr : rM.1 < TX.length
    exacts [Or.inl ⟨⟨rM.1, hr⟩, hrM.trans (hTM_lt hr)⟩, Or.inr ⟨⟨0, hm⟩, hrM.trans (hTM_ge hr)⟩]

/-- Split off the initial nonzero semistable subobject `T.obj 1` from a positive-length
Harder–Narasimhan tower of a Bridgeland slicing `P`. -/
theorem slicing_tower_first_step (P : Slicing D) {A : D}
    (T : HarderNarasimhanTower P.slice A) (hm : 0 < T.length) :
    let X₁ := T.obj ⟨1, Nat.lt_succ_of_le hm⟩
    P.slice (T.phase ⟨0, hm⟩) X₁ ∧ ¬ IsZero X₁ ∧
      ∃ (Q : D) (f : X₁ ⟶ A) (g : A ⟶ Q) (h : Q ⟶ X₁⟦(1 : ℤ)⟧)
        (TQ : HarderNarasimhanTower P.slice Q) (_ : TQ.length = T.length - 1),
        Triangle.mk f g h ∈ distTriang D ∧
          (∀ r : Fin TQ.length, TQ.phase r = T.phase ⟨1 + r.1, by omega⟩) ∧ f ≠ 0 := by
  let X₁ := T.obj ⟨1, Nat.lt_succ_of_le hm⟩
  have : IsIso (T.mor₂ ⟨0, hm⟩) :=
    (Triangle.isZero₁_iff_isIso₂ _ (T.distinguished ⟨0, hm⟩)).mp T.isZero_zero
  have hX₁_s := (P.slice _).prop_of_iso (asIso (T.mor₂ ⟨0, hm⟩)).symm (T.grade_mem ⟨0, hm⟩)
  have hX₁_nz : ¬ IsZero X₁ :=
    fun hZ ↦ T.not_isZero_grade ⟨0, hm⟩ (hZ.of_iso (asIso (T.mor₂ ⟨0, hm⟩)).symm)
  obtain ⟨Q, f, g, h, TQ, hlen, hΔ, hphQ⟩ := T.exists_split_triangle 1 hm
  refine ⟨hX₁_s, hX₁_nz, Q, f, g, h, TQ, hlen, hΔ, hphQ, fun hf0 ↦ ?_⟩
  obtain ⟨liftQ, hliftQ⟩ := Triangle.coyoneda_exact₂ _ (inv_rot_of_distTriang _ hΔ)
    (𝟙 X₁) (show (𝟙 X₁ : X₁ ⟶ X₁) ≫ f = 0 by rw [hf0, comp_zero])
  have hQ_s : P.sliceIic (T.phase ⟨0, hm⟩ - 1) (Q⟦(-1 : ℤ)⟧) := by
    simpa [sub_eq_add_neg] using (P.sliceIic_shift_iff (-1 : ℤ) _ Q).mpr ⟨TQ,
      fun r ↦ by rw [hphQ r]; exact T.phase_strictAnti.antitone (Fin.mk_le_mk.mpr (Nat.zero_le _))⟩
  have h0 := P.hom_eq_zero_of_sliceIoi_sliceIic le_rfl
    (P.slice_le_sliceIoi (by linarith) X₁ hX₁_s) hQ_s liftQ
  exact hX₁_nz ((IsZero.iff_id_eq_zero X₁).mpr (hliftQ.trans (by rw [h0]; exact zero_comp)))
variable [EssentiallySmall.{w} D]
namespace WeakBridgelandPreStability
private lemma mem_tStructure_zero_heart_iff (σ : WeakBridgelandPreStability D) (X : D) :
    (σ.slicing.tStructure 0).heart X ↔ σ.slicing.sliceIoc 0 1 X := by
  have h := congr_fun (σ.slicing.tStructure_heart 0) X; rw [zero_add] at h; exact h.to_iff

theorem slice_iff_of_sliceIoc (σ : WeakBridgelandPreStability D) {φ : ℝ} (hφ : φ ∈ Set.Ioc 0 1)
    {E : D} (hEIoc : σ.slicing.sliceIoc 0 1 E) :
    σ.slicing.slice φ E ↔ IsZero E ∨
      ((σ.charge (TriangulatedK0.of E)).weakPhase = φ ∧
        ∀ (F G : D) (f : F ⟶ E) (g : E ⟶ G) (h : G ⟶ F⟦(1 : ℤ)⟧),
          Triangle.mk f g h ∈ distTriang D →
          σ.slicing.sliceIoc 0 1 F → σ.slicing.sliceIoc 0 1 G → ¬ IsZero F →
            (σ.charge (TriangulatedK0.of F)).weakPhase ≤
              (σ.charge (TriangulatedK0.of E)).weakPhase) := by
  refine ⟨fun hslice ↦ ?_, fun hrhs ↦ ?_⟩
  · by_cases hE0 : IsZero E; · exact Or.inl hE0
    refine Or.inr ⟨σ.weakPhase_charge_of_slice hφ hslice hE0, fun F G f g h hΔ hFIoc hGIoc hF0 ↦ ?_⟩
    rw [σ.weakPhase_charge_of_slice hφ hslice hE0]
    obtain ⟨TF, hmF, hTF⟩ := σ.exists_tower_phase_mem_Ioc hFIoc hF0
    refine (σ.tower_charge_sum_spec TF hmF hTF).2.1.trans ?_; by_contra hgt; push Not at hgt
    obtain ⟨hX₁, _, _, u, _, _, _, _, _, _, hu_nz⟩ := slicing_tower_first_step σ.slicing TF hmF
    obtain ⟨liftG, hliftG⟩ := Triangle.coyoneda_exact₂ _ (inv_rot_of_distTriang _ hΔ) u
      (σ.slicing.hom_eq_zero hgt hX₁ hslice (u ≫ f))
    have hG_s : σ.slicing.sliceIic 0 (G⟦(-1 : ℤ)⟧) := by
      simpa using (σ.slicing.sliceIic_shift_iff (-1 : ℤ) 1 G).mpr hGIoc.2
    exact hu_nz (hliftG.trans (by
      rw [σ.slicing.hom_eq_zero_of_sliceIoi_sliceIic le_rfl
        (σ.slicing.slice_le_sliceIoi (hφ.1.trans hgt) _ hX₁) hG_s liftG]; exact zero_comp))
  · rcases hrhs with hE0 | ⟨hphE, htri⟩; · exact (σ.slicing.slice φ).prop_of_isZero hE0
    by_cases hE0 : IsZero E; · exact (σ.slicing.slice φ).prop_of_isZero hE0
    obtain ⟨T, hm, hT⟩ := σ.exists_tower_phase_mem_Ioc hEIoc hE0
    obtain ⟨hX₁, hX₁_nz, Q, f₁, g₁, h₁, TQ, _, hΔ₁, hphQ, _⟩ :=
      slicing_tower_first_step σ.slicing T hm
    have hle := htri _ Q f₁ g₁ h₁ hΔ₁
      ⟨σ.slicing.slice_le_sliceIoi (hT ⟨0, hm⟩).1 _ hX₁,
        σ.slicing.slice_le_sliceIic (hT ⟨0, hm⟩).2 _ hX₁⟩
      ⟨⟨TQ, fun r ↦ by rw [hphQ r]; exact (hT ⟨1 + r.1, by omega⟩).1⟩,
        ⟨TQ, fun r ↦ by rw [hphQ r]; exact (hT ⟨1 + r.1, by omega⟩).2⟩⟩ hX₁_nz
    rw [σ.weakPhase_charge_of_slice (hT ⟨0, hm⟩) hX₁ hX₁_nz, hphE] at hle
    have hsum := σ.tower_charge_sum_spec T hm hT
    have hlen1 : T.length = 1 := by
      by_contra hne1; have hlt := hsum.2.2 (by omega); rw [hphE] at hlt; linarith
    exact (σ.slicing.slice φ).prop_of_iso
      (eqToIso (congr_arg T.obj (Fin.ext hlen1.symm : ⟨1, _⟩ = Fin.last T.length)) ≪≫ T.isoLast)
      ((le_antisymm hle (hphE ▸ hsum.2.1)) ▸ hX₁)

/-- Restrict `σ : WeakBridgelandPreStability D` to `Z ∘ ι_*` on `(σ.slicing.tStructure 0).heart`. -/
noncomputable def heartWeakStabilityFunction (σ : WeakBridgelandPreStability D) :
    WeakAbelianStabilityFunction (σ.slicing.tStructure 0).heart.FullSubcategory where
  charge := σ.charge.comp (σ.slicing.tStructure 0).heartToTriangulatedK0
  charge_mem_weakUpperHalfPlane E := by
    change (σ.charge ((σ.slicing.tStructure 0).heartToTriangulatedK0 _)).MemWeakUpperHalfPlane
    rw [(σ.slicing.tStructure 0).heartToTriangulatedK0_of]
    exact σ.charge_mem_weakUpperHalfPlane_of_sliceIoc ((σ.mem_tStructure_zero_heart_iff _).mp E.2)

@[simp, grind =] theorem heartWeakStabilityFunction_charge_of (σ : WeakBridgelandPreStability D)
    (E : (σ.slicing.tStructure 0).heart.FullSubcategory) :
    σ.heartWeakStabilityFunction.charge (AbelianK0.of E) = σ.charge (TriangulatedK0.of E.obj) :=
  congrArg σ.charge ((σ.slicing.tStructure 0).heartToTriangulatedK0_of E)

@[simp, grind =] theorem heartWeakStabilityFunction_phase (σ : WeakBridgelandPreStability D)
    (E : (σ.slicing.tStructure 0).heart.FullSubcategory) :
    σ.heartWeakStabilityFunction.phase E = (σ.charge (TriangulatedK0.of E.obj)).weakPhase :=
  congrArg Complex.weakPhase (σ.heartWeakStabilityFunction_charge_of E)

theorem slice_iff_isWeakZSemistable_of_mem_heart (σ : WeakBridgelandPreStability D) {φ : ℝ}
    (hφ : φ ∈ Set.Ioc 0 1) (E : (σ.slicing.tStructure 0).heart.FullSubcategory) :
    σ.slicing.slice φ E.obj ↔ IsZero E ∨
      (IsWeakZSemistable σ.heartWeakStabilityFunction E ∧
        σ.heartWeakStabilityFunction.phase E = φ) := by
  let t₀ := σ.slicing.tStructure 0
  rw [σ.slice_iff_of_sliceIoc hφ ((σ.mem_tStructure_zero_heart_iff E.obj).mp E.2),
    show IsZero E.obj ↔ IsZero E from
      ⟨IsZero.of_full_of_faithful_of_isZero t₀.heart.ι E, t₀.heart.ι.map_isZero⟩]
  refine ⟨?_, ?_⟩
  · rintro (hE0 | ⟨hph, htri⟩); · exact Or.inl hE0
    by_cases hE0 : IsZero E; · exact Or.inl hE0
    refine Or.inr ⟨⟨hE0, fun F i _ hF ↦ ?_⟩, by rwa [heartWeakStabilityFunction_phase]⟩
    obtain ⟨δ, hΔ⟩ := (t₀.heart_shortExact_iff_exists_distTriang _).mp
      (ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel i) inferInstance inferInstance)
    rw [heartWeakStabilityFunction_phase, heartWeakStabilityFunction_phase]
    exact htri F.obj (cokernel i).obj i.hom (cokernel.π i).hom δ hΔ
      ((σ.mem_tStructure_zero_heart_iff _).mp F.2)
      ((σ.mem_tStructure_zero_heart_iff _).mp (cokernel i).2)
      fun hZ ↦ hF (IsZero.of_full_of_faithful_of_isZero t₀.heart.ι F hZ)
  · rintro (hE0 | ⟨hss, hph⟩); · exact Or.inl hE0
    rw [heartWeakStabilityFunction_phase] at hph
    refine Or.inr ⟨hph, fun F G f g h hΔ hFIoc hGIoc hF0 ↦ ?_⟩
    let f' : (⟨F, (σ.mem_tStructure_zero_heart_iff F).mpr hFIoc⟩ : t₀.heart.FullSubcategory) ⟶ E :=
      ObjectProperty.homMk f
    have : Mono f' := ((t₀.heart_shortExact_iff_exists_distTriang (ShortComplex.mk f'
      (ObjectProperty.homMk g : E ⟶ ⟨G, (σ.mem_tStructure_zero_heart_iff G).mpr hGIoc⟩)
      (ObjectProperty.hom_ext _ (comp_distTriang_mor_zero₁₂ _ hΔ)))).mpr ⟨h, hΔ⟩).mono_f
    simpa only [heartWeakStabilityFunction_phase] using
      hss.2 f' fun hZ ↦ hF0 (t₀.heart.ι.map_isZero hZ)

theorem hasHarderNarasimhan_heartWeakStabilityFunction (σ : WeakBridgelandPreStability D) :
    σ.heartWeakStabilityFunction.HasHarderNarasimhan := fun E ↦ by
  let t₀ := σ.slicing.tStructure 0
  by_cases hE0 : IsZero E; · exact ⟨WeakAbelianHarderNarasimhanChain.ofIsZero _ hE0⟩
  obtain ⟨T₁, _, hphIoc⟩ := σ.exists_tower_phase_mem_Ioc
    ((σ.mem_tStructure_zero_heart_iff E.obj).mp E.2)
    fun hZ ↦ hE0 (IsZero.of_full_of_faithful_of_isZero t₀.heart.ι E hZ)
  have hgradeH : ∀ i : Fin T₁.length, t₀.heart (T₁.grade i) := fun i ↦
    (σ.mem_tStructure_zero_heart_iff _).mpr ⟨σ.slicing.slice_le_sliceIoi (hphIoc i).1 _
      (T₁.grade_mem i), σ.slicing.slice_le_sliceIic (hphIoc i).2 _ (T₁.grade_mem i)⟩
  have hobjH : ∀ k : Fin (T₁.length + 1), t₀.heart (T₁.obj k) := fun ⟨k, hk⟩ ↦ by
    induction k with
    | zero => exact t₀.heart.prop_of_isZero T₁.isZero_zero
    | succ k ih =>
      have hklt : k < T₁.length := Nat.lt_of_succ_lt_succ hk
      exact t₀.heart.ext_of_isTriangulatedClosed₂ _ (T₁.distinguished ⟨k, hklt⟩)
        (ih (Nat.lt_succ_of_le hklt.le)) (hgradeH ⟨k, hklt⟩)
  let gradeFn (i : Fin T₁.length) : t₀.heart.FullSubcategory := ⟨T₁.grade i, hgradeH i⟩
  have hss : ∀ i, IsWeakZSemistable σ.heartWeakStabilityFunction (gradeFn i) ∧
      σ.heartWeakStabilityFunction.phase (gradeFn i) = T₁.phase i := fun i ↦
    ((σ.slice_iff_isWeakZSemistable_of_mem_heart (hphIoc i) (gradeFn i)).mp
      (T₁.grade_mem i)).resolve_left fun hZ ↦ T₁.not_isZero_grade i (t₀.heart.ι.map_isZero hZ)
  exact ⟨⟨T₁.length, fun k ↦ ⟨T₁.obj k, hobjH k⟩, gradeFn,
    IsZero.of_full_of_faithful_of_isZero t₀.heart.ι _ T₁.isZero_zero, t₀.heart.isoMk T₁.isoLast,
    fun i ↦ ObjectProperty.homMk (T₁.mor₁ i), fun i ↦ ObjectProperty.homMk (T₁.mor₂ i),
    fun i ↦ ObjectProperty.hom_ext _ (comp_distTriang_mor_zero₁₂ _ (T₁.distinguished i)),
    fun i ↦ (t₀.heart_shortExact_iff_exists_distTriang _).mpr ⟨T₁.mor₃ i, T₁.distinguished i⟩,
    fun i ↦ (hss i).1,
    fun i j hij ↦ by dsimp only; rw [(hss i).2, (hss j).2]; exact T₁.phase_strictAnti hij⟩⟩
end WeakBridgelandPreStability
namespace TStructure
section HeartWeakSlice
variable (t : TStructure D) (Z₀ : WeakAbelianStabilityFunction t.heart.FullSubcategory)
/-- Semistable slice property attached to `(t, Z₀)` at phase `φ : ℝ`. -/
def heartWeakStabilitySlice (φ : ℝ) : ObjectProperty D :=
  fun X ↦ IsZero X ∨ ∃ (n : ℤ) (hX : t.heart (X⟦n⟧)), φ + n ∈ Set.Ioc 0 1 ∧
    IsWeakZSemistable Z₀ ⟨X⟦n⟧, hX⟩ ∧ Z₀.phase ⟨X⟦n⟧, hX⟩ = φ + n

theorem heartWeakStabilitySlice_def (φ : ℝ) (X : D) :
    t.heartWeakStabilitySlice Z₀ φ X = (IsZero X ∨ ∃ (n : ℤ) (hX : t.heart (X⟦n⟧)),
      φ + n ∈ Set.Ioc 0 1 ∧ IsWeakZSemistable Z₀ ⟨X⟦n⟧, hX⟩ ∧ Z₀.phase ⟨X⟦n⟧, hX⟩ = φ + n) := (rfl)

theorem heartWeakStabilitySlice_of_mem_heart {A : t.heart.FullSubcategory}
    (hss : IsWeakZSemistable Z₀ A) {φ : ℝ} (hph : Z₀.phase A = φ) :
    t.heartWeakStabilitySlice Z₀ φ A.obj :=
  let e0 := (shiftFunctorZero D ℤ).app A.obj
  let hH0 : t.heart ((A.obj)⟦(0 : ℤ)⟧) := t.heart.prop_of_iso e0.symm A.2
  let eH : A ≅ ⟨(A.obj)⟦(0 : ℤ)⟧, hH0⟩ := t.heart.isoMk e0.symm
  Or.inr ⟨0, hH0, by simpa using (hph ▸ Z₀.phase_mem_Ioc A), hss.of_iso eH, by
    rw [← Z₀.phase_congr eH, hph, Int.cast_zero, add_zero]⟩

instance instIsClosedUnderIsomorphismsHeartWeakStabilitySlice (φ : ℝ) :
    (t.heartWeakStabilitySlice Z₀ φ).IsClosedUnderIsomorphisms where
  of_iso {X Y} e hX := hX.elim (fun h0 ↦ Or.inl (h0.of_iso e.symm)) fun ⟨n, hXn, hIoc, hss, hph⟩ ↦
    let hYn := t.heart.prop_of_iso ((shiftFunctor D n).mapIso e) hXn
    let eH : (⟨X⟦n⟧, hXn⟩ : t.heart.FullSubcategory) ≅ ⟨Y⟦n⟧, hYn⟩ :=
      t.heart.isoMk ((shiftFunctor D n).mapIso e)
    Or.inr ⟨n, hYn, hIoc, hss.of_iso eH, by rwa [← Z₀.phase_congr eH]⟩

instance instContainsZeroHeartWeakStabilitySlice (φ : ℝ) :
    (t.heartWeakStabilitySlice Z₀ φ).ContainsZero := ⟨⟨0, isZero_zero D, Or.inl (isZero_zero D)⟩⟩

private lemma heartWeakStabilitySlice_shift (m : ℤ) (φ : ℝ) (X : D) :
    t.heartWeakStabilitySlice Z₀ (φ + m) (X⟦m⟧) ↔ t.heartWeakStabilitySlice Z₀ φ X := by
  refine ⟨?_, ?_⟩
  · rintro (h0 | ⟨n, hXmn, hIoc, hss, hph⟩)
    · exact Or.inl (((shiftFunctor D (-m)).map_isZero h0).of_iso ((shiftEquiv D m).unitIso.app X))
    · let e := (shiftFunctorAdd' D m n (m + n) rfl).symm.app X
      let eH : (⟨X⟦m⟧⟦n⟧, hXmn⟩ : t.heart.FullSubcategory) ≅ ⟨X⟦m + n⟧, t.heart.prop_of_iso e hXmn⟩
        := t.heart.isoMk e
      have hadd : φ + (m : ℝ) + (n : ℝ) = φ + ((m + n : ℤ) : ℝ) := by push_cast; ring
      exact Or.inr ⟨m + n, _, hadd ▸ hIoc, hss.of_iso eH, by rw [← Z₀.phase_congr eH, hph, hadd]⟩
  · rintro (h0 | ⟨k, hXk, hIoc, hss, hph⟩)
    · exact Or.inl ((shiftFunctor D m).map_isZero h0)
    · let e := (shiftFunctorAdd' D m (k - m) k (by omega)).app X
      let eH : (⟨X⟦k⟧, hXk⟩ : t.heart.FullSubcategory) ≅ ⟨X⟦m⟧⟦k - m⟧, t.heart.prop_of_iso e hXk⟩
        := t.heart.isoMk e
      have hadd : φ + (m : ℝ) + ((k - m : ℤ) : ℝ) = φ + (k : ℝ) := by push_cast; ring
      exact Or.inr ⟨k - m, _, hadd.symm ▸ hIoc, hss.of_iso eH, by
        rw [← Z₀.phase_congr eH, hph, hadd]⟩

private lemma heartWeakStabilitySlice_hom_eq_zero ⦃φ₁ φ₂ : ℝ⦄ (hφ : φ₂ < φ₁)
    ⦃X Y : D⦄ (hX : t.heartWeakStabilitySlice Z₀ φ₁ X) (hY : t.heartWeakStabilitySlice Z₀ φ₂ Y)
    (f : X ⟶ Y) : f = 0 := by
  rcases hX with hX0 | ⟨n₁, hXn₁, hIoc₁, hss₁, hph₁⟩; · exact hX0.eq_of_src f 0
  rcases hY with hY0 | ⟨n₂, hYn₂, hIoc₂, hss₂, hph₂⟩; · exact hY0.eq_of_tgt f 0
  have hnle : n₁ ≤ n₂ := by
    by_contra hlt; push Not at hlt
    have : (1 : ℝ) ≤ (n₁ : ℝ) - (n₂ : ℝ) := by exact_mod_cast (by omega : 1 ≤ n₁ - n₂)
    linarith [hIoc₁.2, hIoc₂.1, hφ]
  rcases lt_or_eq_of_le hnle with hnlt | rfl
  · have : t.IsLE (X⟦n₁⟧) 0 := ((t.mem_heart_iff _).mp hXn₁).1
    have : t.IsGE (Y⟦n₂⟧) 0 := ((t.mem_heart_iff _).mp hYn₂).2
    exact t.zero_of_isLE_of_isGE f n₁ n₂ hnlt
      (t.isLE_of_shift X n₁ n₁ 0 (add_zero n₁)) (t.isGE_of_shift Y n₂ n₂ 0 (add_zero n₂))
  · exact (shiftFunctor D n₁).map_injective (by
      rw [Functor.map_zero]
      exact congr_arg (·.hom) (hss₁.hom_eq_zero hss₂ (by rw [hph₁, hph₂]; linarith)
        (ObjectProperty.homMk (f⟦n₁⟧') :
          (⟨X⟦n₁⟧, hXn₁⟩ : t.heart.FullSubcategory) ⟶ ⟨Y⟦n₁⟧, hYn₂⟩)))

private noncomputable def towerOfWeakAbelianChain {A : t.heart.FullSubcategory}
    (C : WeakAbelianHarderNarasimhanChain Z₀ A) :
    HarderNarasimhanTower (t.heartWeakStabilitySlice Z₀) (t.heart.ι.obj A) :=
  let stepTri (i : Fin C.length) := (t.heart_shortExact_iff_exists_distTriang _).mp (C.shortExact i)
  ⟨C.length, fun k ↦ t.heart.ι.obj (C.obj k), fun i ↦ t.heart.ι.obj (C.grade i),
    fun i ↦ Z₀.phase (C.grade i), t.heart.ι.map_isZero C.isZero_zero, t.heart.ι.mapIso C.isoLast,
    C.phase_strictAnti,
    fun i ↦ heartWeakStabilitySlice_of_mem_heart t Z₀ (C.grade_semistable i) rfl,
    fun i hZ ↦ C.not_isZero_grade i (IsZero.of_full_of_faithful_of_isZero t.heart.ι _ hZ),
    fun i ↦ t.heart.ι.map (C.mor₁ i), fun i ↦ t.heart.ι.map (C.mor₂ i),
    fun i ↦ (stepTri i).choose, fun i ↦ (stepTri i).choose_spec⟩

private lemma exists_tower_heartWeakStabilitySlice (hHN : Z₀.HasHarderNarasimhan) :
    ∀ (k : ℕ) (X : D) (a b : ℤ) (_ : t.IsGE X a) (_ : t.IsLE X b), (b + 1 - a).toNat ≤ k →
      ∃ T : HarderNarasimhanTower (t.heartWeakStabilitySlice Z₀) X,
        ∀ i : Fin T.length, T.phase i ∈ Set.Ioc (-(b : ℝ)) (1 - (a : ℝ)) := by
  let emptyTower {Y : D} (hY : IsZero Y) : HarderNarasimhanTower (t.heartWeakStabilitySlice Z₀) Y :=
    ⟨0, fun _ ↦ 0, Fin.elim0, Fin.elim0, isZero_zero D, (isZero_zero D).iso hY,
      fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
      fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  intro k; induction k with
  | zero => intro X a b _ _ hk; exact ⟨emptyTower (t.isZero X b a (by omega)), fun i ↦ Fin.elim0 i⟩
  | succ k ih =>
    intro X a b _ _ hk; by_cases hba : b < a
    · exact ⟨emptyTower (t.isZero X b a hba), fun i ↦ Fin.elim0 i⟩
    · obtain ⟨T₁, hT₁⟩ := ih ((t.truncLT b).obj X) a (b - 1) inferInstance
        (t.isLE_truncLT_obj X b (b - 1) (by lia)) (by omega)
      let C_Ab := (hHN ((t.heartCohomology b).obj ((t.truncGE b).obj X))).some
      let T₂s := shiftTowerBy (heartWeakStabilitySlice_shift t Z₀)
        (towerOfWeakAbelianChain t Z₀ C_Ab) (-b)
      let T₂ := { T₂s with isoLast := T₂s.isoLast ≪≫ (truncGEIsoHeartShift t X b).symm }
      have hT₂ : ∀ j : Fin C_Ab.length, T₂.phase j ∈ Set.Ioc (-(b : ℝ)) (1 - (b : ℝ)) := fun j ↦ by
        have hIoc := Z₀.phase_mem_Ioc (C_Ab.grade j); change Z₀.phase (C_Ab.grade j) + (-b : ℤ) ∈ _
        push_cast; exact ⟨by linarith [hIoc.1], by linarith [hIoc.2]⟩
      obtain ⟨TX, hTX⟩ := exists_concat_tower T₂.length (t.triangleLTGE_distinguished b X)
        T₁ T₂ rfl fun j i ↦ by have hi := (hT₁ i).1; have hj := (hT₂ j).2; push_cast at hi; linarith
      refine ⟨TX, fun r ↦ (hTX r).elim (fun ⟨i, hi⟩ ↦ ?_) fun ⟨j, hj⟩ ↦ ?_⟩
      · rw [hi]; have h1 := hT₁ i; push_cast at h1; exact ⟨by linarith [h1.1], h1.2⟩
      · rw [hj]; have h2 := hT₂ j; have habR : (a : ℝ) ≤ (b : ℝ) := mod_cast (not_lt.mp hba)
        exact ⟨h2.1, by linarith [h2.2]⟩

/-- Construct a Bridgeland slicing on `D` from `(t, Z₀)` with `[t.IsBounded]`. -/
noncomputable def slicingOfHeartWeakStability [t.IsBounded] (hHN : Z₀.HasHarderNarasimhan) :
    Slicing D where
  slice := t.heartWeakStabilitySlice Z₀; slice_shift := heartWeakStabilitySlice_shift t Z₀
  hom_eq_zero := heartWeakStabilitySlice_hom_eq_zero t Z₀
  exists_harderNarasimhan E := let ⟨a, b, ha, hb⟩ := t.exists_isGE_and_isLE E
    ⟨(exists_tower_heartWeakStabilitySlice t Z₀ hHN (b + 1 - a).toNat E a b ha hb le_rfl).choose⟩

@[simp, grind =] theorem slicingOfHeartWeakStability_slice [t.IsBounded]
    (hHN : Z₀.HasHarderNarasimhan) (φ : ℝ) :
    (t.slicingOfHeartWeakStability Z₀ hHN).slice φ = t.heartWeakStabilitySlice Z₀ φ := (rfl)

@[simp, grind =] theorem slicingOfHeartWeakStability_tStructure_zero [t.IsBounded]
    (hHN : Z₀.HasHarderNarasimhan) : (t.slicingOfHeartWeakStability Z₀ hHN).tStructure 0 = t := by
  let P := t.slicingOfHeartWeakStability Z₀ hHN
  have hle_eq : ∀ n : ℤ, (P.tStructure 0).le n = t.le n := fun n ↦ by
    ext X; rw [Slicing.tStructure_le, zero_sub, P.mem_sliceIoi_iff, t.le_iff_isLE]
    refine ⟨fun ⟨T, hT⟩ ↦ ⟨tower_prop_of_ext (Q := t.le n) (fun hΔ h₁ h₃ ↦
        (t.isLE₂ _ hΔ n ⟨h₁⟩ ⟨h₃⟩).le) T fun idx ↦ ?_⟩, fun hle ↦
      let ⟨a, _, ha, _⟩ := t.exists_isGE_and_isLE X
      let ⟨T, hT⟩ :=
        exists_tower_heartWeakStabilitySlice t Z₀ hHN (n + 1 - a).toNat X a n ha hle le_rfl
      ⟨T, fun i ↦ (hT i).1⟩⟩
    rcases T.grade_mem idx with h0 | ⟨m, hGm, hIoc, _, _⟩; · exact (t.isLE_of_isZero h0 n).le
    have hm_le : m ≤ n := by
      by_contra hlt; push Not at hlt; have : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hlt
      linarith [hT idx, hIoc.2]
    have : t.IsLE ((T.grade idx)⟦m⟧) 0 := ((t.mem_heart_iff _).mp hGm).1
    have : t.IsLE (T.grade idx) m := t.isLE_of_shift _ m m 0 (add_zero m)
    exact (t.isLE_of_le _ m n hm_le).le
  have hge_eq : ∀ n : ℤ, (P.tStructure 0).ge n = t.ge n := fun n ↦ by
    ext X; rw [Slicing.tStructure_ge, zero_add, P.mem_sliceIic_iff, t.ge_iff_isGE]
    refine ⟨fun ⟨T, hT⟩ ↦ ⟨tower_prop_of_ext (Q := t.ge n) (fun hΔ h₁ h₃ ↦
        (t.isGE₂ _ hΔ n ⟨h₁⟩ ⟨h₃⟩).ge) T fun idx ↦ ?_⟩, fun hge ↦
      let ⟨_, b, _, hb⟩ := t.exists_isGE_and_isLE X
      let ⟨T, hT⟩ :=
        exists_tower_heartWeakStabilitySlice t Z₀ hHN (b + 1 - n).toNat X n b hge hb le_rfl
      ⟨T, fun i ↦ (hT i).2⟩⟩
    rcases T.grade_mem idx with h0 | ⟨m, hGm, hIoc, _, _⟩; · exact (t.isGE_of_isZero h0 n).ge
    have hn_le : n ≤ m := by
      by_contra hlt; push Not at hlt; have : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hlt
      linarith [hT idx, hIoc.1]
    have : t.IsGE ((T.grade idx)⟦m⟧) 0 := ((t.mem_heart_iff _).mp hGm).2
    have : t.IsGE (T.grade idx) m := t.isGE_of_shift _ m m 0 (add_zero m)
    exact (t.isGE_of_ge _ n m hn_le).ge
  cases t with
  | mk le ge _ _ _ _ _ _ _ _ =>
    change TStructure.mk (P.tStructure 0).le (P.tStructure 0).ge _ _ _ _ _ _ _ _ = _
    congr 1; exacts [funext hle_eq, funext hge_eq]
end HeartWeakSlice
end TStructure
namespace WeakBridgelandPreStability
section Reconstruction
variable (t : TStructure D) [t.IsBounded]
  (Z₀ : WeakAbelianStabilityFunction t.heart.FullSubcategory)
private lemma heart_shift_charge_eq {E : D} {n : ℤ} (hEn : t.heart (E⟦n⟧)) :
    Z₀.charge (t.triangulatedToHeartK0 (TriangulatedK0.of E)) = ((n.negOnePow : ℤ) : ℂ) *
      Z₀.charge (AbelianK0.of (⟨E⟦n⟧, hEn⟩ : t.heart.FullSubcategory)) := by
  have hclass : (TriangulatedK0.of E : TriangulatedK0 D) =
      (n.negOnePow : ℤ) • TriangulatedK0.of (⟨E⟦n⟧, hEn⟩ : t.heart.FullSubcategory).obj := by
    symm; rw [show (⟨E⟦n⟧, hEn⟩ : t.heart.FullSubcategory).obj = E⟦n⟧ from rfl,
      TriangulatedK0.of_shift, smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one,
      one_smul]
  rw [hclass, map_zsmul, t.triangulatedToHeartK0_of_ι, map_zsmul, zsmul_eq_mul]

/-- **Weak Bridgeland Reconstruction**: construct `WeakBridgelandPreStability D` from `(t, Z₀)`. -/
noncomputable def ofHeartWeakStability (hHN : Z₀.HasHarderNarasimhan) :
    WeakBridgelandPreStability D where
  charge := Z₀.charge.comp t.triangulatedToHeartK0
  slicing := t.slicingOfHeartWeakStability Z₀ hHN
  exists_nonneg_charge_eq φ E hslice hE := by
    rcases hslice with h0 | ⟨n, hEn, _, _, hph⟩; · exact (hE h0).elim
    let A : t.heart.FullSubcategory := ⟨E⟦n⟧, hEn⟩; let z := Z₀.charge (AbelianK0.of A)
    change ∃ m : ℝ, 0 ≤ m ∧ Z₀.charge (t.triangulatedToHeartK0 (TriangulatedK0.of E)) = _
    rw [heart_shift_charge_eq t Z₀ hEn]
    by_cases hz : z = 0; · exact ⟨0, le_rfl, by change _ * z = _; simp [hz]⟩
    refine ⟨‖z‖, norm_nonneg z, ?_⟩
    have hph' : z.bridgelandPhase = φ + n := by
      rwa [WeakAbelianStabilityFunction.phase_def, Complex.weakPhase_of_ne_zero hz] at hph
    have harg : ((((φ + (n : ℝ)) * Real.pi : ℝ) : ℂ) * Complex.I : ℂ) =
        Real.pi * (φ : ℂ) * Complex.I + n * (Real.pi * Complex.I) := by push_cast; ring
    have hsq : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
      rw [← mul_zpow, show (-1 : ℂ) * (-1 : ℂ) = 1 by norm_num, one_zpow]
    calc ((n.negOnePow : ℤ) : ℂ) * z
        = (‖z‖ : ℂ) * (((n.negOnePow : ℤ) : ℂ) *
            Complex.exp (((z.bridgelandPhase * Real.pi : ℝ) : ℂ) * Complex.I)) := by
          nth_rw 1 [← Complex.norm_mul_exp_bridgelandPhase_mul_pi_mul_I z]; ring
      _ = (‖z‖ : ℂ) * Complex.exp (Real.pi * (φ : ℂ) * Complex.I) := by
          rw [Int.cast_negOnePow, hph', harg, Complex.exp_add, Complex.exp_int_mul,
            Complex.exp_pi_mul_I]
          linear_combination ((‖z‖ : ℂ) * Complex.exp (Real.pi * (φ : ℂ) * Complex.I)) * hsq
  exists_int_of_charge_eq_zero φ E hslice hE h0 := by
    rcases hslice with hZ | ⟨n, hEn, _, _, hph⟩; · exact (hE hZ).elim
    let A : t.heart.FullSubcategory := ⟨E⟦n⟧, hEn⟩
    change Z₀.charge (t.triangulatedToHeartK0 (TriangulatedK0.of E)) = 0 at h0
    rw [heart_shift_charge_eq t Z₀ hEn, Int.cast_negOnePow] at h0
    have hz0 : Z₀.charge (AbelianK0.of A) = 0 :=
      (mul_eq_zero.mp h0).resolve_left (zpow_ne_zero n (by norm_num))
    rw [WeakAbelianStabilityFunction.phase_def, hz0, Complex.weakPhase_zero] at hph
    exact ⟨1 - n, by push_cast; linarith⟩

@[simp, grind =] theorem ofHeartWeakStability_charge_apply (hHN : Z₀.HasHarderNarasimhan)
    (x : TriangulatedK0 D) :
    (ofHeartWeakStability t Z₀ hHN).charge x = Z₀.charge (t.triangulatedToHeartK0 x) := (rfl)

@[simp, grind =] theorem ofHeartWeakStability_slicing (hHN : Z₀.HasHarderNarasimhan) :
    (ofHeartWeakStability t Z₀ hHN).slicing = t.slicingOfHeartWeakStability Z₀ hHN := (rfl)

theorem ofHeartWeakStability_slicing_tStructure_zero (hHN : Z₀.HasHarderNarasimhan) :
    (ofHeartWeakStability t Z₀ hHN).slicing.tStructure 0 = t :=
  t.slicingOfHeartWeakStability_tStructure_zero Z₀ hHN

theorem ofHeartWeakStability_heartWeakStabilityFunction (hHN : Z₀.HasHarderNarasimhan)
    (E : ((ofHeartWeakStability t Z₀ hHN).slicing.tStructure 0).heart.FullSubcategory) :
    (ofHeartWeakStability t Z₀ hHN).heartWeakStabilityFunction.charge (AbelianK0.of E) =
      Z₀.charge (AbelianK0.of ⟨E.obj, (congr_arg (fun t' ↦ t'.heart E.obj)
        (ofHeartWeakStability_slicing_tStructure_zero t Z₀ hHN)).mp E.2⟩) := by
  rw [heartWeakStabilityFunction_charge_of, ofHeartWeakStability_charge_apply]
  exact congrArg Z₀.charge (t.triangulatedToHeartK0_of_ι
    ⟨E.obj, (congr_arg (fun t' ↦ t'.heart E.obj)
      (ofHeartWeakStability_slicing_tStructure_zero t Z₀ hHN)).mp E.2⟩)
end Reconstruction
@[simp, grind =] theorem ofHeartWeakStability_heartWeakStabilityFunction_eq
    (σ : WeakBridgelandPreStability D) :
    ofHeartWeakStability (σ.slicing.tStructure 0) σ.heartWeakStabilityFunction
      σ.hasHarderNarasimhan_heartWeakStabilityFunction = σ := by
  let t₀ := σ.slicing.tStructure 0
  refine WeakBridgelandPreStability.ext (TriangulatedK0.hom_ext fun X ↦ ?_)
    (Slicing.ext (funext fun φ ↦ funext fun X ↦ propext ?_))
  · rw [ofHeartWeakStability_charge_apply]
    change σ.charge (t₀.heartToTriangulatedK0 (t₀.triangulatedToHeartK0 (TriangulatedK0.of X))) = _
    rw [← t₀.heartK0Equiv_toAddMonoidHom, ← t₀.heartK0Equiv_symm_toAddMonoidHom]
    exact congrArg σ.charge (t₀.heartK0Equiv.apply_symm_apply (TriangulatedK0.of X))
  · rw [ofHeartWeakStability_slicing, TStructure.slicingOfHeartWeakStability_slice,
      TStructure.heartWeakStabilitySlice_def]; refine ⟨?_, fun hslice ↦ ?_⟩
    · rintro (h0 | ⟨n, hXn, hIoc, hss, hph⟩); · exact (σ.slicing.slice φ).prop_of_isZero h0
      exact (σ.slicing.slice_shift n φ X).mp
        ((σ.slice_iff_isWeakZSemistable_of_mem_heart hIoc ⟨X⟦n⟧, hXn⟩).mpr (Or.inr ⟨hss, hph⟩))
    · by_cases h0 : IsZero X; · exact Or.inl h0
      let m : ℤ := 1 - ⌈φ⌉
      have hIoc : φ + (m : ℝ) ∈ Set.Ioc 0 1 := by
        dsimp [m]; push_cast
        exact ⟨by linarith [Int.ceil_lt_add_one φ], by linarith [Int.le_ceil φ]⟩
      have hXm_s := (σ.slicing.slice_shift m φ X).mpr hslice
      have hXm_h := (σ.mem_tStructure_zero_heart_iff (X⟦m⟧)).mpr
        ⟨σ.slicing.slice_le_sliceIoi hIoc.1 _ hXm_s, σ.slicing.slice_le_sliceIic hIoc.2 _ hXm_s⟩
      rcases (σ.slice_iff_isWeakZSemistable_of_mem_heart hIoc ⟨X⟦m⟧, hXm_h⟩).mp hXm_s with
        hZ | ⟨hss, hph⟩
      · exact Or.inl (((shiftFunctor D (-m)).map_isZero
          (t₀.heart.ι.map_isZero hZ)).of_iso ((shiftEquiv D m).unitIso.app X))
      · exact Or.inr ⟨m, hXm_h, hIoc, hss, hph⟩
end WeakBridgelandPreStability
end WeakHeartCorrespondence

end Triangulated
end CategoryTheory
