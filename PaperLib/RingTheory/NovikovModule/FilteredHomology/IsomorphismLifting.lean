module

public import PaperLib.RingTheory.NovikovModule.FilteredHomology.SliceOperators
public import TauCeti.Algebra.Homology.SquareZero

/-!
# Filtered Isomorphism Lifting and Successive-Approximation Acyclicity

On a completed Novikov module $\widehat{M}_R(F)$ (`TauCeti.NovikovModule R F`), completeness and
separatedness of the discrete potential step filtration $V_n(F; C_0, \eta) = U_{C_0 - n\eta}^R(F)$
for any window width $\eta > 0$ allow injectivity, surjectivity, bijectivity, topological
homeomorphism, and differential acyclicity to be lifted from finite-window slices
$\overline{f}_{C, \eta}$ (`windowMap`) to stage restrictions $f^{\le C_0}$
(`restrictPotentialSubmodule`) and global maps on $\widehat{M}_R(F)$.

## Main declarations

* `NovikovModule.mem_potentialSubmodule_sub_mul_iff_of_injective_windowMap`,
  `NovikovModule.injective_restrictPotentialSubmodule_of_injective_windowMap`,
  `NovikovModule.injective_of_forall_injective_windowMap`,
  `NovikovModule.surjective_restrictPotentialSubmodule_of_surjective_windowMap`,
  `NovikovModule.map_potentialSubmodule_eq_of_surjective_windowMap`,
  `NovikovModule.surjective_of_forall_surjective_windowMap`,
  `NovikovModule.bijective_of_forall_bijective_windowMap`,
  `NovikovModule.image_potentialSubmodule_eq_of_forall_surjective_windowMap`,
  `NovikovModule.mem_potentialSubmodule_iff_of_forall_bijective_windowMap`,
  `NovikovModule.linearEquivOfBijectiveWindowMap`,
  `NovikovModule.hasPotentialShift_linearEquivOfBijectiveWindowMap_symm`,
  `NovikovModule.continuousLinearEquivOfBijectiveWindowMap`,
  `NovikovModule.image_potentialSubmodule_eq_of_forall_bijective_windowMap`: filtered
  injectivity, surjectivity, filtration reflection, and topological isomorphism lifting from
  window slices.
* `NovikovModule.subsingleton_homology_iff_ker_le_range`,
  `NovikovModule.ker_le_range_restrictPotentialSubmodule_of_acyclic_windowMap`,
  `NovikovModule.ker_eq_range_restrictPotentialSubmodule_of_acyclic_windowMap`,
  `NovikovModule.subsingleton_homology_restrictPotentialSubmodule`,
  `NovikovModule.ker_le_range_of_forall_acyclic_windowMap`,
  `NovikovModule.ker_eq_range_of_forall_acyclic_windowMap`,
  `NovikovModule.subsingleton_homology_of_forall_acyclic_windowMap`: stage and global
  acyclicity and homology vanishing via successive approximation along descending windows.
-/

@[expose] public section

noncomputable section

namespace NovikovModule

open TauCeti (NovikovModule)
open TauCeti.NovikovModule
open PaperLib.NovikovModule

/-! ### 1. Filtered injectivity, surjectivity, and topological isomorphism lifting -/

section FilteredIsomorphismLifting

variable {R S₁ S₀ : Type*} [Ring R] {F₁ : S₁ → ℝ} {F₀ : S₀ → ℝ}

/-- **Strict potential preservation along a step lattice.** If $\eta \ge 0$, $f$ has shift at most
$0$, and every window slice $\overline{f}_{C_0 - n\eta, \eta}$ ($n \in \mathbb{N}$) is injective,
then $f(x) \in U_{C_0 - n\eta}^R(F_0) \iff x \in U_{C_0 - n\eta}^R(F_1)$ for $x \in U_{C_0}^R$. -/
theorem mem_potentialSubmodule_sub_mul_iff_of_injective_windowMap
    {f : NovikovModule R F₁ →ₗ[R] NovikovModule R F₀} (hf : HasPotentialShift f 0)
    {C₀ η : ℝ} (hη : 0 ≤ η)
    (hinj : ∀ n : ℕ, Function.Injective (windowMap f hf (C₀ - n * η) η))
    {x : NovikovModule R F₁} (hx : x ∈ potentialSubmodule R F₁ C₀) (n : ℕ) :
    f x ∈ potentialSubmodule R F₀ (C₀ - n * η) ↔
      x ∈ potentialSubmodule R F₁ (C₀ - n * η) := by
  refine ⟨?_, fun hxn ↦ HasPotentialShift.mem_potentialSubmodule_zero hf hxn⟩
  induction n with
  | zero => intro _; simpa using hx
  | succ k ih =>
    intro hfk1
    have hxk : x ∈ potentialSubmodule R F₁ (C₀ - k * η) :=
      ih (monotone_potentialSubmodule (by push_cast; linarith) hfk1)
    have hzero : windowMap f hf (C₀ - k * η) η (Submodule.Quotient.mk ⟨x, hxk⟩) = 0 := by
      rw [windowMap_mk, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.subtype_apply,
        restrictPotentialSubmodule_coe]
      exact monotone_potentialSubmodule (by push_cast; linarith) hfk1
    have hmk0 : (Submodule.Quotient.mk ⟨x, hxk⟩ : WindowQuotient R F₁ (C₀ - k * η) η) = 0 :=
      hinj k (hzero.trans (map_zero _).symm)
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.subtype_apply] at hmk0
    exact monotone_potentialSubmodule (by push_cast; linarith) hmk0

/-- **Stage injectivity from injective window slices.** -/
theorem injective_restrictPotentialSubmodule_of_injective_windowMap
    {f : NovikovModule R F₁ →ₗ[R] NovikovModule R F₀} (hf : HasPotentialShift f 0)
    {C₀ η : ℝ} (hη : 0 < η)
    (hinj : ∀ n : ℕ, Function.Injective (windowMap f hf (C₀ - n * η) η)) :
    Function.Injective (restrictPotentialSubmodule f hf C₀) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro x hx
  have hfx : f x.1 = 0 := congrArg Subtype.val (LinearMap.mem_ker.1 hx)
  refine Subtype.ext
    ((isCompleteFiltration_stepFiltration (R := R) (F := F₁) (C₀ := C₀) hη).eq_zero_of_forall_mem
      x.1 fun n ↦
        (mem_potentialSubmodule_sub_mul_iff_of_injective_windowMap hf hη.le hinj x.2 n).1
          (hfx ▸ zero_mem _))

/-- **Global injectivity from injective window slices.** -/
theorem injective_of_forall_injective_windowMap
    {f : NovikovModule R F₁ →ₗ[R] NovikovModule R F₀} (hf : HasPotentialShift f 0)
    {η : ℝ} (hη : 0 < η) (hinj : ∀ C : ℝ, Function.Injective (windowMap f hf C η)) :
    Function.Injective f := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro x hx
  obtain ⟨C₀, hxC₀⟩ := exists_mem_potentialFiltration x
  have hinjC₀ := injective_restrictPotentialSubmodule_of_injective_windowMap hf hη
    (C₀ := C₀) fun n ↦ hinj (C₀ - n * η)
  exact congrArg Subtype.val
    (hinjC₀ (a₁ := ⟨x, mem_potentialSubmodule_iff_mem_potentialFiltration.2 hxC₀⟩)
      ((Subtype.ext (LinearMap.mem_ker.1 hx)).trans (map_zero _).symm))

/-- **Stage surjectivity from surjective window slices.** -/
theorem surjective_restrictPotentialSubmodule_of_surjective_windowMap
    {f : NovikovModule R F₁ →ₗ[R] NovikovModule R F₀} (hf : HasPotentialShift f 0)
    {C₀ η : ℝ} (hη : 0 < η)
    (hsurj : ∀ n : ℕ, Function.Surjective (windowMap f hf (C₀ - n * η) η)) :
    Function.Surjective (restrictPotentialSubmodule f hf C₀) := by
  have hS : Set.SurjOn f (stepFiltration R F₁ C₀ η 0) (stepFiltration R F₀ C₀ η 0) := by
    refine (isCompleteFiltration_stepFiltration (R := R) (F := F₁) (C₀ := C₀) hη).surjOn
      (G := stepFiltration R F₀ C₀ η)
      (isCompleteFiltration_stepFiltration (R := R) (F := F₀) (C₀ := C₀) hη).eq_zero_of_forall_mem f
      (fun n ↦ hf.map_stepFiltration_le_of_nonpos le_rfl C₀ η n) fun n z hz ↦ ?_
    obtain ⟨q, hq⟩ := hsurj n (Submodule.Quotient.mk ⟨z, hz⟩)
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [windowMap_mk, Submodule.Quotient.eq, Submodule.mem_comap, Submodule.subtype_apply,
      Submodule.coe_sub, restrictPotentialSubmodule_coe] at hq
    refine ⟨x.1, x.2, monotone_potentialSubmodule ?_ (by simpa only [neg_sub] using neg_mem hq)⟩
    push_cast; linarith
  intro y
  obtain ⟨x, hx, hxy⟩ := hS (by simp : y.1 ∈ stepFiltration R F₀ C₀ η 0)
  exact ⟨⟨x, by rwa [← stepFiltration_zero (η := η)]⟩, Subtype.ext hxy⟩

/-- Submodule image formulation of stage surjectivity: $f(U_{C_0}^R(F_1)) = U_{C_0}^R(F_0)$. -/
theorem map_potentialSubmodule_eq_of_surjective_windowMap
    {f : NovikovModule R F₁ →ₗ[R] NovikovModule R F₀} (hf : HasPotentialShift f 0)
    {C₀ η : ℝ} (hη : 0 < η)
    (hsurj : ∀ n : ℕ, Function.Surjective (windowMap f hf (C₀ - n * η) η)) :
    (potentialSubmodule R F₁ C₀).map f = potentialSubmodule R F₀ C₀ := by
  refine le_antisymm
    (fun _ ⟨_, hx, h⟩ ↦ h ▸ HasPotentialShift.mem_potentialSubmodule_zero hf hx) fun y hy ↦ ?_
  obtain ⟨x, hx⟩ := surjective_restrictPotentialSubmodule_of_surjective_windowMap hf hη hsurj
    ⟨y, hy⟩
  exact ⟨x.1, x.2, congrArg Subtype.val hx⟩

/-- **Global surjectivity from surjective window slices.** -/
theorem surjective_of_forall_surjective_windowMap
    {f : NovikovModule R F₁ →ₗ[R] NovikovModule R F₀} (hf : HasPotentialShift f 0)
    {η : ℝ} (hη : 0 < η) (hsurj : ∀ C : ℝ, Function.Surjective (windowMap f hf C η)) :
    Function.Surjective f := by
  intro y
  obtain ⟨C₀, hyC₀⟩ := exists_mem_potentialFiltration y
  obtain ⟨x, hx⟩ := surjective_restrictPotentialSubmodule_of_surjective_windowMap hf hη
    (C₀ := C₀) (fun n ↦ hsurj (C₀ - n * η))
    ⟨y, mem_potentialSubmodule_iff_mem_potentialFiltration.2 hyC₀⟩
  exact ⟨x.1, congrArg Subtype.val hx⟩

/-- **Global bijectivity from bijective window slices.** -/
theorem bijective_of_forall_bijective_windowMap
    {f : NovikovModule R F₁ →ₗ[R] NovikovModule R F₀} (hf : HasPotentialShift f 0)
    {η : ℝ} (hη : 0 < η) (hbij : ∀ C : ℝ, Function.Bijective (windowMap f hf C η)) :
    Function.Bijective f :=
  ⟨injective_of_forall_injective_windowMap hf hη fun C ↦ (hbij C).1,
   surjective_of_forall_surjective_windowMap hf hη fun C ↦ (hbij C).2⟩

/-- Set-image filtration preservation for surjective window slices:
$f '' U_C^R(F_1) = U_C^R(F_0)$ for every $C \in \mathbb{R}$. -/
theorem image_potentialSubmodule_eq_of_forall_surjective_windowMap
    {f : NovikovModule R F₁ →ₗ[R] NovikovModule R F₀} (hf : HasPotentialShift f 0)
    {η : ℝ} (hη : 0 < η) (hsurj : ∀ C : ℝ, Function.Surjective (windowMap f hf C η)) (C : ℝ) :
    f '' (potentialSubmodule R F₁ C : Set (NovikovModule R F₁)) =
      (potentialSubmodule R F₀ C : Set (NovikovModule R F₀)) :=
  congrArg SetLike.coe (map_potentialSubmodule_eq_of_surjective_windowMap hf hη
    (C₀ := C) fun n ↦ hsurj (C - n * η))

/-- Exact filtration reflection under globally bijective window slices:
$f(x) \in U_C^R(F_0) \iff x \in U_C^R(F_1)$. -/
theorem mem_potentialSubmodule_iff_of_forall_bijective_windowMap
    {f : NovikovModule R F₁ →ₗ[R] NovikovModule R F₀} (hf : HasPotentialShift f 0)
    {η : ℝ} (hη : 0 < η) (hbij : ∀ C : ℝ, Function.Bijective (windowMap f hf C η))
    {C : ℝ} {x : NovikovModule R F₁} :
    f x ∈ potentialSubmodule R F₀ C ↔ x ∈ potentialSubmodule R F₁ C := by
  refine ⟨fun hfx ↦ ?_, fun hx ↦ HasPotentialShift.mem_potentialSubmodule_zero hf hx⟩
  rw [← map_potentialSubmodule_eq_of_surjective_windowMap hf hη
    (C₀ := C) fun n ↦ (hbij (C - n * η)).2, Submodule.mem_map] at hfx
  obtain ⟨x', hx', hx'eq⟩ := hfx
  exact (injective_of_forall_injective_windowMap hf hη (fun D ↦ (hbij D).1) hx'eq) ▸ hx'

/-- **Filtered $R$-linear isomorphism lifting.** -/
def linearEquivOfBijectiveWindowMap
    (f : NovikovModule R F₁ →ₗ[R] NovikovModule R F₀) (hf : HasPotentialShift f 0)
    {η : ℝ} (hη : 0 < η) (hbij : ∀ C : ℝ, Function.Bijective (windowMap f hf C η)) :
    NovikovModule R F₁ ≃ₗ[R] NovikovModule R F₀ :=
  LinearEquiv.ofBijective f (bijective_of_forall_bijective_windowMap hf hη hbij)

/-- Evaluating `linearEquivOfBijectiveWindowMap` at `x` returns `f x`. -/
@[simp, grind =]
theorem linearEquivOfBijectiveWindowMap_apply
    (f : NovikovModule R F₁ →ₗ[R] NovikovModule R F₀) (hf : HasPotentialShift f 0)
    {η : ℝ} (hη : 0 < η) (hbij : ∀ C : ℝ, Function.Bijective (windowMap f hf C η))
    (x : NovikovModule R F₁) : linearEquivOfBijectiveWindowMap f hf hη hbij x = f x := rfl

/-- The inverse of `linearEquivOfBijectiveWindowMap` also has potential shift at most $0$. -/
theorem hasPotentialShift_linearEquivOfBijectiveWindowMap_symm
    (f : NovikovModule R F₁ →ₗ[R] NovikovModule R F₀) (hf : HasPotentialShift f 0)
    {η : ℝ} (hη : 0 < η) (hbij : ∀ C : ℝ, Function.Bijective (windowMap f hf C η)) :
    HasPotentialShift (linearEquivOfBijectiveWindowMap f hf hη hbij).symm.toLinearMap 0 := by
  intro D y hy
  rw [add_zero, ← mem_potentialSubmodule_iff_mem_potentialFiltration]
  rw [← mem_potentialSubmodule_iff_mem_potentialFiltration] at hy
  rw [← mem_potentialSubmodule_iff_of_forall_bijective_windowMap hf hη hbij]
  change linearEquivOfBijectiveWindowMap f hf hη hbij
    ((linearEquivOfBijectiveWindowMap f hf hη hbij).symm y) ∈ potentialSubmodule R F₀ D
  rwa [(linearEquivOfBijectiveWindowMap f hf hη hbij).apply_symm_apply y]

/-- **Filtered topological isomorphism lifting.** -/
def continuousLinearEquivOfBijectiveWindowMap
    (f : NovikovModule R F₁ →ₗ[R] NovikovModule R F₀) (hf : HasPotentialShift f 0)
    {η : ℝ} (hη : 0 < η) (hbij : ∀ C : ℝ, Function.Bijective (windowMap f hf C η)) :
    NovikovModule R F₁ ≃L[R] NovikovModule R F₀ where
  toLinearEquiv := linearEquivOfBijectiveWindowMap f hf hη hbij
  continuous_toFun := by rw [LinearEquiv.toFun_eq_coe]; exact hf.continuous.congr fun _ ↦ rfl
  continuous_invFun := by
    rw [LinearEquiv.invFun_eq_symm]
    exact (hasPotentialShift_linearEquivOfBijectiveWindowMap_symm f hf hη hbij).continuous.congr
      fun _ ↦ rfl

/-- Evaluating `continuousLinearEquivOfBijectiveWindowMap` at `x` returns `f x`. -/
@[simp, grind =]
theorem continuousLinearEquivOfBijectiveWindowMap_apply
    (f : NovikovModule R F₁ →ₗ[R] NovikovModule R F₀) (hf : HasPotentialShift f 0)
    {η : ℝ} (hη : 0 < η) (hbij : ∀ C : ℝ, Function.Bijective (windowMap f hf C η))
    (x : NovikovModule R F₁) :
    continuousLinearEquivOfBijectiveWindowMap f hf hη hbij x = f x := rfl

/-- Evaluating `(continuousLinearEquivOfBijectiveWindowMap ...).symm` at `y` coincides with
`(linearEquivOfBijectiveWindowMap ...).symm y`. -/
@[simp, grind =]
theorem continuousLinearEquivOfBijectiveWindowMap_symm_apply
    (f : NovikovModule R F₁ →ₗ[R] NovikovModule R F₀) (hf : HasPotentialShift f 0)
    {η : ℝ} (hη : 0 < η) (hbij : ∀ C : ℝ, Function.Bijective (windowMap f hf C η))
    (y : NovikovModule R F₀) :
    (continuousLinearEquivOfBijectiveWindowMap f hf hη hbij).symm y =
      (linearEquivOfBijectiveWindowMap f hf hη hbij).symm y := rfl

/-- Set-image filtration preservation for bijective window slices:
$f '' U_C^R(F_1) = U_C^R(F_0)$ for every $C \in \mathbb{R}$. -/
theorem image_potentialSubmodule_eq_of_forall_bijective_windowMap
    {f : NovikovModule R F₁ →ₗ[R] NovikovModule R F₀} (hf : HasPotentialShift f 0)
    {η : ℝ} (hη : 0 < η) (hbij : ∀ C : ℝ, Function.Bijective (windowMap f hf C η)) (C : ℝ) :
    f '' (potentialSubmodule R F₁ C : Set (NovikovModule R F₁)) =
      (potentialSubmodule R F₀ C : Set (NovikovModule R F₀)) :=
  image_potentialSubmodule_eq_of_forall_surjective_windowMap hf hη (fun D ↦ (hbij D).2) C

end FilteredIsomorphismLifting

/-! ### 2. Successive-approximation stage and global acyclicity -/

section Acyclicity

/-- For a square-zero endomorphism $d$, `d.homology hd` is a `Subsingleton` if and only if
$\ker(d) \le \mathrm{im}(d)$. -/
theorem subsingleton_homology_iff_ker_le_range {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {d : Module.End R M} (hd : d ∘ₗ d = 0) :
    Subsingleton (d.homology hd) ↔ LinearMap.ker d ≤ LinearMap.range d := by
  rw [Submodule.Quotient.subsingleton_iff, Submodule.eq_top_iff']
  exact ⟨fun h z hz ↦ h ⟨z, hz⟩, fun h z ↦ h z.2⟩

variable {R S : Type*} [Ring R] {F : S → ℝ}

/-- **Stage acyclicity by successive approximation.** -/
theorem ker_le_range_restrictPotentialSubmodule_of_acyclic_windowMap
    {d : Module.End R (NovikovModule R F)} (hd : d ∘ₗ d = 0) (hd0 : HasPotentialShift d 0)
    {C₀ η : ℝ} (hη : 0 < η)
    (hacyc : ∀ n : ℕ, LinearMap.ker (windowMap d hd0 (C₀ - n * η) η) ≤
      LinearMap.range (windowMap d hd0 (C₀ - n * η) η)) :
    LinearMap.ker (restrictPotentialSubmodule d hd0 C₀) ≤
      LinearMap.range (restrictPotentialSubmodule d hd0 C₀) := by
  intro z hz
  have hdz : d z.1 = 0 := congrArg Subtype.val (LinearMap.mem_ker.1 hz)
  have hd2 : ∀ a, d (d a) = 0 := fun a ↦ congr($hd a)
  have hstep : ∀ (n : ℕ) (w : NovikovModule R F),
      w ∈ stepFiltration R F C₀ η n → d w = 0 →
      ∃ u ∈ stepFiltration R F C₀ η n, w - d u ∈ stepFiltration R F C₀ η (n + 1) := by
    intro n w hw hdw
    have hker : Submodule.Quotient.mk ⟨w, hw⟩ ∈
        LinearMap.ker (windowMap d hd0 (C₀ - n * η) η) := by
      rw [LinearMap.mem_ker, windowMap_mk, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
        Submodule.subtype_apply, restrictPotentialSubmodule_coe, hdw]
      exact zero_mem _
    obtain ⟨q, hq⟩ := hacyc n hker
    obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [windowMap_mk, Submodule.Quotient.eq, Submodule.mem_comap, Submodule.subtype_apply,
      Submodule.coe_sub, restrictPotentialSubmodule_coe] at hq
    refine ⟨u.1, u.2, monotone_potentialSubmodule ?_ (by simpa only [neg_sub] using neg_mem hq)⟩
    push_cast; linarith
  let seq : (n : ℕ) → {x : NovikovModule R F //
      z.1 - d x ∈ stepFiltration R F C₀ η n ∧ d (z.1 - d x) = 0} :=
    fun n ↦ Nat.rec ⟨0, by simp, by simp [hdz]⟩
      (fun n xn ↦
        let hun := hstep n (z.1 - d xn.1) xn.2.1 xn.2.2
        ⟨xn.1 + hun.choose, by rw [map_add, ← sub_sub]; exact hun.choose_spec.2,
          by simp [hdz, hd2]⟩) n
  obtain ⟨L, hL⟩ :=
    (isCompleteFiltration_stepFiltration (R := R) (F := F) (C₀ := C₀) hη).exists_limit
      (fun n ↦ (seq n).1) fun n ↦ by
        have hdiff : (seq (n + 1)).1 - (seq n).1 =
            (hstep n (z.1 - d (seq n).1) (seq n).2.1 (seq n).2.2).choose :=
          add_sub_cancel_left _ _
        rw [hdiff]
        exact (hstep n (z.1 - d (seq n).1) (seq n).2.1 (seq n).2.2).choose_spec.1
  have hL0 : L ∈ stepFiltration R F C₀ η 0 := by simpa [seq] using hL 0
  refine ⟨⟨L, by rwa [← stepFiltration_zero (η := η)]⟩, Subtype.ext ?_⟩
  rw [restrictPotentialSubmodule_coe]; symm
  refine sub_eq_zero.1
    ((isCompleteFiltration_stepFiltration (R := R) (F := F) (C₀ := C₀) hη).eq_zero_of_forall_mem _
      fun n ↦ ?_)
  rw [show z.1 - d L = (z.1 - d (seq n).1) - d (L - (seq n).1) by
    rw [map_sub, sub_sub_sub_cancel_right]]
  exact sub_mem (seq n).2.1 (hd0.map_stepFiltration_le_of_nonpos le_rfl C₀ η n ⟨_, hL n, rfl⟩)

/-- Exactness equality $\ker(d^{\le C_0}) = \mathrm{im}(d^{\le C_0})$ on $U_{C_0}^R(F)$. -/
theorem ker_eq_range_restrictPotentialSubmodule_of_acyclic_windowMap
    {d : Module.End R (NovikovModule R F)} (hd : d ∘ₗ d = 0) (hd0 : HasPotentialShift d 0)
    {C₀ η : ℝ} (hη : 0 < η)
    (hacyc : ∀ n : ℕ, LinearMap.ker (windowMap d hd0 (C₀ - n * η) η) ≤
      LinearMap.range (windowMap d hd0 (C₀ - n * η) η)) :
    LinearMap.ker (restrictPotentialSubmodule d hd0 C₀) =
      LinearMap.range (restrictPotentialSubmodule d hd0 C₀) := by
  refine le_antisymm
    (ker_le_range_restrictPotentialSubmodule_of_acyclic_windowMap hd hd0 hη hacyc) fun _ ⟨x, h⟩ ↦ ?_
  rw [← h, LinearMap.mem_ker, ← LinearMap.comp_apply,
    restrictPotentialSubmodule_comp_self hd hd0 C₀, LinearMap.zero_apply]

/-- Stage homology vanishing $H(U_{C_0}^R(F), d^{\le C_0}) = 0$ from acyclic window slices. -/
theorem subsingleton_homology_restrictPotentialSubmodule
    {d : Module.End R (NovikovModule R F)} (hd : d ∘ₗ d = 0) (hd0 : HasPotentialShift d 0)
    {C₀ η : ℝ} (hη : 0 < η)
    (hacyc : ∀ n : ℕ, Subsingleton
      ((windowMap d hd0 (C₀ - n * η) η).homology
        (windowMap_comp_self hd hd0 (C₀ - n * η) η))) :
    Subsingleton ((restrictPotentialSubmodule d hd0 C₀).homology
      (restrictPotentialSubmodule_comp_self hd hd0 C₀)) :=
  (subsingleton_homology_iff_ker_le_range _).2 <|
    ker_le_range_restrictPotentialSubmodule_of_acyclic_windowMap hd hd0 hη fun n ↦
      (subsingleton_homology_iff_ker_le_range _).1 (hacyc n)

/-- **Global acyclicity ($\ker(d) \le \mathrm{im}(d)$) from acyclic window slices.** -/
theorem ker_le_range_of_forall_acyclic_windowMap
    {d : Module.End R (NovikovModule R F)} (hd : d ∘ₗ d = 0) (hd0 : HasPotentialShift d 0)
    {η : ℝ} (hη : 0 < η)
    (hacyc : ∀ C : ℝ, LinearMap.ker (windowMap d hd0 C η) ≤
      LinearMap.range (windowMap d hd0 C η)) : LinearMap.ker d ≤ LinearMap.range d := by
  intro z hz
  obtain ⟨C₀, hzC₀⟩ := exists_mem_potentialFiltration z
  have hker : (⟨z, mem_potentialSubmodule_iff_mem_potentialFiltration.2 hzC₀⟩ :
      potentialSubmodule R F C₀) ∈ LinearMap.ker (restrictPotentialSubmodule d hd0 C₀) :=
    Subtype.ext (LinearMap.mem_ker.1 hz)
  obtain ⟨x, hx⟩ := ker_le_range_restrictPotentialSubmodule_of_acyclic_windowMap hd hd0 hη
    (C₀ := C₀) (fun n ↦ hacyc (C₀ - n * η)) hker
  exact ⟨x.1, congrArg Subtype.val hx⟩

/-- **Global exactness ($\ker(d) = \mathrm{im}(d)$) from acyclic window slices.** -/
theorem ker_eq_range_of_forall_acyclic_windowMap
    {d : Module.End R (NovikovModule R F)} (hd : d ∘ₗ d = 0) (hd0 : HasPotentialShift d 0)
    {η : ℝ} (hη : 0 < η)
    (hacyc : ∀ C : ℝ, LinearMap.ker (windowMap d hd0 C η) ≤
      LinearMap.range (windowMap d hd0 C η)) : LinearMap.ker d = LinearMap.range d := by
  refine le_antisymm (ker_le_range_of_forall_acyclic_windowMap hd hd0 hη hacyc) fun _ ⟨x, h⟩ ↦ ?_
  rw [← h, LinearMap.mem_ker, ← LinearMap.comp_apply, hd, LinearMap.zero_apply]

/-- **Global homology vanishing ($H(\widehat{M}_R(F), d) = 0$) from acyclic window slices.** -/
theorem subsingleton_homology_of_forall_acyclic_windowMap
    {d : Module.End R (NovikovModule R F)} (hd : d ∘ₗ d = 0) (hd0 : HasPotentialShift d 0)
    {η : ℝ} (hη : 0 < η)
    (hacyc : ∀ C : ℝ, Subsingleton
      ((windowMap d hd0 C η).homology (windowMap_comp_self hd hd0 C η))) :
    Subsingleton (d.homology hd) :=
  (subsingleton_homology_iff_ker_le_range hd).2 <|
    ker_le_range_of_forall_acyclic_windowMap hd hd0 hη fun C ↦
      (subsingleton_homology_iff_ker_le_range _).1 (hacyc C)

end Acyclicity

end NovikovModule
