module

public import PaperLib.RingTheory.NovikovModule.PotentialOrder
public import TauCeti.LinearAlgebra.Submodule.CompleteFiltration

/-!
# Discrete Potential Step Filtrations and Potential-Shift Operators

Sampling the potential-cutoff filtration $U_C^R(F)$ on a completed Novikov module
$\widehat{M}_R(F)$ (`TauCeti.NovikovModule R F`) along descending arithmetic progressions of step
$\eta > 0$ yields discrete submodule filtrations $V_n(F; C_0, \eta) = U_{C_0 - n\eta}^R(F)$
(`stepFiltration`) and their bounded restrictions $V_n^{\le C_0}(F; \eta)$
(`boundedStepFiltration`). Every positive step $\eta > 0$ makes both filtrations complete and
separated (`TauCeti.IsCompleteFiltration`) with unique filtration limits.

This module also develops uniform potential-shift bounds (`HasPotentialShift`) and strictly
potential-contracting endomorphisms (`IsStrictlyContracting`) on completed Novikov modules,
establishing their algebraic closure properties, continuity for the potential-cutoff topology,
action on discrete step filtrations, and equivalence with supported kernel representations.

## Main declarations

- `TauCeti.NovikovModule.stepFiltration`, `TauCeti.NovikovModule.boundedStepFiltration`,
  `TauCeti.NovikovModule.isCompleteFiltration_stepFiltration`,
  `TauCeti.NovikovModule.stepFiltration_limit_unique`,
  `TauCeti.NovikovModule.isCompleteFiltration_boundedStepFiltration`,
  `TauCeti.NovikovModule.boundedStepFiltration_limit_unique`: discrete potential step filtrations
  $V_n(F; C_0, \eta)$ and their restrictions $V_n^{\le C_0}(F; \eta)$, proved complete and
  separated for every $\eta > 0$ with unique limits.
- `TauCeti.NovikovModule.HasPotentialShift`, `TauCeti.NovikovModule.IsStrictlyContracting`,
  `TauCeti.NovikovModule.HasPotentialShift.continuous`,
  `TauCeti.NovikovModule.HasPotentialShift.map_stepFiltration_le_of_nonpos`,
  `TauCeti.NovikovModule.HasPotentialShift.map_stepFiltration_le_succ`,
  `TauCeti.NovikovModule.hasPotentialShift_iff_exists_kernelMap`,
  `TauCeti.NovikovModule.isStrictlyContracting_kernelMap`,
  `TauCeti.NovikovModule.HasPotentialShift.smul`: uniform potential-shift bounds
  $f(U_D(F_1)) \subseteq U_{D + C}(F_0)$ and strictly potential-contracting endomorphisms, with
  algebraic closure properties, continuity, and equivalence with supported kernel representations.
- `TauCeti.NovikovModule.hasPotentialShift_id_negNatPotential`,
  `TauCeti.NovikovModule.not_hasPotentialShift_id_negNatPotential`: positive and negative
  `[Nontrivial]` witnesses for `HasPotentialShift`.
-/

@[expose] public section

open Filter Function Set Topology Uniformity

namespace TauCeti

namespace NovikovModule

open PaperLib.NovikovModule

/-! ### 1. Discrete potential step filtrations and complete separatedness -/

section StepFiltration

variable (R : Type*) [Ring R] {S : Type*} (F : S → ℝ) (C₀ η : ℝ)

/-- The discrete potential step filtration $V_n(F; C_0, \eta) := U_{C_0 - n\eta}^R(F)$ on
`NovikovModule R F`, consisting at step `n : ℕ` of all completed combinations whose coefficients
vanish at every generator `s : S` satisfying `C₀ - n * η < F s`. -/
def stepFiltration (n : ℕ) : Submodule R (NovikovModule R F) :=
  potentialSubmodule R F (C₀ - n * η)

variable {R F C₀ η}

/-- Unfolding characterization of `stepFiltration` in terms of `potentialSubmodule`. -/
theorem stepFiltration_def (n : ℕ) :
    stepFiltration R F C₀ η n = potentialSubmodule R F (C₀ - n * η) :=
  rfl

/-- Membership characterization for step `n` of `stepFiltration R F C₀ η`. -/
@[simp, grind =]
theorem mem_stepFiltration {n : ℕ} {a : NovikovModule R F} :
    a ∈ stepFiltration R F C₀ η n ↔ ∀ s, C₀ - n * η < F s → a.val s = 0 :=
  Iff.rfl

/-- Membership in step `n` of `stepFiltration R F C₀ η` is equivalent to membership in the
additive potential filtration subgroup `potentialFiltration R F (C₀ - n * η)`. -/
theorem mem_stepFiltration_iff_mem_potentialFiltration {n : ℕ} {a : NovikovModule R F} :
    a ∈ stepFiltration R F C₀ η n ↔ a ∈ potentialFiltration R F (C₀ - n * η) :=
  mem_potentialSubmodule_iff_mem_potentialFiltration

/-- Underlying additive subgroup identification `(stepFiltration R F C₀ η n).toAddSubgroup =
potentialFiltration R F (C₀ - n * η)`. -/
theorem stepFiltration_toAddSubgroup (n : ℕ) :
    (stepFiltration R F C₀ η n).toAddSubgroup = potentialFiltration R F (C₀ - n * η) :=
  toAddSubgroup_potentialSubmodule (C₀ - n * η)

/-- At `n = 0`, `stepFiltration R F C₀ η 0` coincides with `potentialSubmodule R F C₀`. -/
@[simp, grind =]
theorem stepFiltration_zero (C₀ η : ℝ) :
    stepFiltration R F C₀ η 0 = potentialSubmodule R F C₀ := by
  simp [stepFiltration]

/-- Shifting the step index by `1` lowers the base potential level from `C₀` to `C₀ - η`. -/
theorem stepFiltration_succ (n : ℕ) :
    stepFiltration R F C₀ η (n + 1) = stepFiltration R F (C₀ - η) η n := by
  change potentialSubmodule R F (C₀ - (n + 1 : ℕ) * η) =
    potentialSubmodule R F (C₀ - η - n * η)
  congr 1
  push_cast
  ring

/-- For nonnegative step `η ≥ 0`, `stepFiltration R F C₀ η` is antitone in `n`. -/
theorem antitone_stepFiltration (hη : 0 ≤ η) : Antitone (stepFiltration R F C₀ η) := by
  intro m n hmn
  refine monotone_potentialSubmodule ?_
  have hmul : (m : ℝ) * η ≤ (n : ℝ) * η :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hmn) hη
  linarith

/-- Each step submodule `stepFiltration R F C₀ η n` is closed in the potential-cutoff topology. -/
theorem isClosed_stepFiltration (n : ℕ) :
    IsClosed (stepFiltration R F C₀ η n : Set (NovikovModule R F)) := by
  have heq : (stepFiltration R F C₀ η n : Set (NovikovModule R F)) =
      (potentialFiltration R F (C₀ - n * η) : Set (NovikovModule R F)) := by
    ext a
    exact mem_stepFiltration_iff_mem_potentialFiltration
  rw [heq]
  exact isClosed_potentialFiltration (C₀ - n * η)

variable (R F C₀ η) in
/-- The restricted discrete potential step filtration
$V_n^{\le C_0}(F; \eta) := V_n(F; C_0, \eta) \cap U_{C_0}^R(F)$ viewed as a descending filtration of
`stepFiltration R F C₀ η 0` by `R`-submodules via preimage along the submodule inclusion. -/
def boundedStepFiltration (n : ℕ) : Submodule R (stepFiltration R F C₀ η 0) :=
  (stepFiltration R F C₀ η n).comap (stepFiltration R F C₀ η 0).subtype

/-- Unfolding characterization of `boundedStepFiltration`. -/
theorem boundedStepFiltration_def (n : ℕ) :
    boundedStepFiltration R F C₀ η n =
      (stepFiltration R F C₀ η n).comap (stepFiltration R F C₀ η 0).subtype :=
  rfl

/-- Membership characterization for `boundedStepFiltration R F C₀ η n`. -/
@[simp, grind =]
theorem mem_boundedStepFiltration {n : ℕ} {a : stepFiltration R F C₀ η 0} :
    a ∈ boundedStepFiltration R F C₀ η n ↔ (a : NovikovModule R F) ∈ stepFiltration R F C₀ η n :=
  Iff.rfl

/-- At `n = 0`, `boundedStepFiltration R F C₀ η 0` is the whole ambient submodule `⊤`. -/
@[simp]
theorem boundedStepFiltration_zero : boundedStepFiltration R F C₀ η 0 = ⊤ := by
  ext a
  exact iff_true_intro a.2

/-- For `η ≥ 0`, `boundedStepFiltration R F C₀ η` is antitone in `n`. -/
theorem antitone_boundedStepFiltration (hη : 0 ≤ η) :
    Antitone (boundedStepFiltration R F C₀ η) :=
  fun _ _ hmn _ ha ↦ antitone_stepFiltration hη hmn ha

/-- Pushing `boundedStepFiltration R F C₀ η n` forward into `NovikovModule R F` recovers the
intersection `stepFiltration R F C₀ η n ⊓ stepFiltration R F C₀ η 0` (which equals
`stepFiltration R F C₀ η n` when `0 ≤ η`). -/
theorem map_subtype_boundedStepFiltration (n : ℕ) :
    (boundedStepFiltration R F C₀ η n).map (stepFiltration R F C₀ η 0).subtype =
      stepFiltration R F C₀ η n ⊓ stepFiltration R F C₀ η 0 := by
  ext a
  simp only [Submodule.mem_map, mem_boundedStepFiltration, Submodule.subtype_apply,
    Submodule.mem_inf]
  exact ⟨fun ⟨x, hx, hxa⟩ ↦ ⟨hxa ▸ hx, hxa ▸ x.2⟩, fun ⟨hn, h0⟩ ↦ ⟨⟨a, h0⟩, hn, rfl⟩⟩

private lemma stepFiltration_sub_mem_of_le (hη : 0 ≤ η) {x : ℕ → NovikovModule R F}
    (hx : ∀ n, x (n + 1) - x n ∈ stepFiltration R F C₀ η n) {n m : ℕ} (hnm : n ≤ m) :
    x m - x n ∈ stepFiltration R F C₀ η n := by
  induction m, hnm using Nat.le_induction with
  | base => simp
  | succ m hnm ih =>
    have hstep : x (m + 1) - x m ∈ stepFiltration R F C₀ η n :=
      antitone_stepFiltration hη hnm (hx m)
    simpa only [sub_add_sub_cancel] using add_mem hstep ih

/-- For every base level `C₀ : ℝ` and positive step `η > 0`, the discrete potential step filtration
`stepFiltration R F C₀ η` on `NovikovModule R F` is complete and separated: its intersection
vanishes, and every sequence `(x_n)` with `x_{n+1} - x_n ∈ V_n` admits a limit `L` satisfying
`L - x_n ∈ V_n` for all `n : ℕ`. -/
theorem isCompleteFiltration_stepFiltration (hη : 0 < η) :
    IsCompleteFiltration (stepFiltration R F C₀ η) where
  antitone := antitone_stepFiltration hη.le
  eq_zero_of_forall_mem x hx := by
    refine eq_zero_of_forall_mem_potentialFiltration fun C ↦ ?_
    obtain ⟨n, hn⟩ := Archimedean.arch (C₀ - C) hη
    have hn' : C₀ - (n : ℝ) * η ≤ C := by
      rw [nsmul_eq_mul] at hn
      linarith
    exact monotone_potentialFiltration hn'
      (mem_stepFiltration_iff_mem_potentialFiltration.mp (hx n))
  exists_limit x hx := by
    have hcauchy : CauchySeq x := by
      rw [CauchySeq, hasBasis_uniformity.cauchy_iff]
      refine ⟨inferInstance, fun C _ ↦ ?_⟩
      obtain ⟨n, hn⟩ := Archimedean.arch (C₀ - C) hη
      have hn' : C₀ - (n : ℝ) * η ≤ C := by
        rw [nsmul_eq_mul] at hn
        linarith
      refine ⟨range fun k : ℕ ↦ x (n + k), ?_, ?_⟩
      · rw [mem_map]
        filter_upwards [eventually_ge_atTop n] with m hm
        exact ⟨m - n, by simp [Nat.add_sub_of_le hm]⟩
      · rintro _ ⟨j, rfl⟩ _ ⟨k, rfl⟩
        have hj := stepFiltration_sub_mem_of_le hη.le hx (Nat.le_add_right n j)
        have hk := stepFiltration_sub_mem_of_le hη.le hx (Nat.le_add_right n k)
        have hjk : x (n + k) - x (n + j) ∈ stepFiltration R F C₀ η n := by
          simpa only [sub_sub_sub_cancel_right] using sub_mem hk hj
        exact monotone_potentialFiltration hn'
          (mem_stepFiltration_iff_mem_potentialFiltration.mp hjk)
    obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
    refine ⟨L, fun n ↦ ?_⟩
    rw [mem_stepFiltration_iff_mem_potentialFiltration]
    refine (isClosed_potentialFiltration (C₀ - n * η)).mem_of_tendsto
      (hL.sub tendsto_const_nhds) ?_
    filter_upwards [eventually_ge_atTop n] with m hm
    exact mem_stepFiltration_iff_mem_potentialFiltration.mp
      (stepFiltration_sub_mem_of_le hη.le hx hm)

/-- Limits with respect to `stepFiltration R F C₀ η` (`η > 0`) are unique. -/
theorem stepFiltration_limit_unique (hη : 0 < η) {x : ℕ → NovikovModule R F}
    {L₁ L₂ : NovikovModule R F}
    (hL₁ : ∀ n, L₁ - x n ∈ stepFiltration R F C₀ η n)
    (hL₂ : ∀ n, L₂ - x n ∈ stepFiltration R F C₀ η n) :
    L₁ = L₂ := by
  refine sub_eq_zero.mp
    ((isCompleteFiltration_stepFiltration (C₀ := C₀) hη).eq_zero_of_forall_mem _ fun n ↦ ?_)
  simpa only [sub_sub_sub_cancel_right] using sub_mem (hL₁ n) (hL₂ n)

/-- For every base level `C₀ : ℝ` and positive step `η > 0`, the restricted filtration
`boundedStepFiltration R F C₀ η` on `stepFiltration R F C₀ η 0` is complete and separated. -/
theorem isCompleteFiltration_boundedStepFiltration (hη : 0 < η) :
    IsCompleteFiltration (R := R) (M := stepFiltration R F C₀ η 0)
      (boundedStepFiltration R F C₀ η) where
  antitone := antitone_boundedStepFiltration hη.le
  eq_zero_of_forall_mem x hx :=
    Subtype.ext
      ((isCompleteFiltration_stepFiltration (C₀ := C₀) hη).eq_zero_of_forall_mem x.1 hx)
  exists_limit x hx := by
    obtain ⟨L, hL⟩ := (isCompleteFiltration_stepFiltration (C₀ := C₀) hη).exists_limit
      (fun n ↦ (x n).1) fun n ↦ hx n
    have hL0 : L ∈ stepFiltration R F C₀ η 0 := by
      have hsub : L - (x 0).1 ∈ stepFiltration R F C₀ η 0 := hL 0
      simpa only [sub_add_cancel] using add_mem hsub (x 0).2
    exact ⟨⟨L, hL0⟩, hL⟩

/-- Limits with respect to `boundedStepFiltration R F C₀ η` (`η > 0`) are unique. -/
theorem boundedStepFiltration_limit_unique (hη : 0 < η)
    {x : ℕ → stepFiltration R F C₀ η 0} {L₁ L₂ : stepFiltration R F C₀ η 0}
    (hL₁ : ∀ n, L₁ - x n ∈ boundedStepFiltration R F C₀ η n)
    (hL₂ : ∀ n, L₂ - x n ∈ boundedStepFiltration R F C₀ η n) :
    L₁ = L₂ :=
  Subtype.ext (stepFiltration_limit_unique hη hL₁ hL₂)

end StepFiltration

/-! ### 2. Potential-shifted and strictly potential-contracting linear maps -/

section PotentialShift

variable {R S S₁ S₂ S₀ : Type*} [Ring R]
  {F : S → ℝ} {F₁ : S₁ → ℝ} {F₂ : S₂ → ℝ} {F₀ : S₀ → ℝ}

/-- An `R`-linear map `f : NovikovModule R F₁ →ₗ[R] NovikovModule R F₀` has potential shift at most
`C : ℝ` if `f` maps `potentialFiltration R F₁ D` into `potentialFiltration R F₀ (D + C)` for every
real cutoff `D : ℝ`. -/
def HasPotentialShift (f : NovikovModule R F₁ →ₗ[R] NovikovModule R F₀) (C : ℝ) : Prop :=
  ∀ D a, a ∈ potentialFiltration R F₁ D → f a ∈ potentialFiltration R F₀ (D + C)

/-- Characterization of `HasPotentialShift f C` in terms of `potentialFiltration`. -/
@[grind =]
theorem hasPotentialShift_iff {f : NovikovModule R F₁ →ₗ[R] NovikovModule R F₀} {C : ℝ} :
    HasPotentialShift f C ↔
      ∀ D a, a ∈ potentialFiltration R F₁ D → f a ∈ potentialFiltration R F₀ (D + C) :=
  Iff.rfl

/-- Increasing the shift bound preserves `HasPotentialShift`. -/
theorem HasPotentialShift.mono {f : NovikovModule R F₁ →ₗ[R] NovikovModule R F₀} {C C' : ℝ}
    (hf : HasPotentialShift f C) (hCC' : C ≤ C') : HasPotentialShift f C' :=
  fun D a ha ↦ monotone_potentialFiltration (add_le_add_right hCC' D) (hf D a ha)

/-- The zero linear map has potential shift at most `C` for every `C : ℝ`. -/
theorem HasPotentialShift.zero (C : ℝ) :
    HasPotentialShift (0 : NovikovModule R F₁ →ₗ[R] NovikovModule R F₀) C :=
  fun D _ _ ↦ zero_mem (potentialFiltration R F₀ (D + C))

/-- The identity linear map on `NovikovModule R F` has potential shift at most `0`. -/
theorem HasPotentialShift.id :
    HasPotentialShift (LinearMap.id : Module.End R (NovikovModule R F)) 0 :=
  fun D _ ha ↦ by simpa only [LinearMap.id_apply, add_zero] using ha

/-- The multiplicative unit `1` in `Module.End R (NovikovModule R F)` has potential shift at most
`0`. -/
theorem HasPotentialShift.one :
    HasPotentialShift (1 : Module.End R (NovikovModule R F)) 0 :=
  HasPotentialShift.id

/-- Addition of linear maps preserves a common potential shift bound `C`, and more generally has
shift at most `max C₁ C₂`. -/
theorem HasPotentialShift.add {f g : NovikovModule R F₁ →ₗ[R] NovikovModule R F₀} {C : ℝ}
    (hf : HasPotentialShift f C) (hg : HasPotentialShift g C) :
    HasPotentialShift (f + g) C :=
  fun D a ha ↦ add_mem (hf D a ha) (hg D a ha)

/-- Adding maps of shifts `C₁` and `C₂` yields a map of shift `max C₁ C₂`. -/
theorem HasPotentialShift.add_max {f g : NovikovModule R F₁ →ₗ[R] NovikovModule R F₀} {C₁ C₂ : ℝ}
    (hf : HasPotentialShift f C₁) (hg : HasPotentialShift g C₂) :
    HasPotentialShift (f + g) (max C₁ C₂) :=
  (hf.mono (le_max_left C₁ C₂)).add (hg.mono (le_max_right C₁ C₂))

/-- Negating a linear map preserves its potential shift bound. -/
theorem HasPotentialShift.neg {f : NovikovModule R F₁ →ₗ[R] NovikovModule R F₀} {C : ℝ}
    (hf : HasPotentialShift f C) : HasPotentialShift (-f) C :=
  fun D a ha ↦ neg_mem (hf D a ha)

/-- Negating a linear map preserves `HasPotentialShift` as an equivalence. -/
theorem hasPotentialShift_neg_iff {f : NovikovModule R F₁ →ₗ[R] NovikovModule R F₀} {C : ℝ} :
    HasPotentialShift (-f) C ↔ HasPotentialShift f C := by
  refine ⟨fun h ↦ ?_, HasPotentialShift.neg⟩
  have hn := h.neg
  rwa [neg_neg f] at hn

/-- Subtraction of linear maps preserves a common potential shift bound. -/
theorem HasPotentialShift.sub {f g : NovikovModule R F₁ →ₗ[R] NovikovModule R F₀} {C : ℝ}
    (hf : HasPotentialShift f C) (hg : HasPotentialShift g C) :
    HasPotentialShift (f - g) C :=
  fun D a ha ↦ sub_mem (hf D a ha) (hg D a ha)

/-- Potential shifts add under composition: if `f` has shift `C` and `g` has shift `C'`, then
`g ∘ₗ f` has shift `C + C'`. -/
theorem HasPotentialShift.comp {f : NovikovModule R F₁ →ₗ[R] NovikovModule R F₂}
    {g : NovikovModule R F₂ →ₗ[R] NovikovModule R F₀} {C C' : ℝ}
    (hg : HasPotentialShift g C') (hf : HasPotentialShift f C) :
    HasPotentialShift (g ∘ₗ f) (C + C') :=
  comp_mem_potentialFiltration_add hf hg

/-- Potential shifts add under multiplication in `Module.End R (NovikovModule R F)`. -/
theorem HasPotentialShift.mul {f g : Module.End R (NovikovModule R F)} {C C' : ℝ}
    (hf : HasPotentialShift f C) (hg : HasPotentialShift g C') :
    HasPotentialShift (f * g) (C' + C) :=
  hf.comp hg

/-- Every linear map with bounded potential shift is continuous for the potential-cutoff
topologies. -/
theorem HasPotentialShift.continuous {f : NovikovModule R F₁ →ₗ[R] NovikovModule R F₀} {C : ℝ}
    (hf : HasPotentialShift f C) : Continuous f :=
  continuous_of_mem_potentialFiltration_add hf

/-- A linear map of shift at most `0` maps every discrete step submodule
`stepFiltration R F₁ C₀ η n` into `stepFiltration R F₀ C₀ η n`. -/
theorem HasPotentialShift.map_stepFiltration_le_of_nonpos
    {f : NovikovModule R F₁ →ₗ[R] NovikovModule R F₀} {C : ℝ}
    (hf : HasPotentialShift f C) (hC : C ≤ 0) (C₀ η : ℝ) (n : ℕ) :
    (stepFiltration R F₁ C₀ η n).map f ≤ stepFiltration R F₀ C₀ η n := by
  rintro _ ⟨a, ha, rfl⟩
  rw [SetLike.mem_coe, mem_stepFiltration_iff_mem_potentialFiltration] at ha
  rw [mem_stepFiltration_iff_mem_potentialFiltration]
  exact monotone_potentialFiltration (by linarith) (hf _ a ha)

/-- A linear map of shift at most `-η` raises `stepFiltration R F C₀ η` by one step. -/
theorem HasPotentialShift.map_stepFiltration_le_succ
    {T : Module.End R (NovikovModule R F)} {η : ℝ}
    (hT : HasPotentialShift T (-η)) (C₀ : ℝ) (n : ℕ) :
    (stepFiltration R F C₀ η n).map T ≤ stepFiltration R F C₀ η (n + 1) := by
  rintro _ ⟨a, ha, rfl⟩
  rw [SetLike.mem_coe, mem_stepFiltration_iff_mem_potentialFiltration] at ha
  rw [mem_stepFiltration_iff_mem_potentialFiltration]
  refine monotone_potentialFiltration ?_ (hT _ a ha)
  push_cast
  linarith

/-- Every supported kernel `m : S₁ → S₀ → R` with potential bound `C` induces a linear map
`kernelMap hm hmfin` of potential shift at most `C`. -/
theorem hasPotentialShift_kernelMap {m : S₁ → S₀ → R} {C : ℝ}
    (hm : ∀ p₁ p₀, m p₁ p₀ ≠ 0 → F₀ p₀ ≤ F₁ p₁ + C)
    (hmfin : ∀ p₁, m p₁ ∈ NovikovModule R F₀) :
    HasPotentialShift (kernelMap hm hmfin) C :=
  fun _ _ ha ↦ kernelMap_mem_potentialFiltration hm hmfin ha

/-- An `R`-linear map `f : NovikovModule R F₁ →ₗ[R] NovikovModule R F₀` has potential shift at most
`C` if and only if it is the `kernelMap` of a supported kernel with potential bound `C` (namely
`toKernel f`). -/
theorem hasPotentialShift_iff_exists_kernelMap
    {f : NovikovModule R F₁ →ₗ[R] NovikovModule R F₀} {C : ℝ} :
    HasPotentialShift f C ↔
      ∃ (m : S₁ → S₀ → R) (hm : ∀ p₁ p₀, m p₁ p₀ ≠ 0 → F₀ p₀ ≤ F₁ p₁ + C)
        (hmfin : ∀ p₁, m p₁ ∈ NovikovModule R F₀),
        kernelMap hm hmfin = f := by
  refine ⟨fun hf ↦ ⟨toKernel f, potential_le_of_toKernel_ne_zero hf, toKernel_mem f,
    kernelMap_toKernel hf⟩, ?_⟩
  rintro ⟨m, hm, hmfin, rfl⟩
  exact hasPotentialShift_kernelMap hm hmfin

/-- An `R`-linear endomorphism `T : Module.End R (NovikovModule R F)` is strictly
potential-contracting if there exists `η > 0` such that `T` has potential shift at most `-η`, i.e.,
`T(U_D(F)) ⊆ U_{D - η}(F)` for every `D : ℝ`. -/
def IsStrictlyContracting (T : Module.End R (NovikovModule R F)) : Prop :=
  ∃ η > 0, HasPotentialShift T (-η)

/-- Characterization of `IsStrictlyContracting T` as existence of `η > 0` with potential shift
at most `-η`. -/
@[grind =]
theorem isStrictlyContracting_iff {T : Module.End R (NovikovModule R F)} :
    IsStrictlyContracting T ↔ ∃ η > 0, HasPotentialShift T (-η) :=
  Iff.rfl

/-- Every strictly potential-contracting endomorphism has potential shift at most `0`. -/
theorem IsStrictlyContracting.hasPotentialShift_zero
    {T : Module.End R (NovikovModule R F)} (hT : IsStrictlyContracting T) :
    HasPotentialShift T 0 := by
  obtain ⟨η, hη, hshift⟩ := hT
  exact hshift.mono (by linarith)

/-- Every strictly potential-contracting endomorphism is continuous. -/
theorem IsStrictlyContracting.continuous
    {T : Module.End R (NovikovModule R F)} (hT : IsStrictlyContracting T) :
    Continuous T :=
  hT.hasPotentialShift_zero.continuous

/-- The zero endomorphism is strictly potential-contracting. -/
theorem IsStrictlyContracting.zero :
    IsStrictlyContracting (0 : Module.End R (NovikovModule R F)) :=
  ⟨1, zero_lt_one, HasPotentialShift.zero (-1)⟩

/-- Strictly potential-contracting endomorphisms are closed under addition. -/
theorem IsStrictlyContracting.add {T₁ T₂ : Module.End R (NovikovModule R F)}
    (hT₁ : IsStrictlyContracting T₁) (hT₂ : IsStrictlyContracting T₂) :
    IsStrictlyContracting (T₁ + T₂) := by
  obtain ⟨η₁, hη₁, h₁⟩ := hT₁
  obtain ⟨η₂, hη₂, h₂⟩ := hT₂
  refine ⟨min η₁ η₂, lt_min hη₁ hη₂, ?_⟩
  exact (h₁.mono (neg_le_neg (min_le_left η₁ η₂))).add
    (h₂.mono (neg_le_neg (min_le_right η₁ η₂)))

/-- Strictly potential-contracting endomorphisms are closed under negation. -/
theorem IsStrictlyContracting.neg {T : Module.End R (NovikovModule R F)}
    (hT : IsStrictlyContracting T) : IsStrictlyContracting (-T) := by
  obtain ⟨η, hη, h⟩ := hT
  exact ⟨η, hη, h.neg⟩

/-- Negating an endomorphism preserves `IsStrictlyContracting` as an equivalence. -/
theorem isStrictlyContracting_neg_iff {T : Module.End R (NovikovModule R F)} :
    IsStrictlyContracting (-T) ↔ IsStrictlyContracting T := by
  refine ⟨fun h ↦ ?_, IsStrictlyContracting.neg⟩
  have hn := h.neg
  rwa [neg_neg T] at hn

/-- Strictly potential-contracting endomorphisms are closed under subtraction. -/
theorem IsStrictlyContracting.sub {T₁ T₂ : Module.End R (NovikovModule R F)}
    (hT₁ : IsStrictlyContracting T₁) (hT₂ : IsStrictlyContracting T₂) :
    IsStrictlyContracting (T₁ - T₂) := by
  have heq : T₁ - T₂ = T₁ + -T₂ := sub_eq_add_neg T₁ T₂
  rw [heq]
  exact hT₁.add hT₂.neg

/-- Composing a shift-`0` map on the left with a strictly potential-contracting endomorphism yields
a strictly potential-contracting endomorphism. -/
theorem IsStrictlyContracting.comp_of_hasPotentialShift_zero_left
    {f T : Module.End R (NovikovModule R F)}
    (hf : HasPotentialShift f 0) (hT : IsStrictlyContracting T) :
    IsStrictlyContracting (f ∘ₗ T) := by
  obtain ⟨η, hη, h⟩ := hT
  exact ⟨η, hη, by simpa only [add_zero] using hf.comp h⟩

/-- Composing a strictly potential-contracting endomorphism on the left with a shift-`0` map yields
a strictly potential-contracting endomorphism. -/
theorem IsStrictlyContracting.comp_of_hasPotentialShift_zero_right
    {T g : Module.End R (NovikovModule R F)}
    (hT : IsStrictlyContracting T) (hg : HasPotentialShift g 0) :
    IsStrictlyContracting (T ∘ₗ g) := by
  obtain ⟨η, hη, h⟩ := hT
  exact ⟨η, hη, by simpa only [zero_add] using h.comp hg⟩

/-- A supported kernel endomorphism whose nonzero entries strictly lower potential by at least
`η > 0` (`F q ≤ F p - η`) is strictly potential-contracting. -/
theorem isStrictlyContracting_kernelMap {m : S → S → R} {η : ℝ} (hη : 0 < η)
    (hm : ∀ p q, m p q ≠ 0 → F q ≤ F p - η)
    (hmfin : ∀ p, m p ∈ NovikovModule R F) :
    IsStrictlyContracting (kernelMap (C := -η)
      (fun p q hpq ↦ by linarith [hm p q hpq]) hmfin) :=
  ⟨η, hη, hasPotentialShift_kernelMap _ hmfin⟩

end PotentialShift

section PotentialShiftCommRing

variable {R S₁ S₀ : Type*} [CommRing R] {F₁ : S₁ → ℝ} {F₀ : S₀ → ℝ}

/-- Scalar multiplication of an `R`-linear map over a commutative ring preserves its potential
shift bound. -/
theorem HasPotentialShift.smul {f : NovikovModule R F₁ →ₗ[R] NovikovModule R F₀} {C : ℝ}
    (r : R) (hf : HasPotentialShift f C) :
    HasPotentialShift (r • f) C :=
  fun D a ha ↦ smul_mem_potentialFiltration r (hf D a ha)

end PotentialShiftCommRing

/-! ### 3. `[Nontrivial]` witnesses for `HasPotentialShift` -/

section Witnesses

/-- Positive `[Nontrivial]` witness: `LinearMap.id` on `NovikovModule ℤ negNatPotential` has
potential shift `0`. -/
theorem hasPotentialShift_id_negNatPotential :
    HasPotentialShift (LinearMap.id : Module.End ℤ (NovikovModule ℤ negNatPotential)) 0 :=
  HasPotentialShift.id

/-- Negative `[Nontrivial]` witness: `LinearMap.id` on `NovikovModule ℤ negNatPotential` does
not have negative potential shift `-1` (and more generally `¬ HasPotentialShift id C` for `C < 0`),
showing `HasPotentialShift` is non-vacuous on a nontrivial completed Novikov module. -/
theorem not_hasPotentialShift_id_negNatPotential {C : ℝ} (hC : C < 0) :
    ¬ HasPotentialShift (LinearMap.id : Module.End ℤ (NovikovModule ℤ negNatPotential)) C := by
  intro hshift
  have h0 : single 0 (1 : ℤ) ∈ potentialFiltration ℤ negNatPotential 0 := by
    rw [mem_potentialFiltration]
    rintro (_ | n) hn
    · simp at hn
    · simp [single_val]
  have hmem := mem_potentialFiltration.mp (hshift 0 (single 0 1) h0) 0 (by simp [hC])
  simp at hmem

end Witnesses

end NovikovModule

end TauCeti
