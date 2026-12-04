module

public import PaperLib.Algebra.NonAssociative.HomLeibniz.Superalgebra

/-!
# Graded Derivations, Inner Derivations, and Centroids of Hom-Leibniz Superalgebras

Graded generalized `(λ, μ, γ)`-`α^k`-derivations, `α^k`-derivations, `α^k`-centroids,
`α^k`-central derivations, and inner `α^{k+1}`-derivations on left and right Hom-Leibniz
superalgebras over an arbitrary commutative ring `R`.

## Main declarations

- `Superalgebra.twistCommutantComp`, `Superalgebra.twistCommutantComp_mem_grading`,
  `Superalgebra.twistCommutantLieSuperalgebra_bracket_eq_of_mem`: commutant composition and
  superbracket formula.
- `LeftHomLeibnizSuperalgebra.{IsGenAlphaPowHomogDerivation,IsAlphaPowHomogDerivation,
  IsAlphaPowHomogCentroid,IsAlphaPowHomogCentralDerivation}`, `alphaPowHomog*Submodule`,
  `alphaPow*Submodule`, `{derivation,centroid,centralDerivation}Submodule`: graded predicates,
  submodules, and intersections.
- `LeftHomLeibnizSuperalgebra.{adK,innerDerivationSubmodule}`,
  `RightHomLeibnizSuperalgebra.{IsAlphaPowHomogDerivation,adRightK}`: inner derivations on left
  and right Hom-Leibniz superalgebras.
-/

public section

universe u v

namespace Superalgebra

/-! ### 0. Commutant Composition and Graded Lattice Helpers -/

private lemma coe_units_smul {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {S : Submodule R M} (u : ℤˣ) (x : ↥S) : ((u • x : ↥S) : M) = u • (x : M) := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma map_units_smul {R M N : Type*} [Semiring R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) (u : ℤˣ) (x : M) : f (u • x) = u • f x := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma mem_sup_two {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    {S : ZMod 2 → Submodule R M} {d : ZMod 2} {x : M} (hx : x ∈ S d) : x ∈ S 0 ⊔ S 1 := by
  rcases eq_zero_or_eq_one d with rfl | rfl <;>
    [exact Submodule.mem_sup_left hx; exact Submodule.mem_sup_right hx]

private lemma isGradedSubmodule_sup_of_le {R M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] (ℳ : ZMod 2 → Submodule R M) [DirectSum.Decomposition ℳ]
    {S₀ S₁ : Submodule R M} (h₀ : S₀ ≤ ℳ 0) (h₁ : S₁ ≤ ℳ 1) :
    IsGradedSubmodule ℳ (S₀ ⊔ S₁) := fun i x hx ↦ by
  rcases Submodule.mem_sup.mp hx with ⟨a, ha, b, hb, rfl⟩; rw [map_add]
  rcases eq_zero_or_eq_one i with rfl | rfl
  · rw [proj_of_mem_same ℳ (h₀ ha), proj_of_mem_ne ℳ (h₁ hb) (by decide), add_zero]
    exact Submodule.mem_sup_left ha
  · rw [proj_of_mem_ne ℳ (h₀ ha) (by decide), proj_of_mem_same ℳ (h₁ hb), zero_add]
    exact Submodule.mem_sup_right hb

private lemma mem_sup_iff_proj_mem {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (ℳ : ZMod 2 → Submodule R M) [DirectSum.Decomposition ℳ] {S₀ S₁ : Submodule R M}
    (h₀ : S₀ ≤ ℳ 0) (h₁ : S₁ ≤ ℳ 1) {x : M} :
    x ∈ S₀ ⊔ S₁ ↔ proj ℳ 0 x ∈ S₀ ∧ proj ℳ 1 x ∈ S₁ := by
  refine ⟨fun hx ↦ ?_, fun ⟨h0, h1⟩ ↦ proj_zero_add_proj_one ℳ x ▸ Submodule.add_mem_sup h0 h1⟩
  rcases Submodule.mem_sup.mp hx with ⟨a, ha, b, hb, rfl⟩
  exact ⟨by rwa [map_add, proj_of_mem_same ℳ (h₀ ha), proj_of_mem_ne ℳ (h₁ hb) (by decide),
      add_zero],
    by rwa [map_add, proj_of_mem_ne ℳ (h₀ ha) (by decide), proj_of_mem_same ℳ (h₁ hb), zero_add]⟩

private lemma isGradedSubmodule_iSup {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (ℳ : ZMod 2 → Submodule R M) [DirectSum.Decomposition ℳ] {ι : Sort*}
    (S : ι → Submodule R M) (hS : ∀ k, IsGradedSubmodule ℳ (S k)) :
    IsGradedSubmodule ℳ (⨆ k, S k) := fun i ↦ (iSup_le fun k x hx ↦
  Submodule.mem_iSup_of_mem k (hS k i x hx) : ⨆ k, S k ≤ (⨆ k, S k).comap (proj ℳ i))

private lemma isGradedSubmodule_span_of_mem {R M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] (ℳ : ZMod 2 → Submodule R M) [DirectSum.Decomposition ℳ] (S : Set M)
    (hS : ∀ x ∈ S, ∃ d : ZMod 2, x ∈ ℳ d) : IsGradedSubmodule ℳ (Submodule.span R S) := fun i ↦
  (Submodule.span_le.mpr fun x hx ↦ by
    rcases hS x hx with ⟨d, hxd⟩; change proj ℳ i x ∈ Submodule.span R S
    by_cases hd : d = i
    · rw [proj_of_mem_same ℳ (hd ▸ hxd)]; exact Submodule.subset_span hx
    · rw [proj_of_mem_ne ℳ hxd hd]; exact zero_mem _ :
    Submodule.span R S ≤ (Submodule.span R S).comap (proj ℳ i))

section TwistCommutantComp

variable {R : Type u} {L : Type v} [CommSemiring R] [AddCommMonoid L] [Module R L]

/-- Composition of two endomorphisms inside `twistCommutantSubmodule α`. -/
@[expose] def twistCommutantComp {α : L →ₗ[R] L}
    (u v : ↥(twistCommutantSubmodule α)) : ↥(twistCommutantSubmodule α) :=
  ⟨(u : L →ₗ[R] L).comp (v : L →ₗ[R] L), comp_mem_twistCommutantSubmodule u.2 v.2⟩

theorem twistCommutantComp_def {α : L →ₗ[R] L} (u v : ↥(twistCommutantSubmodule α)) :
    twistCommutantComp u v =
      ⟨(u : L →ₗ[R] L).comp (v : L →ₗ[R] L), comp_mem_twistCommutantSubmodule u.2 v.2⟩ := rfl

@[simp, grind =] theorem coe_twistCommutantComp {α : L →ₗ[R] L}
    (u v : ↥(twistCommutantSubmodule α)) :
    (twistCommutantComp u v : L →ₗ[R] L) = (u : L →ₗ[R] L).comp (v : L →ₗ[R] L) := rfl

theorem twistCommutantComp_apply {α : L →ₗ[R] L} (u v : ↥(twistCommutantSubmodule α)) (x : L) :
    (twistCommutantComp u v : L →ₗ[R] L) x = (u : L →ₗ[R] L) ((v : L →ₗ[R] L) x) := rfl

/-- Parity adds under `twistCommutantComp` relative to `twistCommutantGrading ℒ α`. -/
theorem twistCommutantComp_mem_grading (ℒ : ZMod 2 → Submodule R L) {α : L →ₗ[R] L}
    {i j : ZMod 2} {u v : ↥(twistCommutantSubmodule α)}
    (hu : u ∈ twistCommutantGrading ℒ α i) (hv : v ∈ twistCommutantGrading ℒ α j) :
    twistCommutantComp u v ∈ twistCommutantGrading ℒ α (i + j) := by
  rw [mem_twistCommutantGrading_iff] at hu hv ⊢
  exact coe_twistCommutantComp u v ▸ add_comm i j ▸ hu.comp hv

theorem twistCommutantComp_add_left {α : L →ₗ[R] L} (u₁ u₂ v : ↥(twistCommutantSubmodule α)) :
    twistCommutantComp (u₁ + u₂) v = twistCommutantComp u₁ v + twistCommutantComp u₂ v :=
  Subtype.ext (LinearMap.add_comp _ _ _)

theorem twistCommutantComp_add_right {α : L →ₗ[R] L} (u v₁ v₂ : ↥(twistCommutantSubmodule α)) :
    twistCommutantComp u (v₁ + v₂) = twistCommutantComp u v₁ + twistCommutantComp u v₂ :=
  Subtype.ext (LinearMap.comp_add _ _ _)

theorem twistCommutantComp_smul_left {α : L →ₗ[R] L} (r : R)
    (u v : ↥(twistCommutantSubmodule α)) :
    twistCommutantComp (r • u) v = r • twistCommutantComp u v :=
  Subtype.ext (LinearMap.smul_comp _ _ _)

theorem twistCommutantComp_smul_right {α : L →ₗ[R] L} (r : R)
    (u v : ↥(twistCommutantSubmodule α)) :
    twistCommutantComp u (r • v) = r • twistCommutantComp u v :=
  Subtype.ext (LinearMap.comp_smul _ _ _)

end TwistCommutantComp

/-- Express the Lie superbracket on homogeneous elements of `twistCommutantSubmodule α` in terms
of `twistCommutantComp`. -/
theorem twistCommutantLieSuperalgebra_bracket_eq_of_mem {R : Type u} {L : Type v} [CommRing R]
    [AddCommGroup L] [Module R L] (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ]
    {α : L →ₗ[R] L} (hα : TauCeti.LinearMap.IsHomogeneous α ℒ ℒ 0) {i j : ZMod 2}
    {u v : ↥(twistCommutantSubmodule α)} (hu : u ∈ twistCommutantGrading ℒ α i)
    (hv : v ∈ twistCommutantGrading ℒ α j) : (twistCommutantLieSuperalgebra ℒ hα).bracket u v =
      twistCommutantComp u v - koszulSign i j • twistCommutantComp v u :=
  Subtype.ext <| by rw [twistCommutantLieSuperalgebra_bracket_apply_of_mem ℒ hα hu hv,
    Submodule.coe_sub, coe_units_smul, coe_twistCommutantComp, coe_twistCommutantComp]

/-! ### 1. Graded Homogeneous Derivations, Centroids, and Central Derivations -/

namespace LeftHomLeibnizSuperalgebra

section GradedPredicates

variable {R : Type u} [CommRing R] {L : Type v} [AddCommGroup L] [Module R L]
variable {ℒ : ZMod 2 → Submodule R L} [DirectSum.Decomposition ℒ]

private lemma twistPow_mem_grading (H : LeftHomLeibnizSuperalgebra R ℒ) :
    ∀ (k : ℕ) {i : ZMod 2} {x : L}, x ∈ ℒ i → H.twistPow k x ∈ ℒ i
  | 0, _, _, hx => by simpa using hx
  | k + 1, _, _, hx => by
      rw [HomModule.twistPow_succ_apply]; exact H.twist_mem_grading (twistPow_mem_grading H k hx)

/-- A graded generalized `(λ, μ, γ)`-`α^k`-derivation of parity `d : ZMod 2` on `H`. -/
@[expose] def IsGenAlphaPowHomogDerivation (H : LeftHomLeibnizSuperalgebra R ℒ)
    (lam mu gam : R) (k : ℕ) (d : ZMod 2) (D : L →ₗ[R] L) : Prop :=
  D.comp H.twist = H.twist.comp D ∧ TauCeti.LinearMap.IsHomogeneous D ℒ ℒ d ∧
    ∀ ⦃i : ZMod 2⦄ ⦃x : L⦄ (y : L), x ∈ ℒ i → lam • D (H.bracket x y) =
      mu • H.bracket (D x) (H.twistPow k y) +
        gam • (koszulSign d i • H.bracket (H.twistPow k x) (D y))

theorem isGenAlphaPowHomogDerivation_def (H : LeftHomLeibnizSuperalgebra R ℒ)
    (lam mu gam : R) (k : ℕ) (d : ZMod 2) (D : L →ₗ[R] L) :
    H.IsGenAlphaPowHomogDerivation lam mu gam k d D = (D.comp H.twist = H.twist.comp D ∧
      TauCeti.LinearMap.IsHomogeneous D ℒ ℒ d ∧ ∀ ⦃i : ZMod 2⦄ ⦃x : L⦄ (y : L), x ∈ ℒ i →
        lam • D (H.bracket x y) = mu • H.bracket (D x) (H.twistPow k y) +
          gam • (koszulSign d i • H.bracket (H.twistPow k x) (D y))) := rfl

@[grind =] theorem isGenAlphaPowHomogDerivation_iff {H : LeftHomLeibnizSuperalgebra R ℒ}
    {lam mu gam : R} {k : ℕ} {d : ZMod 2} {D : L →ₗ[R] L} :
    H.IsGenAlphaPowHomogDerivation lam mu gam k d D ↔ D.comp H.twist = H.twist.comp D ∧
      TauCeti.LinearMap.IsHomogeneous D ℒ ℒ d ∧ ∀ (i : ZMod 2) (x y : L), x ∈ ℒ i →
        lam • D (H.bracket x y) = mu • H.bracket (D x) (H.twistPow k y) +
          gam • (koszulSign d i • H.bracket (H.twistPow k x) (D y)) :=
  ⟨fun ⟨c, h, f⟩ ↦ ⟨c, h, fun _ _ y hx ↦ f y hx⟩,
    fun ⟨c, h, f⟩ ↦ ⟨c, h, fun _ _ y hx ↦ f _ _ y hx⟩⟩

/-- A graded `α^k`-derivation of parity `d : ZMod 2` on `H`. -/
@[expose] def IsAlphaPowHomogDerivation (H : LeftHomLeibnizSuperalgebra R ℒ)
    (k : ℕ) (d : ZMod 2) (D : L →ₗ[R] L) : Prop :=
  D.comp H.twist = H.twist.comp D ∧ TauCeti.LinearMap.IsHomogeneous D ℒ ℒ d ∧
    ∀ ⦃i : ZMod 2⦄ ⦃x : L⦄ (y : L), x ∈ ℒ i → D (H.bracket x y) =
      H.bracket (D x) (H.twistPow k y) + koszulSign d i • H.bracket (H.twistPow k x) (D y)

theorem isAlphaPowHomogDerivation_def (H : LeftHomLeibnizSuperalgebra R ℒ)
    (k : ℕ) (d : ZMod 2) (D : L →ₗ[R] L) :
    H.IsAlphaPowHomogDerivation k d D = (D.comp H.twist = H.twist.comp D ∧
      TauCeti.LinearMap.IsHomogeneous D ℒ ℒ d ∧ ∀ ⦃i : ZMod 2⦄ ⦃x : L⦄ (y : L), x ∈ ℒ i →
        D (H.bracket x y) = H.bracket (D x) (H.twistPow k y) +
          koszulSign d i • H.bracket (H.twistPow k x) (D y)) := rfl

@[grind =] theorem isAlphaPowHomogDerivation_iff {H : LeftHomLeibnizSuperalgebra R ℒ}
    {k : ℕ} {d : ZMod 2} {D : L →ₗ[R] L} :
    H.IsAlphaPowHomogDerivation k d D ↔ D.comp H.twist = H.twist.comp D ∧
      TauCeti.LinearMap.IsHomogeneous D ℒ ℒ d ∧ ∀ (i : ZMod 2) (x y : L), x ∈ ℒ i →
        D (H.bracket x y) = H.bracket (D x) (H.twistPow k y) +
          koszulSign d i • H.bracket (H.twistPow k x) (D y) :=
  ⟨fun ⟨c, h, f⟩ ↦ ⟨c, h, fun _ _ y hx ↦ f y hx⟩,
    fun ⟨c, h, f⟩ ↦ ⟨c, h, fun _ _ y hx ↦ f _ _ y hx⟩⟩

theorem isAlphaPowHomogDerivation_iff_gen (H : LeftHomLeibnizSuperalgebra R ℒ)
    (k : ℕ) (d : ZMod 2) (D : L →ₗ[R] L) :
    H.IsAlphaPowHomogDerivation k d D ↔ H.IsGenAlphaPowHomogDerivation 1 1 1 k d D := by
  simp only [isAlphaPowHomogDerivation_iff, isGenAlphaPowHomogDerivation_iff, one_smul]

/-- A graded `α^k`-centroid element of parity `d : ZMod 2` on `H`. -/
@[expose] def IsAlphaPowHomogCentroid (H : LeftHomLeibnizSuperalgebra R ℒ)
    (k : ℕ) (d : ZMod 2) (D : L →ₗ[R] L) : Prop :=
  D.comp H.twist = H.twist.comp D ∧ TauCeti.LinearMap.IsHomogeneous D ℒ ℒ d ∧
    ∀ ⦃i : ZMod 2⦄ ⦃x : L⦄ (y : L), x ∈ ℒ i →
      D (H.bracket x y) = H.bracket (D x) (H.twistPow k y) ∧
        D (H.bracket x y) = koszulSign d i • H.bracket (H.twistPow k x) (D y)

theorem isAlphaPowHomogCentroid_def (H : LeftHomLeibnizSuperalgebra R ℒ)
    (k : ℕ) (d : ZMod 2) (D : L →ₗ[R] L) :
    H.IsAlphaPowHomogCentroid k d D = (D.comp H.twist = H.twist.comp D ∧
      TauCeti.LinearMap.IsHomogeneous D ℒ ℒ d ∧ ∀ ⦃i : ZMod 2⦄ ⦃x : L⦄ (y : L), x ∈ ℒ i →
        D (H.bracket x y) = H.bracket (D x) (H.twistPow k y) ∧
          D (H.bracket x y) = koszulSign d i • H.bracket (H.twistPow k x) (D y)) := rfl

@[grind =] theorem isAlphaPowHomogCentroid_iff {H : LeftHomLeibnizSuperalgebra R ℒ}
    {k : ℕ} {d : ZMod 2} {D : L →ₗ[R] L} :
    H.IsAlphaPowHomogCentroid k d D ↔ D.comp H.twist = H.twist.comp D ∧
      TauCeti.LinearMap.IsHomogeneous D ℒ ℒ d ∧ ∀ (i : ZMod 2) (x y : L), x ∈ ℒ i →
        D (H.bracket x y) = H.bracket (D x) (H.twistPow k y) ∧
          D (H.bracket x y) = koszulSign d i • H.bracket (H.twistPow k x) (D y) :=
  ⟨fun ⟨c, h, f⟩ ↦ ⟨c, h, fun _ _ y hx ↦ f y hx⟩,
    fun ⟨c, h, f⟩ ↦ ⟨c, h, fun _ _ y hx ↦ f _ _ y hx⟩⟩

theorem isGenAlphaPowHomogDerivation_one_one_zero_iff (H : LeftHomLeibnizSuperalgebra R ℒ)
    (k : ℕ) (d : ZMod 2) (D : L →ₗ[R] L) :
    H.IsGenAlphaPowHomogDerivation 1 1 0 k d D ↔ D.comp H.twist = H.twist.comp D ∧
      TauCeti.LinearMap.IsHomogeneous D ℒ ℒ d ∧ ∀ (i : ZMod 2) (x y : L), x ∈ ℒ i →
        D (H.bracket x y) = H.bracket (D x) (H.twistPow k y) := by
  simp only [isGenAlphaPowHomogDerivation_iff, one_smul, zero_smul, add_zero]

theorem isGenAlphaPowHomogDerivation_one_zero_one_iff (H : LeftHomLeibnizSuperalgebra R ℒ)
    (k : ℕ) (d : ZMod 2) (D : L →ₗ[R] L) :
    H.IsGenAlphaPowHomogDerivation 1 0 1 k d D ↔ D.comp H.twist = H.twist.comp D ∧
      TauCeti.LinearMap.IsHomogeneous D ℒ ℒ d ∧ ∀ (i : ZMod 2) (x y : L), x ∈ ℒ i →
        D (H.bracket x y) = koszulSign d i • H.bracket (H.twistPow k x) (D y) := by
  simp only [isGenAlphaPowHomogDerivation_iff, one_smul, zero_smul, zero_add]

theorem isAlphaPowHomogCentroid_iff_gen (H : LeftHomLeibnizSuperalgebra R ℒ)
    (k : ℕ) (d : ZMod 2) (D : L →ₗ[R] L) :
    H.IsAlphaPowHomogCentroid k d D ↔ H.IsGenAlphaPowHomogDerivation 1 1 0 k d D ∧
      H.IsGenAlphaPowHomogDerivation 1 0 1 k d D := by
  rw [isAlphaPowHomogCentroid_iff, isGenAlphaPowHomogDerivation_one_one_zero_iff,
    isGenAlphaPowHomogDerivation_one_zero_one_iff]
  exact ⟨fun ⟨c, h, f⟩ ↦ ⟨⟨c, h, fun _ _ _ hx ↦ (f _ _ _ hx).1⟩,
      ⟨c, h, fun _ _ _ hx ↦ (f _ _ _ hx).2⟩⟩,
    fun ⟨⟨c, h, f1⟩, ⟨_, _, f2⟩⟩ ↦ ⟨c, h, fun _ _ _ hx ↦ ⟨f1 _ _ _ hx, f2 _ _ _ hx⟩⟩⟩

/-- A graded `α^k`-central derivation of parity `d : ZMod 2` on `H`. -/
@[expose] def IsAlphaPowHomogCentralDerivation (H : LeftHomLeibnizSuperalgebra R ℒ)
    (k : ℕ) (d : ZMod 2) (D : L →ₗ[R] L) : Prop :=
  D.comp H.twist = H.twist.comp D ∧ TauCeti.LinearMap.IsHomogeneous D ℒ ℒ d ∧
    ∀ ⦃i : ZMod 2⦄ ⦃x : L⦄ (y : L), x ∈ ℒ i → D (H.bracket x y) = 0 ∧
      H.bracket (D x) (H.twistPow k y) = 0 ∧ H.bracket (H.twistPow k x) (D y) = 0

theorem isAlphaPowHomogCentralDerivation_def (H : LeftHomLeibnizSuperalgebra R ℒ)
    (k : ℕ) (d : ZMod 2) (D : L →ₗ[R] L) :
    H.IsAlphaPowHomogCentralDerivation k d D = (D.comp H.twist = H.twist.comp D ∧
      TauCeti.LinearMap.IsHomogeneous D ℒ ℒ d ∧ ∀ ⦃i : ZMod 2⦄ ⦃x : L⦄ (y : L), x ∈ ℒ i →
        D (H.bracket x y) = 0 ∧ H.bracket (D x) (H.twistPow k y) = 0 ∧
          H.bracket (H.twistPow k x) (D y) = 0) := rfl

@[grind =] theorem isAlphaPowHomogCentralDerivation_iff
    {H : LeftHomLeibnizSuperalgebra R ℒ} {k : ℕ} {d : ZMod 2} {D : L →ₗ[R] L} :
    H.IsAlphaPowHomogCentralDerivation k d D ↔ D.comp H.twist = H.twist.comp D ∧
      TauCeti.LinearMap.IsHomogeneous D ℒ ℒ d ∧ ∀ (i : ZMod 2) (x y : L), x ∈ ℒ i →
        D (H.bracket x y) = 0 ∧ H.bracket (D x) (H.twistPow k y) = 0 ∧
          H.bracket (H.twistPow k x) (D y) = 0 :=
  ⟨fun ⟨c, h, f⟩ ↦ ⟨c, h, fun _ _ y hx ↦ f y hx⟩,
    fun ⟨c, h, f⟩ ↦ ⟨c, h, fun _ _ y hx ↦ f _ _ y hx⟩⟩

/-- A parity-`d` endomorphism is an `α^k`-central derivation iff it is both an `α^k`-derivation
and an `α^k`-centroid element of parity `d`. -/
theorem isAlphaPowHomogCentralDerivation_iff_der_and_centroid (H : LeftHomLeibnizSuperalgebra R ℒ)
    (k : ℕ) (d : ZMod 2) (D : L →ₗ[R] L) :
    H.IsAlphaPowHomogCentralDerivation k d D ↔
      H.IsAlphaPowHomogDerivation k d D ∧ H.IsAlphaPowHomogCentroid k d D := by
  rw [isAlphaPowHomogCentralDerivation_iff, isAlphaPowHomogDerivation_iff,
    isAlphaPowHomogCentroid_iff]
  refine ⟨fun ⟨c, h, hz⟩ ↦ ⟨⟨c, h, fun i x y hx ↦ by simp [hz i x y hx]⟩,
    ⟨c, h, fun i x y hx ↦ by simp [hz i x y hx]⟩⟩,
    fun ⟨⟨c, h, hd⟩, ⟨_, _, hc⟩⟩ ↦ ⟨c, h, fun i x y hx ↦ ?_⟩⟩
  have ⟨h1, h2⟩ := hc i x y hx
  have h0 : D (H.bracket x y) = 0 := add_left_cancel
    (by have hs := hd i x y hx; rw [← h1, ← h2] at hs; rw [← hs, add_zero])
  have hsm := congrArg (koszulSign d i • ·) (by rw [← h2, h0] :
    koszulSign d i • H.bracket (H.twistPow k x) (D y) = 0)
  rw [smul_smul, koszulSign_mul_self, one_smul, smul_zero] at hsm
  exact ⟨h0, by rw [← h1, h0], hsm⟩

end GradedPredicates

section GradedSubmodules

variable {R : Type u} [CommRing R] {L : Type v} [AddCommGroup L] [Module R L]
variable {ℒ : ZMod 2 → Submodule R L} [DirectSum.Decomposition ℒ]

/-- The `R`-submodule of parity-`d` generalized `(λ, μ, γ)`-`α^k`-derivations. -/
def genAlphaPowHomogDerivationSubmodule (H : LeftHomLeibnizSuperalgebra R ℒ)
    (lam mu gam : R) (k : ℕ) (d : ZMod 2) : Submodule R ↥(twistCommutantSubmodule H.twist) where
  carrier := {D | H.IsGenAlphaPowHomogDerivation lam mu gam k d (D : L →ₗ[R] L)}
  zero_mem' := ⟨by simp, TauCeti.LinearMap.isHomogeneous_zero ℒ ℒ d, fun _ _ _ _ ↦ by simp⟩
  add_mem' h₁ h₂ := ⟨by simp [LinearMap.add_comp, LinearMap.comp_add, h₁.1, h₂.1],
    h₁.2.1.add h₂.2.1, fun _ _ _ hx ↦ by simp only [Submodule.coe_add, LinearMap.add_apply,
      smul_add, map_add, h₁.2.2 _ hx, h₂.2.2 _ hx]; abel⟩
  smul_mem' r _ h := ⟨by simp [LinearMap.smul_comp, LinearMap.comp_smul, h.1], h.2.1.smul r,
    fun i _ _ hx ↦ by simp only [SetLike.val_smul, LinearMap.smul_apply, map_smul]; rw [smul_comm
      lam r, h.2.2 _ hx, smul_add, smul_comm r mu, smul_comm r gam, smul_comm r (koszulSign d i)]⟩

@[simp, grind =] theorem mem_genAlphaPowHomogDerivationSubmodule_iff
    (H : LeftHomLeibnizSuperalgebra R ℒ) (lam mu gam : R) (k : ℕ) (d : ZMod 2)
    (D : ↥(twistCommutantSubmodule H.twist)) : D ∈ H.genAlphaPowHomogDerivationSubmodule lam mu
      gam k d ↔ H.IsGenAlphaPowHomogDerivation lam mu gam k d (D : L →ₗ[R] L) := Iff.rfl

theorem genAlphaPowHomogDerivationSubmodule_le_grading (H : LeftHomLeibnizSuperalgebra R ℒ)
    (lam mu gam : R) (k : ℕ) (d : ZMod 2) :
    H.genAlphaPowHomogDerivationSubmodule lam mu gam k d ≤ twistCommutantGrading ℒ H.twist d :=
  fun _ h ↦ mem_twistCommutantGrading_iff.mpr h.2.1

/-- The `R`-submodule `Der_{α^k}(H)_d` of parity-`d` `α^k`-derivations. -/
def alphaPowHomogDerivationSubmodule (H : LeftHomLeibnizSuperalgebra R ℒ)
    (k : ℕ) (d : ZMod 2) : Submodule R ↥(twistCommutantSubmodule H.twist) :=
  H.genAlphaPowHomogDerivationSubmodule 1 1 1 k d

theorem alphaPowHomogDerivationSubmodule_def (H : LeftHomLeibnizSuperalgebra R ℒ) (k : ℕ)
    (d : ZMod 2) : H.alphaPowHomogDerivationSubmodule k d =
      H.genAlphaPowHomogDerivationSubmodule 1 1 1 k d := by
  rw [alphaPowHomogDerivationSubmodule.eq_1]

@[simp, grind =] theorem mem_alphaPowHomogDerivationSubmodule_iff
    (H : LeftHomLeibnizSuperalgebra R ℒ) (k : ℕ) (d : ZMod 2)
    (D : ↥(twistCommutantSubmodule H.twist)) : D ∈ H.alphaPowHomogDerivationSubmodule k d ↔
      H.IsAlphaPowHomogDerivation k d (D : L →ₗ[R] L) := by
  rw [alphaPowHomogDerivationSubmodule.eq_1, mem_genAlphaPowHomogDerivationSubmodule_iff,
    isAlphaPowHomogDerivation_iff_gen]

theorem alphaPowHomogDerivationSubmodule_le_grading (H : LeftHomLeibnizSuperalgebra R ℒ)
    (k : ℕ) (d : ZMod 2) :
    H.alphaPowHomogDerivationSubmodule k d ≤ twistCommutantGrading ℒ H.twist d :=
  fun _ hD ↦ mem_twistCommutantGrading_iff.mpr
    ((H.mem_alphaPowHomogDerivationSubmodule_iff k d _).mp hD).2.1

/-- The `R`-submodule `Γ_{α^k}(H)_d` of parity-`d` `α^k`-centroid elements. -/
def alphaPowHomogCentroidSubmodule (H : LeftHomLeibnizSuperalgebra R ℒ)
    (k : ℕ) (d : ZMod 2) : Submodule R ↥(twistCommutantSubmodule H.twist) where
  carrier := {D | H.IsAlphaPowHomogCentroid k d (D : L →ₗ[R] L)}
  zero_mem' := ⟨by simp, TauCeti.LinearMap.isHomogeneous_zero ℒ ℒ d, fun _ _ _ _ ↦ by simp⟩
  add_mem' h₁ h₂ := ⟨by simp [LinearMap.add_comp, LinearMap.comp_add, h₁.1, h₂.1],
    h₁.2.1.add h₂.2.1, fun _ _ _ hx ↦ ⟨by simp [(h₁.2.2 _ hx).1, (h₂.2.2 _ hx).1],
      by simp [(h₁.2.2 _ hx).2, (h₂.2.2 _ hx).2, smul_add]⟩⟩
  smul_mem' r _ h := ⟨by simp [LinearMap.smul_comp, LinearMap.comp_smul, h.1], h.2.1.smul r,
    fun i _ _ hx ↦ ⟨by simp [(h.2.2 _ hx).1], by simp only [SetLike.val_smul,
      LinearMap.smul_apply, map_smul, (h.2.2 _ hx).2, smul_comm r (koszulSign d i)]⟩⟩

@[simp, grind =] theorem mem_alphaPowHomogCentroidSubmodule_iff
    (H : LeftHomLeibnizSuperalgebra R ℒ) (k : ℕ) (d : ZMod 2)
    (D : ↥(twistCommutantSubmodule H.twist)) :
    D ∈ H.alphaPowHomogCentroidSubmodule k d ↔ H.IsAlphaPowHomogCentroid k d (D : L →ₗ[R] L) :=
  Iff.rfl

theorem alphaPowHomogCentroidSubmodule_le_grading (H : LeftHomLeibnizSuperalgebra R ℒ)
    (k : ℕ) (d : ZMod 2) :
    H.alphaPowHomogCentroidSubmodule k d ≤ twistCommutantGrading ℒ H.twist d :=
  fun _ h ↦ mem_twistCommutantGrading_iff.mpr h.2.1

/-- The `R`-submodule `ZDer_{α^k}(H)_d` of parity-`d` `α^k`-central derivations. -/
def alphaPowHomogCentralDerivationSubmodule (H : LeftHomLeibnizSuperalgebra R ℒ)
    (k : ℕ) (d : ZMod 2) : Submodule R ↥(twistCommutantSubmodule H.twist) where
  carrier := {D | H.IsAlphaPowHomogCentralDerivation k d (D : L →ₗ[R] L)}
  zero_mem' := ⟨by simp, TauCeti.LinearMap.isHomogeneous_zero ℒ ℒ d, fun _ _ _ _ ↦ by simp⟩
  add_mem' h₁ h₂ := ⟨by simp [LinearMap.add_comp, LinearMap.comp_add, h₁.1, h₂.1],
    h₁.2.1.add h₂.2.1, fun _ _ _ hx ↦ by simp [h₁.2.2 _ hx, h₂.2.2 _ hx]⟩
  smul_mem' r _ h := ⟨by simp [LinearMap.smul_comp, LinearMap.comp_smul, h.1], h.2.1.smul r,
    fun _ _ _ hx ↦ by simp [h.2.2 _ hx]⟩

@[simp, grind =] theorem mem_alphaPowHomogCentralDerivationSubmodule_iff
    (H : LeftHomLeibnizSuperalgebra R ℒ) (k : ℕ) (d : ZMod 2)
    (D : ↥(twistCommutantSubmodule H.twist)) : D ∈ H.alphaPowHomogCentralDerivationSubmodule k d ↔
      H.IsAlphaPowHomogCentralDerivation k d (D : L →ₗ[R] L) := Iff.rfl

theorem alphaPowHomogCentralDerivationSubmodule_le_grading (H : LeftHomLeibnizSuperalgebra R ℒ)
    (k : ℕ) (d : ZMod 2) :
    H.alphaPowHomogCentralDerivationSubmodule k d ≤ twistCommutantGrading ℒ H.twist d :=
  fun _ h ↦ mem_twistCommutantGrading_iff.mpr h.2.1

/-- `ZDer_{α^k}(H)_d = Der_{α^k}(H)_d ⊓ Γ_{α^k}(H)_d`. -/
theorem alphaPowHomogCentralDerivationSubmodule_eq_inf (H : LeftHomLeibnizSuperalgebra R ℒ)
    (k : ℕ) (d : ZMod 2) : H.alphaPowHomogCentralDerivationSubmodule k d =
      H.alphaPowHomogDerivationSubmodule k d ⊓ H.alphaPowHomogCentroidSubmodule k d := by
  ext D; simp only [Submodule.mem_inf, mem_alphaPowHomogCentralDerivationSubmodule_iff,
    mem_alphaPowHomogDerivationSubmodule_iff, mem_alphaPowHomogCentroidSubmodule_iff,
    isAlphaPowHomogCentralDerivation_iff_der_and_centroid]

/-- Full graded `α^k`-derivation submodule `Der_{α^k}(H)_0 ⊔ Der_{α^k}(H)_1`. -/
def alphaPowDerivationSubmodule (H : LeftHomLeibnizSuperalgebra R ℒ) (k : ℕ) :
    Submodule R ↥(twistCommutantSubmodule H.twist) :=
  H.alphaPowHomogDerivationSubmodule k 0 ⊔ H.alphaPowHomogDerivationSubmodule k 1

theorem alphaPowDerivationSubmodule_def (H : LeftHomLeibnizSuperalgebra R ℒ) (k : ℕ) :
    H.alphaPowDerivationSubmodule k = H.alphaPowHomogDerivationSubmodule k 0 ⊔
      H.alphaPowHomogDerivationSubmodule k 1 := by rw [alphaPowDerivationSubmodule.eq_1]

theorem mem_alphaPowDerivationSubmodule_of_mem_homog (H : LeftHomLeibnizSuperalgebra R ℒ) {k : ℕ}
    {d : ZMod 2} {D : ↥(twistCommutantSubmodule H.twist)}
    (hD : D ∈ H.alphaPowHomogDerivationSubmodule k d) : D ∈ H.alphaPowDerivationSubmodule k :=
  mem_sup_two hD

theorem isGradedSubmodule_alphaPowDerivationSubmodule (H : LeftHomLeibnizSuperalgebra R ℒ)
    (k : ℕ) : let _ := decompositionTwistCommutantGrading ℒ H.isHomogeneous_twist
    IsGradedSubmodule (twistCommutantGrading ℒ H.twist) (H.alphaPowDerivationSubmodule k) :=
  let _ := decompositionTwistCommutantGrading ℒ H.isHomogeneous_twist
  H.alphaPowDerivationSubmodule_def k ▸ isGradedSubmodule_sup_of_le _
    (H.alphaPowHomogDerivationSubmodule_le_grading k 0)
    (H.alphaPowHomogDerivationSubmodule_le_grading k 1)

/-- Full graded `α^k`-centroid submodule `Γ_{α^k}(H)_0 ⊔ Γ_{α^k}(H)_1`. -/
def alphaPowCentroidSubmodule (H : LeftHomLeibnizSuperalgebra R ℒ) (k : ℕ) :
    Submodule R ↥(twistCommutantSubmodule H.twist) :=
  H.alphaPowHomogCentroidSubmodule k 0 ⊔ H.alphaPowHomogCentroidSubmodule k 1

theorem alphaPowCentroidSubmodule_def (H : LeftHomLeibnizSuperalgebra R ℒ) (k : ℕ) :
    H.alphaPowCentroidSubmodule k = H.alphaPowHomogCentroidSubmodule k 0 ⊔
      H.alphaPowHomogCentroidSubmodule k 1 := by rw [alphaPowCentroidSubmodule.eq_1]

theorem mem_alphaPowCentroidSubmodule_of_mem_homog (H : LeftHomLeibnizSuperalgebra R ℒ) {k : ℕ}
    {d : ZMod 2} {Φ : ↥(twistCommutantSubmodule H.twist)}
    (hΦ : Φ ∈ H.alphaPowHomogCentroidSubmodule k d) : Φ ∈ H.alphaPowCentroidSubmodule k :=
  mem_sup_two hΦ

theorem isGradedSubmodule_alphaPowCentroidSubmodule (H : LeftHomLeibnizSuperalgebra R ℒ) (k : ℕ) :
    let _ := decompositionTwistCommutantGrading ℒ H.isHomogeneous_twist
    IsGradedSubmodule (twistCommutantGrading ℒ H.twist) (H.alphaPowCentroidSubmodule k) :=
  let _ := decompositionTwistCommutantGrading ℒ H.isHomogeneous_twist
  H.alphaPowCentroidSubmodule_def k ▸ isGradedSubmodule_sup_of_le _
    (H.alphaPowHomogCentroidSubmodule_le_grading k 0)
    (H.alphaPowHomogCentroidSubmodule_le_grading k 1)

/-- Every scalar multiple `r • id` belongs to `Γ_{α^0}(H)_0`. -/
theorem smul_id_mem_alphaPowHomogCentroidSubmodule_zero (H : LeftHomLeibnizSuperalgebra R ℒ)
    (r : R) : r • (⟨LinearMap.id, one_mem_twistCommutantSubmodule H.twist⟩ :
        ↥(twistCommutantSubmodule H.twist)) ∈ H.alphaPowHomogCentroidSubmodule 0 0 :=
  Submodule.smul_mem _ r ((H.mem_alphaPowHomogCentroidSubmodule_iff 0 0 _).mpr
    ⟨by simp, TauCeti.LinearMap.isHomogeneous_id ℒ, fun _ _ _ _ ↦ by simp⟩)

/-- Every scalar multiple `r • id` belongs to `alphaPowCentroidSubmodule H 0`. -/
theorem smul_id_mem_alphaPowCentroidSubmodule_zero (H : LeftHomLeibnizSuperalgebra R ℒ) (r : R) :
    r • (⟨LinearMap.id, one_mem_twistCommutantSubmodule H.twist⟩ :
        ↥(twistCommutantSubmodule H.twist)) ∈ H.alphaPowCentroidSubmodule 0 :=
  H.mem_alphaPowCentroidSubmodule_of_mem_homog (H.smul_id_mem_alphaPowHomogCentroidSubmodule_zero r)

/-- Full graded `α^k`-central derivation submodule `ZDer_{α^k}(H)_0 ⊔ ZDer_{α^k}(H)_1`. -/
def alphaPowCentralDerivationSubmodule (H : LeftHomLeibnizSuperalgebra R ℒ) (k : ℕ) :
    Submodule R ↥(twistCommutantSubmodule H.twist) :=
  H.alphaPowHomogCentralDerivationSubmodule k 0 ⊔ H.alphaPowHomogCentralDerivationSubmodule k 1

theorem alphaPowCentralDerivationSubmodule_def (H : LeftHomLeibnizSuperalgebra R ℒ) (k : ℕ) :
    H.alphaPowCentralDerivationSubmodule k = H.alphaPowHomogCentralDerivationSubmodule k 0 ⊔
      H.alphaPowHomogCentralDerivationSubmodule k 1 := by
  rw [alphaPowCentralDerivationSubmodule.eq_1]

theorem mem_alphaPowCentralDerivationSubmodule_of_mem_homog (H : LeftHomLeibnizSuperalgebra R ℒ)
    {k : ℕ} {d : ZMod 2} {Z : ↥(twistCommutantSubmodule H.twist)}
    (hZ : Z ∈ H.alphaPowHomogCentralDerivationSubmodule k d) :
    Z ∈ H.alphaPowCentralDerivationSubmodule k := mem_sup_two hZ

theorem isGradedSubmodule_alphaPowCentralDerivationSubmodule (H : LeftHomLeibnizSuperalgebra R ℒ)
    (k : ℕ) : let _ := decompositionTwistCommutantGrading ℒ H.isHomogeneous_twist
    IsGradedSubmodule (twistCommutantGrading ℒ H.twist)
      (H.alphaPowCentralDerivationSubmodule k) :=
  let _ := decompositionTwistCommutantGrading ℒ H.isHomogeneous_twist
  H.alphaPowCentralDerivationSubmodule_def k ▸ isGradedSubmodule_sup_of_le _
    (H.alphaPowHomogCentralDerivationSubmodule_le_grading k 0)
    (H.alphaPowHomogCentralDerivationSubmodule_le_grading k 1)

/-- `ZDer_{α^k}(H) = Der_{α^k}(H) ⊓ Γ_{α^k}(H)`. -/
theorem alphaPowCentralDerivationSubmodule_eq_inf (H : LeftHomLeibnizSuperalgebra R ℒ) (k : ℕ) :
    H.alphaPowCentralDerivationSubmodule k =
      H.alphaPowDerivationSubmodule k ⊓ H.alphaPowCentroidSubmodule k := by
  let _ := decompositionTwistCommutantGrading ℒ H.isHomogeneous_twist
  rw [H.alphaPowCentralDerivationSubmodule_def, H.alphaPowDerivationSubmodule_def,
    H.alphaPowCentroidSubmodule_def, H.alphaPowHomogCentralDerivationSubmodule_eq_inf k 0,
    H.alphaPowHomogCentralDerivationSubmodule_eq_inf k 1]
  refine le_antisymm (sup_le (le_inf (inf_le_left.trans le_sup_left)
    (inf_le_right.trans le_sup_left)) (le_inf (inf_le_left.trans le_sup_right)
    (inf_le_right.trans le_sup_right))) fun x hx ↦ ?_
  rw [Submodule.mem_inf, mem_sup_iff_proj_mem _ (H.alphaPowHomogDerivationSubmodule_le_grading k 0)
    (H.alphaPowHomogDerivationSubmodule_le_grading k 1), mem_sup_iff_proj_mem _
    (H.alphaPowHomogCentroidSubmodule_le_grading k 0)
    (H.alphaPowHomogCentroidSubmodule_le_grading k 1)] at hx
  exact proj_zero_add_proj_one (twistCommutantGrading ℒ H.twist) x ▸
    Submodule.add_mem_sup ⟨hx.1.1, hx.2.1⟩ ⟨hx.1.2, hx.2.2⟩

/-- Total derivation submodule `Der(H) = ⨆ k : ℕ, Der_{α^k}(H)`. -/
def derivationSubmodule (H : LeftHomLeibnizSuperalgebra R ℒ) :
    Submodule R ↥(twistCommutantSubmodule H.twist) := ⨆ k : ℕ, H.alphaPowDerivationSubmodule k

theorem derivationSubmodule_def (H : LeftHomLeibnizSuperalgebra R ℒ) : H.derivationSubmodule =
    ⨆ k : ℕ, H.alphaPowDerivationSubmodule k := by rw [derivationSubmodule.eq_1]

theorem alphaPowDerivationSubmodule_le_derivationSubmodule (H : LeftHomLeibnizSuperalgebra R ℒ)
    (k : ℕ) : H.alphaPowDerivationSubmodule k ≤ H.derivationSubmodule := le_iSup _ k

theorem mem_derivationSubmodule_of_mem_homog (H : LeftHomLeibnizSuperalgebra R ℒ) {k : ℕ}
    {d : ZMod 2} {D : ↥(twistCommutantSubmodule H.twist)}
    (hD : D ∈ H.alphaPowHomogDerivationSubmodule k d) : D ∈ H.derivationSubmodule :=
  H.alphaPowDerivationSubmodule_le_derivationSubmodule k
    (H.mem_alphaPowDerivationSubmodule_of_mem_homog hD)

theorem isGradedSubmodule_derivationSubmodule (H : LeftHomLeibnizSuperalgebra R ℒ) :
    let _ := decompositionTwistCommutantGrading ℒ H.isHomogeneous_twist
    IsGradedSubmodule (twistCommutantGrading ℒ H.twist) H.derivationSubmodule :=
  let _ := decompositionTwistCommutantGrading ℒ H.isHomogeneous_twist
  H.derivationSubmodule_def ▸
    isGradedSubmodule_iSup _ _ H.isGradedSubmodule_alphaPowDerivationSubmodule

/-- Total centroid submodule `Γ(H) = ⨆ k : ℕ, Γ_{α^k}(H)`. -/
def centroidSubmodule (H : LeftHomLeibnizSuperalgebra R ℒ) :
    Submodule R ↥(twistCommutantSubmodule H.twist) := ⨆ k : ℕ, H.alphaPowCentroidSubmodule k

theorem centroidSubmodule_def (H : LeftHomLeibnizSuperalgebra R ℒ) :
    H.centroidSubmodule = ⨆ k : ℕ, H.alphaPowCentroidSubmodule k := by rw [centroidSubmodule.eq_1]

theorem alphaPowCentroidSubmodule_le_centroidSubmodule (H : LeftHomLeibnizSuperalgebra R ℒ)
    (k : ℕ) : H.alphaPowCentroidSubmodule k ≤ H.centroidSubmodule := le_iSup _ k

theorem mem_centroidSubmodule_of_mem_homog (H : LeftHomLeibnizSuperalgebra R ℒ) {k : ℕ}
    {d : ZMod 2} {Φ : ↥(twistCommutantSubmodule H.twist)}
    (hΦ : Φ ∈ H.alphaPowHomogCentroidSubmodule k d) : Φ ∈ H.centroidSubmodule :=
  H.alphaPowCentroidSubmodule_le_centroidSubmodule k
    (H.mem_alphaPowCentroidSubmodule_of_mem_homog hΦ)

theorem smul_id_mem_centroidSubmodule (H : LeftHomLeibnizSuperalgebra R ℒ) (r : R) :
    r • (⟨LinearMap.id, one_mem_twistCommutantSubmodule H.twist⟩ :
        ↥(twistCommutantSubmodule H.twist)) ∈ H.centroidSubmodule :=
  H.alphaPowCentroidSubmodule_le_centroidSubmodule 0
    (H.smul_id_mem_alphaPowCentroidSubmodule_zero r)

theorem isGradedSubmodule_centroidSubmodule (H : LeftHomLeibnizSuperalgebra R ℒ) :
    let _ := decompositionTwistCommutantGrading ℒ H.isHomogeneous_twist
    IsGradedSubmodule (twistCommutantGrading ℒ H.twist) H.centroidSubmodule :=
  let _ := decompositionTwistCommutantGrading ℒ H.isHomogeneous_twist
  H.centroidSubmodule_def ▸ isGradedSubmodule_iSup _ _ H.isGradedSubmodule_alphaPowCentroidSubmodule

/-- Total central derivation submodule `ZDer(H) = ⨆ k : ℕ, ZDer_{α^k}(H)`. -/
def centralDerivationSubmodule (H : LeftHomLeibnizSuperalgebra R ℒ) :
    Submodule R ↥(twistCommutantSubmodule H.twist) :=
  ⨆ k : ℕ, H.alphaPowCentralDerivationSubmodule k

theorem centralDerivationSubmodule_def (H : LeftHomLeibnizSuperalgebra R ℒ) :
    H.centralDerivationSubmodule = ⨆ k : ℕ, H.alphaPowCentralDerivationSubmodule k := by
  rw [centralDerivationSubmodule.eq_1]

theorem alphaPowCentralDerivationSubmodule_le_centralDerivationSubmodule
    (H : LeftHomLeibnizSuperalgebra R ℒ) (k : ℕ) :
    H.alphaPowCentralDerivationSubmodule k ≤ H.centralDerivationSubmodule := le_iSup _ k

theorem mem_centralDerivationSubmodule_of_mem_homog (H : LeftHomLeibnizSuperalgebra R ℒ) {k : ℕ}
    {d : ZMod 2} {Z : ↥(twistCommutantSubmodule H.twist)}
    (hZ : Z ∈ H.alphaPowHomogCentralDerivationSubmodule k d) :
    Z ∈ H.centralDerivationSubmodule :=
  H.alphaPowCentralDerivationSubmodule_le_centralDerivationSubmodule k
    (H.mem_alphaPowCentralDerivationSubmodule_of_mem_homog hZ)

theorem isGradedSubmodule_centralDerivationSubmodule (H : LeftHomLeibnizSuperalgebra R ℒ) :
    let _ := decompositionTwistCommutantGrading ℒ H.isHomogeneous_twist
    IsGradedSubmodule (twistCommutantGrading ℒ H.twist) H.centralDerivationSubmodule :=
  let _ := decompositionTwistCommutantGrading ℒ H.isHomogeneous_twist
  H.centralDerivationSubmodule_def ▸ isGradedSubmodule_iSup _ _
    H.isGradedSubmodule_alphaPowCentralDerivationSubmodule

theorem centralDerivationSubmodule_le_derivationSubmodule (H : LeftHomLeibnizSuperalgebra R ℒ) :
    H.centralDerivationSubmodule ≤ H.derivationSubmodule := iSup_le fun k ↦
  (H.alphaPowCentralDerivationSubmodule_eq_inf k ▸ inf_le_left).trans
    (H.alphaPowDerivationSubmodule_le_derivationSubmodule k)

theorem centralDerivationSubmodule_le_centroidSubmodule (H : LeftHomLeibnizSuperalgebra R ℒ) :
    H.centralDerivationSubmodule ≤ H.centroidSubmodule := iSup_le fun k ↦
  (H.alphaPowCentralDerivationSubmodule_eq_inf k ▸ inf_le_right).trans
    (H.alphaPowCentroidSubmodule_le_centroidSubmodule k)

end GradedSubmodules

/-! ### 2. Inner `α^{k+1}`-Derivations on Left and Right Hom-Leibniz Superalgebras -/

section LeftInnerDerivations

variable {R : Type u} [CommRing R] {L : Type v} [AddCommGroup L] [Module R L]
variable {ℒ : ZMod 2 → Submodule R L} [DirectSum.Decomposition ℒ]

/-- Left inner map `ad_k(a) : x ↦ [a, α^k(x)]` on a left Hom-Leibniz superalgebra. -/
@[expose] def adK (H : LeftHomLeibnizSuperalgebra R ℒ) (k : ℕ) (a : L) : L →ₗ[R] L :=
  (H.bracket a).comp (H.twistPow k)

theorem adK_def (H : LeftHomLeibnizSuperalgebra R ℒ) (k : ℕ) (a : L) :
    H.adK k a = (H.bracket a).comp (H.twistPow k) := rfl

@[simp, grind =] theorem adK_apply (H : LeftHomLeibnizSuperalgebra R ℒ) (k : ℕ) (a x : L) :
    H.adK k a x = H.bracket a (H.twistPow k x) := rfl

theorem isHomogeneous_adK (H : LeftHomLeibnizSuperalgebra R ℒ) (k : ℕ) {d : ZMod 2} {a : L}
    (ha : a ∈ ℒ d) : TauCeti.LinearMap.IsHomogeneous (H.adK k a) ℒ ℒ d :=
  TauCeti.LinearMap.isHomogeneous_def.mpr fun i _ hx ↦
    adK_apply H k a _ ▸ add_comm i d ▸ H.bracket_mem_grading ha (twistPow_mem_grading H k hx)

theorem adK_mem_twistCommutantSubmodule (H : LeftHomLeibnizSuperalgebra R ℒ)
    [H.IsMultiplicative] (k : ℕ) {a : L} (htw : H.twist a = a) :
    H.adK k a ∈ twistCommutantSubmodule H.twist :=
  mem_twistCommutantSubmodule_iff.mpr <| LinearMap.ext fun x ↦ by
    simp only [LinearMap.comp_apply, adK_apply, IsMultiplicative.map_bracket, htw]
    rw [← HomModule.twistPow_succ_apply, HomModule.twistPow_succ_apply']

/-- If `H` is multiplicative, `a ∈ ℒ d`, and `H.twist a = a`, then `H.adK k a` is a parity-`d`
`α^{k+1}`-derivation of `H`. -/
theorem isAlphaPowHomogDerivation_adK (H : LeftHomLeibnizSuperalgebra R ℒ)
    [H.IsMultiplicative] (k : ℕ) {d : ZMod 2} {a : L} (ha : a ∈ ℒ d) (htw : H.twist a = a) :
    H.IsAlphaPowHomogDerivation (k + 1) d (H.adK k a) :=
  isAlphaPowHomogDerivation_iff.mpr ⟨mem_twistCommutantSubmodule_iff.mp
    (H.adK_mem_twistCommutantSubmodule k htw), H.isHomogeneous_adK k ha, fun _ _ y hx ↦ by
      simp only [adK_apply, IsMultiplicative.map_twistPow_bracket]; conv_lhs => rw [← htw]
      rw [H.left_leibniz (H.twistPow k y) ha (twistPow_mem_grading H k hx)]
      simp only [HomModule.twistPow_succ_apply]⟩

/-- The inner derivation submodule `Inn(H)` spanned by all `ad_k(a)` for homogeneous `twist`-fixed
elements `a`. -/
def innerDerivationSubmodule (H : LeftHomLeibnizSuperalgebra R ℒ) :
    Submodule R ↥(twistCommutantSubmodule H.twist) :=
  Submodule.span R {D : ↥(twistCommutantSubmodule H.twist) |
    ∃ (k : ℕ) (d : ZMod 2) (a : L), a ∈ ℒ d ∧ H.twist a = a ∧ (D : L →ₗ[R] L) = H.adK k a}

theorem innerDerivationSubmodule_def (H : LeftHomLeibnizSuperalgebra R ℒ) :
    H.innerDerivationSubmodule = Submodule.span R {D : ↥(twistCommutantSubmodule H.twist) |
      ∃ (k : ℕ) (d : ZMod 2) (a : L), a ∈ ℒ d ∧ H.twist a = a ∧ (D : L →ₗ[R] L) = H.adK k a} :=
  by rw [innerDerivationSubmodule.eq_1]

theorem adK_mem_innerDerivationSubmodule (H : LeftHomLeibnizSuperalgebra R ℒ) [H.IsMultiplicative]
    (k : ℕ) {d : ZMod 2} {a : L} (ha : a ∈ ℒ d) (htw : H.twist a = a) :
    (⟨H.adK k a, H.adK_mem_twistCommutantSubmodule k htw⟩ :
        ↥(twistCommutantSubmodule H.twist)) ∈ H.innerDerivationSubmodule :=
  Submodule.subset_span ⟨k, d, a, ha, htw, rfl⟩

theorem isGradedSubmodule_innerDerivationSubmodule (H : LeftHomLeibnizSuperalgebra R ℒ) :
    let _ := decompositionTwistCommutantGrading ℒ H.isHomogeneous_twist
    IsGradedSubmodule (twistCommutantGrading ℒ H.twist) H.innerDerivationSubmodule :=
  let _ := decompositionTwistCommutantGrading ℒ H.isHomogeneous_twist
  H.innerDerivationSubmodule_def ▸ isGradedSubmodule_span_of_mem _ _ fun _ ⟨k, d, _, ha, _, hD⟩ ↦
    ⟨d, mem_twistCommutantGrading_iff.mpr (hD ▸ H.isHomogeneous_adK k ha)⟩

theorem innerDerivationSubmodule_le_derivationSubmodule (H : LeftHomLeibnizSuperalgebra R ℒ)
    [H.IsMultiplicative] : H.innerDerivationSubmodule ≤ H.derivationSubmodule := by
  rw [H.innerDerivationSubmodule_def, Submodule.span_le]; rintro _ ⟨k, d, _, ha, htw, hD⟩
  exact H.mem_derivationSubmodule_of_mem_homog (k := k + 1) (d := d)
    ((H.mem_alphaPowHomogDerivationSubmodule_iff (k + 1) d _).mpr
      (hD ▸ H.isAlphaPowHomogDerivation_adK k ha htw))

end LeftInnerDerivations

end LeftHomLeibnizSuperalgebra

namespace RightHomLeibnizSuperalgebra

variable {R : Type u} [CommRing R] {L : Type v} [AddCommGroup L] [Module R L]
variable {ℒ : ZMod 2 → Submodule R L} [DirectSum.Decomposition ℒ]

private lemma bracket_units_smul_left (H : RightHomLeibnizSuperalgebra R ℒ) (u : ℤˣ) (x y : L) :
    H.bracket (u • x) y = u • H.bracket x y := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma bracket_units_smul_right (H : RightHomLeibnizSuperalgebra R ℒ) (u : ℤˣ) (x y : L) :
    H.bracket x (u • y) = u • H.bracket x y := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma units_smul_mem_submodule {S : Submodule R L} (u : ℤˣ) {x : L} (hx : x ∈ S) :
    u • x ∈ S := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> [simpa; simpa using S.neg_mem hx]

private lemma twistPow_mem_grading (H : RightHomLeibnizSuperalgebra R ℒ) :
    ∀ (k : ℕ) {i : ZMod 2} {x : L}, x ∈ ℒ i → H.twistPow k x ∈ ℒ i
  | 0, _, _, hx => by simpa using hx
  | k + 1, _, _, hx => by
      rw [HomModule.twistPow_succ_apply]; exact H.twist_mem_grading (twistPow_mem_grading H k hx)

/-- A graded `α^k`-derivation of parity `d : ZMod 2` on a right Hom-Leibniz superalgebra `H`. -/
@[expose] def IsAlphaPowHomogDerivation (H : RightHomLeibnizSuperalgebra R ℒ)
    (k : ℕ) (d : ZMod 2) (D : L →ₗ[R] L) : Prop :=
  D.comp H.twist = H.twist.comp D ∧ TauCeti.LinearMap.IsHomogeneous D ℒ ℒ d ∧
    ∀ ⦃i : ZMod 2⦄ ⦃x : L⦄ (y : L), x ∈ ℒ i → D (H.bracket x y) =
      H.bracket (D x) (H.twistPow k y) + koszulSign d i • H.bracket (H.twistPow k x) (D y)

theorem isAlphaPowHomogDerivation_def (H : RightHomLeibnizSuperalgebra R ℒ)
    (k : ℕ) (d : ZMod 2) (D : L →ₗ[R] L) :
    H.IsAlphaPowHomogDerivation k d D = (D.comp H.twist = H.twist.comp D ∧
      TauCeti.LinearMap.IsHomogeneous D ℒ ℒ d ∧ ∀ ⦃i : ZMod 2⦄ ⦃x : L⦄ (y : L), x ∈ ℒ i →
        D (H.bracket x y) = H.bracket (D x) (H.twistPow k y) +
          koszulSign d i • H.bracket (H.twistPow k x) (D y)) := rfl

@[grind =] theorem isAlphaPowHomogDerivation_iff {H : RightHomLeibnizSuperalgebra R ℒ}
    {k : ℕ} {d : ZMod 2} {D : L →ₗ[R] L} :
    H.IsAlphaPowHomogDerivation k d D ↔ D.comp H.twist = H.twist.comp D ∧
      TauCeti.LinearMap.IsHomogeneous D ℒ ℒ d ∧ ∀ (i : ZMod 2) (x y : L), x ∈ ℒ i →
        D (H.bracket x y) = H.bracket (D x) (H.twistPow k y) +
          koszulSign d i • H.bracket (H.twistPow k x) (D y) :=
  ⟨fun ⟨c, h, f⟩ ↦ ⟨c, h, fun _ _ y hx ↦ f y hx⟩,
    fun ⟨c, h, f⟩ ↦ ⟨c, h, fun _ _ y hx ↦ f _ _ y hx⟩⟩

/-- Right inner map `adRight_k(d, a)` sending homogeneous `x ∈ ℒ i` to
`(-1)^{di} • [α^k(x), a]`. -/
@[expose] def adRightK (H : RightHomLeibnizSuperalgebra R ℒ) (k : ℕ) (d : ZMod 2) (a : L) :
    L →ₗ[R] L :=
  koszulSign d 0 • ((H.bracket.flip a).comp ((H.twistPow k).comp (proj ℒ 0))) +
    koszulSign d 1 • ((H.bracket.flip a).comp ((H.twistPow k).comp (proj ℒ 1)))

theorem adRightK_def (H : RightHomLeibnizSuperalgebra R ℒ) (k : ℕ) (d : ZMod 2) (a : L) :
    H.adRightK k d a =
      koszulSign d 0 • ((H.bracket.flip a).comp ((H.twistPow k).comp (proj ℒ 0))) +
        koszulSign d 1 • ((H.bracket.flip a).comp ((H.twistPow k).comp (proj ℒ 1))) := rfl

theorem adRightK_apply_of_mem (H : RightHomLeibnizSuperalgebra R ℒ) (k : ℕ) (d : ZMod 2)
    {i : ZMod 2} (a : L) {x : L} (hx : x ∈ ℒ i) :
    H.adRightK k d a x = koszulSign d i • H.bracket (H.twistPow k x) a := by
  rw [adRightK_def]; simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    LinearMap.flip_apply]
  rcases eq_zero_or_eq_one i with rfl | rfl
  · rw [proj_of_mem_same ℒ hx, proj_of_mem_ne ℒ hx (by decide), map_zero, bracket_zero_left,
      smul_zero, add_zero]
  · rw [proj_of_mem_ne ℒ hx (by decide), proj_of_mem_same ℒ hx, map_zero, bracket_zero_left,
      smul_zero, zero_add]

theorem isHomogeneous_adRightK (H : RightHomLeibnizSuperalgebra R ℒ) (k : ℕ)
    {d : ZMod 2} {a : L} (ha : a ∈ ℒ d) :
    TauCeti.LinearMap.IsHomogeneous (H.adRightK k d a) ℒ ℒ d :=
  TauCeti.LinearMap.isHomogeneous_def.mpr fun _ _ hx ↦ H.adRightK_apply_of_mem k d a hx ▸
    units_smul_mem_submodule _ (H.bracket_mem_grading (twistPow_mem_grading H k hx) ha)

theorem adRightK_mem_twistCommutantSubmodule (H : RightHomLeibnizSuperalgebra R ℒ)
    [H.IsMultiplicative] (k : ℕ) (d : ZMod 2) {a : L} (htw : H.twist a = a) :
    H.adRightK k d a ∈ twistCommutantSubmodule H.twist :=
  mem_twistCommutantSubmodule_iff.mpr <| linearMap_ext_of_mem ℒ fun _ _ hx ↦ by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, H.adRightK_apply_of_mem k d a
      (H.twist_mem_grading hx), H.adRightK_apply_of_mem k d a hx, map_units_smul,
      IsMultiplicative.map_bracket, htw, ← HomModule.twistPow_succ_apply,
      HomModule.twistPow_succ_apply']

/-- If `H` is multiplicative, `a ∈ ℒ d`, and `H.twist a = a`, then `H.adRightK k d a` is a
parity-`d` `α^{k+1}`-derivation of `H`. -/
theorem isAlphaPowHomogDerivation_adRightK (H : RightHomLeibnizSuperalgebra R ℒ)
    [H.IsMultiplicative] (k : ℕ) {d : ZMod 2} {a : L} (ha : a ∈ ℒ d) (htw : H.twist a = a) :
    H.IsAlphaPowHomogDerivation (k + 1) d (H.adRightK k d a) := by
  refine isAlphaPowHomogDerivation_iff.mpr ⟨mem_twistCommutantSubmodule_iff.mp
    (H.adRightK_mem_twistCommutantSubmodule k d htw), H.isHomogeneous_adRightK k ha,
    fun i x y hx ↦ ?_⟩
  have hhom {j : ZMod 2} {w : L} (hw : w ∈ ℒ j) : H.adRightK k d a (H.bracket x w) =
      H.bracket (H.adRightK k d a x) (H.twistPow (k + 1) w) +
        koszulSign d i • H.bracket (H.twistPow (k + 1) x) (H.adRightK k d a w) := by
    rw [H.adRightK_apply_of_mem k d a (H.bracket_mem_grading hx hw), H.adRightK_apply_of_mem k d a
      hx, H.adRightK_apply_of_mem k d a hw, IsMultiplicative.map_twistPow_bracket]
    have hleib := eq_add_of_sub_eq
      (H.right_leibniz (H.twistPow k x) (twistPow_mem_grading H k hw) ha).symm
    rw [htw] at hleib
    simp only [H.bracket_units_smul_left, H.bracket_units_smul_right, smul_smul]
    rw [hleib, smul_add, smul_smul, (by decide : ∀ d i j : ZMod 2, koszulSign d (i + j) *
      koszulSign j d = koszulSign d i) d i j, koszulSign_add_right, add_comm]
    simp only [← HomModule.twistPow_succ_apply]
  rw [← proj_zero_add_proj_one ℒ y]
  simp only [map_add, smul_add, hhom (proj_mem ℒ 0 y), hhom (proj_mem ℒ 1 y)]; abel

end RightHomLeibnizSuperalgebra

end Superalgebra
