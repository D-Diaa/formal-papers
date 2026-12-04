module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import TauCeti.AlgebraicGeometry.Cohomology.Biproduct
public import TauCeti.AlgebraicGeometry.Cohomology.Cech.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.ClosedImmersion.Linear
public import TauCeti.AlgebraicGeometry.Cohomology.EulerCharacteristic
public import TauCeti.AlgebraicGeometry.Cohomology.FlatBaseChange
public import TauCeti.AlgebraicGeometry.Cohomology.MayerVietoris
public import TauCeti.AlgebraicGeometry.Cohomology.Module.Opens
public import TauCeti.AlgebraicGeometry.Cohomology.OpenImmersion

/-!
# Finite-Dimensional Vanishing Cohomology, Euler Characteristics, and Leray Pushforward

This module packages sheaves of modules over a scheme `X` over a field `k` whose cohomology is
finite-dimensional in every degree and vanishes above some degree (`HasFiniteCohom`), together
with their total Euler characteristic (`eulerChar`), two-out-of-three stability and additivity on
short exact sequences, vanishing on bounded exact complexes, and a Čech–Leray pushforward
isomorphism for morphisms with acyclic fibers over a finite affine cover.

## Main declarations

* `AlgebraicGeometry.HasFiniteCohom`: finite-dimensional cohomology in all degrees with eventual
  vanishing.
* `AlgebraicGeometry.eulerChar`: total Euler characteristic $\chi(X, \mathcal{M}) \in \mathbb{Z}$.
* `AlgebraicGeometry.HasFiniteCohom.of_shortExact_mid`,
  `AlgebraicGeometry.HasFiniteCohom.of_shortExact_left`,
  `AlgebraicGeometry.HasFiniteCohom.of_shortExact_right`,
  `AlgebraicGeometry.eulerChar_shortExact`: two-out-of-three stability and additivity on short
  exact sequences.
* `AlgebraicGeometry.eulerChar_exactComplex_eq_zero`: vanishing of the alternating sum of Euler
  characteristics on a bounded exact sequence.
* `AlgebraicGeometry.cohomologyPushforwardBaseLinearEquivOfLerayCover`: $R$-linear comparison
  $H^n(Y, f_* \mathcal{M}) \simeq_R H^n(X, \mathcal{M})$ when a finite affine cover of $Y$ pulls
  back to a Leray cover for $\mathcal{M}$.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TopologicalSpace AlgebraicGeometry Scheme.Modules
open TauCeti TauCeti.AlgebraicGeometry.Scheme.Modules
open Module (finrank)

namespace AlgebraicGeometry

universe u

section FiniteCohom

variable (k : Type u) [Field k] (X : Scheme.{u}) [Scheme.Over X (Spec (.of k))]

/-- A sheaf of modules `M` on a `k`-scheme `X` has finite eventually vanishing cohomology if
`H^q(X, M)` is finite-dimensional over `k` for every `q` and vanishes for all sufficiently large
`q`. -/
def HasFiniteCohom (M : X.Modules) : Prop :=
  (∀ q : ℕ, FiniteDimensional k (Cohomology M q)) ∧
    ∃ N : ℕ, ∀ q : ℕ, N ≤ q → Subsingleton (Cohomology M q)

variable {X}

/-- Total Euler characteristic `χ(X, M) = ∑_{i < N} (-1)^i dim_k H^i(X, M)` using a vanishing bound
when `M` has finite eventually vanishing cohomology, and `0` otherwise. -/
def eulerChar (M : X.Modules) : ℤ :=
  @dite _ (∃ N : ℕ, ∀ q : ℕ, N ≤ q → Subsingleton (Cohomology M q))
    (Classical.propDecidable _)
    (fun h ↦ eulerCharBelow k X M (Classical.choose h))
    (fun _ ↦ 0)

/-- `eulerCharBelow` stabilizes once cohomology vanishes from degree `N` onward. -/
theorem eulerCharBelow_eq_of_vanish {M : X.Modules} {N N' : ℕ} (hNN' : N ≤ N')
    (hvan : ∀ q : ℕ, N ≤ q → Subsingleton (Cohomology M q)) :
    eulerCharBelow k X M N' = eulerCharBelow k X M N := by
  induction hNN' with
  | refl => rfl
  | step hle ih =>
    rename_i m
    rw [eulerCharBelow_succ, ih]
    have hsub := hvan m hle
    simp [Module.finrank_zero_of_subsingleton]

/-- Whenever cohomology of `M` vanishes in all degrees `≥ N`, `eulerChar k M` equals
`eulerCharBelow k X M N`. -/
theorem eulerChar_eq_eulerCharBelow_of_vanish {M : X.Modules} {N : ℕ}
    (hvan : ∀ q : ℕ, N ≤ q → Subsingleton (Cohomology M q)) :
    eulerChar k M = eulerCharBelow k X M N := by
  have hex : ∃ n : ℕ, ∀ q : ℕ, n ≤ q → Subsingleton (Cohomology M q) := ⟨N, hvan⟩
  unfold eulerChar
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  set N₀ := Classical.choose hex
  have hvan₀ : ∀ q : ℕ, N₀ ≤ q → Subsingleton (Cohomology M q) := Classical.choose_spec hex
  rcases le_total N₀ N with h | h
  · exact (eulerCharBelow_eq_of_vanish k h hvan₀).symm
  · exact eulerCharBelow_eq_of_vanish k h hvan

/-- `HasFiniteCohom` is invariant under isomorphism of sheaves of modules. -/
theorem HasFiniteCohom.of_iso {M N : X.Modules} (e : M ≅ N) (hM : HasFiniteCohom k X M) :
    HasFiniteCohom k X N := by
  refine ⟨fun q ↦ (finiteDimensional_cohomology_congr k e q).mp (hM.1 q), ?_⟩
  obtain ⟨B, hB⟩ := hM.2
  refine ⟨B, fun q hq ↦ ?_⟩
  have := hB q hq
  exact (cohomologyBaseLinearEquivOfIso k e q).toEquiv.subsingleton_congr.mp this

/-- Isomorphic sheaves of modules have the same total Euler characteristic. -/
theorem eulerChar_congr {M N : X.Modules} (e : M ≅ N) :
    eulerChar k M = eulerChar k N := by
  by_cases hM : ∃ B : ℕ, ∀ q : ℕ, B ≤ q → Subsingleton (Cohomology M q)
  · obtain ⟨B, hB⟩ := hM
    have hB' : ∀ q : ℕ, B ≤ q → Subsingleton (Cohomology N q) := fun q hq ↦ by
      have := hB q hq
      exact (cohomologyBaseLinearEquivOfIso k e q).toEquiv.subsingleton_congr.mp this
    rw [eulerChar_eq_eulerCharBelow_of_vanish k hB,
      eulerChar_eq_eulerCharBelow_of_vanish k hB']
    exact eulerCharBelow_congr k e B
  · have hN : ¬ ∃ B : ℕ, ∀ q : ℕ, B ≤ q → Subsingleton (Cohomology N q) := by
      rintro ⟨B, hB⟩
      refine hM ⟨B, fun q hq ↦ ?_⟩
      have := hB q hq
      exact (cohomologyBaseLinearEquivOfIso k e.symm q).toEquiv.subsingleton_congr.mp this
    have h1 : eulerChar k M = 0 := dite_eq_right_of_eq_false (eq_false hM)
    have h2 : eulerChar k N = 0 := dite_eq_right_of_eq_false (eq_false hN)
    exact h1.trans h2.symm

/-- Any zero sheaf has finite eventually vanishing cohomology. -/
theorem HasFiniteCohom.of_isZero {M : X.Modules} (hM : IsZero M) : HasFiniteCohom k X M := by
  have hsub : ∀ q : ℕ, Subsingleton (Cohomology M q) := fun q ↦ by
    have hz : IsZero ((cohomologyFunctor X q).obj M) := (cohomologyFunctor X q).map_isZero hM
    exact AddCommGrpCat.isZero_iff_subsingleton.mp hz
  exact ⟨fun q ↦ let _ := hsub q; inferInstance, 0, fun q _ ↦ hsub q⟩

/-- Any zero sheaf has Euler characteristic `0`. -/
@[simp]
theorem eulerChar_of_isZero {M : X.Modules} (hM : IsZero M) : eulerChar k M = 0 := by
  have hsub : ∀ q : ℕ, Subsingleton (Cohomology M q) := fun q ↦ by
    have hz : IsZero ((cohomologyFunctor X q).obj M) := (cohomologyFunctor X q).map_isZero hM
    exact AddCommGrpCat.isZero_iff_subsingleton.mp hz
  rw [eulerChar_eq_eulerCharBelow_of_vanish k (N := 0) (fun q _ ↦ hsub q), eulerCharBelow_zero]

/-- Constant finite biproducts preserve `HasFiniteCohom`. -/
theorem HasFiniteCohom.biproduct_const {ι : Type*} [Finite ι] {M : X.Modules}
    [HasBiproduct (fun _ : ι ↦ M)] (hM : HasFiniteCohom k X M) :
    HasFiniteCohom k X (⨁ fun _ : ι ↦ M) := by
  let _ := Fintype.ofFinite ι
  refine ⟨fun q ↦ ?_, ?_⟩
  · have := hM.1 q
    exact Module.Finite.equiv (cohomologyBiproductLinearEquiv k (fun _ : ι ↦ M) q).symm
  · obtain ⟨B, hB⟩ := hM.2
    refine ⟨B, fun q hq ↦ ?_⟩
    have := hB q hq
    exact (cohomologyBiproductLinearEquiv k (fun _ : ι ↦ M) q).toEquiv.subsingleton_congr.mpr
      inferInstance

/-- Constant finite biproducts multiply `eulerChar` by the cardinality of the index type. -/
theorem eulerChar_biproduct_const {ι : Type*} [Fintype ι] {M : X.Modules}
    [HasBiproduct (fun _ : ι ↦ M)] (hM : HasFiniteCohom k X M) :
    eulerChar k (⨁ fun _ : ι ↦ M) = (Fintype.card ι : ℤ) * eulerChar k M := by
  obtain ⟨B, hB⟩ := hM.2
  have hB' : ∀ q : ℕ, B ≤ q → Subsingleton (Cohomology (⨁ fun _ : ι ↦ M) q) := fun q hq ↦ by
    have := hB q hq
    exact (cohomologyBiproductLinearEquiv k (fun _ : ι ↦ M) q).toEquiv.subsingleton_congr.mpr
      inferInstance
  rw [eulerChar_eq_eulerCharBelow_of_vanish k hB', eulerChar_eq_eulerCharBelow_of_vanish k hB,
    eulerCharBelow_biproduct_const]

/-- Pushforward along a closed immersion preserves `HasFiniteCohom` in both directions. -/
theorem hasFiniteCohom_pushforward_iff_of_isClosedImmersion {Y : Scheme.{u}}
    [Scheme.Over Y (Spec (.of k))] (f : X ⟶ Y) [IsClosedImmersion f] [f.IsOver (Spec (.of k))]
    (M : X.Modules) :
    HasFiniteCohom k Y ((pushforward f).obj M) ↔ HasFiniteCohom k X M := by
  constructor
  · rintro ⟨hfd, B, hB⟩
    refine ⟨fun q ↦ (f.moduleFinite_cohomology_pushforward_iff k M q).mp (hfd q),
      B, fun q hq ↦ ?_⟩
    have := hB q hq
    exact (f.cohomologyPushforwardBaseLinearEquiv k M q).toEquiv.subsingleton_congr.mp this
  · rintro ⟨hfd, B, hB⟩
    refine ⟨fun q ↦ (f.moduleFinite_cohomology_pushforward_iff k M q).mpr (hfd q),
      B, fun q hq ↦ ?_⟩
    have := hB q hq
    exact (f.cohomologyPushforwardBaseLinearEquiv k M q).toEquiv.subsingleton_congr.mpr this

/-- Pushforward along a closed immersion preserves `eulerChar`. -/
theorem eulerChar_pushforward_of_isClosedImmersion {Y : Scheme.{u}}
    [Scheme.Over Y (Spec (.of k))] (f : X ⟶ Y) [IsClosedImmersion f] [f.IsOver (Spec (.of k))]
    (M : X.Modules) (hM : HasFiniteCohom k X M) :
    eulerChar k ((pushforward f).obj M) = eulerChar k M := by
  obtain ⟨B, hB⟩ := hM.2
  have hB' : ∀ q : ℕ, B ≤ q → Subsingleton (Cohomology ((pushforward f).obj M) q) := fun q hq ↦ by
    have := hB q hq
    exact (f.cohomologyPushforwardBaseLinearEquiv k M q).toEquiv.subsingleton_congr.mpr this
  rw [eulerChar_eq_eulerCharBelow_of_vanish k hB', eulerChar_eq_eulerCharBelow_of_vanish k hB,
    f.eulerCharBelow_pushforward]

section ShortExact

variable {S : ShortComplex X.Modules} (hS : S.ShortExact)

include hS in
/-- In a short exact sequence `0 → X₁ → X₂ → X₃ → 0`, if `X₁` and `X₃` have finite eventually
vanishing cohomology, then so does `X₂`. -/
theorem HasFiniteCohom.of_shortExact_mid (h₁ : HasFiniteCohom k X S.X₁)
    (h₃ : HasFiniteCohom k X S.X₃) : HasFiniteCohom k X S.X₂ := by
  refine ⟨fun q ↦ ?_, ?_⟩
  · have := h₁.1 q
    have := h₃.1 q
    exact finiteDimensional_cohomology_X₂ k X hS q
  · obtain ⟨B₁, hB₁⟩ := h₁.2
    obtain ⟨B₃, hB₃⟩ := h₃.2
    exact ⟨max B₁ B₃, fun q hq ↦
      subsingleton_cohomology_X₂ hS q (hB₁ q (le_trans (le_max_left _ _) hq))
        (hB₃ q (le_trans (le_max_right _ _) hq))⟩

include hS in
/-- In a short exact sequence `0 → X₁ → X₂ → X₃ → 0`, if `X₂` and `X₃` have finite eventually
vanishing cohomology, then so does `X₁`. -/
theorem HasFiniteCohom.of_shortExact_left (h₂ : HasFiniteCohom k X S.X₂)
    (h₃ : HasFiniteCohom k X S.X₃) : HasFiniteCohom k X S.X₁ := by
  refine ⟨fun q ↦ ?_, ?_⟩
  · cases q with
    | zero =>
      have := hS.mono_f
      have := h₂.1 0
      exact finiteDimensional_cohomology_zero_of_mono k X S.f
    | succ q =>
      have := h₂.1 (q + 1)
      have := h₃.1 q
      exact finiteDimensional_cohomology_X₁ k X hS q (q + 1) rfl
  · obtain ⟨B₂, hB₂⟩ := h₂.2
    obtain ⟨B₃, hB₃⟩ := h₃.2
    refine ⟨max B₂ (B₃ + 1), fun q hq ↦ ?_⟩
    cases q with
    | zero => omega
    | succ q =>
      exact subsingleton_cohomology_X₁ hS q (q + 1) rfl
        (hB₃ q (by omega)) (hB₂ (q + 1) (le_trans (le_max_left _ _) hq))

include hS in
/-- In a short exact sequence `0 → X₁ → X₂ → X₃ → 0`, if `X₁` and `X₂` have finite eventually
vanishing cohomology, then so does `X₃`. -/
theorem HasFiniteCohom.of_shortExact_right (h₁ : HasFiniteCohom k X S.X₁)
    (h₂ : HasFiniteCohom k X S.X₂) : HasFiniteCohom k X S.X₃ := by
  refine ⟨fun q ↦ ?_, ?_⟩
  · have := h₂.1 q
    have := h₁.1 (q + 1)
    have hex : Function.Exact (cohomologyMapBaseLinear k X S.g q)
        (cohomologyδBaseLinear k X hS q (q + 1) rfl).rangeRestrict := by
      rw [LinearMap.exact_iff, LinearMap.ker_rangeRestrict, ← LinearMap.exact_iff]
      exact exact_cohomologyMapBaseLinear_cohomologyδBaseLinear k X hS q
    exact Module.Finite.of_exact hex (LinearMap.surjective_rangeRestrict _)
  · obtain ⟨B₁, hB₁⟩ := h₁.2
    obtain ⟨B₂, hB₂⟩ := h₂.2
    exact ⟨max B₁ B₂, fun q hq ↦
      subsingleton_cohomology_X₃ hS q (q + 1) rfl
        (hB₂ q (le_trans (le_max_right _ _) hq))
        (hB₁ (q + 1) (by omega))⟩

include hS in
/-- Total Euler characteristic is additive on short exact sequences of sheaves with finite
eventually vanishing cohomology. -/
theorem eulerChar_shortExact (h₁ : HasFiniteCohom k X S.X₁) (h₂ : HasFiniteCohom k X S.X₂)
    (h₃ : HasFiniteCohom k X S.X₃) :
    eulerChar k S.X₂ = eulerChar k S.X₁ + eulerChar k S.X₃ := by
  obtain ⟨B₁, hB₁⟩ := h₁.2
  obtain ⟨B₂, hB₂⟩ := h₂.2
  obtain ⟨B₃, hB₃⟩ := h₃.2
  set N := max B₁ (max B₂ B₃)
  have hvan₁ : ∀ q, N ≤ q → Subsingleton (Cohomology S.X₁ q) :=
    fun q hq ↦ hB₁ q (le_trans (le_max_left _ _) hq)
  have hvan₂ : ∀ q, N ≤ q → Subsingleton (Cohomology S.X₂ q) :=
    fun q hq ↦ hB₂ q (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hq)
  have hvan₃ : ∀ q, N ≤ q → Subsingleton (Cohomology S.X₃ q) :=
    fun q hq ↦ hB₃ q (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hq)
  rw [eulerChar_eq_eulerCharBelow_of_vanish k hvan₁,
    eulerChar_eq_eulerCharBelow_of_vanish k hvan₂,
    eulerChar_eq_eulerCharBelow_of_vanish k hvan₃]
  exact eulerCharBelow_eq_add k hS N (fun i _ _ ↦ h₁.1 i) (fun i _ ↦ h₂.1 i) (hvan₁ N le_rfl)

end ShortExact

section ExactSequence

/-- On a bounded exact sequence `0 → M_{m+1} → M_m → ... → M_0 → 0` of sheaves with finite
eventually vanishing cohomology, the alternating sum `∑ p, (-1)^p χ(M_p)` vanishes. -/
theorem eulerChar_exactSequence_eq_zero :
    ∀ (m : ℕ) (M : Fin (m + 2) → X.Modules)
      (d : ∀ i : Fin (m + 1), M i.succ ⟶ M i.castSucc)
      (hcomp : ∀ i : Fin m, d i.succ ≫ d i.castSucc = 0),
      (∀ i : Fin (m + 2), HasFiniteCohom k X (M i)) →
      Epi (d 0) →
      Mono (d (Fin.last m)) →
      (∀ i : Fin m, (ShortComplex.mk (d i.succ) (d i.castSucc) (hcomp i)).Exact) →
      ∑ i : Fin (m + 2), (-1 : ℤ) ^ i.val * eulerChar k (M i) = 0 := by
  intro m
  induction m with
  | zero =>
    intro M d _ _ hepi hmono _
    have hmono0 : Mono (d 0) := hmono
    have hiso : IsIso (d 0) := isIso_of_mono_of_epi (d 0)
    have h01 : eulerChar k (M 1) = eulerChar k (M 0) := eulerChar_congr k (asIso (d 0))
    rw [Fin.sum_univ_two]
    simp [h01]
  | succ m ih =>
    intro M d hcomp hfin hepi hmono hex
    let K : X.Modules := kernel (d 0)
    let S₀ : ShortComplex X.Modules := ShortComplex.mk (kernel.ι (d 0)) (d 0) (kernel.condition _)
    have hS₀ : S₀.ShortExact :=
      .mk' (ShortComplex.exact_of_f_is_kernel S₀ (kernelIsKernel (d 0))) inferInstance hepi
    have hfinK : HasFiniteCohom k X K := HasFiniteCohom.of_shortExact_left k hS₀ (hfin 1) (hfin 0)
    have hχ₀ : eulerChar k (M 1) = eulerChar k K + eulerChar k (M 0) :=
      eulerChar_shortExact k hS₀ hfinK (hfin 1) (hfin 0)
    let M' : Fin (m + 2) → X.Modules := Fin.cases K (fun i ↦ M i.succ.succ)
    let d₀' : M 2 ⟶ K := kernel.lift (d 0) (d 1) (hcomp 0)
    let d' : ∀ i : Fin (m + 1), M' i.succ ⟶ M' i.castSucc :=
      Fin.cases d₀' (fun i ↦ d i.succ.succ)
    have hcomp' : ∀ i : Fin m, d' i.succ ≫ d' i.castSucc = 0 := by
      cases m with
      | zero => intro i; exact i.elim0
      | succ m' =>
        intro i
        refine Fin.cases ?_ ?_ i
        · exact (cancel_mono (kernel.ι (d 0))).mp <|
            (Category.assoc _ _ _).trans <|
              (congrArg (d 2 ≫ ·) (kernel.lift_ι (d 0) (d 1) (hcomp 0))).trans <|
                (hcomp 1).trans (zero_comp).symm
        · intro j
          exact hcomp j.succ.succ
    have hfin' : ∀ i : Fin (m + 2), HasFiniteCohom k X (M' i) :=
      Fin.cases hfinK (fun i ↦ hfin i.succ.succ)
    have hepi' : Epi (d' 0) := by
      change Epi (kernel.lift (d 0) (d 1) (hcomp 0))
      exact (hex 0).epi_kernelLift
    have hmono' : Mono (d' (Fin.last m)) := by
      cases m with
      | zero =>
        change Mono (kernel.lift (d 0) (d 1) (hcomp 0))
        have h1 : Mono (d 1) := hmono
        exact mono_of_mono_fac (kernel.lift_ι (d 0) (d 1) (hcomp 0))
      | succ m' =>
        exact hmono
    have hex' : ∀ i : Fin m, (ShortComplex.mk (d' i.succ) (d' i.castSucc) (hcomp' i)).Exact := by
      cases m with
      | zero => intro i; exact i.elim0
      | succ m' =>
        intro i
        refine Fin.cases ?_ ?_ i
        · let φ : ShortComplex.mk (d' (0 : Fin (m' + 1)).succ) (d' (0 : Fin (m' + 1)).castSucc)
                (hcomp' 0) ⟶
              ShortComplex.mk (d (1 : Fin (m' + 2)).succ) (d (1 : Fin (m' + 2)).castSucc)
                (hcomp 1) :=
            ShortComplex.homMk (𝟙 _) (𝟙 _) (kernel.ι (d 0))
              ((Category.id_comp _).trans (Category.comp_id _).symm)
              ((Category.id_comp _).trans (kernel.lift_ι (d 0) (d 1) (hcomp 0)).symm)
          have : Epi φ.τ₁ := inferInstanceAs (Epi (𝟙 _))
          have : IsIso φ.τ₂ := inferInstanceAs (IsIso (𝟙 _))
          have : Mono φ.τ₃ := inferInstanceAs (Mono (kernel.ι (d 0)))
          exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).mpr (hex 1)
        · intro j
          exact hex j.succ.succ
    have hsum' := ih M' d' hcomp' hfin' hepi' hmono' hex'
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    rw [Fin.sum_univ_succ] at hsum'
    simp only [Fin.val_zero, Fin.val_succ, pow_zero, one_mul, pow_succ] at hsum' ⊢
    change eulerChar k (M 0) +
        (-1 * eulerChar k (M 1) +
          ∑ x : Fin (m + 1), (-1 : ℤ) ^ x.val * -1 * -1 * eulerChar k (M x.succ.succ)) = 0
    change eulerChar k K +
        ∑ x : Fin (m + 1), (-1 : ℤ) ^ x.val * -1 * eulerChar k (M x.succ.succ) = 0 at hsum'
    have hsum_neg :
        ∑ x : Fin (m + 1), (-1 : ℤ) ^ x.val * -1 * -1 * eulerChar k (M x.succ.succ) =
          -(∑ x : Fin (m + 1), (-1 : ℤ) ^ x.val * -1 * eulerChar k (M x.succ.succ)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ by ring
    linarith

end ExactSequence

end FiniteCohom

section LerayPushforward

open TauCeti.CategoryTheory

variable {X Y : Scheme.{u}} (f : X ⟶ Y) {ι : Type u} (U : ι → Y.Opens)

/-- The Čech complex of `f_* M` for the cover `U` is isomorphic to the Čech complex of `M` for
the preimage cover `f ⁻¹ᵁ U`. -/
def cechComplexPushforwardIsoLeray (M : X.Modules) :
    (cechComplexFunctor U).obj
        ((SheafOfModules.toSheaf Y.ringCatSheaf).obj ((pushforward f).obj M)).obj ≅
      (cechComplexFunctor fun i ↦ f ⁻¹ᵁ U i).obj
        ((SheafOfModules.toSheaf X.ringCatSheaf).obj M).obj :=
  (TauCeti.CategoryTheory.cechComplexCompIso (Opens.map f.base) U
    ((SheafOfModules.toSheaf X.ringCatSheaf).obj M).obj
    fun _ _ ↦ inferInstance).symm

private lemma cechComplexPushforwardIsoLeray_naturality {M N : X.Modules} (α : M ⟶ N) :
    (cechComplexFunctor U).map
          ((SheafOfModules.toSheaf Y.ringCatSheaf).map ((pushforward f).map α)).hom ≫
        (cechComplexPushforwardIsoLeray f U N).hom =
      (cechComplexPushforwardIsoLeray f U M).hom ≫ (cechComplexFunctor fun i ↦ f ⁻¹ᵁ U i).map
        ((SheafOfModules.toSheaf X.ringCatSheaf).map α).hom :=
  (Iso.eq_inv_comp _).2 <| (Category.assoc _ _ _).symm.trans <| (Iso.comp_inv_eq _).2 <|
    (TauCeti.CategoryTheory.cechComplexFunctor_map_comp_cechComplexCompIso_hom (Opens.map f.base)
      U _ (fun _ _ ↦ inferInstance)
      ((SheafOfModules.toSheaf X.ringCatSheaf).map α).hom).symm

/-- **Leray pushforward isomorphism in cohomology.** Let `f : X ⟶ Y` be any morphism of schemes,
`U` a finite open cover of `Y` whose nonempty finite intersections are affine, and `M` a sheaf of
modules on `X` such that `f_* M` is quasi-coherent and `M` has no higher cohomology on the
preimages of nonempty finite intersections of `U`. Then `Hⁿ(Y, f_* M) ≅ Hⁿ(X, M)` for every `n`. -/
def cohomologyPushforwardIsoOfLerayCover [Finite ι]
    (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U)) (hcover : ⨆ i, U i = ⊤)
    (M : X.Modules) [((pushforward f).obj M).IsQuasicoherent]
    (hM : ∀ s : Finset ι, s.Nonempty → ∀ q : ℕ,
      Subsingleton (cohomologyOn M (q + 1) (s.inf fun i ↦ f ⁻¹ᵁ U i)))
    (n : ℕ) :
    AddCommGrpCat.of (Cohomology ((pushforward f).obj M) n) ≅
      AddCommGrpCat.of (Cohomology M n) :=
  (homologyCechComplexIsoCohomology U hU hcover ((pushforward f).obj M) n).symm ≪≫
    HomologicalComplex.homologyMapIso (cechComplexPushforwardIsoLeray f U M) n ≪≫
    TauCeti.Topology.homologyCechComplexIsoH (fun i ↦ f ⁻¹ᵁ U i)
      (f.iSup_preimage_eq_top hcover) _ hM n

/-- Naturality of `cohomologyPushforwardIsoOfLerayCover` in `M`. -/
@[reassoc]
theorem cohomologyPushforwardIsoOfLerayCover_naturality [Finite ι]
    (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U)) (hcover : ⨆ i, U i = ⊤)
    {M N : X.Modules} [((pushforward f).obj M).IsQuasicoherent]
    [((pushforward f).obj N).IsQuasicoherent]
    (hM : ∀ s : Finset ι, s.Nonempty → ∀ q : ℕ,
      Subsingleton (cohomologyOn M (q + 1) (s.inf fun i ↦ f ⁻¹ᵁ U i)))
    (hN : ∀ s : Finset ι, s.Nonempty → ∀ q : ℕ,
      Subsingleton (cohomologyOn N (q + 1) (s.inf fun i ↦ f ⁻¹ᵁ U i)))
    (α : M ⟶ N) (n : ℕ) :
    (cohomologyFunctor Y n).map ((pushforward f).map α) ≫
        (cohomologyPushforwardIsoOfLerayCover f U hU hcover N hN n).hom =
      (cohomologyPushforwardIsoOfLerayCover f U hU hcover M hM n).hom ≫
        (cohomologyFunctor X n).map α := by
  have hY := homologyMap_comp_homologyCechComplexIsoCohomology_hom U hU hcover
    ((pushforward f).map α) n
  have hC := congrArg (HomologicalComplex.homologyMap · n)
    (cechComplexPushforwardIsoLeray_naturality f U α)
  have hX := TauCeti.Topology.homologyMap_comp_homologyCechComplexIsoH_hom
    (fun i ↦ f ⁻¹ᵁ U i) (f.iSup_preimage_eq_top hcover) hM hN
    ((SheafOfModules.toSheaf X.ringCatSheaf).map α) n
  simp only [HomologicalComplex.homologyMap_comp] at hC
  simp only [cohomologyPushforwardIsoOfLerayCover, Iso.trans_hom, Iso.symm_hom,
    HomologicalComplex.homologyMapIso_hom]
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine (Iso.eq_inv_comp _).2 ?_
  exact (Category.assoc _ _ _).symm.trans <| (hY.symm =≫ _).trans <|
    (Category.assoc _ _ _).trans <| (_ ≫= Iso.hom_inv_id_assoc _ _).trans <|
    (Category.assoc _ _ _).symm.trans <| (hC =≫ _).trans <| (Category.assoc _ _ _).trans <|
    (_ ≫= hX).trans (Category.assoc _ _ _).symm

/-- `cohomologyPushforwardIsoOfLerayCover` intertwines the global-sections action on `Y` with its
pullback to `X`. -/
lemma cohomologyPushforwardIsoOfLerayCover_hom_smul [Finite ι]
    (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U)) (hcover : ⨆ i, U i = ⊤)
    (M : X.Modules) [((pushforward f).obj M).IsQuasicoherent]
    (hM : ∀ s : Finset ι, s.Nonempty → ∀ q : ℕ,
      Subsingleton (cohomologyOn M (q + 1) (s.inf fun i ↦ f ⁻¹ᵁ U i)))
    (n : ℕ) (r : Γ(Y, ⊤)) (x : Cohomology ((pushforward f).obj M) n) :
    (cohomologyPushforwardIsoOfLerayCover f U hU hcover M hM n).hom (r • x) =
      f.appTop r • (cohomologyPushforwardIsoOfLerayCover f U hU hcover M hM n).hom x := by
  have h := ConcreteCategory.congr_hom (cohomologyPushforwardIsoOfLerayCover_naturality f U hU
    hcover hM hM (M.globalSectionsSmul (f.appTop r)) n) x
  rw [pushforward_map_globalSectionsSmul] at h
  erw [AddCommGrpCat.comp_apply, AddCommGrpCat.comp_apply] at h
  rw [cohomology_smul, cohomology_smul]
  exact h

/-- **Leray pushforward isomorphism over a base ring.** For a morphism `f : X ⟶ Y` over `Spec R`,
the Leray comparison `Hⁿ(Y, f_* M) ≃ₗ[R] Hⁿ(X, M)` is `R`-linear. -/
def cohomologyPushforwardBaseLinearEquivOfLerayCover [Finite ι]
    (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U)) (hcover : ⨆ i, U i = ⊤)
    (R : Type u) [CommRing R] [Scheme.Over X (Spec (.of R))] [Scheme.Over Y (Spec (.of R))]
    [f.IsOver (Spec (.of R))]
    (M : X.Modules) [((pushforward f).obj M).IsQuasicoherent]
    (hM : ∀ s : Finset ι, s.Nonempty → ∀ q : ℕ,
      Subsingleton (cohomologyOn M (q + 1) (s.inf fun i ↦ f ⁻¹ᵁ U i)))
    (n : ℕ) :
    Cohomology ((pushforward f).obj M) n ≃ₗ[R] Cohomology M n where
  __ := (cohomologyPushforwardIsoOfLerayCover f U hU hcover M hM n).addCommGroupIsoToAddEquiv
  map_smul' r x := by
    have hr : f.appTop (baseRingToGlobalSections R Y r) = baseRingToGlobalSections R X r := by
      rw [baseRingToGlobalSections_apply, baseRingToGlobalSections_apply,
        ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, HomIsOver.comp_over]
    change (cohomologyPushforwardIsoOfLerayCover f U hU hcover M hM n).hom (r • x) =
      r • (cohomologyPushforwardIsoOfLerayCover f U hU hcover M hM n).hom x
    simp only [base_smul_cohomology]
    rw [cohomologyPushforwardIsoOfLerayCover_hom_smul, hr]

/-- Under a Leray cover for `f : X ⟶ Y` over a field `k`, `HasFiniteCohom` transfers between
`f_* M` and `M`. -/
theorem hasFiniteCohom_of_lerayCover [Finite ι]
    (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U)) (hcover : ⨆ i, U i = ⊤)
    (k : Type u) [Field k] [Scheme.Over X (Spec (.of k))] [Scheme.Over Y (Spec (.of k))]
    [f.IsOver (Spec (.of k))]
    (M : X.Modules) [((pushforward f).obj M).IsQuasicoherent]
    (hM : ∀ s : Finset ι, s.Nonempty → ∀ q : ℕ,
      Subsingleton (cohomologyOn M (q + 1) (s.inf fun i ↦ f ⁻¹ᵁ U i))) :
    HasFiniteCohom k Y ((pushforward f).obj M) ↔ HasFiniteCohom k X M := by
  constructor
  · rintro ⟨hfd, B, hB⟩
    refine ⟨fun q ↦ ?_, B, fun q hq ↦ ?_⟩
    · have := hfd q
      exact Module.Finite.equiv
        (cohomologyPushforwardBaseLinearEquivOfLerayCover f U hU hcover k M hM q)
    · have := hB q hq
      exact (cohomologyPushforwardBaseLinearEquivOfLerayCover f U hU hcover k M hM q
        ).toEquiv.subsingleton_congr.mp this
  · rintro ⟨hfd, B, hB⟩
    refine ⟨fun q ↦ ?_, B, fun q hq ↦ ?_⟩
    · have := hfd q
      exact Module.Finite.equiv
        (cohomologyPushforwardBaseLinearEquivOfLerayCover f U hU hcover k M hM q).symm
    · have := hB q hq
      exact (cohomologyPushforwardBaseLinearEquivOfLerayCover f U hU hcover k M hM q
        ).toEquiv.subsingleton_congr.mpr this

/-- Under a Leray cover for `f : X ⟶ Y` over a field `k`, `χ(X, M) = χ(Y, f_* M)`. -/
theorem eulerChar_of_lerayCover [Finite ι]
    (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U)) (hcover : ⨆ i, U i = ⊤)
    (k : Type u) [Field k] [Scheme.Over X (Spec (.of k))] [Scheme.Over Y (Spec (.of k))]
    [f.IsOver (Spec (.of k))]
    (M : X.Modules) [((pushforward f).obj M).IsQuasicoherent]
    (hM : ∀ s : Finset ι, s.Nonempty → ∀ q : ℕ,
      Subsingleton (cohomologyOn M (q + 1) (s.inf fun i ↦ f ⁻¹ᵁ U i)))
    (hfin : HasFiniteCohom k Y ((pushforward f).obj M)) :
    eulerChar k M = eulerChar k ((pushforward f).obj M) := by
  obtain ⟨B, hB⟩ := hfin.2
  have hB' : ∀ q : ℕ, B ≤ q → Subsingleton (Cohomology M q) := fun q hq ↦ by
    have := hB q hq
    exact (cohomologyPushforwardBaseLinearEquivOfLerayCover f U hU hcover k M hM q
      ).toEquiv.subsingleton_congr.mp this
  rw [eulerChar_eq_eulerCharBelow_of_vanish k hB', eulerChar_eq_eulerCharBelow_of_vanish k hB]
  clear hB hB' hfin
  induction B with
  | zero => rw [eulerCharBelow_zero, eulerCharBelow_zero]
  | succ n ih =>
    rw [eulerCharBelow_succ, eulerCharBelow_succ, ih,
      (cohomologyPushforwardBaseLinearEquivOfLerayCover f U hU hcover k M hM n).finrank_eq]

end LerayPushforward

end AlgebraicGeometry
