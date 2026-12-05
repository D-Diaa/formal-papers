module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Group.Action.Faithful
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.Order.Filter.Cofinite
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Ultrafilter Limit Rings and Projective Taylor–Wiles–Kisin Patching

This module develops the ultrafilter-limit algebra underlying Kisin's ultrafilter formulation of
the Taylor–Wiles–Diamond patching method in the namespace
`NumberTheory.GaloisRepresentations.PatchedModuleFlatness.UltrafilterLimitRing`.

Given an ultrafilter `𝔘 : Ultrafilter ι` (and, in arithmetic applications, the nonprincipal
co-cofinite ultrafilter `Filter.hyperfilter ℕ`) together with sequences of algebraic data valued
in finite Artinian quotients, the pushforward ultrafilter `𝔘.map f` on any finite carrier `α` is
principal (`Ultrafilter.eq_pure_of_finite`). Consequently every sequence `f : ι → α` takes a
unique `𝔘`-eventual value `ultrafilterLimit 𝔘 f : α`, turning pointwise ultrafilter passage at
each finite congruence depth `k : ℕ` into an exact, functorial construction from Taylor–Wiles
approximation levels to a coherent projective tower whose inverse limit reconstructs the patched
local ring and patched module.

## Main declarations

* `existsUnique_eventually_eq_of_finite`, `ultrafilterLimit`, `eventually_eq_ultrafilterLimit`,
  `ultrafilterLimit_eq_iff`, `ultrafilterLimit_comp`, `ultrafilterLimit_comp₂`: unique eventual
  values of sequences in finite carriers along an ultrafilter and functoriality under operations.
* `eventually_hyperfilter_of_forall_ge`, `ultrafilterLimit_hyperfilter_tail_invariance`: cofinal
  tail invariance of `ultrafilterLimit (Filter.hyperfilter ℕ)` for sequences agreeing from `N₀`.
* `ultrafilterLimitRingHom`, `ultrafilterLimitRingEquivOfEventuallyBijective`,
  `finite_addMonoidEnd`, `ultrafilterLimitModule`, `ultrafilterLimitLinearMap`,
  `ultrafilterLimitLinearEquivOfEventuallyBijective`: ultrafilter limits of ring homomorphisms,
  module structures, linear maps, and equivalences on finite Artinian quotients.
* `ultrafilterLimitLinearMap_exact_iff`, `hyperfilterLinearMap_exact_of_forall_ge`,
  `hyperfilterLinearMap_shortExact_of_forall_ge`: exactness and short-exact-sequence preservation.
* `hyperfilterPatchedBasisEquiv`, `moduleFree_of_hyperfilter_eventually_bijective`,
  `faithfulSMul_patchedQuotient_of_forall_ge`: preservation of finite-rank freeness and faithful
  quotient ring actions at fixed truncation depth.
* `ProjectivePatchingTower`, `PatchedInverseLimit`,
  `ProjectivePatchingTower.trans_patchedAction_comm`,
  `PatchedInverseLimit.proj_surjective_of_surjective`: multi-depth hyperfilter patching across
  truncation towers `(M_k)_{k : ℕ}`, induced projective-limit ring and module structures, and
  Mittag-Leffler / König surjectivity of canonical projections via `ultrafilterLimit`.
* `zmodThreePatchingTower`, `zmodFivePatchingTower`, `cofinite_alternating_fails_limit`,
  `infinite_carrier_no_hyperfilter_point_limit`: unconditional `3`-adic and `5`-adic witnesses and
  sharpness counterexamples.

## References

* R. Taylor and A. Wiles (1995), *Ring-theoretic properties of certain Hecke algebras*,
  Ann. of Math. 141, 553–572 (§3).
* F. Diamond (1997), *The Taylor–Wiles method for modules*, Invent. Math. 128, 379–391 (§2).
* M. Kisin (2009), *Moduli of finite flat group schemes, and modularity*,
  Ann. of Math. 170, 1085–1180 (§3, Ultrafilter Patching).

## Source correspondence

Companion exposition in `UltrafilterLimitRing.tex`:
* `\label{sec:ulr-overview}`, `\label{lem:ulr-map-eq-pure}`, `\label{def:ulr-limit}`,
  `\label{prop:ulr-functorial-api}`, `\label{thm:ulr-hyperfilter-tail}`: §1 finite-carrier
  ultrafilter limits and hyperfilter tail invariance.
* `\label{def:ulr-ring-hom}`, `\label{thm:ulr-ring-hom-bijective}`, `\label{def:ulr-linear-map}`,
  `\label{thm:ulr-exactness}`, `\label{thm:ulr-freeness-faithfulness}`: §2 ring and module
  patching, exactness, freeness, and faithful quotient factorization.
* `\label{def:ulr-patching-tower}`, `\label{thm:ulr-tower-commutation}`,
  `\label{def:ulr-patched-inverse-limit}`, `\label{thm:ulr-mittag-leffler-surjective}`: §3
  projective patching towers, inverse limits, and Mittag-Leffler surjectivity.
* `\label{prop:ulr-zmod-witnesses}`, `\label{thm:ulr-cofinite-counterexample}`,
  `\label{thm:ulr-infinite-carrier-counterexample}`: §4 arithmetic witnesses and counterexamples.
-/

@[expose] public section

namespace NumberTheory.GaloisRepresentations.PatchedModuleFlatness.UltrafilterLimitRing

open Filter Function Set

universe u v w

/-! ### 1. Finite-carrier ultrafilter limits and cofinal tail invariance -/

section FiniteUltrafilterLimit

variable {ι : Type u} {α : Type v} {β : Type w}

/-- Codomain nonemptiness along an ultrafilter (`\label{lem:ulr-map-eq-pure}`). -/
theorem nonempty_of_ultrafilter_to_type (𝔘 : Ultrafilter ι) (f : ι → α) : Nonempty α := by
  obtain ⟨i₀, -⟩ := Ultrafilter.nonempty_of_mem (f := 𝔘) Filter.univ_mem
  exact ⟨f i₀⟩

/-- `𝔘.map f = pure L` iff `f` is eventually `L` along `𝔘` (`\label{lem:ulr-map-eq-pure}`). -/
theorem map_eq_pure_iff_eventually_eq (𝔘 : Ultrafilter ι) (f : ι → α) (L : α) :
    𝔘.map f = pure L ↔ ∀ᶠ i in (𝔘 : Filter ι), f i = L := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hmem : ({L} : Set α) ∈ 𝔘.map f := by
      rw [h]
      exact Ultrafilter.mem_pure.mpr rfl
    exact Ultrafilter.mem_map.mp hmem
  · apply Ultrafilter.eq_of_le
    rw [Ultrafilter.coe_map, Ultrafilter.coe_pure, Filter.le_pure_iff]
    exact h

/-- Existence and uniqueness of eventual values in `[Finite α]` (`\label{lem:ulr-map-eq-pure}`). -/
theorem existsUnique_eventually_eq_of_finite (𝔘 : Ultrafilter ι) [Finite α] (f : ι → α) :
    ∃! L : α, ∀ᶠ i in (𝔘 : Filter ι), f i = L := by
  obtain ⟨L, hL⟩ := Ultrafilter.eq_pure_of_finite (𝔘.map f)
  refine ⟨L, (map_eq_pure_iff_eventually_eq 𝔘 f L).mp hL, fun L' hL' ↦ ?_⟩
  exact Ultrafilter.pure_injective (((map_eq_pure_iff_eventually_eq 𝔘 f L').mpr hL').symm.trans hL)

/-- Unique eventual value of `f : ι → α` along `𝔘` (`\label{def:ulr-limit}`). -/
noncomputable def ultrafilterLimit (𝔘 : Ultrafilter ι) [Finite α] (f : ι → α) : α :=
  (existsUnique_eventually_eq_of_finite 𝔘 f).choose

/-- `f` is eventually equal to `ultrafilterLimit 𝔘 f` along `𝔘` (`\label{def:ulr-limit}`). -/
theorem eventually_eq_ultrafilterLimit (𝔘 : Ultrafilter ι) [Finite α] (f : ι → α) :
    ∀ᶠ i in (𝔘 : Filter ι), f i = ultrafilterLimit 𝔘 f :=
  (existsUnique_eventually_eq_of_finite 𝔘 f).choose_spec.1

/-- `𝔘.map f = pure (ultrafilterLimit 𝔘 f)` on finite `α` (`\label{def:ulr-limit}`). -/
theorem map_eq_pure_ultrafilterLimit (𝔘 : Ultrafilter ι) [Finite α] (f : ι → α) :
    𝔘.map f = pure (ultrafilterLimit 𝔘 f) :=
  (map_eq_pure_iff_eventually_eq 𝔘 f (ultrafilterLimit 𝔘 f)).mpr
    (eventually_eq_ultrafilterLimit 𝔘 f)

/-- `ultrafilterLimit 𝔘 f = L` iff `f i = L` eventually (`\label{def:ulr-limit}`). -/
theorem ultrafilterLimit_eq_iff (𝔘 : Ultrafilter ι) [Finite α] (f : ι → α) (L : α) :
    ultrafilterLimit 𝔘 f = L ↔ ∀ᶠ i in (𝔘 : Filter ι), f i = L := by
  refine ⟨fun h ↦ h ▸ eventually_eq_ultrafilterLimit 𝔘 f, fun h ↦ ?_⟩
  exact ((existsUnique_eventually_eq_of_finite 𝔘 f).choose_spec.2 L h).symm

/-- Identifying `ultrafilterLimit 𝔘 f` from eventual equality (`\label{def:ulr-limit}`). -/
theorem eq_ultrafilterLimit_of_eventually_eq (𝔘 : Ultrafilter ι) [Finite α] {f : ι → α} {L : α}
    (h : ∀ᶠ i in (𝔘 : Filter ι), f i = L) : ultrafilterLimit 𝔘 f = L :=
  (ultrafilterLimit_eq_iff 𝔘 f L).mpr h

/-- `ultrafilterLimit 𝔘 f` always belongs to `Set.range f` (see `\label{def:ulr-limit}`). -/
theorem ultrafilterLimit_mem_range (𝔘 : Ultrafilter ι) [Finite α] (f : ι → α) :
    ultrafilterLimit 𝔘 f ∈ Set.range f := by
  obtain ⟨i₀, hi₀⟩ := Ultrafilter.nonempty_of_mem (f := 𝔘) (eventually_eq_ultrafilterLimit 𝔘 f)
  exact ⟨i₀, hi₀⟩

/-- `ultrafilterLimit` of a constant family (`\label{prop:ulr-functorial-api}`). -/
@[scoped simp] theorem ultrafilterLimit_const (𝔘 : Ultrafilter ι) [Finite α] (a : α) :
    ultrafilterLimit 𝔘 (fun _ : ι ↦ a) = a :=
  eq_ultrafilterLimit_of_eventually_eq 𝔘 (Filter.Eventually.of_forall fun _ ↦ rfl)

/-- `ultrafilterLimit` along `pure i₀` evaluates at `i₀` (`\label{prop:ulr-functorial-api}`). -/
@[scoped simp] theorem ultrafilterLimit_pure [Finite α] (i₀ : ι) (f : ι → α) :
    ultrafilterLimit (pure i₀) f = f i₀ := by
  apply eq_ultrafilterLimit_of_eventually_eq
  rw [Ultrafilter.coe_pure]
  exact Filter.eventually_pure.mpr rfl

/-- Eventual congruence `f =ᶠ[𝔘] g` for `ultrafilterLimit` (`\label{prop:ulr-functorial-api}`). -/
theorem ultrafilterLimit_congr_eventually (𝔘 : Ultrafilter ι) [Finite α] {f g : ι → α}
    (h : f =ᶠ[(𝔘 : Filter ι)] g) : ultrafilterLimit 𝔘 f = ultrafilterLimit 𝔘 g :=
  eq_ultrafilterLimit_of_eventually_eq 𝔘 (h.trans (eventually_eq_ultrafilterLimit 𝔘 g))

/-- Unary functoriality `ultrafilterLimit 𝔘 (g ∘ f)` (`\label{prop:ulr-functorial-api}`). -/
theorem ultrafilterLimit_comp (𝔘 : Ultrafilter ι) [Finite α] [Finite β]
    (g : α → β) (f : ι → α) : ultrafilterLimit 𝔘 (g ∘ f) = g (ultrafilterLimit 𝔘 f) :=
  eq_ultrafilterLimit_of_eventually_eq 𝔘
    ((eventually_eq_ultrafilterLimit 𝔘 f).mono fun _ hi ↦ congrArg g hi)

/-- Lambda form of `ultrafilterLimit_comp` (`\label{prop:ulr-functorial-api}`). -/
theorem ultrafilterLimit_map (𝔘 : Ultrafilter ι) [Finite α] [Finite β]
    (g : α → β) (f : ι → α) : ultrafilterLimit 𝔘 (fun i ↦ g (f i)) = g (ultrafilterLimit 𝔘 f) :=
  ultrafilterLimit_comp 𝔘 g f

/-- Binary functoriality of `ultrafilterLimit` (`\label{prop:ulr-functorial-api}`). -/
theorem ultrafilterLimit_comp₂ {γ : Type*} (𝔘 : Ultrafilter ι) [Finite α] [Finite β] [Finite γ]
    (op : α → β → γ) (f₁ : ι → α) (f₂ : ι → β) :
    ultrafilterLimit 𝔘 (fun i ↦ op (f₁ i) (f₂ i)) =
      op (ultrafilterLimit 𝔘 f₁) (ultrafilterLimit 𝔘 f₂) := by
  apply eq_ultrafilterLimit_of_eventually_eq
  refine ((eventually_eq_ultrafilterLimit 𝔘 f₁).and
    (eventually_eq_ultrafilterLimit 𝔘 f₂)).mono fun _ ⟨h₁, h₂⟩ ↦ ?_
  rw [h₁, h₂]

/-- Ternary functoriality of `ultrafilterLimit` (`\label{prop:ulr-functorial-api}`). -/
theorem ultrafilterLimit_comp₃ {γ δ : Type*} (𝔘 : Ultrafilter ι)
    [Finite α] [Finite β] [Finite γ] [Finite δ]
    (op : α → β → γ → δ) (f₁ : ι → α) (f₂ : ι → β) (f₃ : ι → γ) :
    ultrafilterLimit 𝔘 (fun i ↦ op (f₁ i) (f₂ i) (f₃ i)) =
      op (ultrafilterLimit 𝔘 f₁) (ultrafilterLimit 𝔘 f₂) (ultrafilterLimit 𝔘 f₃) := by
  apply eq_ultrafilterLimit_of_eventually_eq
  refine ((eventually_eq_ultrafilterLimit 𝔘 f₁).and ((eventually_eq_ultrafilterLimit 𝔘 f₂).and
    (eventually_eq_ultrafilterLimit 𝔘 f₃))).mono fun _ ⟨h₁, h₂, h₃⟩ ↦ ?_
  rw [h₁, h₂, h₃]

/-- Cartesian pairing under `ultrafilterLimit` (`\label{prop:ulr-functorial-api}`). -/
@[scoped simp] theorem ultrafilterLimit_prod_mk (𝔘 : Ultrafilter ι) [Finite α] [Finite β]
    (f : ι → α) (g : ι → β) :
    ultrafilterLimit 𝔘 (fun i ↦ (f i, g i)) = (ultrafilterLimit 𝔘 f, ultrafilterLimit 𝔘 g) :=
  ultrafilterLimit_comp₂ 𝔘 Prod.mk f g

/-- Coordinate evaluation of `ultrafilterLimit` (`\label{prop:ulr-functorial-api}`). -/
@[scoped simp] theorem ultrafilterLimit_pi_apply {κ : Type*} {π : κ → Type*} (𝔘 : Ultrafilter ι)
    [Finite κ] [∀ k, Finite (π k)] (F : ι → ∀ k, π k) (k : κ) :
    ultrafilterLimit 𝔘 F k = ultrafilterLimit 𝔘 (fun i ↦ F i k) :=
  (ultrafilterLimit_map 𝔘 (fun g : ∀ j, π j ↦ g k) F).symm

/-- Predicate transfer principle on finite carriers (see `\label{prop:ulr-functorial-api}`). -/
theorem ultrafilterLimit_prop_iff (𝔘 : Ultrafilter ι) [Finite α] (P : α → Prop) (f : ι → α) :
    P (ultrafilterLimit 𝔘 f) ↔ ∀ᶠ i in (𝔘 : Filter ι), P (f i) := by
  refine ⟨fun hP ↦ (eventually_eq_ultrafilterLimit 𝔘 f).mono fun _ hi ↦ hi.symm ▸ hP, fun h ↦ ?_⟩
  obtain ⟨i₀, hi₀, hPi₀⟩ :=
    Ultrafilter.nonempty_of_mem (f := 𝔘) ((eventually_eq_ultrafilterLimit 𝔘 f).and h)
  exact hi₀ ▸ hPi₀

/-- Set membership characterization for `ultrafilterLimit` (`\label{prop:ulr-functorial-api}`). -/
theorem ultrafilterLimit_mem_iff (𝔘 : Ultrafilter ι) [Finite α] (f : ι → α) (s : Set α) :
    ultrafilterLimit 𝔘 f ∈ s ↔ ∀ᶠ i in (𝔘 : Filter ι), f i ∈ s :=
  ultrafilterLimit_prop_iff 𝔘 (· ∈ s) f

/-- Uniform eventual stabilization on finite domains (`\label{prop:ulr-functorial-api}`). -/
theorem eventually_forall_eq_ultrafilterLimit (𝔘 : Ultrafilter ι) [Finite α] [Finite β]
    (F : ι → α → β) :
    ∀ᶠ i in (𝔘 : Filter ι), ∀ a : α, F i a = ultrafilterLimit 𝔘 (fun j ↦ F j a) :=
  Filter.eventually_all.mpr fun a ↦ eventually_eq_ultrafilterLimit 𝔘 (fun j ↦ F j a)

end FiniteUltrafilterLimit

section HyperfilterTailInvariance

variable {α : Type u}

/-- Cofinal rays `n ≥ N₀` belong to `Filter.hyperfilter ℕ` (`\label{thm:ulr-hyperfilter-tail}`). -/
theorem eventually_hyperfilter_of_forall_ge {P : ℕ → Prop} {N₀ : ℕ} (h : ∀ n ≥ N₀, P n) :
    ∀ᶠ n in (Filter.hyperfilter ℕ : Filter ℕ), P n :=
  Nat.hyperfilter_le_atTop (Filter.eventually_atTop.mpr ⟨N₀, h⟩)

/-- Congruence along `Filter.atTop` for `hyperfilter ℕ` (`\label{thm:ulr-hyperfilter-tail}`). -/
theorem ultrafilterLimit_hyperfilter_congr_of_atTop [Finite α] {f g : ℕ → α}
    (h : f =ᶠ[Filter.atTop] g) :
    ultrafilterLimit (Filter.hyperfilter ℕ) f = ultrafilterLimit (Filter.hyperfilter ℕ) g :=
  ultrafilterLimit_congr_eventually (Filter.hyperfilter ℕ) (Nat.hyperfilter_le_atTop h)

/-- Hyperfilter limit of a sequence constant for `n ≥ N₀` (`\label{thm:ulr-hyperfilter-tail}`). -/
theorem ultrafilterLimit_hyperfilter_eq_of_forall_ge [Finite α] {f : ℕ → α} {L : α}
    (h : ∃ N₀ : ℕ, ∀ n ≥ N₀, f n = L) : ultrafilterLimit (Filter.hyperfilter ℕ) f = L := by
  obtain ⟨N₀, hN₀⟩ := h
  exact eq_ultrafilterLimit_of_eventually_eq (Filter.hyperfilter ℕ)
    (eventually_hyperfilter_of_forall_ge hN₀)

/-- Cofinal tail invariance for `Filter.hyperfilter ℕ` (`\label{thm:ulr-hyperfilter-tail}`). -/
theorem ultrafilterLimit_hyperfilter_tail_invariance [Finite α] {f g : ℕ → α}
    (h : ∃ N₀ : ℕ, ∀ n ≥ N₀, f n = g n) :
    ultrafilterLimit (Filter.hyperfilter ℕ) f = ultrafilterLimit (Filter.hyperfilter ℕ) g := by
  obtain ⟨N₀, hN₀⟩ := h
  exact ultrafilterLimit_congr_eventually (Filter.hyperfilter ℕ)
    (eventually_hyperfilter_of_forall_ge hN₀)

end HyperfilterTailInvariance

/-! ### 2. Exactness, functoriality, freeness, and faithfulness on finite Artinian quotients -/

section PatchedRingHoms

variable {ι R S T : Type*} [Semiring R] [Semiring S] [Semiring T]

/-- Pointwise ultrafilter limit of ring homomorphisms (`\label{def:ulr-ring-hom}`). -/
noncomputable def ultrafilterLimitRingHom (𝔘 : Ultrafilter ι) [Finite S]
    (φ : ι → (R →+* S)) : R →+* S where
  toFun r := ultrafilterLimit 𝔘 (fun i ↦ φ i r)
  map_one' := by simpa only [map_one] using ultrafilterLimit_const 𝔘 (1 : S)
  map_mul' x y := by
    simpa only [map_mul] using ultrafilterLimit_comp₂ 𝔘 (· * ·) (fun i ↦ φ i x) (fun i ↦ φ i y)
  map_zero' := by simpa only [map_zero] using ultrafilterLimit_const 𝔘 (0 : S)
  map_add' x y := by
    simpa only [map_add] using ultrafilterLimit_comp₂ 𝔘 (· + ·) (fun i ↦ φ i x) (fun i ↦ φ i y)

/-- Pointwise evaluation of `ultrafilterLimitRingHom` (see `\label{def:ulr-ring-hom}`). -/
@[scoped simp] theorem ultrafilterLimitRingHom_apply (𝔘 : Ultrafilter ι) [Finite S]
    (φ : ι → (R →+* S)) (r : R) :
    ultrafilterLimitRingHom 𝔘 φ r = ultrafilterLimit 𝔘 (fun i ↦ φ i r) := rfl

/-- Constant family under `ultrafilterLimitRingHom` (see `\label{def:ulr-ring-hom}`). -/
@[scoped simp] theorem ultrafilterLimitRingHom_const (𝔘 : Ultrafilter ι) [Finite S] (ψ : R →+* S) :
    ultrafilterLimitRingHom 𝔘 (fun _ ↦ ψ) = ψ := RingHom.ext fun _ ↦ ultrafilterLimit_const 𝔘 _

/-- Identity ring homomorphism under `ultrafilterLimitRingHom` (see `\label{def:ulr-ring-hom}`). -/
theorem ultrafilterLimitRingHom_id (𝔘 : Ultrafilter ι) (A : Type*) [Semiring A] [Finite A] :
    ultrafilterLimitRingHom 𝔘 (fun _ : ι ↦ RingHom.id A) = RingHom.id A :=
  ultrafilterLimitRingHom_const 𝔘 (RingHom.id A)

/-- Eventual stabilization to `ultrafilterLimitRingHom 𝔘 φ` (`\label{def:ulr-ring-hom}`). -/
theorem eventually_eq_ultrafilterLimitRingHom (𝔘 : Ultrafilter ι) [Finite R] [Finite S]
    (φ : ι → (R →+* S)) : ∀ᶠ i in (𝔘 : Filter ι), φ i = ultrafilterLimitRingHom 𝔘 φ :=
  (eventually_forall_eq_ultrafilterLimit 𝔘 (fun i r ↦ φ i r)).mono fun _ hi ↦ RingHom.ext hi

/-- Composition functoriality of `ultrafilterLimitRingHom` (see `\label{def:ulr-ring-hom}`). -/
theorem ultrafilterLimitRingHom_comp (𝔘 : Ultrafilter ι) [Finite S] [Finite T]
    (ψ : ι → (S →+* T)) (φ : ι → (R →+* S)) :
    ultrafilterLimitRingHom 𝔘 (fun i ↦ (ψ i).comp (φ i)) =
      (ultrafilterLimitRingHom 𝔘 ψ).comp (ultrafilterLimitRingHom 𝔘 φ) := by
  ext r
  simp only [ultrafilterLimitRingHom_apply, RingHom.comp_apply]
  apply eq_ultrafilterLimit_of_eventually_eq
  refine ((eventually_eq_ultrafilterLimitRingHom 𝔘 ψ).and
    (eventually_eq_ultrafilterLimit 𝔘 (fun i ↦ φ i r))).mono fun _ ⟨hψ, hφ⟩ ↦ ?_
  rw [hψ, hφ]
  rfl

/-- Eventual stabilization of ring-homomorphism kernels (see `\label{def:ulr-ring-hom}`). -/
theorem eventually_ker_ultrafilterLimitRingHom (𝔘 : Ultrafilter ι)
    {A B : Type*} [Ring A] [Ring B] [Finite A] [Finite B] (φ : ι → (A →+* B)) :
    ∀ᶠ i in (𝔘 : Filter ι), RingHom.ker (φ i) = RingHom.ker (ultrafilterLimitRingHom 𝔘 φ) :=
  (eventually_eq_ultrafilterLimitRingHom 𝔘 φ).mono fun _ hi ↦ congrArg RingHom.ker hi

/-- Ultrafilter limit of ring equivalences `e_i : R ≃+* S` (see `\label{def:ulr-ring-hom}`). -/
noncomputable def ultrafilterLimitRingEquiv (𝔘 : Ultrafilter ι) [Finite R] [Finite S]
    (e : ι → (R ≃+* S)) : R ≃+* S :=
  { ultrafilterLimitRingHom 𝔘 (fun i ↦ (e i : R →+* S)) with
    invFun := ultrafilterLimitRingHom 𝔘 (fun i ↦ ((e i).symm : S →+* R))
    left_inv := fun r ↦ by
      obtain ⟨i₀, hi₁, hi₂⟩ := Ultrafilter.nonempty_of_mem (f := 𝔘)
        ((eventually_eq_ultrafilterLimitRingHom 𝔘 (fun i ↦ (e i : R →+* S))).and
          (eventually_eq_ultrafilterLimitRingHom 𝔘 (fun i ↦ ((e i).symm : S →+* R))))
      change (ultrafilterLimitRingHom 𝔘 (fun i ↦ ((e i).symm : S →+* R)))
        ((ultrafilterLimitRingHom 𝔘 (fun i ↦ (e i : R →+* S))) r) = r
      rw [← hi₁, ← hi₂]
      exact (e i₀).symm_apply_apply r
    right_inv := fun s ↦ by
      obtain ⟨i₀, hi₁, hi₂⟩ := Ultrafilter.nonempty_of_mem (f := 𝔘)
        ((eventually_eq_ultrafilterLimitRingHom 𝔘 (fun i ↦ (e i : R →+* S))).and
          (eventually_eq_ultrafilterLimitRingHom 𝔘 (fun i ↦ ((e i).symm : S →+* R))))
      change (ultrafilterLimitRingHom 𝔘 (fun i ↦ (e i : R →+* S)))
        ((ultrafilterLimitRingHom 𝔘 (fun i ↦ ((e i).symm : S →+* R))) s) = s
      rw [← hi₁, ← hi₂]
      exact (e i₀).apply_symm_apply s }

/-- Injectivity iff for `ultrafilterLimitRingHom` (`\label{thm:ulr-ring-hom-bijective}`). -/
theorem ultrafilterLimitRingHom_injective_iff (𝔘 : Ultrafilter ι) [Finite R] [Finite S]
    (φ : ι → (R →+* S)) :
    Function.Injective (ultrafilterLimitRingHom 𝔘 φ) ↔
      ∀ᶠ i in (𝔘 : Filter ι), Function.Injective (φ i) := by
  have heq := eventually_eq_ultrafilterLimitRingHom 𝔘 φ
  refine ⟨fun hinj ↦ heq.mono fun _ hi ↦ hi.symm ▸ hinj, fun h ↦ ?_⟩
  obtain ⟨i₀, hi₀, hinj₀⟩ := Ultrafilter.nonempty_of_mem (f := 𝔘) (heq.and h)
  exact hi₀ ▸ hinj₀

/-- Surjectivity iff for `ultrafilterLimitRingHom` (`\label{thm:ulr-ring-hom-bijective}`). -/
theorem ultrafilterLimitRingHom_surjective_iff (𝔘 : Ultrafilter ι) [Finite R] [Finite S]
    (φ : ι → (R →+* S)) :
    Function.Surjective (ultrafilterLimitRingHom 𝔘 φ) ↔
      ∀ᶠ i in (𝔘 : Filter ι), Function.Surjective (φ i) := by
  have heq := eventually_eq_ultrafilterLimitRingHom 𝔘 φ
  refine ⟨fun hsurj ↦ heq.mono fun _ hi ↦ hi.symm ▸ hsurj, fun h ↦ ?_⟩
  obtain ⟨i₀, hi₀, hsurj₀⟩ := Ultrafilter.nonempty_of_mem (f := 𝔘) (heq.and h)
  exact hi₀ ▸ hsurj₀

/-- Bijectivity iff for `ultrafilterLimitRingHom` (`\label{thm:ulr-ring-hom-bijective}`). -/
theorem ultrafilterLimitRingHom_bijective_iff (𝔘 : Ultrafilter ι) [Finite R] [Finite S]
    (φ : ι → (R →+* S)) :
    Function.Bijective (ultrafilterLimitRingHom 𝔘 φ) ↔
      ∀ᶠ i in (𝔘 : Filter ι), Function.Bijective (φ i) := by
  simp only [Function.Bijective, Filter.eventually_and,
    ultrafilterLimitRingHom_injective_iff, ultrafilterLimitRingHom_surjective_iff]

/-- Unit characterization along `𝔘` (`\label{thm:ulr-ring-hom-bijective}`). -/
theorem isUnit_ultrafilterLimit_iff (𝔘 : Ultrafilter ι)
    {M : Type*} [Monoid M] [Finite M] (f : ι → M) :
    IsUnit (ultrafilterLimit 𝔘 f) ↔ ∀ᶠ i in (𝔘 : Filter ι), IsUnit (f i) :=
  ultrafilterLimit_prop_iff 𝔘 IsUnit f

/-- Ring equivalence from eventually bijective `φ_i` (`\label{thm:ulr-ring-hom-bijective}`). -/
noncomputable def ultrafilterLimitRingEquivOfEventuallyBijective (𝔘 : Ultrafilter ι)
    [Finite R] [Finite S] (φ : ι → (R →+* S))
    (hbij : ∀ᶠ i in (𝔘 : Filter ι), Function.Bijective (φ i)) : R ≃+* S :=
  RingEquiv.ofBijective (ultrafilterLimitRingHom 𝔘 φ)
    ((ultrafilterLimitRingHom_bijective_iff 𝔘 φ).mpr hbij)

/-- Hyperfilter ring equivalence from `φ_n` bijective for `n ≥ N₀`
(see `\label{thm:ulr-ring-hom-bijective}`). -/
noncomputable def hyperfilterRingEquivOfForallGe [Finite R] [Finite S]
    (φ : ℕ → (R →+* S)) {N₀ : ℕ} (hbij : ∀ n ≥ N₀, Function.Bijective (φ n)) : R ≃+* S :=
  ultrafilterLimitRingEquivOfEventuallyBijective (Filter.hyperfilter ℕ) φ
    (eventually_hyperfilter_of_forall_ge hbij)

end PatchedRingHoms

/-- Finiteness of `AddMonoid.End M` for `[Finite M]` (`\label{def:ulr-linear-map}`). -/
theorem finite_addMonoidEnd {M : Type*} [AddCommMonoid M] [Finite M] : Finite (AddMonoid.End M) :=
  Finite.of_injective (fun f : AddMonoid.End M ↦ (f : M → M)) DFunLike.coe_injective

local instance instFiniteAddMonoidEnd {M : Type*} [AddCommMonoid M] [Finite M] :
    Finite (AddMonoid.End M) := finite_addMonoidEnd

section PatchedLinearMaps

variable {ι : Type*} {R M N P : Type*} [Semiring R]
  [AddCommMonoid M] [AddCommMonoid N] [AddCommMonoid P]
  [Module R M] [Module R N] [Module R P]

/-- Patched `Module S M'` structure along `𝔘` (`\label{def:ulr-linear-map}`). -/
@[instance_reducible] noncomputable def ultrafilterLimitModule (𝔘 : Ultrafilter ι)
    {S M' : Type*} [Semiring S] [AddCommMonoid M'] [Finite M']
    (inst : ι → Module S M') : Module S M' :=
  Module.compHom M' (ultrafilterLimitRingHom 𝔘 (fun i ↦ @Module.toAddMonoidEnd S M' _ _ (inst i)))

/-- Pointwise ultrafilter limit of `R`-linear maps (`\label{def:ulr-linear-map}`). -/
noncomputable def ultrafilterLimitLinearMap (𝔘 : Ultrafilter ι) [Finite N]
    (u : ι → (M →ₗ[R] N)) : M →ₗ[R] N where
  toFun m := ultrafilterLimit 𝔘 (fun i ↦ u i m)
  map_add' x y := by
    simpa only [map_add] using ultrafilterLimit_comp₂ 𝔘 (· + ·) (fun i ↦ u i x) (fun i ↦ u i y)
  map_smul' r x := by
    simpa only [map_smul, RingHom.id_apply] using
      ultrafilterLimit_map 𝔘 (fun n : N ↦ r • n) (fun i ↦ u i x)

/-- Pointwise evaluation of `ultrafilterLimitLinearMap` (see `\label{def:ulr-linear-map}`). -/
@[scoped simp] theorem ultrafilterLimitLinearMap_apply (𝔘 : Ultrafilter ι) [Finite N]
    (u : ι → (M →ₗ[R] N)) (m : M) :
    ultrafilterLimitLinearMap 𝔘 u m = ultrafilterLimit 𝔘 (fun i ↦ u i m) := rfl

/-- Identity linear map under `ultrafilterLimitLinearMap` (see `\label{def:ulr-linear-map}`). -/
@[scoped simp] theorem ultrafilterLimitLinearMap_id (𝔘 : Ultrafilter ι) [Finite M] :
    ultrafilterLimitLinearMap 𝔘 (fun _ : ι ↦ (LinearMap.id : M →ₗ[R] M)) = LinearMap.id :=
  LinearMap.ext fun _ ↦ ultrafilterLimit_const 𝔘 _

/-- Zero linear map under `ultrafilterLimitLinearMap` (see `\label{def:ulr-linear-map}`). -/
@[scoped simp] theorem ultrafilterLimitLinearMap_zero (𝔘 : Ultrafilter ι) [Finite N] :
    ultrafilterLimitLinearMap 𝔘 (fun _ : ι ↦ (0 : M →ₗ[R] N)) = 0 :=
  LinearMap.ext fun _ ↦ ultrafilterLimit_const 𝔘 0

/-- Eventual stabilization to `ultrafilterLimitLinearMap 𝔘 u` (`\label{def:ulr-linear-map}`). -/
theorem eventually_eq_ultrafilterLimitLinearMap (𝔘 : Ultrafilter ι) [Finite M] [Finite N]
    (u : ι → (M →ₗ[R] N)) : ∀ᶠ i in (𝔘 : Filter ι), u i = ultrafilterLimitLinearMap 𝔘 u :=
  (eventually_forall_eq_ultrafilterLimit 𝔘 (fun i m ↦ u i m)).mono fun _ hi ↦ LinearMap.ext hi

/-- Composition functoriality of `ultrafilterLimitLinearMap` (see `\label{def:ulr-linear-map}`). -/
theorem ultrafilterLimitLinearMap_comp (𝔘 : Ultrafilter ι) [Finite N] [Finite P]
    (v : ι → (N →ₗ[R] P)) (u : ι → (M →ₗ[R] N)) :
    ultrafilterLimitLinearMap 𝔘 (fun i ↦ (v i).comp (u i)) =
      (ultrafilterLimitLinearMap 𝔘 v).comp (ultrafilterLimitLinearMap 𝔘 u) := by
  ext m
  simp only [ultrafilterLimitLinearMap_apply, LinearMap.comp_apply]
  apply eq_ultrafilterLimit_of_eventually_eq
  refine ((eventually_eq_ultrafilterLimitLinearMap 𝔘 v).and
    (eventually_eq_ultrafilterLimit 𝔘 (fun i ↦ u i m))).mono fun _ ⟨hv, hu⟩ ↦ ?_
  rw [hv, hu]
  rfl

/-- Ultrafilter limit of `R`-linear equivalences (`\label{def:ulr-linear-map}`). -/
noncomputable def ultrafilterLimitLinearEquiv (𝔘 : Ultrafilter ι) [Finite M] [Finite N]
    (e : ι → (M ≃ₗ[R] N)) : M ≃ₗ[R] N :=
  LinearEquiv.ofLinearMap
    (ultrafilterLimitLinearMap 𝔘 (fun i ↦ (e i : M →ₗ[R] N)))
    (ultrafilterLimitLinearMap 𝔘 (fun i ↦ ((e i).symm : N →ₗ[R] M)))
    (by
      rw [← ultrafilterLimitLinearMap_comp]
      have h : (fun i ↦ ((e i : M →ₗ[R] N)).comp ((e i).symm : N →ₗ[R] M)) = fun _ ↦ .id :=
        funext fun i ↦ (e i).comp_symm
      rw [h, ultrafilterLimitLinearMap_id])
    (by
      rw [← ultrafilterLimitLinearMap_comp]
      have h : (fun i ↦ (((e i).symm : N →ₗ[R] M)).comp (e i : M →ₗ[R] N)) = fun _ ↦ .id :=
        funext fun i ↦ (e i).symm_comp
      rw [h, ultrafilterLimitLinearMap_id])

/-- Injectivity iff for `ultrafilterLimitLinearMap` (`\label{thm:ulr-exactness}`). -/
theorem ultrafilterLimitLinearMap_injective_iff (𝔘 : Ultrafilter ι) [Finite M] [Finite N]
    (u : ι → (M →ₗ[R] N)) :
    Function.Injective (ultrafilterLimitLinearMap 𝔘 u) ↔
      ∀ᶠ i in (𝔘 : Filter ι), Function.Injective (u i) := by
  have heq := eventually_eq_ultrafilterLimitLinearMap 𝔘 u
  refine ⟨fun hinj ↦ heq.mono fun _ hi ↦ hi.symm ▸ hinj, fun h ↦ ?_⟩
  obtain ⟨i₀, hi₀, hinj₀⟩ := Ultrafilter.nonempty_of_mem (f := 𝔘) (heq.and h)
  exact hi₀ ▸ hinj₀

/-- Surjectivity iff for `ultrafilterLimitLinearMap` (`\label{thm:ulr-exactness}`). -/
theorem ultrafilterLimitLinearMap_surjective_iff (𝔘 : Ultrafilter ι) [Finite M] [Finite N]
    (u : ι → (M →ₗ[R] N)) :
    Function.Surjective (ultrafilterLimitLinearMap 𝔘 u) ↔
      ∀ᶠ i in (𝔘 : Filter ι), Function.Surjective (u i) := by
  have heq := eventually_eq_ultrafilterLimitLinearMap 𝔘 u
  refine ⟨fun hsurj ↦ heq.mono fun _ hi ↦ hi.symm ▸ hsurj, fun h ↦ ?_⟩
  obtain ⟨i₀, hi₀, hsurj₀⟩ := Ultrafilter.nonempty_of_mem (f := 𝔘) (heq.and h)
  exact hi₀ ▸ hsurj₀

/-- Bijectivity iff for `ultrafilterLimitLinearMap` (`\label{thm:ulr-exactness}`). -/
theorem ultrafilterLimitLinearMap_bijective_iff (𝔘 : Ultrafilter ι) [Finite M] [Finite N]
    (u : ι → (M →ₗ[R] N)) :
    Function.Bijective (ultrafilterLimitLinearMap 𝔘 u) ↔
      ∀ᶠ i in (𝔘 : Filter ι), Function.Bijective (u i) := by
  simp only [Function.Bijective, Filter.eventually_and,
    ultrafilterLimitLinearMap_injective_iff, ultrafilterLimitLinearMap_surjective_iff]

/-- Linear equivalence from eventually bijective `u_i` (`\label{thm:ulr-exactness}`). -/
noncomputable def ultrafilterLimitLinearEquivOfEventuallyBijective (𝔘 : Ultrafilter ι)
    [Finite M] [Finite N] (u : ι → (M →ₗ[R] N))
    (hbij : ∀ᶠ i in (𝔘 : Filter ι), Function.Bijective (u i)) : M ≃ₗ[R] N :=
  LinearEquiv.ofBijective (ultrafilterLimitLinearMap 𝔘 u)
    ((ultrafilterLimitLinearMap_bijective_iff 𝔘 u).mpr hbij)

/-- Eventual kernel stabilization for `ultrafilterLimitLinearMap` (`\label{thm:ulr-exactness}`). -/
theorem eventually_ker_ultrafilterLimitLinearMap (𝔘 : Ultrafilter ι) [Finite M] [Finite N]
    (u : ι → (M →ₗ[R] N)) :
    ∀ᶠ i in (𝔘 : Filter ι), LinearMap.ker (u i) = LinearMap.ker (ultrafilterLimitLinearMap 𝔘 u) :=
  (eventually_eq_ultrafilterLimitLinearMap 𝔘 u).mono fun _ hi ↦ congrArg LinearMap.ker hi

/-- Eventual range stabilization for `ultrafilterLimitLinearMap` (`\label{thm:ulr-exactness}`). -/
theorem eventually_range_ultrafilterLimitLinearMap (𝔘 : Ultrafilter ι) [Finite M] [Finite N]
    (u : ι → (M →ₗ[R] N)) :
    ∀ᶠ i in (𝔘 : Filter ι),
      LinearMap.range (u i) = LinearMap.range (ultrafilterLimitLinearMap 𝔘 u) :=
  (eventually_eq_ultrafilterLimitLinearMap 𝔘 u).mono fun _ hi ↦ congrArg LinearMap.range hi

/-- Exactness characterization on finite `R`-modules along `𝔘` (see `\label{thm:ulr-exactness}`). -/
theorem ultrafilterLimitLinearMap_exact_iff (𝔘 : Ultrafilter ι) [Finite M] [Finite N] [Finite P]
    (u : ι → (M →ₗ[R] N)) (v : ι → (N →ₗ[R] P)) :
    Function.Exact (ultrafilterLimitLinearMap 𝔘 u) (ultrafilterLimitLinearMap 𝔘 v) ↔
      ∀ᶠ i in (𝔘 : Filter ι), Function.Exact (u i) (v i) := by
  have hu := eventually_eq_ultrafilterLimitLinearMap 𝔘 u
  have hv := eventually_eq_ultrafilterLimitLinearMap 𝔘 v
  refine ⟨fun hex ↦ (hu.and hv).mono fun _ ⟨hiu, hiv⟩ ↦ hiu.symm ▸ hiv.symm ▸ hex, fun h ↦ ?_⟩
  obtain ⟨i₀, ⟨hiu, hiv⟩, hex₀⟩ := Ultrafilter.nonempty_of_mem (f := 𝔘) ((hu.and hv).and h)
  exact hiu ▸ hiv ▸ hex₀

/-- Exactness preservation in `range = ker` form (`\label{thm:ulr-exactness}`). -/
theorem ultrafilterLimitLinearMap_range_eq_ker_of_eventually (𝔘 : Ultrafilter ι)
    [Finite M] [Finite N] [Finite P] {u : ι → (M →ₗ[R] N)} {v : ι → (N →ₗ[R] P)}
    (h : ∀ᶠ i in (𝔘 : Filter ι), LinearMap.range (u i) = LinearMap.ker (v i)) :
    LinearMap.range (ultrafilterLimitLinearMap 𝔘 u) =
      LinearMap.ker (ultrafilterLimitLinearMap 𝔘 v) := by
  symm
  rw [← LinearMap.exact_iff, ultrafilterLimitLinearMap_exact_iff]
  exact h.mono fun _ hi ↦ LinearMap.exact_iff.mpr hi.symm

end PatchedLinearMaps

section HyperfilterExactness

variable {R M N P : Type*} [Semiring R]
  [AddCommMonoid M] [AddCommMonoid N] [AddCommMonoid P]
  [Module R M] [Module R N] [Module R P] [Finite M] [Finite N] [Finite P]

/-- Hyperfilter exactness preservation for `n ≥ N₀` (`\label{thm:ulr-exactness}`). -/
theorem hyperfilterLinearMap_exact_of_forall_ge {u : ℕ → (M →ₗ[R] N)} {v : ℕ → (N →ₗ[R] P)} {N₀ : ℕ}
    (h : ∀ n ≥ N₀, Function.Exact (u n) (v n)) :
    Function.Exact (ultrafilterLimitLinearMap (Filter.hyperfilter ℕ) u)
      (ultrafilterLimitLinearMap (Filter.hyperfilter ℕ) v) :=
  (ultrafilterLimitLinearMap_exact_iff (Filter.hyperfilter ℕ) u v).mpr
    (eventually_hyperfilter_of_forall_ge h)

/-- Hyperfilter short-exact-sequence preservation (`\label{thm:ulr-exactness}`). -/
theorem hyperfilterLinearMap_shortExact_of_forall_ge
    {u : ℕ → (M →ₗ[R] N)} {v : ℕ → (N →ₗ[R] P)} {N₀ : ℕ}
    (hinj : ∀ n ≥ N₀, Function.Injective (u n))
    (hex : ∀ n ≥ N₀, Function.Exact (u n) (v n))
    (hsurj : ∀ n ≥ N₀, Function.Surjective (v n)) :
    Function.Injective (ultrafilterLimitLinearMap (Filter.hyperfilter ℕ) u) ∧
      Function.Exact (ultrafilterLimitLinearMap (Filter.hyperfilter ℕ) u)
        (ultrafilterLimitLinearMap (Filter.hyperfilter ℕ) v) ∧
      Function.Surjective (ultrafilterLimitLinearMap (Filter.hyperfilter ℕ) v) :=
  ⟨(ultrafilterLimitLinearMap_injective_iff (Filter.hyperfilter ℕ) u).mpr
      (eventually_hyperfilter_of_forall_ge hinj),
    hyperfilterLinearMap_exact_of_forall_ge hex,
    (ultrafilterLimitLinearMap_surjective_iff (Filter.hyperfilter ℕ) v).mpr
      (eventually_hyperfilter_of_forall_ge hsurj)⟩

end HyperfilterExactness

section FreenessAtDepth

variable {S M : Type*} [Semiring S] [AddCommMonoid M] [Module S M] [Finite S] [Finite M] {d : ℕ}

/-- Patched free-module isomorphism `(Fin d → S) ≃ₗ[S] M`
(see `\label{thm:ulr-freeness-faithfulness}`). -/
noncomputable def hyperfilterPatchedBasisEquiv (b : ℕ → ((Fin d → S) →ₗ[S] M)) {N₀ : ℕ}
    (hbij : ∀ n ≥ N₀, Function.Bijective (b n)) : (Fin d → S) ≃ₗ[S] M :=
  ultrafilterLimitLinearEquivOfEventuallyBijective (Filter.hyperfilter ℕ) b
    (eventually_hyperfilter_of_forall_ge hbij)

/-- Patched `Module.Basis (Fin d) S M` (`\label{thm:ulr-freeness-faithfulness}`). -/
noncomputable def hyperfilterPatchedBasis (b : ℕ → ((Fin d → S) →ₗ[S] M)) {N₀ : ℕ}
    (hbij : ∀ n ≥ N₀, Function.Bijective (b n)) : Module.Basis (Fin d) S M :=
  (Pi.basisFun S (Fin d)).map (hyperfilterPatchedBasisEquiv b hbij)

/-- Freeness preservation at fixed truncation depth (`\label{thm:ulr-freeness-faithfulness}`). -/
theorem moduleFree_of_hyperfilter_eventually_bijective (b : ℕ → ((Fin d → S) →ₗ[S] M)) {N₀ : ℕ}
    (hbij : ∀ n ≥ N₀, Function.Bijective (b n)) : Module.Free S M :=
  Module.Free.of_basis (hyperfilterPatchedBasis b hbij)

end FreenessAtDepth

section FaithfulnessAtDepth

/-- Eventual stabilization `RingHom.ker (q n) = RingHom.ker ρ_∞` when `act n` is eventually
faithful along `Filter.hyperfilter ℕ` (see `\label{thm:ulr-freeness-faithfulness}`). -/
theorem eventually_ker_eq_ker_ultrafilterLimitRingHom
    {R M : Type*} [CommRing R] [AddCommGroup M] [Finite R] [Finite M]
    {T : ℕ → Type*} [∀ n, Ring (T n)]
    (q : ∀ n, R →+* T n) (act : ∀ n, T n →+* AddMonoid.End M)
    (hfin : ∀ᶠ n in (Filter.hyperfilter ℕ : Filter ℕ), Function.Injective (act n)) :
    let ρ := ultrafilterLimitRingHom (Filter.hyperfilter ℕ) (fun n ↦ (act n).comp (q n))
    ∀ᶠ n in (Filter.hyperfilter ℕ : Filter ℕ), RingHom.ker (q n) = RingHom.ker ρ := by
  intro ρ
  have heq := eventually_eq_ultrafilterLimitRingHom (Filter.hyperfilter ℕ)
    (fun n ↦ (act n).comp (q n))
  refine (heq.and hfin).mono fun n ⟨hn_eq, hn_inj⟩ ↦ ?_
  ext r
  simp only [RingHom.mem_ker]
  dsimp only [ρ]
  rw [← hn_eq, RingHom.comp_apply]
  exact ⟨fun hr ↦ by rw [hr, map_zero], fun hr ↦ hn_inj (by rw [hr, map_zero])⟩

/-- Quotient module `Module (R ⧸ RingHom.ker ρ) M` (`\label{thm:ulr-freeness-faithfulness}`). -/
@[instance_reducible] def patchedQuotientModule {R M : Type*} [CommRing R] [AddCommGroup M]
    (ρ : R →+* AddMonoid.End M) : Module (R ⧸ RingHom.ker ρ) M :=
  Module.compHom M (RingHom.kerLift ρ)

/-- Faithful quotient factorization at fixed truncation depth: if `q n : R →+* T n` is surjective
and `act n : T n →+* AddMonoid.End M` is injective for `n ≥ N₀`, then `T n ≃+* R ⧸ ker ρ_∞`
eventually along `Filter.hyperfilter ℕ` and `R ⧸ ker ρ_∞` acts faithfully on `M`
(see `\label{thm:ulr-freeness-faithfulness}`). -/
theorem faithfulSMul_patchedQuotient_of_forall_ge
    {R M : Type*} [CommRing R] [AddCommGroup M] [Finite R] [Finite M]
    {T : ℕ → Type*} [∀ n, CommRing (T n)]
    (q : ∀ n, R →+* T n) (act : ∀ n, T n →+* AddMonoid.End M) {N₀ : ℕ}
    (hsurj : ∀ n ≥ N₀, Function.Surjective (q n))
    (hfaith : ∀ n ≥ N₀, Function.Injective (act n)) :
    let ρ := ultrafilterLimitRingHom (Filter.hyperfilter ℕ) (fun n ↦ (act n).comp (q n))
    let instMod := patchedQuotientModule ρ
    Function.Surjective (Ideal.Quotient.mk (RingHom.ker ρ)) ∧
      Function.Injective (RingHom.kerLift ρ) ∧
      (∀ᶠ n in (Filter.hyperfilter ℕ : Filter ℕ), Nonempty (T n ≃+* (R ⧸ RingHom.ker ρ))) ∧
      @FaithfulSMul (R ⧸ RingHom.ker ρ) M instMod.toSMul := by
  intro ρ instMod
  have hev_inj := eventually_hyperfilter_of_forall_ge hfaith
  have hev_surj := eventually_hyperfilter_of_forall_ge hsurj
  have hev_ker := eventually_ker_eq_ker_ultrafilterLimitRingHom q act hev_inj
  refine ⟨Ideal.Quotient.mk_surjective, RingHom.kerLift_injective ρ, ?_, ?_⟩
  · refine (hev_surj.and hev_ker).mono fun n ⟨hsn, hkn⟩ ↦ ?_
    exact ⟨(RingHom.quotientKerEquivOfSurjective hsn).symm.trans (Ideal.quotEquivOfEq hkn)⟩
  · refine @FaithfulSMul.mk (R ⧸ RingHom.ker ρ) M instMod.toSMul fun hsmul ↦ ?_
    exact RingHom.kerLift_injective ρ (AddMonoidHom.ext hsmul)

end FaithfulnessAtDepth

/-! ### 3. Compatible projective patching tower and `PatchedInverseLimit` -/

/-- A projective Taylor–Wiles–Kisin patching tower across congruence depths `k : ℕ` and
Taylor–Wiles levels `n : ℕ` (see `\label{def:ulr-patching-tower}`). -/
structure ProjectivePatchingTower (S : ℕ → Type u) (M : ℕ → Type v)
    [∀ k, CommRing (S k)] [∀ k, Finite (S k)]
    [∀ k, AddCommGroup (M k)] [∀ k, Finite (M k)] where
  /-- Ring transition homomorphisms `S_{k+1} →+* S_k` between finite coefficient quotients. -/
  ringTrans : ∀ k : ℕ, S (k + 1) →+* S k
  /-- Module transition homomorphisms `M_{k+1} →+ M_k` between finite module quotients. -/
  trans : ∀ k : ℕ, M (k + 1) →+ M k
  /-- Level-`n` `S_k`-module action on `M_k`, encoded as `S_k →+* AddMonoid.End (M_k)`. -/
  levelAction : ℕ → ∀ k : ℕ, S k →+* AddMonoid.End (M k)
  /-- Semilinear transition compatibility at depth `k` for all Taylor–Wiles levels `n ≥ k + 1`. -/
  comm_of_le : ∀ (k n : ℕ), k + 1 ≤ n → ∀ (s : S (k + 1)) (x : M (k + 1)),
    trans k (levelAction n (k + 1) s x) = levelAction n k (ringTrans k s) (trans k x)

private theorem moduleFree_of_bijective_map
    {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] {d : ℕ} (f : (Fin d → R) → M)
    (hadd : ∀ u v : Fin d → R, f (u + v) = f u + f v)
    (hsmul : ∀ (r : R) (u : Fin d → R), f (r • u) = r • f u)
    (hbij : Function.Bijective f) : Module.Free R M := by
  let lin : (Fin d → R) →ₗ[R] M :=
    { toFun := f
      map_add' := hadd
      map_smul' := fun r u ↦ by
        rw [RingHom.id_apply]
        exact hsmul r u }
  exact Module.Free.of_basis ((Pi.basisFun R (Fin d)).map (LinearEquiv.ofBijective lin hbij))

namespace ProjectivePatchingTower

variable {S : ℕ → Type u} {M : ℕ → Type v}
  [∀ k, CommRing (S k)] [∀ k, Finite (S k)]
  [∀ k, AddCommGroup (M k)] [∀ k, Finite (M k)]

/-- Patched `S_k`-action at depth `k` (`\label{def:ulr-patching-tower}`). -/
noncomputable def patchedAction (B : ProjectivePatchingTower S M) (k : ℕ) :
    S k →+* AddMonoid.End (M k) :=
  ultrafilterLimitRingHom (Filter.hyperfilter ℕ) (fun n ↦ B.levelAction n k)

/-- Patched `Module (S k) (M k)` at depth `k` (`\label{def:ulr-patching-tower}`). -/
@[instance_reducible]
noncomputable def patchedModule (B : ProjectivePatchingTower S M) (k : ℕ) : Module (S k) (M k) :=
  Module.compHom (M k) (B.patchedAction k)

/-- Eventual stabilization to `B.patchedAction k` (`\label{thm:ulr-tower-commutation}`). -/
theorem eventually_levelAction_eq_patchedAction (B : ProjectivePatchingTower S M) (k : ℕ) :
    ∀ᶠ n in (Filter.hyperfilter ℕ : Filter ℕ), B.levelAction n k = B.patchedAction k :=
  eventually_eq_ultrafilterLimitRingHom (Filter.hyperfilter ℕ) (fun n ↦ B.levelAction n k)

/-- Semilinear commutation of `B.patchedAction` with `B.trans`
(see `\label{thm:ulr-tower-commutation}`). -/
theorem trans_patchedAction_comm (B : ProjectivePatchingTower S M) (k : ℕ)
    (s : S (k + 1)) (x : M (k + 1)) :
    B.trans k (B.patchedAction (k + 1) s x) =
      B.patchedAction k (B.ringTrans k s) (B.trans k x) := by
  have hev₁ := B.eventually_levelAction_eq_patchedAction (k + 1)
  have hev₂ := B.eventually_levelAction_eq_patchedAction k
  have hev₃ := eventually_hyperfilter_of_forall_ge (N₀ := k + 1) fun _ hn ↦ hn
  obtain ⟨n₀, ⟨h₁, h₂⟩, hle⟩ :=
    Ultrafilter.nonempty_of_mem (f := Filter.hyperfilter ℕ) ((hev₁.and hev₂).and hev₃)
  rw [← h₁, ← h₂]
  exact B.comm_of_le k n₀ hle s x

/-- Patched morphism `M k →+ M₂ k` at depth `k` (`\label{thm:ulr-tower-commutation}`). -/
noncomputable def patchedHom {M₂ : ℕ → Type w} [∀ k, AddCommGroup (M₂ k)] [∀ k, Finite (M₂ k)]
    (u : ℕ → ∀ k : ℕ, M k →+ M₂ k) (k : ℕ) : M k →+ M₂ k where
  toFun x := ultrafilterLimit (Filter.hyperfilter ℕ) (fun n ↦ u n k x)
  map_zero' := by
    simpa only [map_zero] using ultrafilterLimit_const (Filter.hyperfilter ℕ) (0 : M₂ k)
  map_add' x y := by
    simpa only [map_add] using
      ultrafilterLimit_comp₂ (Filter.hyperfilter ℕ) (· + ·) (fun n ↦ u n k x) (fun n ↦ u n k y)

/-- Eventual stabilization to `patchedHom u k` (`\label{thm:ulr-tower-commutation}`). -/
theorem eventually_eq_patchedHom {M₂ : ℕ → Type w} [∀ k, AddCommGroup (M₂ k)] [∀ k, Finite (M₂ k)]
    (u : ℕ → ∀ k : ℕ, M k →+ M₂ k) (k : ℕ) :
    ∀ᶠ n in (Filter.hyperfilter ℕ : Filter ℕ), u n k = patchedHom u k :=
  (eventually_forall_eq_ultrafilterLimit (Filter.hyperfilter ℕ) (fun n x ↦ u n k x)).mono
    fun _ hn ↦ AddMonoidHom.ext hn

/-- `patchedAction`-equivariance of `patchedHom u k` (`\label{thm:ulr-tower-commutation}`). -/
theorem patchedHom_equivariant {M₂ : ℕ → Type w} [∀ k, AddCommGroup (M₂ k)] [∀ k, Finite (M₂ k)]
    (B₁ : ProjectivePatchingTower S M) (B₂ : ProjectivePatchingTower S M₂)
    (u : ℕ → ∀ k : ℕ, M k →+ M₂ k) (k : ℕ)
    (hequiv : ∀ n : ℕ, k + 1 ≤ n → ∀ (s : S k) (x : M k),
      u n k (B₁.levelAction n k s x) = B₂.levelAction n k s (u n k x))
    (s : S k) (x : M k) :
    patchedHom u k (B₁.patchedAction k s x) = B₂.patchedAction k s (patchedHom u k x) := by
  have hu := eventually_eq_patchedHom u k
  have h₁ := B₁.eventually_levelAction_eq_patchedAction k
  have h₂ := B₂.eventually_levelAction_eq_patchedAction k
  have hle := eventually_hyperfilter_of_forall_ge (N₀ := k + 1) fun _ hn ↦ hn
  obtain ⟨n₀, ⟨⟨hu₀, h₁₀⟩, h₂₀⟩, hle₀⟩ :=
    Ultrafilter.nonempty_of_mem (f := Filter.hyperfilter ℕ) (((hu.and h₁).and h₂).and hle)
  rw [← hu₀, ← h₁₀, ← h₂₀]
  exact hequiv n₀ hle₀ s x

/-- Transition commutation for `patchedHom u` (`\label{thm:ulr-tower-commutation}`). -/
theorem patchedHom_comm_trans {M₂ : ℕ → Type w} [∀ k, AddCommGroup (M₂ k)] [∀ k, Finite (M₂ k)]
    (B₁ : ProjectivePatchingTower S M) (B₂ : ProjectivePatchingTower S M₂)
    (u : ℕ → ∀ k : ℕ, M k →+ M₂ k) (k : ℕ)
    (hcomm : ∀ n : ℕ, k + 1 ≤ n → ∀ x : M (k + 1),
      B₂.trans k (u n (k + 1) x) = u n k (B₁.trans k x)) (x : M (k + 1)) :
    B₂.trans k (patchedHom u (k + 1) x) = patchedHom u k (B₁.trans k x) := by
  have hu₁ := eventually_eq_patchedHom u (k + 1)
  have hu₀ := eventually_eq_patchedHom u k
  have hle := eventually_hyperfilter_of_forall_ge (N₀ := k + 1) fun _ hn ↦ hn
  obtain ⟨n₀, ⟨h₁₀, h₀₀⟩, hle₀⟩ :=
    Ultrafilter.nonempty_of_mem (f := Filter.hyperfilter ℕ) ((hu₁.and hu₀).and hle)
  rw [← h₁₀, ← h₀₀]
  exact hcomm n₀ hle₀ x

/-- Freeness of `B.patchedModule k` when `M k` admits bijective `S k`-linear parametrizations for
`n ≥ N₀` (see `\label{thm:ulr-tower-commutation}`). -/
theorem patchedFree_of_level_bijective (B : ProjectivePatchingTower S M) (k d : ℕ)
    (b : ℕ → (Fin d → S k) → M k)
    (hadd : ∀ n, ∀ u v : Fin d → S k, b n (u + v) = b n u + b n v)
    (hsmul : ∀ n, ∀ (s : S k) (u : Fin d → S k), b n (s • u) = B.levelAction n k s (b n u))
    {N₀ : ℕ} (hbij : ∀ n ≥ N₀, Function.Bijective (b n)) :
    @Module.Free (S k) (M k) _ _ (B.patchedModule k) := by
  obtain ⟨n₀, hact₀, hbij₀⟩ := Ultrafilter.nonempty_of_mem (f := Filter.hyperfilter ℕ)
    ((B.eventually_levelAction_eq_patchedAction k).and (eventually_hyperfilter_of_forall_ge hbij))
  refine @moduleFree_of_bijective_map (S k) (M k) _ _ (B.patchedModule k) d
    (b n₀) (hadd n₀) (fun s u ↦ ?_) hbij₀
  rw [hsmul n₀ s u, hact₀]
  rfl

end ProjectivePatchingTower
open scoped ProjectivePatchingTower

/-- Iterated transition map `M b → M a` for `a ≤ b` (`\label{def:ulr-patched-inverse-limit}`). -/
def transitionLe {M : ℕ → Type u} (π : ∀ k : ℕ, M (k + 1) → M k) : ∀ {a b : ℕ}, a ≤ b → M b → M a
  | a, 0, hab, x => Nat.eq_zero_of_le_zero hab ▸ x
  | a, b + 1, hab, x =>
    if h : a ≤ b then transitionLe π h (π b x) else (show b + 1 = a by omega) ▸ x

/-- Reflexivity of `transitionLe` (see `\label{def:ulr-patched-inverse-limit}`). -/
@[scoped simp] theorem transitionLe_refl {M : ℕ → Type u} (π : ∀ k : ℕ, M (k + 1) → M k)
    {a : ℕ} (ha : a ≤ a) (x : M a) : transitionLe π ha x = x := by
  cases a with
  | zero => rfl
  | succ b =>
    change (if h : b + 1 ≤ b then transitionLe π h (π b x)
      else (show b + 1 = b + 1 by omega) ▸ x) = x
    split_ifs with h
    · omega
    · rfl

/-- Top-step unfolding of `transitionLe` (`\label{def:ulr-patched-inverse-limit}`). -/
theorem transitionLe_succ_of_le {M : ℕ → Type u} (π : ∀ k : ℕ, M (k + 1) → M k)
    {a b : ℕ} (hab : a ≤ b) (hab' : a ≤ b + 1) (x : M (b + 1)) :
    transitionLe π hab' x = transitionLe π hab (π b x) := by
  change (if h : a ≤ b then transitionLe π h (π b x)
    else (show b + 1 = a by omega) ▸ x) = transitionLe π hab (π b x)
  split_ifs
  rfl

/-- Bottom-step compatibility of `transitionLe` (`\label{def:ulr-patched-inverse-limit}`). -/
theorem step_transitionLe {M : ℕ → Type u} (π : ∀ k : ℕ, M (k + 1) → M k)
    {m N : ℕ} (hm : m + 1 ≤ N) (hm₀ : m ≤ N) (w : M N) :
    π m (transitionLe π hm w) = transitionLe π hm₀ w := by
  induction N generalizing m with
  | zero => omega
  | succ b ih =>
    by_cases hmb : m + 1 ≤ b
    · have hmb₀ : m ≤ b := Nat.le_of_succ_le hmb
      rw [transitionLe_succ_of_le π hmb hm, transitionLe_succ_of_le π hmb₀ hm₀]
      exact ih hmb hmb₀ (π b w)
    · obtain rfl : b = m := by omega
      rw [transitionLe_refl π hm, transitionLe_succ_of_le π (le_refl b) hm₀,
        transitionLe_refl π (le_refl b)]

/-- Surjectivity of `transitionLe` (`\label{thm:ulr-mittag-leffler-surjective}`). -/
theorem transitionLe_surjective_of_surjective {M : ℕ → Type u}
    {π : ∀ k : ℕ, M (k + 1) → M k} (hsurj : ∀ k : ℕ, Function.Surjective (π k))
    {a b : ℕ} (hab : a ≤ b) : Function.Surjective (transitionLe π hab) := by
  induction b generalizing a with
  | zero =>
    intro y
    obtain rfl : a = 0 := Nat.eq_zero_of_le_zero hab
    exact ⟨y, rfl⟩
  | succ b ih =>
    intro y
    by_cases h : a ≤ b
    · obtain ⟨w, hw⟩ := ih h y
      obtain ⟨z, hz⟩ := hsurj b w
      exact ⟨z, by rw [transitionLe_succ_of_le π h hab, hz, hw]⟩
    · obtain rfl : b + 1 = a := by omega
      exact ⟨y, transitionLe_refl π hab y⟩

/-- Projective-limit carrier of `(M_k, π_k)_{k : ℕ}` (`\label{def:ulr-patched-inverse-limit}`). -/
@[ext] structure PatchedInverseLimit {M : ℕ → Type u} (π : ∀ k : ℕ, M (k + 1) → M k) : Type u where
  /-- Depth-`k` component of a compatible projective thread. -/
  proj : ∀ k : ℕ, M k
  /-- Single-step compatibility `π k (proj (k + 1)) = proj k` across all depths `k : ℕ`. -/
  proj_step : ∀ k : ℕ, π k (proj (k + 1)) = proj k

namespace PatchedInverseLimit

section SetLevel

variable {M : ℕ → Type u} {π : ∀ k : ℕ, M (k + 1) → M k}

/-- Subtype equivalence for `PatchedInverseLimit` (`\label{def:ulr-patched-inverse-limit}`). -/
def equivSubtype : PatchedInverseLimit π ≃ {x : ∀ k : ℕ, M k // ∀ k : ℕ, π k (x (k + 1)) = x k} :=
  ⟨fun x ↦ ⟨x.proj, x.proj_step⟩, fun y ↦ ⟨y.1, y.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Injectivity of `PatchedInverseLimit.proj` (see `\label{def:ulr-patched-inverse-limit}`). -/
theorem proj_injective : Function.Injective (PatchedInverseLimit.proj (π := π)) :=
  fun _ _ h ↦ PatchedInverseLimit.ext h

/-- Universal cone lifting into `PatchedInverseLimit` (`\label{def:ulr-patched-inverse-limit}`). -/
def lift {Y : Type*} (f : ∀ k : ℕ, Y → M k)
    (hcompat : ∀ (k : ℕ) (y : Y), π k (f (k + 1) y) = f k y) (y : Y) :
    PatchedInverseLimit π := ⟨fun k ↦ f k y, fun k ↦ hcompat k y⟩

/-- Projection of `PatchedInverseLimit.lift` (`\label{def:ulr-patched-inverse-limit}`). -/
@[scoped simp] theorem proj_lift {Y : Type*} (f : ∀ k : ℕ, Y → M k)
    (hcompat : ∀ (k : ℕ) (y : Y), π k (f (k + 1) y) = f k y) (y : Y) (k : ℕ) :
    (lift f hcompat y).proj k = f k y := rfl

/-- Multi-step projection compatibility (`\label{def:ulr-patched-inverse-limit}`). -/
theorem transitionLe_proj (x : PatchedInverseLimit π) {a b : ℕ} (hab : a ≤ b) :
    transitionLe π hab (x.proj b) = x.proj a := by
  induction b generalizing a with
  | zero =>
    obtain rfl : a = 0 := Nat.eq_zero_of_le_zero hab
    rfl
  | succ b ih =>
    by_cases h : a ≤ b
    · rw [transitionLe_succ_of_le π h hab, x.proj_step b]
      exact ih h
    · obtain rfl : b + 1 = a := by omega
      exact transitionLe_refl π hab (x.proj (b + 1))

/-- Mittag-Leffler / König fiber lifting via `ultrafilterLimit (Filter.hyperfilter ℕ)` on finite
towers (see `\label{thm:ulr-mittag-leffler-surjective}`). -/
theorem exists_preimage_of_nonempty_fibers [∀ m, Finite (M m)] {k₀ : ℕ} {y₀ : M k₀}
    (hfib : ∀ N : ℕ, ∀ hN : k₀ ≤ N, ∃ w : M N, transitionLe π hN w = y₀) :
    ∃ x : PatchedInverseLimit π, x.proj k₀ = y₀ := by
  have hne : ∀ m : ℕ, Nonempty (M m) := fun m ↦ by
    obtain ⟨w, -⟩ := hfib (max k₀ m) (le_max_left k₀ m)
    exact ⟨transitionLe π (le_max_right k₀ m) w⟩
  let fallback : ∀ m : ℕ, M m := fun m ↦ Classical.choice (hne m)
  let liftAt : ∀ n : ℕ, M (k₀ + n) := fun n ↦
    Classical.choose (hfib (k₀ + n) (Nat.le_add_right k₀ n))
  have hliftAt : ∀ n : ℕ, transitionLe π (Nat.le_add_right k₀ n) (liftAt n) = y₀ := fun n ↦
    Classical.choose_spec (hfib (k₀ + n) (Nat.le_add_right k₀ n))
  let approx : ℕ → ∀ m : ℕ, M m := fun n m ↦
    if hm : m ≤ k₀ + n then transitionLe π hm (liftAt n) else fallback m
  let xSeq : ∀ m : ℕ, M m := fun m ↦
    ultrafilterLimit (Filter.hyperfilter ℕ) (fun n ↦ approx n m)
  have hx_compat : ∀ m : ℕ, π m (xSeq (m + 1)) = xSeq m := by
    intro m
    dsimp only [xSeq]
    rw [← ultrafilterLimit_map (Filter.hyperfilter ℕ) (π m)]
    apply ultrafilterLimit_hyperfilter_tail_invariance
    refine ⟨m + 1, fun n hn ↦ ?_⟩
    have hm1 : m + 1 ≤ k₀ + n := by omega
    have hm0 : m ≤ k₀ + n := by omega
    dsimp only [approx]
    simp only [hm1, hm0, ↓reduceDIte]
    exact step_transitionLe π hm1 hm0 (liftAt n)
  refine ⟨⟨xSeq, hx_compat⟩, ?_⟩
  dsimp only [xSeq, approx]
  have hconst : (fun n : ℕ ↦
      if hm : k₀ ≤ k₀ + n then transitionLe π hm (liftAt n) else fallback k₀) = fun _ : ℕ ↦ y₀ := by
    funext n
    have hk0n : k₀ ≤ k₀ + n := Nat.le_add_right k₀ n
    simp only [hk0n, ↓reduceDIte]
    exact hliftAt n
  rw [hconst, ultrafilterLimit_const]

/-- Projection surjectivity on finite towers (`\label{thm:ulr-mittag-leffler-surjective}`). -/
theorem proj_surjective_of_surjective [∀ m, Finite (M m)]
    (hsurj : ∀ m : ℕ, Function.Surjective (π m)) (k : ℕ) :
    Function.Surjective (fun x : PatchedInverseLimit π ↦ x.proj k) :=
  fun y₀ ↦ exists_preimage_of_nonempty_fibers fun _ hN ↦
    transitionLe_surjective_of_surjective hsurj hN y₀

/-- Nonemptiness of finite surjective towers (`\label{thm:ulr-mittag-leffler-surjective}`). -/
theorem nonempty_of_surjective [∀ m, Finite (M m)] [Nonempty (M 0)]
    (hsurj : ∀ m : ℕ, Function.Surjective (π m)) : Nonempty (PatchedInverseLimit π) := by
  obtain ⟨y₀⟩ := ‹Nonempty (M 0)›
  obtain ⟨x, -⟩ := proj_surjective_of_surjective hsurj 0 y₀
  exact ⟨x⟩

end SetLevel

section AdditiveStructure

variable {M : ℕ → Type u} [∀ k, AddCommGroup (M k)] (π : ∀ k : ℕ, M (k + 1) →+ M k)

/-- Componentwise `0` on `PatchedInverseLimit` (`\label{def:ulr-patched-inverse-limit}`). -/
scoped instance instZeroPatchedInverseLimit :
    Zero (PatchedInverseLimit (fun k ↦ (π k : M (k + 1) → M k))) :=
  ⟨⟨fun _ ↦ 0, fun k ↦ map_zero (π k)⟩⟩

/-- Componentwise `+` on `PatchedInverseLimit` (`\label{def:ulr-patched-inverse-limit}`). -/
scoped instance instAddPatchedInverseLimit :
    Add (PatchedInverseLimit (fun k ↦ (π k : M (k + 1) → M k))) :=
  ⟨fun x y ↦ ⟨fun k ↦ x.proj k + y.proj k, fun k ↦ by rw [map_add, x.proj_step k, y.proj_step k]⟩⟩

/-- Componentwise negation on `PatchedInverseLimit` (`\label{def:ulr-patched-inverse-limit}`). -/
scoped instance instNegPatchedInverseLimit :
    Neg (PatchedInverseLimit (fun k ↦ (π k : M (k + 1) → M k))) :=
  ⟨fun x ↦ ⟨fun k ↦ -x.proj k, fun k ↦ by rw [map_neg, x.proj_step k]⟩⟩

/-- Componentwise subtraction on `PatchedInverseLimit` (`\label{def:ulr-patched-inverse-limit}`). -/
scoped instance instSubPatchedInverseLimit :
    Sub (PatchedInverseLimit (fun k ↦ (π k : M (k + 1) → M k))) :=
  ⟨fun x y ↦ ⟨fun k ↦ x.proj k - y.proj k, fun k ↦ by rw [map_sub, x.proj_step k, y.proj_step k]⟩⟩

/-- Componentwise `ℕ`-action on `PatchedInverseLimit` (`\label{def:ulr-patched-inverse-limit}`). -/
scoped instance instNSMulPatchedInverseLimit :
    SMul ℕ (PatchedInverseLimit (fun k ↦ (π k : M (k + 1) → M k))) :=
  ⟨fun n x ↦ ⟨fun k ↦ n • x.proj k, fun k ↦ by rw [map_nsmul, x.proj_step k]⟩⟩

/-- Componentwise `ℤ`-action on `PatchedInverseLimit` (`\label{def:ulr-patched-inverse-limit}`). -/
scoped instance instZSMulPatchedInverseLimit :
    SMul ℤ (PatchedInverseLimit (fun k ↦ (π k : M (k + 1) → M k))) :=
  ⟨fun z x ↦ ⟨fun k ↦ z • x.proj k, fun k ↦ by rw [map_zsmul, x.proj_step k]⟩⟩

/-- `AddCommGroup` structure on `PatchedInverseLimit` (`\label{def:ulr-patched-inverse-limit}`). -/
scoped instance instAddCommGroupPatchedInverseLimit :
    AddCommGroup (PatchedInverseLimit (fun k ↦ (π k : M (k + 1) → M k))) :=
  proj_injective.addCommGroup PatchedInverseLimit.proj rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Additive projection `PatchedInverseLimit π →+ M k` (`\label{def:ulr-patched-inverse-limit}`). -/
def projAddMonoidHom (k : ℕ) : PatchedInverseLimit (fun j ↦ (π j : M (j + 1) → M j)) →+ M k :=
  ⟨⟨fun x ↦ x.proj k, rfl⟩, fun _ _ ↦ rfl⟩

/-- Additive cone lifting into `PatchedInverseLimit` (`\label{def:ulr-patched-inverse-limit}`). -/
def liftAddMonoidHom {A : Type*} [AddCommMonoid A] (f : ∀ k : ℕ, A →+ M k)
    (hcompat : ∀ (k : ℕ) (a : A), π k (f (k + 1) a) = f k a) :
    A →+ PatchedInverseLimit (fun j ↦ (π j : M (j + 1) → M j)) :=
  { toFun := lift (fun k a ↦ f k a) hcompat
    map_zero' := PatchedInverseLimit.ext (funext fun k ↦ map_zero (f k))
    map_add' := fun a b ↦ PatchedInverseLimit.ext (funext fun k ↦ map_add (f k) a b) }

end AdditiveStructure

section RingStructure

variable {R : ℕ → Type u} [∀ k, CommRing (R k)] (π : ∀ k : ℕ, R (k + 1) →+* R k)

/-- Componentwise `1` on `PatchedInverseLimit` (`\label{def:ulr-patched-inverse-limit}`). -/
scoped instance instOnePatchedInverseLimit :
    One (PatchedInverseLimit (fun k ↦ (π k : R (k + 1) → R k))) :=
  ⟨⟨fun _ ↦ 1, fun k ↦ map_one (π k)⟩⟩

/-- Componentwise `*` on `PatchedInverseLimit` (`\label{def:ulr-patched-inverse-limit}`). -/
scoped instance instMulPatchedInverseLimit :
    Mul (PatchedInverseLimit (fun k ↦ (π k : R (k + 1) → R k))) :=
  ⟨fun x y ↦ ⟨fun k ↦ x.proj k * y.proj k, fun k ↦ by rw [map_mul, x.proj_step k, y.proj_step k]⟩⟩

/-- Componentwise powers on `PatchedInverseLimit` (`\label{def:ulr-patched-inverse-limit}`). -/
scoped instance instPowPatchedInverseLimit :
    Pow (PatchedInverseLimit (fun k ↦ (π k : R (k + 1) → R k))) ℕ :=
  ⟨fun x n ↦ ⟨fun k ↦ x.proj k ^ n, fun k ↦ by rw [map_pow, x.proj_step k]⟩⟩

/-- Componentwise `ℕ`-cast on `PatchedInverseLimit` (`\label{def:ulr-patched-inverse-limit}`). -/
scoped instance instNatCastPatchedInverseLimit :
    NatCast (PatchedInverseLimit (fun k ↦ (π k : R (k + 1) → R k))) :=
  ⟨fun n ↦ ⟨fun _ ↦ n, fun k ↦ map_natCast (π k) n⟩⟩

/-- Componentwise `ℤ`-cast on `PatchedInverseLimit` (`\label{def:ulr-patched-inverse-limit}`). -/
scoped instance instIntCastPatchedInverseLimit :
    IntCast (PatchedInverseLimit (fun k ↦ (π k : R (k + 1) → R k))) :=
  ⟨fun z ↦ ⟨fun _ ↦ z, fun k ↦ map_intCast (π k) z⟩⟩

/-- `CommRing` structure on `PatchedInverseLimit` (`\label{def:ulr-patched-inverse-limit}`). -/
scoped instance instCommRingPatchedInverseLimit :
    CommRing (PatchedInverseLimit (fun k ↦ (π k : R (k + 1) → R k))) :=
  let _ : AddCommGroup (PatchedInverseLimit (fun k ↦ (π k : R (k + 1) → R k))) :=
    instAddCommGroupPatchedInverseLimit (fun k ↦ (π k).toAddMonoidHom)
  proj_injective.commRing PatchedInverseLimit.proj rfl rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Ring projection `PatchedInverseLimit π →+* R k` (`\label{def:ulr-patched-inverse-limit}`). -/
def projRingHom (k : ℕ) : PatchedInverseLimit (fun j ↦ (π j : R (j + 1) → R j)) →+* R k :=
  { toFun := fun x ↦ x.proj k, map_one' := rfl, map_mul' := fun _ _ ↦ rfl,
    map_zero' := rfl, map_add' := fun _ _ ↦ rfl }

/-- Ring cone lifting into `PatchedInverseLimit` (`\label{def:ulr-patched-inverse-limit}`). -/
def liftRingHom {A : Type*} [Semiring A] (f : ∀ k : ℕ, A →+* R k)
    (hcompat : ∀ (k : ℕ) (a : A), π k (f (k + 1) a) = f k a) :
    A →+* PatchedInverseLimit (fun j ↦ (π j : R (j + 1) → R j)) :=
  { toFun := lift (fun k a ↦ f k a) hcompat
    map_one' := PatchedInverseLimit.ext (funext fun k ↦ map_one (f k))
    map_mul' := fun a b ↦ PatchedInverseLimit.ext (funext fun k ↦ map_mul (f k) a b)
    map_zero' := PatchedInverseLimit.ext (funext fun k ↦ map_zero (f k))
    map_add' := fun a b ↦ PatchedInverseLimit.ext (funext fun k ↦ map_add (f k) a b) }

end RingStructure

end PatchedInverseLimit
open scoped PatchedInverseLimit

namespace ProjectivePatchingTower

open scoped PatchedInverseLimit

variable {S : ℕ → Type u} {M : ℕ → Type v}
  [∀ k, CommRing (S k)] [∀ k, Finite (S k)]
  [∀ k, AddCommGroup (M k)] [∀ k, Finite (M k)]

/-- Inverse-limit scalar multiplication (`\label{def:ulr-patched-inverse-limit}`). -/
noncomputable def limitSMul (B : ProjectivePatchingTower S M)
    (s : PatchedInverseLimit (fun k ↦ (B.ringTrans k : S (k + 1) → S k)))
    (x : PatchedInverseLimit (fun k ↦ (B.trans k : M (k + 1) → M k))) :
    PatchedInverseLimit (fun k ↦ (B.trans k : M (k + 1) → M k)) where
  proj k := B.patchedAction k (s.proj k) (x.proj k)
  proj_step k := by
    rw [B.trans_patchedAction_comm k (s.proj (k + 1)) (x.proj (k + 1)),
      s.proj_step k, x.proj_step k]

/-- Projection compatibility for `limitSMul` (`\label{def:ulr-patched-inverse-limit}`). -/
@[scoped simp] theorem proj_limitSMul (B : ProjectivePatchingTower S M)
    (s : PatchedInverseLimit (fun k ↦ (B.ringTrans k : S (k + 1) → S k)))
    (x : PatchedInverseLimit (fun k ↦ (B.trans k : M (k + 1) → M k))) (k : ℕ) :
    (B.limitSMul s x).proj k = B.patchedAction k (s.proj k) (x.proj k) := rfl

/-- Genuine `Module` structure on `PatchedInverseLimit B.trans` over
`PatchedInverseLimit B.ringTrans` (see `\label{def:ulr-patched-inverse-limit}`). -/
@[instance_reducible] noncomputable def limitModule (B : ProjectivePatchingTower S M) : @Module
      (PatchedInverseLimit (fun k ↦ (B.ringTrans k : S (k + 1) → S k)))
      (PatchedInverseLimit (fun k ↦ (B.trans k : M (k + 1) → M k)))
      (PatchedInverseLimit.instCommRingPatchedInverseLimit B.ringTrans).toSemiring
      (PatchedInverseLimit.instAddCommGroupPatchedInverseLimit B.trans).toAddCommMonoid :=
  @Module.mk
    (PatchedInverseLimit (fun k ↦ (B.ringTrans k : S (k + 1) → S k)))
    (PatchedInverseLimit (fun k ↦ (B.trans k : M (k + 1) → M k)))
    (PatchedInverseLimit.instCommRingPatchedInverseLimit B.ringTrans).toSemiring
    (PatchedInverseLimit.instAddCommGroupPatchedInverseLimit B.trans).toAddCommMonoid
    { smul := B.limitSMul
      one_smul := fun x ↦ PatchedInverseLimit.ext <| funext fun k ↦ by
        change B.patchedAction k 1 (x.proj k) = x.proj k
        rw [map_one]
        rfl
      mul_smul := fun r s x ↦ PatchedInverseLimit.ext <| funext fun k ↦ by
        change B.patchedAction k (r.proj k * s.proj k) (x.proj k) =
          B.patchedAction k (r.proj k) (B.patchedAction k (s.proj k) (x.proj k))
        rw [map_mul]
        rfl
      smul_zero := fun s ↦ PatchedInverseLimit.ext <| funext fun k ↦
        map_zero (B.patchedAction k (s.proj k))
      smul_add := fun s x y ↦ PatchedInverseLimit.ext <| funext fun k ↦
        map_add (B.patchedAction k (s.proj k)) (x.proj k) (y.proj k) }
    (fun r s x ↦ PatchedInverseLimit.ext <| funext fun k ↦ by
      change B.patchedAction k (r.proj k + s.proj k) (x.proj k) =
        B.patchedAction k (r.proj k) (x.proj k) + B.patchedAction k (s.proj k) (x.proj k)
      rw [map_add]
      rfl)
    (fun x ↦ PatchedInverseLimit.ext <| funext fun k ↦ by
      change B.patchedAction k 0 (x.proj k) = 0
      rw [map_zero]
      rfl)

/-- Surjectivity of `projRingHom` on `B` (`\label{thm:ulr-mittag-leffler-surjective}`). -/
theorem projRingHom_surjective (B : ProjectivePatchingTower S M)
    (hsurj : ∀ m : ℕ, Function.Surjective (B.ringTrans m)) (k : ℕ) :
    Function.Surjective (PatchedInverseLimit.projRingHom B.ringTrans k) :=
  PatchedInverseLimit.proj_surjective_of_surjective hsurj k

/-- Surjectivity of `projAddMonoidHom` on `B` (`\label{thm:ulr-mittag-leffler-surjective}`). -/
theorem projAddMonoidHom_surjective (B : ProjectivePatchingTower S M)
    (hsurj : ∀ m : ℕ, Function.Surjective (B.trans m)) (k : ℕ) :
    Function.Surjective (PatchedInverseLimit.projAddMonoidHom B.trans k) :=
  PatchedInverseLimit.proj_surjective_of_surjective hsurj k

end ProjectivePatchingTower
open scoped ProjectivePatchingTower

/-! ### 4. Concrete `ZMod (3 ^ k)` and `ZMod (5 ^ k)` witnesses and sharpness counterexamples -/

section ArithmeticWitnesses

/-- Modular reduction `ZMod (p ^ (k + 1)) →+* ZMod (p ^ k)` (`\label{prop:ulr-zmod-witnesses}`). -/
def zmodPowCastHom (p k : ℕ) : ZMod (p ^ (k + 1)) →+* ZMod (p ^ k) :=
  ZMod.castHom (Nat.pow_dvd_pow p (Nat.le_succ k)) (ZMod (p ^ k))

/-- Surjectivity of `zmodPowCastHom p k` (see `\label{prop:ulr-zmod-witnesses}`). -/
theorem zmodPowCastHom_surjective (p k : ℕ) : Function.Surjective (zmodPowCastHom p k) :=
  ZMod.castHom_surjective (Nat.pow_dvd_pow p (Nat.le_succ k))

/-- Product ring transition (`\label{prop:ulr-zmod-witnesses}`). -/
def zmodProdRingTrans (p k : ℕ) :
    ZMod (p ^ (k + 1)) × ZMod (p ^ (k + 1)) →+* ZMod (p ^ k) × ZMod (p ^ k) :=
  RingHom.prodMap (zmodPowCastHom p k) (zmodPowCastHom p k)

/-- Coordinatewise vector transition (`\label{prop:ulr-zmod-witnesses}`). -/
def zmodVecAddTrans (p k : ℕ) : (Fin 2 → ZMod (p ^ (k + 1))) →+ (Fin 2 → ZMod (p ^ k)) where
  toFun v i := zmodPowCastHom p k (v i)
  map_zero' := funext fun _ ↦ map_zero (zmodPowCastHom p k)
  map_add' u v := funext fun i ↦ map_add (zmodPowCastHom p k) (u i) (v i)

/-- Augmentation action `(a, b) • v = a • v` (`\label{prop:ulr-zmod-witnesses}`). -/
def zmodFirstProjAction (p k : ℕ) :
    ZMod (p ^ k) × ZMod (p ^ k) →+* AddMonoid.End (Fin 2 → ZMod (p ^ k)) :=
  (Module.toAddMonoidEnd (ZMod (p ^ k)) (Fin 2 → ZMod (p ^ k))).comp
    (RingHom.fst (ZMod (p ^ k)) (ZMod (p ^ k)))

/-- Coordinate ring homomorphism `R × R →+* (Fin 2 → R)` (`\label{prop:ulr-zmod-witnesses}`). -/
def pairToFinTwoRingHom (R : Type*) [Semiring R] : R × R →+* (Fin 2 → R) where
  toFun s i := if (i : ℕ) = 0 then s.1 else s.2
  map_one' := funext fun _ ↦ by
    split_ifs
    · rfl
    · rfl
  map_mul' _ _ := funext fun _ ↦ by
    dsimp only [Pi.mul_apply]
    split_ifs
    · rfl
    · rfl
  map_zero' := funext fun _ ↦ by
    split_ifs
    · rfl
    · rfl
  map_add' _ _ := funext fun _ ↦ by
    dsimp only [Pi.add_apply]
    split_ifs
    · rfl
    · rfl

/-- Faithful diagonal diamond action (`\label{prop:ulr-zmod-witnesses}`). -/
def zmodDiagDiamondAction (p k : ℕ) :
    ZMod (p ^ k) × ZMod (p ^ k) →+* AddMonoid.End (Fin 2 → ZMod (p ^ k)) :=
  (Module.toAddMonoidEnd (Fin 2 → ZMod (p ^ k)) (Fin 2 → ZMod (p ^ k))).comp
    (pairToFinTwoRingHom (ZMod (p ^ k)))

private lemma zmodPow_finite (p : ℕ) [NeZero p] (k : ℕ) : Finite (ZMod (p ^ k)) := by
  have hp : NeZero (p ^ k) := ⟨pow_ne_zero k (NeZero.ne p)⟩
  exact @Fintype.finite _ (@ZMod.fintype (p ^ k) hp)

local instance instFiniteZModThreePow (k : ℕ) : Finite (ZMod (3 ^ k)) := zmodPow_finite 3 k

local instance instFiniteZModFivePow (k : ℕ) : Finite (ZMod (5 ^ k)) := zmodPow_finite 5 k

/-- `3`-adic producer for `ProjectivePatchingTower` (`\label{prop:ulr-zmod-witnesses}`). -/
def zmodThreePatchingTower : ProjectivePatchingTower
      (fun k ↦ ZMod (3 ^ k) × ZMod (3 ^ k)) (fun k ↦ Fin 2 → ZMod (3 ^ k)) where
  ringTrans k := zmodProdRingTrans 3 k
  trans k := zmodVecAddTrans 3 k
  levelAction n k := if k ≤ n then zmodDiagDiamondAction 3 k else zmodFirstProjAction 3 k
  comm_of_le k n hkn s x := by
    have hk0 : k ≤ n := Nat.le_of_succ_le hkn
    simp only [hkn, hk0, ↓reduceIte]
    funext i
    change zmodPowCastHom 3 k ((if (i : ℕ) = 0 then s.1 else s.2) * x i) =
      (if (i : ℕ) = 0 then zmodPowCastHom 3 k s.1 else zmodPowCastHom 3 k s.2) *
        zmodPowCastHom 3 k (x i)
    split_ifs
    · exact map_mul (zmodPowCastHom 3 k) s.1 (x i)
    · exact map_mul (zmodPowCastHom 3 k) s.2 (x i)

/-- `5`-adic producer for `ProjectivePatchingTower` (`\label{prop:ulr-zmod-witnesses}`). -/
def zmodFivePatchingTower : ProjectivePatchingTower
      (fun k ↦ ZMod (5 ^ k) × ZMod (5 ^ k)) (fun k ↦ Fin 2 → ZMod (5 ^ k)) where
  ringTrans k := zmodProdRingTrans 5 k
  trans k := zmodVecAddTrans 5 k
  levelAction n k := if k ≤ n then zmodDiagDiamondAction 5 k else zmodFirstProjAction 5 k
  comm_of_le k n hkn s x := by
    have hk0 : k ≤ n := Nat.le_of_succ_le hkn
    simp only [hkn, hk0, ↓reduceIte]
    funext i
    change zmodPowCastHom 5 k ((if (i : ℕ) = 0 then s.1 else s.2) * x i) =
      (if (i : ℕ) = 0 then zmodPowCastHom 5 k s.1 else zmodPowCastHom 5 k s.2) *
        zmodPowCastHom 5 k (x i)
    split_ifs
    · exact map_mul (zmodPowCastHom 5 k) s.1 (x i)
    · exact map_mul (zmodPowCastHom 5 k) s.2 (x i)

/-- Non-constant levels for `zmodThreePatchingTower` (`\label{prop:ulr-zmod-witnesses}`). -/
theorem zmodThreePatchingTower_nonconstant_levels :
    zmodThreePatchingTower.levelAction 0 1 ≠ zmodThreePatchingTower.levelAction 2 1 ∧
      zmodThreePatchingTower.patchedAction 1 = zmodDiagDiamondAction 3 1 := by
  constructor
  · intro h
    have heval := congrFun (DFunLike.congr_fun
      (DFunLike.congr_fun h ((0 : ZMod (3 ^ 1)), (1 : ZMod (3 ^ 1))))
      (fun _ : Fin 2 ↦ (1 : ZMod (3 ^ 1)))) 1
    change (0 : ZMod (3 ^ 1)) * 1 = 1 * 1 at heval
    exact absurd heval (by decide)
  · ext s v i
    obtain ⟨n₀, hn₀, hle₀⟩ := Ultrafilter.nonempty_of_mem (f := Filter.hyperfilter ℕ)
      ((zmodThreePatchingTower.eventually_levelAction_eq_patchedAction 1).and
        (eventually_hyperfilter_of_forall_ge (N₀ := 1) fun _ hn ↦ hn))
    rw [← hn₀]
    dsimp only [zmodThreePatchingTower]
    simp only [hle₀, ↓reduceIte]

/-- Non-constant levels for `zmodFivePatchingTower` (`\label{prop:ulr-zmod-witnesses}`). -/
theorem zmodFivePatchingTower_nonconstant_levels :
    zmodFivePatchingTower.levelAction 0 1 ≠ zmodFivePatchingTower.levelAction 2 1 ∧
      zmodFivePatchingTower.patchedAction 1 = zmodDiagDiamondAction 5 1 := by
  constructor
  · intro h
    have heval := congrFun (DFunLike.congr_fun
      (DFunLike.congr_fun h ((0 : ZMod (5 ^ 1)), (1 : ZMod (5 ^ 1))))
      (fun _ : Fin 2 ↦ (1 : ZMod (5 ^ 1)))) 1
    change (0 : ZMod (5 ^ 1)) * 1 = 1 * 1 at heval
    exact absurd heval (by decide)
  · ext s v i
    obtain ⟨n₀, hn₀, hle₀⟩ := Ultrafilter.nonempty_of_mem (f := Filter.hyperfilter ℕ)
      ((zmodFivePatchingTower.eventually_levelAction_eq_patchedAction 1).and
        (eventually_hyperfilter_of_forall_ge (N₀ := 1) fun _ hn ↦ hn))
    rw [← hn₀]
    dsimp only [zmodFivePatchingTower]
    simp only [hle₀, ↓reduceIte]

/-- `3`-adic thread producer for `PatchedInverseLimit` (`\label{prop:ulr-zmod-witnesses}`). -/
def zmodThreeUnitThread :
    @PatchedInverseLimit (fun k ↦ ZMod (3 ^ k)) (fun k ↦ zmodPowCastHom 3 k) :=
  ⟨fun _ ↦ 2, fun k ↦ map_ofNat (zmodPowCastHom 3 k) 2⟩

/-- `5`-adic thread producer for `PatchedInverseLimit` (`\label{prop:ulr-zmod-witnesses}`). -/
def zmodFiveUnitThread : @PatchedInverseLimit (fun k ↦ ZMod (5 ^ k)) (fun k ↦ zmodPowCastHom 5 k) :=
  ⟨fun _ ↦ 3, fun k ↦ map_ofNat (zmodPowCastHom 5 k) 3⟩

/-- `3`-adic inverse-limit projection surjectivity (`\label{prop:ulr-zmod-witnesses}`). -/
theorem zmodThree_proj_surjective (k : ℕ) : Function.Surjective
      (@PatchedInverseLimit.projRingHom (fun m ↦ ZMod (3 ^ m)) _ (fun m ↦ zmodPowCastHom 3 m) k) ∧
    Function.Surjective
      (@PatchedInverseLimit.projAddMonoidHom (fun m ↦ Fin 2 → ZMod (3 ^ m)) _
        zmodThreePatchingTower.trans k) := by
  refine ⟨@PatchedInverseLimit.proj_surjective_of_surjective (fun m ↦ ZMod (3 ^ m))
      (fun m ↦ zmodPowCastHom 3 m) _ (zmodPowCastHom_surjective 3) k, ?_⟩
  apply zmodThreePatchingTower.projAddMonoidHom_surjective
  intro m w
  exact ⟨fun i ↦ Classical.choose (zmodPowCastHom_surjective 3 m (w i)),
    funext fun i ↦ Classical.choose_spec (zmodPowCastHom_surjective 3 m (w i))⟩

/-- `5`-adic inverse-limit projection surjectivity (`\label{prop:ulr-zmod-witnesses}`). -/
theorem zmodFive_proj_surjective (k : ℕ) : Function.Surjective
      (@PatchedInverseLimit.projRingHom (fun m ↦ ZMod (5 ^ m)) _ (fun m ↦ zmodPowCastHom 5 m) k) ∧
    Function.Surjective
      (@PatchedInverseLimit.projAddMonoidHom (fun m ↦ Fin 2 → ZMod (5 ^ m)) _
        zmodFivePatchingTower.trans k) := by
  refine ⟨@PatchedInverseLimit.proj_surjective_of_surjective (fun m ↦ ZMod (5 ^ m))
      (fun m ↦ zmodPowCastHom 5 m) _ (zmodPowCastHom_surjective 5) k, ?_⟩
  apply zmodFivePatchingTower.projAddMonoidHom_surjective
  intro m w
  exact ⟨fun i ↦ Classical.choose (zmodPowCastHom_surjective 5 m (w i)),
    funext fun i ↦ Classical.choose_spec (zmodPowCastHom_surjective 5 m (w i))⟩

/-- Alternating sequence in `ZMod 3` (`\label{thm:ulr-cofinite-counterexample}`). -/
def alternatingZModThree (n : ℕ) : ZMod 3 := if Even n then 1 else 2

/-- Sharpness counterexample 1: no `a : ZMod 3` satisfies
`{n | (if Even n then 1 else 2) = a} ∈ Filter.cofinite`, proving necessity of extending
`Filter.cofinite` to `Filter.hyperfilter ℕ` (see `\label{thm:ulr-cofinite-counterexample}`). -/
theorem cofinite_alternating_fails_limit :
    ¬ ∃ a : ZMod 3, {n : ℕ | (if Even n then (1 : ZMod 3) else 2) = a} ∈ Filter.cofinite := by
  rintro ⟨a, ha⟩
  rw [Nat.cofinite_eq_atTop, Filter.mem_atTop_sets] at ha
  obtain ⟨N, hN⟩ := ha
  have heven : Even (2 * N) := even_two_mul N
  have hodd : ¬ Even (2 * N + 1) := by
    rw [Nat.even_add_one]
    exact fun hne ↦ hne heven
  have h₁ : (if Even (2 * N) then (1 : ZMod 3) else 2) = a := hN (2 * N) (by omega)
  have h₂ : (if Even (2 * N + 1) then (1 : ZMod 3) else 2) = a := hN (2 * N + 1) (by omega)
  simp only [heven, ↓reduceIte] at h₁
  simp only [hodd, ↓reduceIte] at h₂
  exact absurd (h₁.trans h₂.symm) (by decide)

/-- `cofinite_alternating_fails_limit` on `alternatingZModThree`
(see `\label{thm:ulr-cofinite-counterexample}`). -/
theorem cofinite_alternatingZModThree_fails_limit :
    ¬ ∃ a : ZMod 3, {n : ℕ | alternatingZModThree n = a} ∈ Filter.cofinite :=
  cofinite_alternating_fails_limit

/-- `Filter.hyperfilter ℕ` selects a definite limit in `{1, 2} ⊆ ZMod 3` for `alternatingZModThree`
(see `\label{thm:ulr-cofinite-counterexample}`). -/
theorem hyperfilter_alternatingZModThree_limit_dichotomy :
    ultrafilterLimit (Filter.hyperfilter ℕ) alternatingZModThree = 1 ∨
      ultrafilterLimit (Filter.hyperfilter ℕ) alternatingZModThree = 2 := by
  obtain ⟨n₀, hn₀⟩ := ultrafilterLimit_mem_range (Filter.hyperfilter ℕ) alternatingZModThree
  rw [← hn₀]
  unfold alternatingZModThree
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Unbounded integer sequence `n ↦ (n : ℤ)` (`\label{thm:ulr-infinite-carrier-counterexample}`). -/
def natCastIntSeq (n : ℕ) : ℤ := (n : ℤ)

/-- Sharpness counterexample 2: on the infinite carrier `ℤ`, for every `a : ℤ`,
`{n : ℕ | (n : ℤ) = a} ∉ Filter.hyperfilter ℕ`, proving necessity of passing to finite Artinian
quotients at each depth before taking the projective limit
(see `\label{thm:ulr-infinite-carrier-counterexample}`). -/
theorem infinite_carrier_no_hyperfilter_point_limit (a : ℤ) :
    {n : ℕ | (n : ℤ) = a} ∉ Filter.hyperfilter ℕ := by
  apply Filter.notMem_hyperfilter_of_finite
  apply Set.Subsingleton.finite
  intro n₁ hn₁ n₂ hn₂
  exact Nat.cast_injective (hn₁.trans hn₂.symm)

/-- Pushforward form of `infinite_carrier_no_hyperfilter_point_limit`
(see `\label{thm:ulr-infinite-carrier-counterexample}`). -/
theorem infinite_carrier_map_ne_pure (a : ℤ) : (Filter.hyperfilter ℕ).map natCastIntSeq ≠ pure a :=
  fun h ↦ infinite_carrier_no_hyperfilter_point_limit a
    ((map_eq_pure_iff_eventually_eq (Filter.hyperfilter ℕ) natCastIntSeq a).mp h)

end ArithmeticWitnesses

end NumberTheory.GaloisRepresentations.PatchedModuleFlatness.UltrafilterLimitRing

end
