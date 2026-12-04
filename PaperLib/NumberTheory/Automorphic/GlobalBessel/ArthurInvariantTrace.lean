module

public import Mathlib.GroupTheory.ClassEquation
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Count

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Compact-Quotient Arthur-Selberg Invariant Trace Formula and Congruence Truncation

This module formalizes the geometric and spectral expansions of the compact-quotient Arthur-Selberg
trace formula for anisotropic reductive and unitary groups, together with weighted conjugacy-class
truncation for congruence subgroups $K(N)$, following J. Arthur, *An introduction to the trace
formula*, Clay Math. Proc. 4 (2005), 1-263 (MR2192011, Sections 1-4). All results are proved
unconditionally under standard Lean axioms, with a non-abelian `A₃ ⊴ S₃` ground realization and
drop-one sharpness counterexamples.
-/

public section

namespace PaperLib.NumberTheory.Automorphic.GlobalBessel

open Filter MeasureTheory
open scoped BigOperators ENNReal NNReal

private lemma integrable_finset_sum_aux {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset ι) (f : ι → α → ℂ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_aux {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset ι) (f : ι → α → ℂ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have hft : ∀ i ∈ t, Integrable (f i) μ := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [show (fun x ↦ ∑ i ∈ insert a t, f i x) = fun x ↦ f a x + ∑ i ∈ t, f i x from
          funext fun x ↦ Finset.sum_insert ha, Finset.sum_insert ha,
      integral_add (hf a (Finset.mem_insert_self a t)) (integrable_finset_sum_aux μ t f hft),
      ih hft]

/-! ### 1. Centralizer Quotients, Conjugation Orbits, and Conjugation Hulls -/

section CentralizerQuotients

/-- Right-coset quotient `G_γ \ G` of `G` by left multiplication of `Subgroup.centralizer {γ}`. -/
abbrev CentralizerQuotient (G : Type*) [Group G] (γ : G) : Type _ :=
  Quotient (MulAction.orbitRel (Subgroup.centralizer ({γ} : Set G)) G)

variable {G : Type*} [Group G]

/-- Canonical quotient projection `G → G_γ \ G`. -/
@[expose] def centralizerQuotientMk (γ g : G) : CentralizerQuotient G γ := Quotient.mk'' g

/-- Canonical conjugation-orbit map `G_γ \ G → G`, sending `G_γ g` to `g⁻¹ * γ * g`. -/
@[expose] def conjOrbitMap (γ : G) : CentralizerQuotient G γ → G :=
  Quotient.lift (fun g : G ↦ g⁻¹ * γ * g) <| by
    intro g₁ g₂ ⟨⟨h, hh⟩, hrel⟩; subst hrel
    have hcomm : γ * h = h * γ := Subgroup.mem_centralizer_iff.mp hh γ rfl
    change (h * g₂)⁻¹ * γ * (h * g₂) = g₂⁻¹ * γ * g₂
    calc (h * g₂)⁻¹ * γ * (h * g₂) = g₂⁻¹ * (h⁻¹ * (γ * h)) * g₂ := by group
      _ = g₂⁻¹ * (h⁻¹ * (h * γ)) * g₂ := by rw [hcomm]
      _ = g₂⁻¹ * γ * g₂ := by group

/-- Pointwise evaluation of `conjOrbitMap` on a coset representative. -/
@[simp] theorem conjOrbitMap_mk (γ g : G) :
    conjOrbitMap γ (centralizerQuotientMk γ g) = g⁻¹ * γ * g := rfl

/-- `conjOrbitMap γ : G_γ \ G → G` is injective. -/
theorem conjOrbitMap_injective (γ : G) : Function.Injective (conjOrbitMap γ) := by
  intro q₁ q₂ hq
  refine Quotient.inductionOn₂ q₁ q₂ (fun g₁ g₂ h ↦ Quotient.sound ?_) hq
  change g₁⁻¹ * γ * g₁ = g₂⁻¹ * γ * g₂ at h
  have hmem : g₁ * g₂⁻¹ ∈ Subgroup.centralizer ({γ} : Set G) := by
    rw [Subgroup.mem_centralizer_iff]; intro x hx; rw [Set.mem_singleton_iff.mp hx]
    calc γ * (g₁ * g₂⁻¹) = g₁ * (g₁⁻¹ * γ * g₁) * g₂⁻¹ := by group
      _ = g₁ * (g₂⁻¹ * γ * g₂) * g₂⁻¹ := by rw [h]
      _ = g₁ * g₂⁻¹ * γ := by group
  exact ⟨⟨g₁ * g₂⁻¹, hmem⟩, by change (g₁ * g₂⁻¹) * g₂ = g₁; group⟩

/-- The range of `conjOrbitMap γ` is `{x | ∃ g, g⁻¹ * γ * g = x}`. -/
theorem range_conjOrbitMap (γ : G) :
    Set.range (conjOrbitMap γ) = {x : G | ∃ g : G, g⁻¹ * γ * g = x} :=
  Set.ext fun _ ↦ ⟨fun ⟨q, hq⟩ ↦ Quotient.inductionOn q (fun g hg ↦ ⟨g, hg⟩) hq,
    fun ⟨g, hg⟩ ↦ ⟨centralizerQuotientMk γ g, hg⟩⟩

/-- For a central element `γ ∈ Subgroup.center G`, `conjOrbitMap γ` is identically `γ`. -/
theorem conjOrbitMap_eq_const_of_mem_center {γ : G} (hγ : γ ∈ Subgroup.center G)
    (q : CentralizerQuotient G γ) : conjOrbitMap γ q = γ :=
  Quotient.inductionOn q fun g ↦ by
    change g⁻¹ * γ * g = γ
    rw [mul_assoc, ← (Subgroup.mem_center_iff.mp hγ) g]; group

/-- At the identity `1 : G`, `conjOrbitMap 1` is identically `1`. -/
@[simp] theorem conjOrbitMap_one (q : CentralizerQuotient G 1) : conjOrbitMap (1 : G) q = 1 :=
  conjOrbitMap_eq_const_of_mem_center (Subgroup.one_mem _) q

/-- Measurability of `conjOrbitMap γ` on any measurable group. -/
theorem measurable_conjOrbitMap [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] (γ : G) :
    Measurable (conjOrbitMap γ) := by
  rw [measurable_from_quotient]; exact (measurable_inv.mul measurable_const).mul measurable_id

/-- Canonical bijection between `Γ_γ \ Γ` and the `Γ`-conjugacy class of `γ` inside `Γ`. -/
@[expose] noncomputable def centralizerQuotientEquivConjClass {Γ : Type*} [Group Γ] (γ : Γ) :
    CentralizerQuotient Γ γ ≃ {x : Γ // ConjClasses.mk x = ConjClasses.mk γ} :=
  Equiv.ofBijective
    (fun q ↦ ⟨conjOrbitMap γ q, Quotient.inductionOn q (fun δ ↦ by
      change ConjClasses.mk (δ⁻¹ * γ * δ) = ConjClasses.mk γ
      rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_iff]; exact ⟨δ, by group⟩)⟩)
    ⟨fun _ _ h ↦ conjOrbitMap_injective γ (congrArg Subtype.val h), fun ⟨x, hx⟩ ↦ by
      rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_iff] at hx
      rcases hx with ⟨c, hc⟩
      exact ⟨centralizerQuotientMk γ c, Subtype.ext (by
        change c⁻¹ * γ * c = x; rw [← hc]; group)⟩⟩

/-- Underlying group element of `centralizerQuotientEquivConjClass`. -/
@[simp] theorem centralizerQuotientEquivConjClass_apply_coe {Γ : Type*} [Group Γ] (γ : Γ)
    (q : CentralizerQuotient Γ γ) :
    (centralizerQuotientEquivConjClass γ q : Γ) = conjOrbitMap γ q := rfl

/-- Conjugation equivalence `G_γ \ G ≃ G_{h γ h⁻¹} \ G`, `G_γ g ↦ G_{h γ h⁻¹} (h * g)`. -/
@[expose] def conjCentralizerQuotientEquiv (γ h : G) :
    CentralizerQuotient G γ ≃ CentralizerQuotient G (h * γ * h⁻¹) where
  toFun := Quotient.lift (fun g : G ↦ centralizerQuotientMk (h * γ * h⁻¹) (h * g)) <| by
    intro g₁ g₂ ⟨⟨c, hc⟩, hrel⟩; subst hrel; apply Quotient.sound
    have hcomm : γ * c = c * γ := Subgroup.mem_centralizer_iff.mp hc γ rfl
    refine ⟨⟨h * c * h⁻¹, ?_⟩, by change (h * c * h⁻¹) * (h * g₂) = h * (c * g₂); group⟩
    rw [Subgroup.mem_centralizer_iff]; intro x hx; rw [Set.mem_singleton_iff.mp hx]
    calc h * γ * h⁻¹ * (h * c * h⁻¹) = h * (γ * c) * h⁻¹ := by group
      _ = h * (c * γ) * h⁻¹ := by rw [hcomm]
      _ = h * c * h⁻¹ * (h * γ * h⁻¹) := by group
  invFun := Quotient.lift (fun g : G ↦ centralizerQuotientMk γ (h⁻¹ * g)) <| by
    intro g₁ g₂ ⟨⟨c, hc⟩, hrel⟩; subst hrel; apply Quotient.sound
    have hcomm := Subgroup.mem_centralizer_iff.mp hc (h * γ * h⁻¹) rfl
    refine ⟨⟨h⁻¹ * c * h, ?_⟩, by change (h⁻¹ * c * h) * (h⁻¹ * g₂) = h⁻¹ * (c * g₂); group⟩
    rw [Subgroup.mem_centralizer_iff]; intro x hx; rw [Set.mem_singleton_iff.mp hx]
    calc γ * (h⁻¹ * c * h) = h⁻¹ * (h * γ * h⁻¹ * c) * h := by group
      _ = h⁻¹ * (c * (h * γ * h⁻¹)) * h := by rw [hcomm]
      _ = h⁻¹ * c * h * γ := by group
  left_inv q := Quotient.inductionOn q fun g ↦ by
    change centralizerQuotientMk γ (h⁻¹ * (h * g)) = centralizerQuotientMk γ g; simp
  right_inv q := Quotient.inductionOn q fun g ↦ by
    change centralizerQuotientMk (h * γ * h⁻¹) (h * (h⁻¹ * g)) =
      centralizerQuotientMk (h * γ * h⁻¹) g; simp

/-- `conjCentralizerQuotientEquiv` intertwines `conjOrbitMap` identically. -/
@[simp] theorem conjOrbitMap_conjCentralizerQuotientEquiv (γ h : G) (q : CentralizerQuotient G γ) :
    conjOrbitMap (h * γ * h⁻¹) (conjCentralizerQuotientEquiv γ h q) = conjOrbitMap γ q :=
  Quotient.inductionOn q fun g ↦ by
    change (h * g)⁻¹ * (h * γ * h⁻¹) * (h * g) = g⁻¹ * γ * g; group

/-- Right multiplication `G_γ g ↦ G_γ (g * y)` on the centralizer quotient `G_γ \ G`. -/
@[expose] def rightMulCentralizerQuotient (γ y : G) :
    CentralizerQuotient G γ ≃ CentralizerQuotient G γ where
  toFun := Quotient.lift (fun g : G ↦ centralizerQuotientMk γ (g * y)) <| fun _ g₂ ⟨⟨c, hc⟩, h⟩ ↦
    h ▸ Quotient.sound ⟨⟨c, hc⟩, by change c * (g₂ * y) = c * g₂ * y; group⟩
  invFun := Quotient.lift (fun g : G ↦ centralizerQuotientMk γ (g * y⁻¹)) <| fun _ g₂ ⟨⟨c, hc⟩, h⟩ ↦
    h ▸ Quotient.sound ⟨⟨c, hc⟩, by change c * (g₂ * y⁻¹) = c * g₂ * y⁻¹; group⟩
  left_inv q := Quotient.inductionOn q fun g ↦ by
    change centralizerQuotientMk γ (g * y * y⁻¹) = centralizerQuotientMk γ g; simp
  right_inv q := Quotient.inductionOn q fun g ↦ by
    change centralizerQuotientMk γ (g * y⁻¹ * y) = centralizerQuotientMk γ g; simp

/-- Effect of right multiplication on `conjOrbitMap`. -/
@[simp] theorem conjOrbitMap_rightMulCentralizerQuotient (γ y : G) (q : CentralizerQuotient G γ) :
    conjOrbitMap γ (rightMulCentralizerQuotient γ y q) = y⁻¹ * conjOrbitMap γ q * y :=
  Quotient.inductionOn q fun g ↦ by
    change (g * y)⁻¹ * γ * (g * y) = y⁻¹ * (g⁻¹ * γ * g) * y; group

/-- The `G`-conjugation hull `conjHull S = {γ ∈ G | ∃ g ∈ G, g⁻¹ * γ * g ∈ S}`. -/
@[expose] def conjHull (S : Set G) : Set G := {γ : G | ∃ g : G, g⁻¹ * γ * g ∈ S}

/-- Membership characterization of `conjHull S`. -/
theorem mem_conjHull_iff {S : Set G} {γ : G} :
    γ ∈ conjHull S ↔ ∃ g : G, g⁻¹ * γ * g ∈ S := Iff.rfl

/-- Every subset is contained in its conjugation hull. -/
theorem subset_conjHull (S : Set G) : S ⊆ conjHull S := fun _ hγ ↦ ⟨1, by simpa using hγ⟩

/-- Monotonicity of conjugation hulls under subset inclusion. -/
theorem conjHull_mono {S₁ S₂ : Set G} (h : S₁ ⊆ S₂) : conjHull S₁ ⊆ conjHull S₂ :=
  fun _ ⟨g, hg⟩ ↦ ⟨g, h hg⟩

/-- Conjugation invariance of `conjHull S`. -/
theorem mem_conjHull_conj_iff {S : Set G} {γ h : G} :
    h⁻¹ * γ * h ∈ conjHull S ↔ γ ∈ conjHull S :=
  ⟨fun ⟨g, hg⟩ ↦ ⟨h * g, by convert hg using 1; group⟩,
   fun ⟨g, hg⟩ ↦ ⟨h⁻¹ * g, by convert hg using 1; group⟩⟩

/-- For a normal subgroup `K ⊴ G`, its conjugation hull equals `K` itself. -/
theorem conjHull_normal_eq (K : Subgroup G) [hN : K.Normal] :
    conjHull (K : Set G) = (K : Set G) := Set.ext fun γ ↦
  ⟨fun ⟨g, hg⟩ ↦ by
    have h := hN.conj_mem _ hg g; rw [show g * (g⁻¹ * γ * g) * g⁻¹ = γ by group] at h; exact h,
   fun hγ ↦ subset_conjHull (K : Set G) hγ⟩

/-- The identity belongs to the conjugation hull of any subgroup `K ≤ G`. -/
theorem one_mem_conjHull_subgroup (K : Subgroup G) : (1 : G) ∈ conjHull (K : Set G) :=
  subset_conjHull (K : Set G) K.one_mem

/-- The `G`-orbit of `γ` meets `S` if and only if `γ ∈ conjHull S`. -/
theorem exists_conjOrbitMap_mem_iff {S : Set G} {γ : G} :
    (∃ q : CentralizerQuotient G γ, conjOrbitMap γ q ∈ S) ↔ γ ∈ conjHull S :=
  ⟨fun ⟨q, hq⟩ ↦ Quotient.inductionOn q (fun g hg ↦ ⟨g, hg⟩) hq,
   fun ⟨g, hg⟩ ↦ ⟨centralizerQuotientMk γ g, hg⟩⟩

end CentralizerQuotients

/-! ### 2. Orbital Integrals and Support Vanishing -/

section OrbitalIntegrals

variable {G : Type*} [Group G] [MeasurableSpace G]

/-- Orbital integral `𝒪_γ(μOrb, f) = ∫_{G_γ \ G} f(g⁻¹ γ g) dμOrb(g)`. -/
@[expose] noncomputable def orbitalIntegral (γ : G)
    (μOrb : Measure (CentralizerQuotient G γ)) (f : G → ℂ) : ℂ :=
  ∫ q, f (conjOrbitMap γ q) ∂μOrb

/-- The orbital integral of the zero test function vanishes. -/
@[simp] theorem orbitalIntegral_zero (γ : G) (μOrb : Measure (CentralizerQuotient G γ)) :
    orbitalIntegral γ μOrb 0 = 0 := by simp [orbitalIntegral]

/-- Scalar homogeneity of orbital integrals over `ℂ`. -/
@[simp] theorem orbitalIntegral_smul (γ : G) (μOrb : Measure (CentralizerQuotient G γ))
    (c : ℂ) (f : G → ℂ) :
    orbitalIntegral γ μOrb (fun g ↦ c * f g) = c * orbitalIntegral γ μOrb f := by
  simpa [orbitalIntegral, smul_eq_mul] using
    (integral_smul c (fun q ↦ f (conjOrbitMap γ q)) (μ := μOrb))

/-- Additivity of orbital integrals for integrable test functions. -/
theorem orbitalIntegral_add (γ : G) (μOrb : Measure (CentralizerQuotient G γ)) {f₁ f₂ : G → ℂ}
    (hf₁ : Integrable (fun q ↦ f₁ (conjOrbitMap γ q)) μOrb)
    (hf₂ : Integrable (fun q ↦ f₂ (conjOrbitMap γ q)) μOrb) :
    orbitalIntegral γ μOrb (fun g ↦ f₁ g + f₂ g) =
      orbitalIntegral γ μOrb f₁ + orbitalIntegral γ μOrb f₂ := integral_add hf₁ hf₂

/-- Subtraction law for orbital integrals of integrable test functions. -/
theorem orbitalIntegral_sub (γ : G) (μOrb : Measure (CentralizerQuotient G γ)) {f₁ f₂ : G → ℂ}
    (hf₁ : Integrable (fun q ↦ f₁ (conjOrbitMap γ q)) μOrb)
    (hf₂ : Integrable (fun q ↦ f₂ (conjOrbitMap γ q)) μOrb) :
    orbitalIntegral γ μOrb (fun g ↦ f₁ g - f₂ g) =
      orbitalIntegral γ μOrb f₁ - orbitalIntegral γ μOrb f₂ := integral_sub hf₁ hf₂

/-- Finite-sum linearity of orbital integrals. -/
theorem orbitalIntegral_finset_sum {ι : Type*} (s : Finset ι) (γ : G)
    (μOrb : Measure (CentralizerQuotient G γ)) (f : ι → G → ℂ)
    (hf : ∀ i ∈ s, Integrable (fun q ↦ f i (conjOrbitMap γ q)) μOrb) :
    orbitalIntegral γ μOrb (fun g ↦ ∑ i ∈ s, f i g) = ∑ i ∈ s, orbitalIntegral γ μOrb (f i) :=
  integral_finset_sum_aux μOrb s (fun i q ↦ f i (conjOrbitMap γ q)) hf

/-- Support vanishing criterion: if `Function.support f ⊆ S` and `γ ∉ conjHull S`, then
`𝒪_γ(f) = 0`. -/
theorem orbitalIntegral_eq_zero_of_not_mem_conjHull {γ : G}
    (μOrb : Measure (CentralizerQuotient G γ)) {S : Set G} {f : G → ℂ}
    (hsupp : Function.support f ⊆ S) (hγ : γ ∉ conjHull S) :
    orbitalIntegral γ μOrb f = 0 := by
  have hzero : ∀ q, f (conjOrbitMap γ q) = 0 := fun q ↦ by
    by_contra hne; exact hγ (exists_conjOrbitMap_mem_iff.mp ⟨q, hsupp hne⟩)
  simp [orbitalIntegral, hzero]

/-- For a normal congruence subgroup `K ⊴ G`, any test function supported in `K` has vanishing
orbital integral at every `γ ∉ K`. -/
theorem orbitalIntegral_eq_zero_of_normal_not_mem {γ : G}
    (μOrb : Measure (CentralizerQuotient G γ)) (K : Subgroup G) [K.Normal] {f : G → ℂ}
    (hsupp : Function.support f ⊆ (K : Set G)) (hγ : γ ∉ K) :
    orbitalIntegral γ μOrb f = 0 :=
  orbitalIntegral_eq_zero_of_not_mem_conjHull μOrb hsupp (by rwa [conjHull_normal_eq K])

/-- Exact evaluation of an orbital integral at a central element `γ ∈ Subgroup.center G`. -/
theorem orbitalIntegral_of_mem_center {γ : G} (hγ : γ ∈ Subgroup.center G)
    (μOrb : Measure (CentralizerQuotient G γ)) (f : G → ℂ) :
    orbitalIntegral γ μOrb f = (μOrb.real Set.univ : ℂ) * f γ := by
  rw [orbitalIntegral, show (fun q ↦ f (conjOrbitMap γ q)) = fun _ ↦ f γ from
    funext fun q ↦ by rw [conjOrbitMap_eq_const_of_mem_center hγ q],
    integral_const, Complex.real_smul]

/-- Exact evaluation of the identity orbital integral `𝒪_1(f)`. -/
@[simp] theorem orbitalIntegral_one (μOrb : Measure (CentralizerQuotient G 1)) (f : G → ℂ) :
    orbitalIntegral (1 : G) μOrb f = (μOrb.real Set.univ : ℂ) * f 1 :=
  orbitalIntegral_of_mem_center (Subgroup.one_mem _) μOrb f

/-- Pointwise-supremum norm bound on an orbital integral over a finite orbital measure. -/
theorem norm_orbitalIntegral_le_mul_measureReal {γ : G}
    (μOrb : Measure (CentralizerQuotient G γ)) [IsFiniteMeasure μOrb] {f : G → ℂ} {M : ℝ}
    (hM : ∀ q : CentralizerQuotient G γ, ‖f (conjOrbitMap γ q)‖ ≤ M) :
    ‖orbitalIntegral γ μOrb f‖ ≤ M * μOrb.real Set.univ := by
  simpa [orbitalIntegral] using
    (norm_integral_le_of_norm_le_const (μ := μOrb) (Filter.Eventually.of_forall hM))

/-- Conjugacy invariance of orbital integrals under pushforward along
`conjCentralizerQuotientEquiv γ h`. -/
theorem orbitalIntegral_conj_eq (γ h : G) (μOrb : Measure (CentralizerQuotient G γ)) (f : G → ℂ)
    (hmeas : AEMeasurable (conjCentralizerQuotientEquiv γ h) μOrb)
    (hf : AEStronglyMeasurable (fun q ↦ f (conjOrbitMap (h * γ * h⁻¹) q))
      (μOrb.map (conjCentralizerQuotientEquiv γ h))) :
    orbitalIntegral (h * γ * h⁻¹) (μOrb.map (conjCentralizerQuotientEquiv γ h)) f =
      orbitalIntegral γ μOrb f := by
  rw [orbitalIntegral, integral_map hmeas hf]; simp [orbitalIntegral]

/-- Invariance of an orbital integral under test-function conjugation `g ↦ f (y⁻¹ * g * y)` when
`μOrb` is right-invariant under `rightMulCentralizerQuotient γ y`. -/
theorem orbitalIntegral_conj_testFun_eq (γ y : G) (μOrb : Measure (CentralizerQuotient G γ))
    (f : G → ℂ) (hmp : MeasurePreserving (rightMulCentralizerQuotient γ y) μOrb μOrb)
    (hf : AEStronglyMeasurable (fun q ↦ f (conjOrbitMap γ q)) μOrb) :
    orbitalIntegral γ μOrb (fun g ↦ f (y⁻¹ * g * y)) = orbitalIntegral γ μOrb f := by
  have hmap := integral_map (φ := rightMulCentralizerQuotient γ y) hmp.measurable.aemeasurable
    (f := fun q ↦ f (conjOrbitMap γ q)) (by rwa [hmp.map_eq])
  rw [hmp.map_eq] at hmap; simpa [orbitalIntegral] using hmap.symm

end OrbitalIntegrals

/-! ### 3. Compact-Quotient Arthur-Selberg Trace Formula -/

section CompactQuotientTrace

/-- Data-only specification of a compact-quotient Arthur-Selberg trace formula setting for a
discrete cocompact lattice `Γ ≤ G`, quotient space `(X, μ)` with lift `lift : X → G`, conjugacy
class representatives, centralizer volumes, orbital measures, and an automorphic spectral basis. -/
@[ext]
structure CompactQuotientTraceSpace (G : Type*) [Group G] [MeasurableSpace G]
    (X : Type*) [MeasurableSpace X] (Θ : Type*) where
  /-- Discrete cocompact lattice `Γ ≤ G`. -/
  lattice : Subgroup G
  /-- Right-invariant quotient measure `μ` on `X ≃ Γ \ G`. -/
  quotMeasure : Measure X
  /-- Fundamental-domain lift `s : X → G`. -/
  lift : X → G
  /-- Representative `γ_c ∈ Γ` chosen for each `Γ`-conjugacy class `c ∈ ConjClasses Γ`. -/
  classRep : ConjClasses lattice → lattice
  /-- Centralizer quotient volume `vol(Γ_{γ_c} \ G_{γ_c}) ∈ ℝ` for each class `c`. -/
  centralizerVol : ConjClasses lattice → ℝ
  /-- Orbital measure on `G_{γ_c} \ G` for each conjugacy class `c`. -/
  orbMeasure : ∀ c : ConjClasses lattice, Measure (CentralizerQuotient G (classRep c : G))
  /-- Automorphic multiplicity `m(π) ∈ ℕ` of each spectral constituent `π ∈ Θ`. -/
  mult : Θ → ℕ
  /-- Active finite-dimensional `K`-fixed block dimension `d(π) ∈ ℕ` for `π ∈ Θ`. -/
  blockDim : Θ → ℕ
  /-- Automorphic spectral basis functions `ψ_{π, j, k} : X → ℂ`. -/
  basis : ∀ π : Θ, Fin (mult π) → Fin (blockDim π) → (X → ℂ)

/-- Canonical alias for `CompactQuotientTraceSpace`. -/
abbrev CompactQuotientTraceDatum (G : Type*) [Group G] [MeasurableSpace G]
    (X : Type*) [MeasurableSpace X] (Θ : Type*) :=
  CompactQuotientTraceSpace G X Θ

/-- Raw left-`Γ`-bi-invariant automorphic kernel `∑' γ : Γ, f (g₁⁻¹ * γ * g₂)` on `G × G`. -/
@[expose] noncomputable def rawAutomorphicKernel {G : Type*} [Group G]
    (Γ : Subgroup G) (f : G → ℂ) (g₁ g₂ : G) : ℂ :=
  ∑' γ : Γ, f (g₁⁻¹ * (γ : G) * g₂)

/-- Left `Γ × Γ`-invariance of `rawAutomorphicKernel`. -/
theorem rawAutomorphicKernel_left_mul {G : Type*} [Group G] (Γ : Subgroup G) (f : G → ℂ)
    (δ₁ δ₂ : Γ) (g₁ g₂ : G) :
    rawAutomorphicKernel Γ f ((δ₁ : G) * g₁) ((δ₂ : G) * g₂) = rawAutomorphicKernel Γ f g₁ g₂ := by
  let e : Γ ≃ Γ :=
    { toFun := fun γ ↦ δ₁ * γ * δ₂⁻¹, invFun := fun γ ↦ δ₁⁻¹ * γ * δ₂
      left_inv := fun γ ↦ by group, right_inv := fun γ ↦ by group }
  rw [rawAutomorphicKernel, rawAutomorphicKernel, ← Equiv.tsum_eq e]
  congr 1; funext γ
  simp only [e, Equiv.coe_fn_mk, Subgroup.coe_mul, Subgroup.coe_inv]; congr 1; group

end CompactQuotientTrace

section CompactQuotientTraceCore

variable {G : Type*} [Group G] [MeasurableSpace G] {X : Type*} [MeasurableSpace X] {Θ : Type*}

/-- Automorphic kernel `K_f(x, y) = ∑' γ : Γ, f ((lift x)⁻¹ * γ * lift y)` on `X × X`. -/
@[expose] noncomputable def automorphicKernel (D : CompactQuotientTraceDatum G X Θ)
    (f : G → ℂ) (x y : X) : ℂ := rawAutomorphicKernel D.lattice f (D.lift x) (D.lift y)

/-- The automorphic kernel of the zero test function vanishes identically. -/
@[simp] theorem automorphicKernel_zero (D : CompactQuotientTraceDatum G X Θ) (x y : X) :
    automorphicKernel D 0 x y = 0 := by simp [automorphicKernel, rawAutomorphicKernel]

/-- Conjugacy-class diagonal kernel contribution for a single `Γ`-conjugacy class `c`. -/
@[expose] noncomputable def conjClassKernel (D : CompactQuotientTraceDatum G X Θ)
    (f : G → ℂ) (c : ConjClasses D.lattice) (x : X) : ℂ :=
  ∑' q : CentralizerQuotient D.lattice (D.classRep c),
    f ((D.lift x)⁻¹ * ((conjOrbitMap (G := D.lattice) (D.classRep c) q : D.lattice) : G) *
      D.lift x)

/-- Canonical unfolding map `(Γ_{γ_c} \ Γ) × X → G_{γ_c} \ G`,
`([δ], x) ↦ G_{γ_c} (δ * lift x)`. -/
@[expose] def unfoldingMap (D : CompactQuotientTraceDatum G X Θ) (c : ConjClasses D.lattice) :
    CentralizerQuotient D.lattice (D.classRep c) × X →
      CentralizerQuotient G (D.classRep c : G) :=
  fun p ↦ Quotient.liftOn p.1
    (fun δ : D.lattice ↦ centralizerQuotientMk (D.classRep c : G) ((δ : G) * D.lift p.2)) <| by
    intro δ₁ δ₂ ⟨⟨h, hh⟩, hrel⟩; subst hrel; apply Quotient.sound
    have hcommΓ := Subgroup.mem_centralizer_iff.mp hh (D.classRep c) rfl
    refine ⟨⟨(h : G), ?_⟩, by
      change (h : G) * ((δ₂ : G) * D.lift p.2) = ((h * δ₂ : D.lattice) : G) * D.lift p.2
      simp [mul_assoc]⟩
    rw [Subgroup.mem_centralizer_iff]; intro y hy; rw [Set.mem_singleton_iff.mp hy]
    exact_mod_cast hcommΓ

/-- Exact intertwining between `conjOrbitMap` and `unfoldingMap`. -/
@[simp] theorem conjOrbitMap_unfoldingMap (D : CompactQuotientTraceDatum G X Θ)
    (c : ConjClasses D.lattice) (q : CentralizerQuotient D.lattice (D.classRep c)) (x : X) :
    conjOrbitMap (D.classRep c : G) (unfoldingMap D c (q, x)) =
      (D.lift x)⁻¹ * ((conjOrbitMap (G := D.lattice) (D.classRep c) q : D.lattice) : G) *
        D.lift x :=
  Quotient.inductionOn q fun δ ↦ by
    change ((δ : G) * D.lift x)⁻¹ * (D.classRep c : G) * ((δ : G) * D.lift x) =
      (D.lift x)⁻¹ * ((δ⁻¹ * D.classRep c * δ : D.lattice) : G) * D.lift x
    push_cast; group

/-- Weil's `f`-independent quotient-measure disintegration predicate: `classRep` selects a
representative for each `Γ`-conjugacy class, centralizer volumes are nonnegative, and summing the
pushforwards of `quotMeasure` along `unfoldingMap D c` equals `vol(c) • orbMeasure c`. -/
@[expose] def HasWeilQuotientMeasure (D : CompactQuotientTraceDatum G X Θ) : Prop :=
  (∀ c : ConjClasses D.lattice, ConjClasses.mk (D.classRep c) = c) ∧
  (∀ c : ConjClasses D.lattice, 0 ≤ D.centralizerVol c) ∧
  (∀ c : ConjClasses D.lattice,
    Measure.sum (fun q ↦ D.quotMeasure.map (fun x ↦ unfoldingMap D c (q, x))) =
      ENNReal.ofReal (D.centralizerVol c) • D.orbMeasure c)

/-- Fubini-Tonelli measurability and integrability regularity for unfolding `f` on `D`. -/
@[expose] def IsGeometricTraceIntegrable (D : CompactQuotientTraceDatum G X Θ) (f : G → ℂ) : Prop :=
  (∀ x : X, Summable (fun γ : D.lattice ↦ f ((D.lift x)⁻¹ * (γ : G) * D.lift x))) ∧
  (∀ c : ConjClasses D.lattice, AEStronglyMeasurable (conjClassKernel D f c) D.quotMeasure) ∧
  ((∑' c : ConjClasses D.lattice, ∫⁻ x, ‖conjClassKernel D f c x‖ₑ ∂D.quotMeasure) ≠ ⊤) ∧
  (∀ (c : ConjClasses D.lattice) (q : CentralizerQuotient D.lattice (D.classRep c)),
    AEMeasurable (fun x ↦ unfoldingMap D c (q, x)) D.quotMeasure) ∧
  (∀ c : ConjClasses D.lattice, AEStronglyMeasurable (fun p ↦ f (conjOrbitMap (D.classRep c : G) p))
      (ENNReal.ofReal (D.centralizerVol c) • D.orbMeasure c)) ∧
  (∀ c : ConjClasses D.lattice, Integrable (fun p ↦ f (conjOrbitMap (D.classRep c : G) p))
      (ENNReal.ofReal (D.centralizerVol c) • D.orbMeasure c)) ∧
  (∀ c : ConjClasses D.lattice,
    (∑' q : CentralizerQuotient D.lattice (D.classRep c),
      ∫⁻ x, ‖f (conjOrbitMap (D.classRep c : G) (unfoldingMap D c (q, x)))‖ₑ ∂D.quotMeasure) ≠ ⊤)

/-- Geometric orbital expansion `I_geom(D, f) = ∑' c, vol(c) * 𝒪_{γ_c}(f)`. -/
@[expose] noncomputable def geometricTrace (D : CompactQuotientTraceDatum G X Θ) (f : G → ℂ) : ℂ :=
  ∑' c : ConjClasses D.lattice,
    (D.centralizerVol c : ℂ) * orbitalIntegral (D.classRep c : G) (D.orbMeasure c) f

/-- The geometric trace of the zero test function is zero. -/
@[simp] theorem geometricTrace_zero (D : CompactQuotientTraceDatum G X Θ) :
    geometricTrace D 0 = 0 := by simp [geometricTrace]

/-- Spectral trace expansion `I_spec(D, M) = ∑' π, m(π) * tr(M_π)`. -/
@[expose] noncomputable def spectralTrace (D : CompactQuotientTraceDatum G X Θ)
    (repMat : ∀ π : Θ, Matrix (Fin (D.blockDim π)) (Fin (D.blockDim π)) ℂ) : ℂ :=
  ∑' π : Θ, (D.mult π : ℂ) * Matrix.trace (repMat π)

/-- The spectral trace of the zero operator family is zero. -/
@[simp] theorem spectralTrace_zero (D : CompactQuotientTraceDatum G X Θ) :
    spectralTrace D (fun _ ↦ 0) = 0 := by simp [spectralTrace]

/-- Spectral kernel contribution of a single automorphic constituent `π ∈ Θ`. -/
@[expose] def spectralKernelTerm (D : CompactQuotientTraceDatum G X Θ)
    (repMat : ∀ π : Θ, Matrix (Fin (D.blockDim π)) (Fin (D.blockDim π)) ℂ) (π : Θ) (x y : X) : ℂ :=
  ∑ j : Fin (D.mult π), ∑ k : Fin (D.blockDim π), ∑ k' : Fin (D.blockDim π),
    repMat π k k' * D.basis π j k x * star (D.basis π j k' y)

/-- Within-block `L²(X, μ)` orthonormality of the automorphic basis `D.basis`. -/
@[expose] def IsOrthonormalAutomorphicBasis (D : CompactQuotientTraceDatum G X Θ) : Prop :=
  ∀ (π : Θ) (j : Fin (D.mult π)) (k k' : Fin (D.blockDim π)),
    Integrable (fun x ↦ D.basis π j k x * star (D.basis π j k' x)) D.quotMeasure ∧
    ∫ x, D.basis π j k x * star (D.basis π j k' x) ∂D.quotMeasure = if k = k' then 1 else 0

/-- Full cross-constituent `L²(X, μ)` orthonormality of the automorphic basis `D.basis`. -/
@[expose] def IsFullOrthonormalAutomorphicBasis (D : CompactQuotientTraceDatum G X Θ) : Prop :=
  (∀ (π₁ π₂ : Θ) (j₁ : Fin (D.mult π₁)) (j₂ : Fin (D.mult π₂))
    (k₁ : Fin (D.blockDim π₁)) (k₂ : Fin (D.blockDim π₂)),
    Integrable (fun x ↦ D.basis π₁ j₁ k₁ x * star (D.basis π₂ j₂ k₂ x)) D.quotMeasure) ∧
  (∀ (π : Θ) (j : Fin (D.mult π)) (k : Fin (D.blockDim π)),
    ∫ x, D.basis π j k x * star (D.basis π j k x) ∂D.quotMeasure = 1) ∧
  (∀ (π₁ π₂ : Θ) (j₁ : Fin (D.mult π₁)) (j₂ : Fin (D.mult π₂))
    (k₁ : Fin (D.blockDim π₁)) (k₂ : Fin (D.blockDim π₂)),
    (⟨π₁, j₁, k₁⟩ : Σ π : Θ, Fin (D.mult π) × Fin (D.blockDim π)) ≠ ⟨π₂, j₂, k₂⟩ →
    ∫ x, D.basis π₁ j₁ k₁ x * star (D.basis π₂ j₂ k₂ x) ∂D.quotMeasure = 0)

/-- Full cross-constituent orthonormality implies within-block orthonormality. -/
theorem IsFullOrthonormalAutomorphicBasis.toBlockOrthonormal
    {D : CompactQuotientTraceDatum G X Θ} (hfull : IsFullOrthonormalAutomorphicBasis D) :
    IsOrthonormalAutomorphicBasis D := fun π j k k' ↦ by
  refine ⟨hfull.1 π π j j k k', ?_⟩
  by_cases hk : k = k'
  · subst hk; simpa using hfull.2.1 π j k
  · simp only [hk, ↓reduceIte]; exact hfull.2.2 π π j j k k' (fun h ↦ hk (by simpa using h))

/-- Pointwise conjugacy-class fiber decomposition of the diagonal automorphic kernel. -/
theorem automorphicKernel_diag_eq_tsum_conjClassKernel
    (D : CompactQuotientTraceDatum G X Θ) (f : G → ℂ) (x : X)
    (hrep : ∀ c : ConjClasses D.lattice, ConjClasses.mk (D.classRep c) = c)
    (hsumm : Summable (fun γ : D.lattice ↦ f ((D.lift x)⁻¹ * (γ : G) * D.lift x))) :
    automorphicKernel D f x x = ∑' c : ConjClasses D.lattice, conjClassKernel D f c x := by
  let eFib : (Σ c : ConjClasses D.lattice, {γ : D.lattice // ConjClasses.mk γ = c}) ≃ D.lattice :=
    Equiv.sigmaFiberEquiv (ConjClasses.mk : D.lattice → ConjClasses D.lattice)
  calc automorphicKernel D f x x
      = ∑' p : Σ c : ConjClasses D.lattice, {γ : D.lattice // ConjClasses.mk γ = c},
          f ((D.lift x)⁻¹ * ((eFib p : D.lattice) : G) * D.lift x) := by
        rw [automorphicKernel, rawAutomorphicKernel, ← Equiv.tsum_eq eFib]
    _ = ∑' c : ConjClasses D.lattice, ∑' γ : {γ : D.lattice // ConjClasses.mk γ = c},
          f ((D.lift x)⁻¹ * ((γ : D.lattice) : G) * D.lift x) := by
        simpa [eFib] using (hsumm.comp_injective eFib.injective).tsum_sigma
    _ = ∑' c : ConjClasses D.lattice, conjClassKernel D f c x := by
        refine congrArg tsum (funext fun c ↦ ?_)
        rw [conjClassKernel, ← Equiv.tsum_eq
          ((centralizerQuotientEquivConjClass (D.classRep c)).trans
            (Equiv.subtypeEquivRight fun _ ↦ by rw [hrep c]))]; rfl

/-- Unfolding the diagonal integral of a single conjugacy-class kernel into
`vol(Γ_{γ_c} \ G_{γ_c}) * 𝒪_{γ_c}(f)` via Weil's quotient-measure disintegration. -/
theorem integral_conjClassKernel_eq_mul_orbitalIntegral
    (D : CompactQuotientTraceDatum G X Θ) (f : G → ℂ) (c : ConjClasses D.lattice)
    [Countable (CentralizerQuotient D.lattice (D.classRep c))]
    (hweil : HasWeilQuotientMeasure D) (hint : IsGeometricTraceIntegrable D f) :
    ∫ x, conjClassKernel D f c x ∂D.quotMeasure =
      (D.centralizerVol c : ℂ) * orbitalIntegral (D.classRep c : G) (D.orbMeasure c) f := by
  have hsumEq := hweil.2.2 c
  let μFam : CentralizerQuotient D.lattice (D.classRep c) →
      Measure (CentralizerQuotient G (D.classRep c : G)) :=
    fun q ↦ D.quotMeasure.map (fun x ↦ unfoldingMap D c (q, x))
  have hmeasEach : ∀ q, AEStronglyMeasurable (fun p ↦ f (conjOrbitMap (D.classRep c : G) p))
      (μFam q) := fun q ↦
    (hint.2.2.2.2.1 c).mono_measure (le_trans (Measure.le_sum μFam q) (le_of_eq hsumEq))
  have hmeasX : ∀ q, AEStronglyMeasurable
      (fun x ↦ f (conjOrbitMap (D.classRep c : G) (unfoldingMap D c (q, x)))) D.quotMeasure :=
    fun q ↦ (hmeasEach q).comp_aemeasurable (hint.2.2.2.1 c q)
  rw [show (fun x ↦ conjClassKernel D f c x) =
        fun x ↦ ∑' q, f (conjOrbitMap (D.classRep c : G) (unfoldingMap D c (q, x))) from
        funext fun x ↦ by simp [conjClassKernel],
    integral_tsum hmeasX (hint.2.2.2.2.2.2 c)]
  have hterm : ∀ q, ∫ x, f (conjOrbitMap (D.classRep c : G) (unfoldingMap D c (q, x)))
      ∂D.quotMeasure = ∫ p, f (conjOrbitMap (D.classRep c : G) p) ∂(μFam q) :=
    fun q ↦ (integral_map (hint.2.2.2.1 c q) (hmeasEach q)).symm
  simp_rw [hterm]
  have hintSum : Integrable (fun p ↦ f (conjOrbitMap (D.classRep c : G) p)) (Measure.sum μFam) := by
    rw [show Measure.sum μFam = ENNReal.ofReal (D.centralizerVol c) • D.orbMeasure c from hsumEq]
    exact hint.2.2.2.2.2.1 c
  rw [← integral_sum_measure hintSum,
    show Measure.sum μFam = ENNReal.ofReal (D.centralizerVol c) • D.orbMeasure c from hsumEq,
    integral_smul_measure, ENNReal.toReal_ofReal (hweil.2.1 c), Complex.real_smul, orbitalIntegral]

/-- **Geometric Expansion of the Compact-Quotient Trace Formula**: integrating the diagonal
automorphic kernel `K_f(x, x)` over `(X, μ)` yields `∑' c, vol(Γ_{γ_c} \ G_{γ_c}) * 𝒪_{γ_c}(f)`. -/
theorem integral_automorphicKernel_eq_geometricTrace
    (D : CompactQuotientTraceDatum G X Θ) (f : G → ℂ)
    [Countable (ConjClasses D.lattice)]
    [∀ c : ConjClasses D.lattice, Countable (CentralizerQuotient D.lattice (D.classRep c))]
    (hweil : HasWeilQuotientMeasure D) (hint : IsGeometricTraceIntegrable D f) :
    ∫ x, automorphicKernel D f x x ∂D.quotMeasure = geometricTrace D f := by
  rw [show (fun x ↦ automorphicKernel D f x x) = fun x ↦ ∑' c, conjClassKernel D f c x from
        funext fun x ↦ automorphicKernel_diag_eq_tsum_conjClassKernel D f x hweil.1 (hint.1 x),
    integral_tsum hint.2.1 hint.2.2.1, geometricTrace]
  exact congrArg tsum (funext fun c ↦
    integral_conjClassKernel_eq_mul_orbitalIntegral D f c hweil hint)

private lemma integrable_spectralKernelTerm_diag (D : CompactQuotientTraceDatum G X Θ)
    (repMat : ∀ π : Θ, Matrix (Fin (D.blockDim π)) (Fin (D.blockDim π)) ℂ)
    (horth : IsOrthonormalAutomorphicBasis D) (π : Θ) :
    Integrable (fun x ↦ spectralKernelTerm D repMat π x x) D.quotMeasure :=
  integrable_finset_sum_aux D.quotMeasure Finset.univ _ fun j _ ↦
    integrable_finset_sum_aux D.quotMeasure Finset.univ _ fun k _ ↦
      integrable_finset_sum_aux D.quotMeasure Finset.univ _ fun k' _ ↦ by
        simpa [mul_assoc] using (horth π j k k').1.const_mul (repMat π k k')

/-- Diagonal integral of a single spectral constituent kernel equals `m(π) * tr(M_π)`. -/
theorem integral_spectralKernelTerm_eq_mul_trace (D : CompactQuotientTraceDatum G X Θ)
    (repMat : ∀ π : Θ, Matrix (Fin (D.blockDim π)) (Fin (D.blockDim π)) ℂ)
    (horth : IsOrthonormalAutomorphicBasis D) (π : Θ) :
    ∫ x, spectralKernelTerm D repMat π x x ∂D.quotMeasure =
      (D.mult π : ℂ) * Matrix.trace (repMat π) := by
  have hintE : ∀ j k k', Integrable (fun x ↦ repMat π k k' * D.basis π j k x *
      star (D.basis π j k' x)) D.quotMeasure := fun j k k' ↦ by
    simpa [mul_assoc] using (horth π j k k').1.const_mul (repMat π k k')
  have hstep : ∀ j : Fin (D.mult π),
      ∫ x, (∑ k, ∑ k', repMat π k k' * D.basis π j k x * star (D.basis π j k' x)) ∂D.quotMeasure =
        Matrix.trace (repMat π) := fun j ↦ by
    rw [integral_finset_sum_aux D.quotMeasure Finset.univ _ fun k _ ↦
      integrable_finset_sum_aux D.quotMeasure Finset.univ _ fun k' _ ↦ hintE j k k']
    have hrow : ∀ k : Fin (D.blockDim π),
        ∫ x, (∑ k', repMat π k k' * D.basis π j k x * star (D.basis π j k' x)) ∂D.quotMeasure =
          repMat π k k := fun k ↦ by
      rw [integral_finset_sum_aux D.quotMeasure Finset.univ _ fun k' _ ↦ hintE j k k']
      have hterm : ∀ k', ∫ x, (repMat π k k' * D.basis π j k x * star (D.basis π j k' x))
          ∂D.quotMeasure = if k' = k then repMat π k k else 0 := fun k' ↦ by
        have hsc := integral_smul (μ := D.quotMeasure) (repMat π k k')
          (fun x ↦ D.basis π j k x * star (D.basis π j k' x))
        simp only [smul_eq_mul, ← mul_assoc] at hsc; rw [hsc, (horth π j k k').2]
        by_cases hk : k' = k <;> simp [hk, Ne.symm]
      simp_rw [hterm]; simp
    simp_rw [hrow]; rfl
  rw [show (fun x ↦ spectralKernelTerm D repMat π x x) =
      fun x ↦ ∑ j, ∑ k, ∑ k', repMat π k k' * D.basis π j k x * star (D.basis π j k' x) from rfl,
    integral_finset_sum_aux D.quotMeasure Finset.univ _ fun j _ ↦
      integrable_finset_sum_aux D.quotMeasure Finset.univ _ fun k _ ↦
        integrable_finset_sum_aux D.quotMeasure Finset.univ _ fun k' _ ↦ hintE j k k']
  simp_rw [hstep]; simp

/-- **Spectral Expansion of the Compact-Quotient Trace Formula**: integrating the Mercer spectral
kernel over the diagonal yields `∑' π, m(π) * tr(M_π)`. -/
theorem integral_spectralKernel_eq_spectralTrace (D : CompactQuotientTraceDatum G X Θ)
    (repMat : ∀ π : Θ, Matrix (Fin (D.blockDim π)) (Fin (D.blockDim π)) ℂ) [Countable Θ]
    (horth : IsOrthonormalAutomorphicBasis D)
    (hlintSpec : (∑' π : Θ, ∫⁻ x, ‖spectralKernelTerm D repMat π x x‖ₑ ∂D.quotMeasure) ≠ ⊤) :
    ∫ x, (∑' π : Θ, spectralKernelTerm D repMat π x x) ∂D.quotMeasure = spectralTrace D repMat := by
  rw [integral_tsum (fun π ↦ (integrable_spectralKernelTerm_diag D repMat horth π).1) hlintSpec,
    spectralTrace]
  exact congrArg tsum (funext fun π ↦ integral_spectralKernelTerm_eq_mul_trace D repMat horth π)

/-- **Arthur-Selberg Invariant Trace Formula for Compact Quotients**: equating the spectral
Mercer expansion and the geometric conjugacy-class unfolding of the diagonal automorphic kernel
yields `∑' π, m(π) * tr(M_π) = ∑' c, vol(Γ_{γ_c} \ G_{γ_c}) * 𝒪_{γ_c}(f)`. -/
theorem arthurSelberg_compact_spectral_eq_geometric (D : CompactQuotientTraceDatum G X Θ)
    (f : G → ℂ) (repMat : ∀ π : Θ, Matrix (Fin (D.blockDim π)) (Fin (D.blockDim π)) ℂ)
    [Countable Θ] [Countable (ConjClasses D.lattice)]
    [∀ c : ConjClasses D.lattice, Countable (CentralizerQuotient D.lattice (D.classRep c))]
    (horth : IsOrthonormalAutomorphicBasis D) (hweil : HasWeilQuotientMeasure D)
    (hint : IsGeometricTraceIntegrable D f)
    (hmercer : ∀ x : X, automorphicKernel D f x x = ∑' π : Θ, spectralKernelTerm D repMat π x x)
    (hlintSpec : (∑' π : Θ, ∫⁻ x, ‖spectralKernelTerm D repMat π x x‖ₑ ∂D.quotMeasure) ≠ ⊤) :
    spectralTrace D repMat = geometricTrace D f := by
  rw [← integral_spectralKernel_eq_spectralTrace D repMat horth hlintSpec,
    show (fun x ↦ ∑' π : Θ, spectralKernelTerm D repMat π x x) =
      fun x ↦ automorphicKernel D f x x from funext fun x ↦ (hmercer x).symm]
  exact integral_automorphicKernel_eq_geometricTrace D f hweil hint

/-- Derivation of the Mercer kernel identity from the finite-rank integral operator equation
`(R(f) ψ_{π,j,k'})(x) = ∫ K_f(x, y) ψ_{π,j,k'}(y) dμ(y) = ∑_k M_π(f)_{k,k'} ψ_{π,j,k}(x)`. -/
theorem automorphicKernel_eq_spectralKernel_of_integralOperator
    (D : CompactQuotientTraceDatum G X Θ) (f : G → ℂ)
    (repMat : ∀ π : Θ, Matrix (Fin (D.blockDim π)) (Fin (D.blockDim π)) ℂ) [Fintype Θ]
    (hfull : IsFullOrthonormalAutomorphicBasis D)
    (hspan : ∀ x : X, ∃ coeff : ∀ π : Θ, Fin (D.mult π) → Fin (D.blockDim π) → ℂ,
      ∀ y : X, automorphicKernel D f x y = ∑ π, ∑ j, ∑ k', coeff π j k' * star (D.basis π j k' y))
    (hop : ∀ (π : Θ) (j : Fin (D.mult π)) (k' : Fin (D.blockDim π)) (x : X),
      ∫ y, automorphicKernel D f x y * D.basis π j k' y ∂D.quotMeasure =
        ∑ k : Fin (D.blockDim π), repMat π k k' * D.basis π j k x) (x y : X) :
    automorphicKernel D f x y = ∑' π : Θ, spectralKernelTerm D repMat π x y := by
  classical
  rcases hspan x with ⟨coeff, hcoeff⟩
  have hcoeffEq : ∀ π₀ j₀ k₀, coeff π₀ j₀ k₀ = ∑ k, repMat π₀ k k₀ * D.basis π₀ j₀ k x := by
    intro π₀ j₀ k₀
    let I := Σ π : Θ, Fin (D.mult π) × Fin (D.blockDim π)
    have hIntEval : ∫ z, automorphicKernel D f x z * D.basis π₀ j₀ k₀ z ∂D.quotMeasure =
        coeff π₀ j₀ k₀ := by
      have hfn : (fun z ↦ automorphicKernel D f x z * D.basis π₀ j₀ k₀ z) =
          fun z ↦ ∑ p : I, coeff p.1 p.2.1 p.2.2 *
            (D.basis π₀ j₀ k₀ z * star (D.basis p.1 p.2.1 p.2.2 z)) := funext fun z ↦ by
        rw [hcoeff z, Fintype.sum_sigma, Finset.sum_mul]
        refine Finset.sum_congr rfl fun π _ ↦ by
          rw [Fintype.sum_prod_type, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k' _ ↦ by ring
      rw [hfn, integral_finset_sum_aux D.quotMeasure Finset.univ _ fun p _ ↦
        (hfull.1 π₀ p.1 j₀ p.2.1 k₀ p.2.2).const_mul _]
      have hterm : ∀ p : I, ∫ z, coeff p.1 p.2.1 p.2.2 *
            (D.basis π₀ j₀ k₀ z * star (D.basis p.1 p.2.1 p.2.2 z)) ∂D.quotMeasure =
          if p = (⟨π₀, j₀, k₀⟩ : I) then coeff π₀ j₀ k₀ else 0 := fun p ↦ by
        have hsc := integral_smul (μ := D.quotMeasure) (coeff p.1 p.2.1 p.2.2)
          (fun z ↦ D.basis π₀ j₀ k₀ z * star (D.basis p.1 p.2.1 p.2.2 z))
        simp only [smul_eq_mul] at hsc; rw [hsc]
        by_cases hp : p = (⟨π₀, j₀, k₀⟩ : I)
        · subst hp; rw [hfull.2.1 π₀ j₀ k₀]; simp
        · rw [hfull.2.2 π₀ p.1 j₀ p.2.1 k₀ p.2.2 (Ne.symm hp)]; simp [hp]
      simp_rw [hterm]; simp
    rw [← hIntEval, hop π₀ j₀ k₀ x]
  rw [tsum_fintype, hcoeff y]
  refine Finset.sum_congr rfl fun π _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hswap : (∑ k', coeff π j k' * star (D.basis π j k' y)) =
      ∑ k', ∑ k, repMat π k k' * D.basis π j k x * star (D.basis π j k' y) :=
    Finset.sum_congr rfl fun k' _ ↦ by rw [hcoeffEq π j k', Finset.sum_mul]
  rw [hswap, Finset.sum_comm]

/-- Finite-spectrum Arthur-Selberg trace formula directly from the integral operator action
`(R(f) ψ)(x) = ∫ K_f(x, y) ψ(y) dμ(y)`. -/
theorem arthurSelberg_compact_of_integralOperator (D : CompactQuotientTraceDatum G X Θ)
    (f : G → ℂ) (repMat : ∀ π : Θ, Matrix (Fin (D.blockDim π)) (Fin (D.blockDim π)) ℂ)
    [Fintype Θ] [Countable (ConjClasses D.lattice)]
    [∀ c : ConjClasses D.lattice, Countable (CentralizerQuotient D.lattice (D.classRep c))]
    (hfull : IsFullOrthonormalAutomorphicBasis D) (hweil : HasWeilQuotientMeasure D)
    (hint : IsGeometricTraceIntegrable D f)
    (hspan : ∀ x : X, ∃ coeff : ∀ π : Θ, Fin (D.mult π) → Fin (D.blockDim π) → ℂ,
      ∀ y : X, automorphicKernel D f x y = ∑ π, ∑ j, ∑ k', coeff π j k' * star (D.basis π j k' y))
    (hop : ∀ (π : Θ) (j : Fin (D.mult π)) (k' : Fin (D.blockDim π)) (x : X),
      ∫ y, automorphicKernel D f x y * D.basis π j k' y ∂D.quotMeasure =
        ∑ k : Fin (D.blockDim π), repMat π k k' * D.basis π j k x) :
    spectralTrace D repMat = geometricTrace D f := by
  refine arthurSelberg_compact_spectral_eq_geometric D f repMat hfull.toBlockOrthonormal hweil hint
    (fun x ↦ automorphicKernel_eq_spectralKernel_of_integralOperator D f repMat hfull hspan hop x x)
    ?_
  rw [tsum_fintype, ne_eq, ENNReal.sum_eq_top]; push Not
  exact fun π _ ↦ (integrable_spectralKernelTerm_diag D repMat hfull.toBlockOrthonormal π).2.ne

end CompactQuotientTraceCore

/-! ### 4. Weighted Conjugacy-Class Truncation for Congruence Subgroups `K(N)` -/

section CongruenceTruncation

variable {G : Type*} [Group G] [MeasurableSpace G] {X : Type*} [MeasurableSpace X] {Θ : Type*}

/-- Reduction of the geometric trace to a finite active conjugacy-class set `F` when
`Function.support f ⊆ K` and every class outside `F` misses `conjHull K`. -/
theorem geometricTrace_eq_finset_sum_of_support_subset
    (D : CompactQuotientTraceDatum G X Θ) (K : Subgroup G) (f : G → ℂ)
    (F : Finset (ConjClasses D.lattice)) (hsupp : Function.support f ⊆ (K : Set G))
    (hexhaust : ∀ c : ConjClasses D.lattice, c ∉ F → (D.classRep c : G) ∉ conjHull (K : Set G)) :
    geometricTrace D f = ∑ c ∈ F,
      (D.centralizerVol c : ℂ) * orbitalIntegral (D.classRep c : G) (D.orbMeasure c) f :=
  tsum_eq_sum fun c hc ↦ by
    rw [orbitalIntegral_eq_zero_of_not_mem_conjHull (D.orbMeasure c) hsupp (hexhaust c hc),
      mul_zero]

/-- Separation of central/main classes `Z ⊆ F` from active non-central classes in `F \ Z`
meeting `conjHull K`. -/
theorem geometricTrace_sub_central_eq_active_sum (D : CompactQuotientTraceDatum G X Θ)
    (K : Subgroup G) (f : G → ℂ) [DecidableEq (ConjClasses D.lattice)]
    [DecidablePred (fun c : ConjClasses D.lattice ↦ (D.classRep c : G) ∈ conjHull (K : Set G))]
    (F Z : Finset (ConjClasses D.lattice)) (hZF : Z ⊆ F)
    (hsupp : Function.support f ⊆ (K : Set G))
    (hexhaust : ∀ c : ConjClasses D.lattice, c ∉ F → (D.classRep c : G) ∉ conjHull (K : Set G)) :
    geometricTrace D f -
      ∑ c ∈ Z, (D.centralizerVol c : ℂ) * orbitalIntegral (D.classRep c : G) (D.orbMeasure c) f =
      ∑ c ∈ (F \ Z).filter (fun c ↦ (D.classRep c : G) ∈ conjHull (K : Set G)),
        (D.centralizerVol c : ℂ) * orbitalIntegral (D.classRep c : G) (D.orbMeasure c) f := by
  rw [geometricTrace_eq_finset_sum_of_support_subset D K f F hsupp hexhaust]
  have hsplit : ∑ c ∈ F, (D.centralizerVol c : ℂ) * orbitalIntegral (D.classRep c : G)
        (D.orbMeasure c) f = (∑ c ∈ Z, (D.centralizerVol c : ℂ) * orbitalIntegral (D.classRep c : G)
        (D.orbMeasure c) f) + ∑ c ∈ F \ Z, (D.centralizerVol c : ℂ) *
        orbitalIntegral (D.classRep c : G) (D.orbMeasure c) f := by
    rw [← Finset.sum_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hZF]
  rw [hsplit, add_sub_cancel_left]; symm; refine Finset.sum_filter_of_ne fun c _ hne ↦ ?_
  by_contra hnot
  exact hne (by
    rw [orbitalIntegral_eq_zero_of_not_mem_conjHull (D.orbMeasure c) hsupp hnot, mul_zero])

/-- **Weighted Congruence-Subgroup Conjugacy-Class Truncation Bound**: for any test function `f`
supported in a congruence subgroup `K ≤ G` whose active classes lie in `F` with main subset
`Z ⊆ F`, the non-central geometric tail is bounded by the centralizer-volume weighted sum of
orbital bounds over classes in `F \ Z` meeting `conjHull K`. -/
theorem congruence_orbital_truncation_bound (D : CompactQuotientTraceDatum G X Θ)
    (K : Subgroup G) (f : G → ℂ) [DecidableEq (ConjClasses D.lattice)]
    [DecidablePred (fun c : ConjClasses D.lattice ↦ (D.classRep c : G) ∈ conjHull (K : Set G))]
    (F Z : Finset (ConjClasses D.lattice)) (B : ConjClasses D.lattice → ℝ)
    (hZF : Z ⊆ F) (hvol : ∀ c ∈ F \ Z, 0 ≤ D.centralizerVol c)
    (hsupp : Function.support f ⊆ (K : Set G))
    (hexhaust : ∀ c : ConjClasses D.lattice, c ∉ F → (D.classRep c : G) ∉ conjHull (K : Set G))
    (hbound : ∀ c ∈ F \ Z, (D.classRep c : G) ∈ conjHull (K : Set G) →
      ‖orbitalIntegral (D.classRep c : G) (D.orbMeasure c) f‖ ≤ B c) :
    ‖geometricTrace D f -
      ∑ c ∈ Z, (D.centralizerVol c : ℂ) * orbitalIntegral (D.classRep c : G) (D.orbMeasure c) f‖ ≤
      ∑ c ∈ (F \ Z).filter (fun c ↦ (D.classRep c : G) ∈ conjHull (K : Set G)),
        D.centralizerVol c * B c := by
  rw [geometricTrace_sub_central_eq_active_sum D K f F Z hZF hsupp hexhaust]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c hc ↦ ?_)
  rw [Finset.mem_filter] at hc
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hvol c hc.1)]
  exact mul_le_mul_of_nonneg_left (hbound c hc.1 hc.2) (hvol c hc.1)

/-- Spectral-side congruence truncation bound combining the trace formula and
`congruence_orbital_truncation_bound`. -/
theorem congruence_orbital_truncation_bound_spectral (D : CompactQuotientTraceDatum G X Θ)
    (K : Subgroup G) (f : G → ℂ)
    (repMat : ∀ π : Θ, Matrix (Fin (D.blockDim π)) (Fin (D.blockDim π)) ℂ)
    [DecidableEq (ConjClasses D.lattice)]
    [DecidablePred (fun c : ConjClasses D.lattice ↦ (D.classRep c : G) ∈ conjHull (K : Set G))]
    (F Z : Finset (ConjClasses D.lattice)) (B : ConjClasses D.lattice → ℝ)
    (htrace : spectralTrace D repMat = geometricTrace D f) (hZF : Z ⊆ F)
    (hvol : ∀ c ∈ F \ Z, 0 ≤ D.centralizerVol c) (hsupp : Function.support f ⊆ (K : Set G))
    (hexhaust : ∀ c : ConjClasses D.lattice, c ∉ F → (D.classRep c : G) ∉ conjHull (K : Set G))
    (hbound : ∀ c ∈ F \ Z, (D.classRep c : G) ∈ conjHull (K : Set G) →
      ‖orbitalIntegral (D.classRep c : G) (D.orbMeasure c) f‖ ≤ B c) :
    ‖spectralTrace D repMat -
      ∑ c ∈ Z, (D.centralizerVol c : ℂ) * orbitalIntegral (D.classRep c : G) (D.orbMeasure c) f‖ ≤
      ∑ c ∈ (F \ Z).filter (fun c ↦ (D.classRep c : G) ∈ conjHull (K : Set G)),
        D.centralizerVol c * B c :=
  htrace ▸ congruence_orbital_truncation_bound D K f F Z B hZF hvol hsupp hexhaust hbound

/-- Uniform orbital-bound specialization of `congruence_orbital_truncation_bound`. -/
theorem congruence_orbital_truncation_uniform_bound (D : CompactQuotientTraceDatum G X Θ)
    (K : Subgroup G) (f : G → ℂ) [DecidableEq (ConjClasses D.lattice)]
    [DecidablePred (fun c : ConjClasses D.lattice ↦ (D.classRep c : G) ∈ conjHull (K : Set G))]
    (F Z : Finset (ConjClasses D.lattice)) (M : ℝ) (hZF : Z ⊆ F)
    (hvol : ∀ c ∈ F \ Z, 0 ≤ D.centralizerVol c) (hsupp : Function.support f ⊆ (K : Set G))
    (hexhaust : ∀ c : ConjClasses D.lattice, c ∉ F → (D.classRep c : G) ∉ conjHull (K : Set G))
    (hbound : ∀ c ∈ F \ Z, (D.classRep c : G) ∈ conjHull (K : Set G) →
      ‖orbitalIntegral (D.classRep c : G) (D.orbMeasure c) f‖ ≤ M) :
    ‖geometricTrace D f -
      ∑ c ∈ Z, (D.centralizerVol c : ℂ) * orbitalIntegral (D.classRep c : G) (D.orbMeasure c) f‖ ≤
      M * ∑ c ∈ (F \ Z).filter (fun c ↦ (D.classRep c : G) ∈ conjHull (K : Set G)),
        D.centralizerVol c := by
  simpa [Finset.mul_sum, mul_comm] using
    congruence_orbital_truncation_bound D K f F Z (fun _ ↦ M) hZF hvol hsupp hexhaust hbound

/-- Normal congruence subgroup specialization where `conjHull K = K`. -/
theorem congruence_orbital_truncation_normal_bound (D : CompactQuotientTraceDatum G X Θ)
    (K : Subgroup G) [K.Normal] (f : G → ℂ) [DecidableEq (ConjClasses D.lattice)]
    [DecidablePred (fun c : ConjClasses D.lattice ↦ (D.classRep c : G) ∈ K)]
    (F Z : Finset (ConjClasses D.lattice)) (B : ConjClasses D.lattice → ℝ)
    (hZF : Z ⊆ F) (hvol : ∀ c ∈ F \ Z, 0 ≤ D.centralizerVol c)
    (hsupp : Function.support f ⊆ (K : Set G))
    (hexhaust : ∀ c : ConjClasses D.lattice, c ∉ F → (D.classRep c : G) ∉ K)
    (hbound : ∀ c ∈ F \ Z, (D.classRep c : G) ∈ K →
      ‖orbitalIntegral (D.classRep c : G) (D.orbMeasure c) f‖ ≤ B c) :
    ‖geometricTrace D f -
      ∑ c ∈ Z, (D.centralizerVol c : ℂ) * orbitalIntegral (D.classRep c : G) (D.orbMeasure c) f‖ ≤
      ∑ c ∈ (F \ Z).filter (fun c ↦ (D.classRep c : G) ∈ K), D.centralizerVol c * B c := by
  classical
  have h := congruence_orbital_truncation_bound D K f F Z B hZF hvol hsupp
    (fun c hc ↦ by rw [conjHull_normal_eq K]; exact hexhaust c hc)
    (fun c hc hmem ↦ hbound c hc (by rwa [conjHull_normal_eq K] at hmem))
  have hfilt : ((F \ Z).filter (fun c ↦ (D.classRep c : G) ∈ conjHull (K : Set G))) =
      (F \ Z).filter (fun c ↦ (D.classRep c : G) ∈ K) := by ext c; simp [conjHull_normal_eq K]
  rwa [hfilt] at h

/-- Exact identity-term isolation for a neat congruence subgroup `K ≤ G` whose conjugation hull
meets `D.lattice` only at `1`. -/
theorem congruence_identity_isolation_of_neat (D : CompactQuotientTraceDatum G X Θ)
    (K : Subgroup G) (f : G → ℂ)
    (hrep : ∀ c : ConjClasses D.lattice, ConjClasses.mk (D.classRep c) = c)
    (hsupp : Function.support f ⊆ (K : Set G))
    (hneat : ∀ γ : D.lattice, (γ : G) ∈ conjHull (K : Set G) → γ = 1) :
    geometricTrace D f =
      (D.centralizerVol (ConjClasses.mk (1 : D.lattice)) : ℂ) *
        ((D.orbMeasure (ConjClasses.mk (1 : D.lattice))).real Set.univ : ℂ) * f 1 := by
  have htsum : geometricTrace D f = (D.centralizerVol (ConjClasses.mk (1 : D.lattice)) : ℂ) *
      orbitalIntegral (D.classRep (ConjClasses.mk (1 : D.lattice)) : G)
        (D.orbMeasure (ConjClasses.mk (1 : D.lattice))) f :=
    tsum_eq_single (ConjClasses.mk (1 : D.lattice)) fun c hc ↦ by
      rw [orbitalIntegral_eq_zero_of_not_mem_conjHull (D.orbMeasure c) hsupp
        (fun hmem ↦ hc (by rw [← hrep c, hneat (D.classRep c) hmem])), mul_zero]
  have hrep1 : D.classRep (ConjClasses.mk (1 : D.lattice)) = 1 :=
    isConj_one_right.mp (ConjClasses.mk_eq_mk_iff_isConj.mp (hrep (ConjClasses.mk 1))).symm
  have hcent : (D.classRep (ConjClasses.mk (1 : D.lattice)) : G) ∈ Subgroup.center G :=
    by rw [hrep1]; exact Subgroup.one_mem _
  rw [htsum, orbitalIntegral_of_mem_center hcent, mul_assoc]
  congr 1; congr 1; exact congrArg f (by rw [hrep1]; rfl)

/-- Eventual exact central isolation along a congruence tower `K : ℕ → Subgroup G` separating
every non-central class in `F \ Z`. -/
theorem congruence_tower_eventually_isolated (D : CompactQuotientTraceDatum G X Θ)
    (K : ℕ → Subgroup G) [DecidableEq (ConjClasses D.lattice)]
    (F Z : Finset (ConjClasses D.lattice)) (hZF : Z ⊆ F)
    (hexhaust : ∀ N : ℕ, ∀ c : ConjClasses D.lattice, c ∉ F →
      (D.classRep c : G) ∉ conjHull (K N : Set G))
    (hsep : ∀ c ∈ F \ Z, ∃ N₀ : ℕ, ∀ N ≥ N₀, (D.classRep c : G) ∉ conjHull (K N : Set G)) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ f : G → ℂ, Function.support f ⊆ (K N : Set G) →
      geometricTrace D f =
        ∑ c ∈ Z, (D.centralizerVol c : ℂ) *
          orbitalIntegral (D.classRep c : G) (D.orbMeasure c) f := by
  classical
  choose Nof hNof using hsep
  refine ⟨(F \ Z).attach.sup (fun c ↦ Nof c.1 c.2), fun N hN f hsupp ↦ ?_⟩
  have hsub := geometricTrace_sub_central_eq_active_sum D (K N) f F Z hZF hsupp (hexhaust N)
  have hempty : ((F \ Z).filter (fun c ↦ (D.classRep c : G) ∈ conjHull (K N : Set G))) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun c hc ↦ hNof c hc N (le_trans (Finset.le_sup
      (f := fun x : {x // x ∈ F \ Z} ↦ Nof x.1 x.2) (Finset.mem_attach _ ⟨c, hc⟩)) hN)
  rw [hempty, Finset.sum_empty, sub_eq_zero] at hsub; exact hsub

end CongruenceTruncation

/-! ### 5. Non-Abelian `A₃ ⊴ S₃` Realization and Drop-One Sharpness Counterexamples -/

section RealizationAndSharpness

/-- Alternating subgroup `A₃ = ker(sign) ⊴ S₃`. -/
@[expose] def s3AlternatingSubgroup : Subgroup (Equiv.Perm (Fin 3)) := Equiv.Perm.sign.ker

private lemma s3Alternating_comm (a b : s3AlternatingSubgroup) : a * b = b * a := by
  rcases a with ⟨x, hx⟩; rcases b with ⟨y, hy⟩; apply Subtype.ext
  change Equiv.Perm.sign x = 1 at hx; change Equiv.Perm.sign y = 1 at hy
  change x * y = y * x; revert x y hx hy; decide

private def s3Lift (x : Fin 2) : Equiv.Perm (Fin 3) :=
  if x = 0 then 1 else Equiv.swap (0 : Fin 3) 1

private noncomputable def s3HalfCountMeasure : Measure (Fin 2) := (1 / 2 : ENNReal) • Measure.count

private lemma s3HalfCountMeasure_isFinite : IsFiniteMeasure s3HalfCountMeasure := ⟨by
  change ((1 / 2 : ENNReal) * Measure.count (Set.univ : Set (Fin 2))) < ⊤
  rw [Measure.count_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
  exact ENNReal.mul_lt_top (by norm_num) (by simp)⟩

private def s3Basis (π : Fin 2) (_ : Fin 1) (_ : Fin 1) (x : Fin 2) : ℂ :=
  if π = 0 then 1 else if x = 0 then 1 else -1

/-- Canonical conjugacy-class representative `ConjClasses A₃ → A₃` (inverse to `ConjClasses.mk`
since `A₃` is abelian). -/
@[expose] def s3ClassRep : ConjClasses s3AlternatingSubgroup → s3AlternatingSubgroup :=
  Quotient.lift id fun a b hab ↦ by
    rcases isConj_iff.mp hab with ⟨c, rfl⟩; change a = c * a * c⁻¹
    calc a = a * c * c⁻¹ := by group
      _ = c * a * c⁻¹ := by rw [s3Alternating_comm a c]

/-- Evaluating `s3ClassRep` on `ConjClasses.mk γ` returns `γ`. -/
@[simp] theorem s3ClassRep_mk (γ : s3AlternatingSubgroup) : s3ClassRep (ConjClasses.mk γ) = γ := rfl

private lemma s3ClassRep_mk_inv (c : ConjClasses s3AlternatingSubgroup) :
    ConjClasses.mk (s3ClassRep c) = c := Quotient.inductionOn c fun _ ↦ rfl

/-- Concrete non-abelian compact-quotient trace datum on `A₃ ⊴ S₃` with quotient `X = Fin 2`,
probability measure `(1/2) • Measure.count`, distinct centralizer volumes (`1` at `1`, `1/2` at
3-cycles), and orthonormal character basis on `Fin 2`. -/
@[expose] noncomputable def s3AlternatingTraceDatum :
    @CompactQuotientTraceDatum (Equiv.Perm (Fin 3)) _ ⊤ (Fin 2) _ (Fin 2) :=
  let _ : MeasurableSpace (Equiv.Perm (Fin 3)) := ⊤
  { lattice := s3AlternatingSubgroup, quotMeasure := (1 / 2 : ENNReal) • Measure.count
    lift := fun x ↦ if x = 0 then 1 else Equiv.swap (0 : Fin 3) 1, classRep := s3ClassRep
    centralizerVol := fun c ↦ if s3ClassRep c = 1 then 1 else 1 / 2
    orbMeasure := fun _ ↦ Measure.count, mult := fun _ ↦ 1, blockDim := fun _ ↦ 1
    basis := fun π _ _ x ↦ if π = 0 then 1 else if x = 0 then 1 else -1 }

/-- Spectral `1 × 1` representation matrix `M_π(f)` for `π ∈ Fin 2` (trivial and sign characters)
on `S₃`. -/
@[expose] noncomputable def s3RepMat (f : Equiv.Perm (Fin 3) → ℂ) (π : Fin 2) :
    Matrix (Fin 1) (Fin 1) ℂ :=
  Matrix.of fun _ _ ↦
    if π = 0 then (1 / 2 : ℂ) * ∑ g : Equiv.Perm (Fin 3), f g
    else (1 / 2 : ℂ) * ∑ g : Equiv.Perm (Fin 3), ((Equiv.Perm.sign g : ℤ) : ℂ) * f g

private lemma s3_swap_conj_cycle_ne (γ : s3AlternatingSubgroup) (hγ : γ ≠ 1) :
    (Equiv.swap (0 : Fin 3) 1)⁻¹ * (γ : Equiv.Perm (Fin 3)) * Equiv.swap (0 : Fin 3) 1 ≠
      (γ : Equiv.Perm (Fin 3)) := by
  rcases γ with ⟨x, hx⟩; have hne : x ≠ 1 := fun h ↦ hγ (Subtype.ext h)
  change Equiv.Perm.sign x = 1 at hx; clear hγ; revert x hx hne; decide

private lemma s3_conj_cycle_mem_two (γ : s3AlternatingSubgroup) (hγ : γ ≠ 1)
    (g : Equiv.Perm (Fin 3)) :
    g⁻¹ * (γ : Equiv.Perm (Fin 3)) * g = (γ : Equiv.Perm (Fin 3)) ∨
      g⁻¹ * (γ : Equiv.Perm (Fin 3)) * g =
        (Equiv.swap (0 : Fin 3) 1)⁻¹ * (γ : Equiv.Perm (Fin 3)) * Equiv.swap (0 : Fin 3) 1 := by
  rcases γ with ⟨x, hx⟩; have hne : x ≠ 1 := fun h ↦ hγ (Subtype.ext h)
  change Equiv.Perm.sign x = 1 at hx; clear hγ; revert x hx hne g; decide

private lemma s3_integral_halfCount (g : Fin 2 → ℂ) :
    ∫ x, g x ∂s3HalfCountMeasure = (1 / 2 : ℂ) * (g 0 + g 1) := by
  rw [s3HalfCountMeasure, integral_smul_measure, integral_count g, Fin.sum_univ_two,
    show ((1 / 2 : ENNReal)).toReal = (1 / 2 : ℝ) by norm_num, Complex.real_smul]; norm_num

private lemma s3Alternating_weilMeasure :
    @HasWeilQuotientMeasure (Equiv.Perm (Fin 3)) _ ⊤ (Fin 2) _ (Fin 2)
      s3AlternatingTraceDatum := by
  let _ : MeasurableSpace (Equiv.Perm (Fin 3)) := ⊤
  refine ⟨s3ClassRep_mk_inv, fun (c : ConjClasses s3AlternatingSubgroup) ↦ by
    change 0 ≤ if s3ClassRep c = 1 then (1 : ℝ) else 1 / 2; split_ifs <;> norm_num,
    fun (c : ConjClasses s3AlternatingSubgroup) ↦ ?_⟩
  let qMap : Fin 2 → CentralizerQuotient (Equiv.Perm (Fin 3)) (s3ClassRep c : Equiv.Perm (Fin 3)) :=
    fun x ↦ centralizerQuotientMk (s3ClassRep c : Equiv.Perm (Fin 3)) (s3Lift x)
  change (Measure.sum (fun q : CentralizerQuotient s3AlternatingSubgroup (s3ClassRep c) ↦
      s3HalfCountMeasure.map (fun x ↦ unfoldingMap s3AlternatingTraceDatum c (q, x))) :
      Measure (CentralizerQuotient (Equiv.Perm (Fin 3)) (s3ClassRep c : Equiv.Perm (Fin 3)))) =
    ENNReal.ofReal (if s3ClassRep c = 1 then 1 else 1 / 2) • Measure.count
  have hsub : Subsingleton (CentralizerQuotient s3AlternatingSubgroup (s3ClassRep c)) :=
    ⟨fun q₁ q₂ ↦ Quotient.inductionOn₂ q₁ q₂ fun a b ↦ Quotient.sound
      ⟨⟨a * b⁻¹, by rw [Subgroup.mem_centralizer_iff]; intro x _; exact s3Alternating_comm x _⟩,
       by change a * b⁻¹ * b = a; group⟩⟩
  have hsum : Measure.sum (fun q : CentralizerQuotient s3AlternatingSubgroup (s3ClassRep c) ↦
      s3HalfCountMeasure.map (fun x ↦ unfoldingMap s3AlternatingTraceDatum c (q, x))) =
      s3HalfCountMeasure.map (fun x ↦ unfoldingMap s3AlternatingTraceDatum c
        (centralizerQuotientMk (s3ClassRep c) 1, x)) := by
    ext s hs; rw [Measure.sum_apply _ hs]
    exact tsum_eq_single (centralizerQuotientMk (s3ClassRep c) 1)
      (fun q hq ↦ absurd (hsub.elim q _) hq)
  have hfunEq : (fun x : Fin 2 ↦ unfoldingMap s3AlternatingTraceDatum c
      (centralizerQuotientMk (s3ClassRep c) 1, x)) = qMap := funext fun x ↦ by
    change centralizerQuotientMk (s3ClassRep c : Equiv.Perm (Fin 3))
      ((1 : Equiv.Perm (Fin 3)) * s3Lift x) = qMap x; simp [qMap]
  refine (hsum.trans (congrArg (fun φ ↦ s3HalfCountMeasure.map φ) hfunEq)).trans ?_
  suffices hgoal : (s3HalfCountMeasure.map qMap :
      Measure (CentralizerQuotient (Equiv.Perm (Fin 3)) (s3ClassRep c : Equiv.Perm (Fin 3)))) =
      ENNReal.ofReal (if s3ClassRep c = 1 then 1 else 1 / 2) • Measure.count from hgoal
  have hmap : ∀ (s : Set (CentralizerQuotient (Equiv.Perm (Fin 3))
        (s3ClassRep c : Equiv.Perm (Fin 3)))), MeasurableSet s →
      (s3HalfCountMeasure.map qMap) s = (1 / 2 : ENNReal) * Measure.count (qMap ⁻¹' s) :=
    fun s hs ↦ by
      rw [Measure.map_apply (measurable_of_countable _) hs]
      change ((1 / 2 : ENNReal) • Measure.count) _ = _; simp
  by_cases hc : s3ClassRep c = 1
  · ext s hs; rw [hmap s hs]; simp only [hc, ↓reduceIte, ENNReal.ofReal_one, one_smul]
    have hall : ∀ q : CentralizerQuotient (Equiv.Perm (Fin 3))
        (s3ClassRep c : Equiv.Perm (Fin 3)),
        q = centralizerQuotientMk (s3ClassRep c : Equiv.Perm (Fin 3)) 1 := fun q ↦
      conjOrbitMap_injective _ (Quotient.inductionOn q fun g ↦ by
        change g⁻¹ * (s3ClassRep c : Equiv.Perm (Fin 3)) * g = _; rw [hc]; simp)
    by_cases hmem : centralizerQuotientMk (s3ClassRep c : Equiv.Perm (Fin 3)) 1 ∈ s
    · rw [show qMap ⁻¹' s = Set.univ from Set.eq_univ_of_forall fun x ↦ by
            change qMap x ∈ s; rw [hall (qMap x)]; exact hmem,
        show s = {centralizerQuotientMk (s3ClassRep c : Equiv.Perm (Fin 3)) 1} from
          Set.ext fun q ↦ by simp [hall q, hmem],
        Measure.count_singleton, Measure.count_univ, ENat.card_eq_coe_fintype_card,
        Fintype.card_fin]; simp [ENNReal.inv_mul_cancel]
    · rw [show qMap ⁻¹' s = ∅ from Set.eq_empty_of_forall_notMem fun x hx ↦ hmem (by
            change qMap x ∈ s at hx; rwa [hall (qMap x)] at hx),
        show s = ∅ from Set.eq_empty_of_forall_notMem fun q hq ↦ hmem (by rwa [← hall q]),
        measure_empty, measure_empty, mul_zero]
  · have hbij : Function.Bijective qMap :=
      ⟨fun x₁ x₂ h ↦ by
        have heq := congrArg (conjOrbitMap (s3ClassRep c : Equiv.Perm (Fin 3))) h
        fin_cases x₁ <;> fin_cases x₂
        · rfl
        · exact absurd (by simpa [qMap, s3Lift] using heq) (s3_swap_conj_cycle_ne _ hc).symm
        · exact absurd (by simpa [qMap, s3Lift] using heq) (s3_swap_conj_cycle_ne _ hc)
        · rfl,
       fun q ↦ Quotient.inductionOn q fun g ↦ by
        rcases s3_conj_cycle_mem_two _ hc g with h1 | h2
        · exact ⟨0, conjOrbitMap_injective _ (by
            simpa [qMap, s3Lift, conjOrbitMap, centralizerQuotientMk] using h1.symm)⟩
        · exact ⟨1, conjOrbitMap_injective _ (by
            simpa [qMap, s3Lift, conjOrbitMap, centralizerQuotientMk] using h2.symm)⟩⟩
    ext s hs; rw [hmap s hs]; simp only [hc, ↓reduceIte, smul_apply, smul_eq_mul]
    rw [show ENNReal.ofReal (1 / 2 : ℝ) = (1 / 2 : ENNReal) by
      rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]]
    congr 1; let e := Equiv.ofBijective _ hbij
    change Measure.count (e ⁻¹' s) = Measure.count s
    rw [← Equiv.image_symm_eq_preimage, Measure.count_injective_image e.symm.injective]

private lemma s3Alternating_fullOrthonormal :
    @IsFullOrthonormalAutomorphicBasis (Equiv.Perm (Fin 3)) _ ⊤ (Fin 2) _ (Fin 2)
      s3AlternatingTraceDatum := by
  let _ : MeasurableSpace (Equiv.Perm (Fin 3)) := ⊤
  have _ : IsFiniteMeasure s3AlternatingTraceDatum.quotMeasure := s3HalfCountMeasure_isFinite
  refine ⟨fun _ _ _ _ _ _ ↦ Integrable.of_finite, fun π j k ↦ ?_, fun π₁ π₂ j₁ j₂ k₁ k₂ hne ↦ ?_⟩
  · change ∫ x, s3Basis π j k x * star (s3Basis π j k x) ∂s3HalfCountMeasure = 1
    rw [s3_integral_halfCount]
    fin_cases π <;> fin_cases j <;> fin_cases k <;> simp [s3Basis] <;> norm_num
  · change ∫ x, s3Basis π₁ j₁ k₁ x * star (s3Basis π₂ j₂ k₂ x) ∂s3HalfCountMeasure = 0
    rw [s3_integral_halfCount]
    fin_cases π₁ <;> fin_cases π₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
      fin_cases k₁ <;> fin_cases k₂ <;> first | exact absurd rfl hne | simp [s3Basis]

private lemma s3_half_sign_sum (f : Equiv.Perm (Fin 3) → ℂ) (s : ℤˣ) :
    (1 / 2 : ℂ) * (∑ g : Equiv.Perm (Fin 3), f g) +
      ((s : ℤ) : ℂ) * ((1 / 2 : ℂ) *
        ∑ g : Equiv.Perm (Fin 3), ((Equiv.Perm.sign g : ℤ) : ℂ) * f g) =
      ∑ g ∈ Finset.univ.filter (fun g : Equiv.Perm (Fin 3) ↦ Equiv.Perm.sign g = s), f g := by
  rw [Finset.sum_filter, ← mul_left_comm, ← mul_add, Finset.mul_sum, ← Finset.sum_add_distrib,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rcases Int.units_eq_one_or s with rfl | rfl <;>
    rcases Int.units_eq_one_or (Equiv.Perm.sign g) with hg | hg <;> simp [hg] <;> ring

private lemma s3Alternating_mercer (f : Equiv.Perm (Fin 3) → ℂ) (x y : Fin 2) :
    @automorphicKernel (Equiv.Perm (Fin 3)) _ ⊤ (Fin 2) _ (Fin 2) s3AlternatingTraceDatum f x y =
      ∑' π : Fin 2, @spectralKernelTerm (Equiv.Perm (Fin 3)) _ ⊤ (Fin 2) _ (Fin 2)
        s3AlternatingTraceDatum (s3RepMat f) π x y := by
  let _ : MeasurableSpace (Equiv.Perm (Fin 3)) := ⊤; classical
  have hbij : ∀ a b : Equiv.Perm (Fin 3),
      ∑ γ : s3AlternatingSubgroup, f (a⁻¹ * (γ : Equiv.Perm (Fin 3)) * b) =
        ∑ g ∈ Finset.univ.filter (fun g : Equiv.Perm (Fin 3) ↦
          Equiv.Perm.sign g = Equiv.Perm.sign a * Equiv.Perm.sign b), f g := fun a b ↦
    Finset.sum_bij (fun (γ : s3AlternatingSubgroup) _ ↦ a⁻¹ * (γ : Equiv.Perm (Fin 3)) * b)
      (fun γ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have hγ : Equiv.Perm.sign (γ : Equiv.Perm (Fin 3)) = 1 := γ.2
        simp only [map_mul, map_inv, hγ, mul_one]
        rcases Int.units_eq_one_or (Equiv.Perm.sign a) with h | h <;> simp [h]⟩)
      (fun _ _ _ _ h ↦ Subtype.ext (mul_left_cancel (mul_right_cancel h)))
      (fun g hg ↦ ⟨⟨a * g * b⁻¹, by
        change Equiv.Perm.sign (a * g * b⁻¹) = 1
        simp only [map_mul, map_inv, (Finset.mem_filter.mp hg).2]
        rcases Int.units_eq_one_or (Equiv.Perm.sign a) with ha | ha <;>
          rcases Int.units_eq_one_or (Equiv.Perm.sign b) with hb | hb <;> simp [ha, hb]⟩,
        Finset.mem_univ _, by group⟩) (fun _ _ ↦ rfl)
  rw [tsum_fintype, automorphicKernel, rawAutomorphicKernel, tsum_fintype]
  change ∑ γ : s3AlternatingSubgroup, f ((s3Lift x)⁻¹ * (γ : Equiv.Perm (Fin 3)) * s3Lift y) =
    ∑ π : Fin 2, ∑ j : Fin 1, ∑ k : Fin 1, ∑ k' : Fin 1,
      s3RepMat f π k k' * s3Basis π j k x * star (s3Basis π j k' y)
  rw [hbij (s3Lift x) (s3Lift y)]
  fin_cases x <;> fin_cases y <;>
    first
    | simpa [Fin.sum_univ_two, s3Basis, s3RepMat, s3Lift, Equiv.Perm.sign_swap] using
        (s3_half_sign_sum f 1).symm
    | simpa [Fin.sum_univ_two, s3Basis, s3RepMat, s3Lift, Equiv.Perm.sign_swap] using
        (s3_half_sign_sum f (-1)).symm

private lemma s3_fintype_lintegral_ne_top {ι : Type*} [Finite ι] (g : ι → Fin 2 → ℂ) :
    (∑' i : ι, ∫⁻ x, ‖g i x‖ₑ ∂s3HalfCountMeasure) ≠ ⊤ := by
  have _ : Fintype ι := Fintype.ofFinite ι
  have _ : IsFiniteMeasure s3HalfCountMeasure := s3HalfCountMeasure_isFinite
  rw [tsum_fintype, ne_eq, ENNReal.sum_eq_top]; push Not
  exact fun i _ ↦ (Integrable.of_finite (μ := s3HalfCountMeasure) (f := g i)).2.ne

private lemma s3_isGeometricTraceIntegrable
    (v : ConjClasses s3AlternatingSubgroup → ℝ)
    (b : ∀ _ : Fin 2, Fin 1 → Fin 1 → Fin 2 → ℂ) (f : Equiv.Perm (Fin 3) → ℂ) :
    let _ : MeasurableSpace (Equiv.Perm (Fin 3)) := ⊤
    IsGeometricTraceIntegrable
      { lattice := s3AlternatingSubgroup, quotMeasure := s3HalfCountMeasure, lift := s3Lift
        classRep := s3ClassRep, centralizerVol := v, orbMeasure := fun _ ↦ Measure.count
        mult := fun _ ↦ 1, blockDim := fun _ ↦ 1, basis := b } f := by
  let _ : MeasurableSpace (Equiv.Perm (Fin 3)) := ⊤; classical
  refine ⟨fun _ ↦ (hasSum_fintype _).summable,
    fun _ ↦ (measurable_of_countable _).aestronglyMeasurable, s3_fintype_lintegral_ne_top _,
    fun _ _ ↦ (measurable_of_countable _).aemeasurable,
    fun _ ↦ (measurable_of_countable _).aestronglyMeasurable, fun c ↦ ?_,
    fun _ ↦ s3_fintype_lintegral_ne_top _⟩
  have _ : IsFiniteMeasure (ENNReal.ofReal (v c) •
      (Measure.count : Measure (CentralizerQuotient (Equiv.Perm (Fin 3))
        (s3ClassRep c : Equiv.Perm (Fin 3))))) := ⟨by
    simp only [smul_apply, smul_eq_mul, Measure.count_univ, ENat.card_eq_coe_fintype_card]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.natCast_lt_top _)⟩
  exact Integrable.of_finite

/-- Unconditional zero-binder realization of the compact-quotient Arthur-Selberg trace formula on
the non-abelian pair `A₃ ⊴ S₃` for every test function `f : S₃ → ℂ`. -/
theorem s3Alternating_spectral_eq_geometric (f : Equiv.Perm (Fin 3) → ℂ) :
    @spectralTrace (Equiv.Perm (Fin 3)) _ ⊤ (Fin 2) _ (Fin 2) s3AlternatingTraceDatum (s3RepMat f) =
      @geometricTrace (Equiv.Perm (Fin 3)) _ ⊤ (Fin 2) _ (Fin 2) s3AlternatingTraceDatum f := by
  let _ : MeasurableSpace (Equiv.Perm (Fin 3)) := ⊤
  exact arthurSelberg_compact_spectral_eq_geometric s3AlternatingTraceDatum f (s3RepMat f)
    s3Alternating_fullOrthonormal.toBlockOrthonormal s3Alternating_weilMeasure
    (s3_isGeometricTraceIntegrable _ _ f) (fun x ↦ s3Alternating_mercer f x x)
    (s3_fintype_lintegral_ne_top _)

private lemma s3Alternating_spectralTrace_eval (f : Equiv.Perm (Fin 3) → ℂ) :
    @spectralTrace (Equiv.Perm (Fin 3)) _ ⊤ (Fin 2) _ (Fin 2)
      s3AlternatingTraceDatum (s3RepMat f) =
      (1 / 2 : ℂ) * (∑ g : Equiv.Perm (Fin 3), f g) +
        (1 / 2 : ℂ) * (∑ g : Equiv.Perm (Fin 3), ((Equiv.Perm.sign g : ℤ) : ℂ) * f g) := by
  let _ : MeasurableSpace (Equiv.Perm (Fin 3)) := ⊤
  unfold spectralTrace; rw [tsum_fintype, Fin.sum_univ_two]
  change ((1 : ℕ) : ℂ) * Matrix.trace (s3RepMat f 0) +
      ((1 : ℕ) : ℂ) * Matrix.trace (s3RepMat f 1) = _
  rw [Matrix.trace_fin_one, Matrix.trace_fin_one]; simp [s3RepMat]

/-- Closed numerical evaluation of the `A₃ ⊴ S₃` trace formula on the identity indicator:
both the spectral trace and the geometric trace equal `1`. -/
theorem s3Alternating_trace_eval_indicator_one :
    let _ : MeasurableSpace (Equiv.Perm (Fin 3)) := ⊤
    let f₁ : Equiv.Perm (Fin 3) → ℂ := fun g ↦ if g = 1 then 1 else 0
    spectralTrace s3AlternatingTraceDatum (s3RepMat f₁) = 1 ∧
      geometricTrace s3AlternatingTraceDatum f₁ = 1 := by
  intro _ f₁
  have hspec : @spectralTrace (Equiv.Perm (Fin 3)) _ ⊤ (Fin 2) _ (Fin 2)
      s3AlternatingTraceDatum (s3RepMat f₁) = 1 := by
    rw [s3Alternating_spectralTrace_eval f₁]; simp [f₁]; norm_num
  exact ⟨hspec, (s3Alternating_spectral_eq_geometric f₁).symm.trans hspec⟩

/-- Non-normal congruence subgroup `K = ⟨(0 1)⟩ ≤ S₃` is neat relative to `A₃`, isolating the
identity term for every test function supported in `K`. -/
theorem s3Alternating_nonnormal_congruence_isolation :
    let _ : MeasurableSpace (Equiv.Perm (Fin 3)) := ⊤
    let K : Subgroup (Equiv.Perm (Fin 3)) := Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)
    let f : Equiv.Perm (Fin 3) → ℂ :=
      fun g ↦ if g = 1 then 5 else if g = Equiv.swap 0 1 then 7 else 0
    ¬ K.Normal ∧
      (∀ γ : s3AlternatingSubgroup,
        (γ : Equiv.Perm (Fin 3)) ∈ conjHull (K : Set (Equiv.Perm (Fin 3))) → γ = 1) ∧
      Function.support f ⊆ (K : Set (Equiv.Perm (Fin 3))) ∧
      geometricTrace s3AlternatingTraceDatum f = 5 := by
  intro _ K f
  have hpow : ∀ n : ℤ, (Equiv.swap (0 : Fin 3) 1) ^ n = 1 ∨
      (Equiv.swap (0 : Fin 3) 1) ^ n = Equiv.swap (0 : Fin 3) 1 := fun n ↦ by
    have hsq : (Equiv.swap (0 : Fin 3) 1) ^ (2 : ℤ) = 1 := by decide
    rw [← Int.mul_ediv_add_emod n 2, zpow_add, zpow_mul, hsq, one_zpow, one_mul]
    rcases Int.emod_two_eq_zero_or_one n with h | h <;> simp [h]
  have hnotN : ¬ K.Normal := fun hN ↦ by
    rcases Subgroup.mem_zpowers_iff.mp (hN.conj_mem _ (Subgroup.mem_zpowers _)
      (Equiv.swap (0 : Fin 3) 2)) with ⟨n, hn⟩
    rcases hn ▸ hpow n with h | h <;> exact absurd h (by decide)
  have hsupp : Function.support f ⊆ (K : Set (Equiv.Perm (Fin 3))) := fun g hg ↦ by
    by_cases h1 : g = 1
    · exact h1 ▸ K.one_mem
    · by_cases h2 : g = Equiv.swap 0 1
      · exact h2 ▸ Subgroup.mem_zpowers _
      · exact absurd (by simp [f, h1, h2]) hg
  have hneat : ∀ γ : s3AlternatingSubgroup,
      (γ : Equiv.Perm (Fin 3)) ∈ conjHull (K : Set (Equiv.Perm (Fin 3))) → γ = 1 := by
    intro γ ⟨g, hg⟩; rcases Subgroup.mem_zpowers_iff.mp hg with ⟨n, hn⟩
    rcases hn ▸ hpow n with h1 | hsw
    · exact Subtype.ext (by
        calc (γ : Equiv.Perm (Fin 3)) = g * (g⁻¹ * (γ : Equiv.Perm (Fin 3)) * g) * g⁻¹ := by group
          _ = 1 := by rw [h1]; group)
    · exfalso; have hs := congrArg Equiv.Perm.sign hsw
      have hγ : Equiv.Perm.sign (γ : Equiv.Perm (Fin 3)) = 1 := γ.2
      simp only [map_mul, map_inv, hγ, mul_one, inv_mul_cancel] at hs
      exact absurd hs (by decide)
  refine ⟨hnotN, hneat, hsupp, ?_⟩
  let _ : MeasurableSpace (Equiv.Perm (Fin 3)) := ⊤
  have hiso := congruence_identity_isolation_of_neat s3AlternatingTraceDatum K f
    s3ClassRep_mk_inv hsupp hneat
  have hreal1 : (s3AlternatingTraceDatum.orbMeasure (ConjClasses.mk 1)).real Set.univ = 1 := by
    have _ : Unique (CentralizerQuotient (Equiv.Perm (Fin 3)) (1 : Equiv.Perm (Fin 3))) :=
      ⟨⟨centralizerQuotientMk 1 1⟩, fun q ↦ conjOrbitMap_injective 1
        (Quotient.inductionOn q fun _ ↦ by simp)⟩
    change (Measure.count (Set.univ : Set (CentralizerQuotient (Equiv.Perm (Fin 3)) 1))).toReal = 1
    rw [Measure.count_univ, ENat.card_eq_coe_fintype_card, Fintype.card_unique]; simp
  rw [hiso, show s3AlternatingTraceDatum.centralizerVol (ConjClasses.mk 1) = 1 by
    change (if s3ClassRep (ConjClasses.mk 1) = 1 then (1 : ℝ) else 1 / 2) = 1; simp,
    hreal1]; simp [f]

/-- **Drop-one sharpness (necessity of `IsOrthonormalAutomorphicBasis`)**: scaling the automorphic
basis by `2` preserves every remaining hypothesis of `arthurSelberg_compact_spectral_eq_geometric`
yet breaks `spectralTrace = geometricTrace` (`1/4 ≠ 1`). -/
theorem not_spectral_eq_geometric_without_orthonormality :
    let _ : MeasurableSpace (Equiv.Perm (Fin 3)) := ⊤
    ∃ (D : CompactQuotientTraceDatum (Equiv.Perm (Fin 3)) (Fin 2) (Fin 2))
      (f : Equiv.Perm (Fin 3) → ℂ)
      (repMat : ∀ π : Fin 2, Matrix (Fin (D.blockDim π)) (Fin (D.blockDim π)) ℂ),
      HasWeilQuotientMeasure D ∧ IsGeometricTraceIntegrable D f ∧
      (∀ x : Fin 2, automorphicKernel D f x x = ∑' π : Fin 2, spectralKernelTerm D repMat π x x) ∧
      (∑' π : Fin 2, ∫⁻ x, ‖spectralKernelTerm D repMat π x x‖ₑ ∂D.quotMeasure) ≠ ⊤ ∧
      ¬ IsOrthonormalAutomorphicBasis D ∧
      spectralTrace D repMat ≠ geometricTrace D f := by
  let _ : MeasurableSpace (Equiv.Perm (Fin 3)) := ⊤
  let D : CompactQuotientTraceDatum (Equiv.Perm (Fin 3)) (Fin 2) (Fin 2) :=
    { lattice := s3AlternatingSubgroup, quotMeasure := s3HalfCountMeasure, lift := s3Lift
      classRep := s3ClassRep, centralizerVol := fun c ↦ if s3ClassRep c = 1 then 1 else 1 / 2
      orbMeasure := fun _ ↦ Measure.count, mult := fun _ ↦ 1, blockDim := fun _ ↦ 1
      basis := fun π j k x ↦ (2 : ℂ) * s3Basis π j k x }
  let f : Equiv.Perm (Fin 3) → ℂ := fun g ↦ if g = 1 then 1 else 0
  let repMat : ∀ π : Fin 2, Matrix (Fin (D.blockDim π)) (Fin (D.blockDim π)) ℂ :=
    fun π ↦ (1 / 4 : ℂ) • s3RepMat f π
  refine ⟨D, f, repMat, s3Alternating_weilMeasure, s3_isGeometricTraceIntegrable _ _ f,
    fun x ↦ ?_, s3_fintype_lintegral_ne_top _, fun horth ↦ ?_, ?_⟩
  · change automorphicKernel s3AlternatingTraceDatum f x x = _
    rw [s3Alternating_mercer f x x, tsum_fintype, tsum_fintype]
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    change ∑ j : Fin 1, ∑ k : Fin 1, ∑ k' : Fin 1,
        s3RepMat f π k k' * s3Basis π j k x * star (s3Basis π j k' x) =
      ∑ j : Fin 1, ∑ k : Fin 1, ∑ k' : Fin 1,
        ((1 / 4 : ℂ) * s3RepMat f π k k') * ((2 : ℂ) * s3Basis π j k x) *
          star ((2 : ℂ) * s3Basis π j k' x)
    simp only [Fin.sum_univ_one]; rw [star_mul', show star (2 : ℂ) = 2 by simp]; ring
  · have h0 := (horth 0 0 0 0).2
    change ∫ x, (2 : ℂ) * s3Basis 0 0 0 x * star ((2 : ℂ) * s3Basis 0 0 0 x)
      ∂s3HalfCountMeasure = 1 at h0
    rw [s3_integral_halfCount] at h0
    simp only [s3Basis, ↓reduceIte, mul_one, star_ofNat] at h0; norm_num at h0
  · have hgeom : geometricTrace D f = 1 := s3Alternating_trace_eval_indicator_one.2
    have hspec : spectralTrace D repMat = 1 / 4 := by
      have h0 := s3Alternating_trace_eval_indicator_one.1
      unfold spectralTrace at h0 ⊢; rw [tsum_fintype] at h0 ⊢
      have hpull : (∑ π : Fin 2, (D.mult π : ℂ) * Matrix.trace (repMat π)) =
          (1 / 4 : ℂ) * ∑ π : Fin 2, (s3AlternatingTraceDatum.mult π : ℂ) *
            Matrix.trace (s3RepMat f π) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun π _ ↦ by
          simp only [D, repMat, s3AlternatingTraceDatum, Nat.cast_one, one_mul, Matrix.trace_smul,
            smul_eq_mul]
      rw [hpull, show (∑ π : Fin 2, (s3AlternatingTraceDatum.mult π : ℂ) *
        Matrix.trace (s3RepMat f π)) = 1 from h0, mul_one]
    rw [hspec, hgeom]; norm_num

/-- **Drop-one sharpness (necessity of `HasWeilQuotientMeasure`)**: doubling the centralizer
volumes preserves every remaining hypothesis of `arthurSelberg_compact_spectral_eq_geometric` yet
breaks `spectralTrace = geometricTrace` (`1 ≠ 2`). -/
theorem not_spectral_eq_geometric_without_weilMeasure :
    let _ : MeasurableSpace (Equiv.Perm (Fin 3)) := ⊤
    ∃ (D : CompactQuotientTraceDatum (Equiv.Perm (Fin 3)) (Fin 2) (Fin 2))
      (f : Equiv.Perm (Fin 3) → ℂ)
      (repMat : ∀ π : Fin 2, Matrix (Fin (D.blockDim π)) (Fin (D.blockDim π)) ℂ),
      IsOrthonormalAutomorphicBasis D ∧ IsGeometricTraceIntegrable D f ∧
      (∀ x : Fin 2, automorphicKernel D f x x = ∑' π : Fin 2, spectralKernelTerm D repMat π x x) ∧
      (∑' π : Fin 2, ∫⁻ x, ‖spectralKernelTerm D repMat π x x‖ₑ ∂D.quotMeasure) ≠ ⊤ ∧
      ¬ HasWeilQuotientMeasure D ∧
      spectralTrace D repMat ≠ geometricTrace D f := by
  let _ : MeasurableSpace (Equiv.Perm (Fin 3)) := ⊤; classical
  let v : ConjClasses s3AlternatingSubgroup → ℝ :=
    fun c ↦ 2 * (if s3ClassRep c = 1 then 1 else 1 / 2)
  let D : CompactQuotientTraceDatum (Equiv.Perm (Fin 3)) (Fin 2) (Fin 2) :=
    { lattice := s3AlternatingSubgroup, quotMeasure := s3HalfCountMeasure, lift := s3Lift
      classRep := s3ClassRep, centralizerVol := v, orbMeasure := fun _ ↦ Measure.count
      mult := fun _ ↦ 1, blockDim := fun _ ↦ 1, basis := s3Basis }
  let f : Equiv.Perm (Fin 3) → ℂ := fun g ↦ if g = 1 then 1 else 0
  have hspec : spectralTrace D (s3RepMat f) = 1 := s3Alternating_trace_eval_indicator_one.1
  have hgeom : geometricTrace D f = 2 := by
    have h0 := s3Alternating_trace_eval_indicator_one.2
    rw [geometricTrace, tsum_fintype] at h0 ⊢
    have hpull : (∑ c : ConjClasses D.lattice, (D.centralizerVol c : ℂ) *
          orbitalIntegral (D.classRep c : Equiv.Perm (Fin 3)) (D.orbMeasure c) f) =
        (2 : ℂ) * ∑ c : ConjClasses s3AlternatingTraceDatum.lattice,
          (s3AlternatingTraceDatum.centralizerVol c : ℂ) *
            orbitalIntegral (s3AlternatingTraceDatum.classRep c : Equiv.Perm (Fin 3))
              (s3AlternatingTraceDatum.orbMeasure c) f := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ ↦ by
        simp only [D, v, s3AlternatingTraceDatum, Complex.ofReal_mul, Complex.ofReal_ofNat]; ring
    rw [hpull, h0, mul_one]
  refine ⟨D, f, s3RepMat f, s3Alternating_fullOrthonormal.toBlockOrthonormal,
    s3_isGeometricTraceIntegrable v s3Basis f, fun x ↦ s3Alternating_mercer f x x,
    s3_fintype_lintegral_ne_top _, fun hweil ↦ ?_, by rw [hspec, hgeom]; norm_num⟩
  have heq := arthurSelberg_compact_spectral_eq_geometric D f (s3RepMat f)
    s3Alternating_fullOrthonormal.toBlockOrthonormal hweil
    (s3_isGeometricTraceIntegrable v s3Basis f) (fun x ↦ s3Alternating_mercer f x x)
    (s3_fintype_lintegral_ne_top _)
  rw [hspec, hgeom] at heq; norm_num at heq

/-- **Drop-one sharpness (necessity of `Function.support f ⊆ K` in
`congruence_orbital_truncation_bound`)**: for the neat subgroup `K = ⊥ ≤ S₃`, a test function
supported off `1` violates the `K`-truncated central-term bound (`2 > 0`). -/
theorem not_congruence_truncation_without_support :
    let _ : MeasurableSpace (Equiv.Perm (Fin 3)) := ⊤
    let K : Subgroup (Equiv.Perm (Fin 3)) := ⊥
    let Z : Finset (ConjClasses s3AlternatingTraceDatum.lattice) :=
      {ConjClasses.mk (1 : s3AlternatingTraceDatum.lattice)}
    let f : Equiv.Perm (Fin 3) → ℂ := fun g ↦ if g = 1 then 0 else 1
    ¬ (Function.support f ⊆ (K : Set (Equiv.Perm (Fin 3)))) ∧
      0 < ‖geometricTrace s3AlternatingTraceDatum f -
        ∑ c ∈ Z, (s3AlternatingTraceDatum.centralizerVol c : ℂ) *
          orbitalIntegral (s3AlternatingTraceDatum.classRep c : Equiv.Perm (Fin 3))
            (s3AlternatingTraceDatum.orbMeasure c) f‖ := by
  intro _ K Z f
  refine ⟨fun hsub ↦ absurd (Subgroup.mem_bot.mp (hsub (by simp [f] :
    Equiv.swap (0 : Fin 3) 1 ∈ Function.support f))) (by decide), ?_⟩
  let _ : MeasurableSpace (Equiv.Perm (Fin 3)) := ⊤
  have hgeom : geometricTrace s3AlternatingTraceDatum f = 2 := by
    rw [← s3Alternating_spectral_eq_geometric f, s3Alternating_spectralTrace_eval f]
    have h1 : (∑ g : Equiv.Perm (Fin 3), f g) = 5 := by
      simpa [f] using congrArg (Int.cast : ℤ → ℂ)
        (by decide : (∑ g : Equiv.Perm (Fin 3), if g = 1 then (0 : ℤ) else 1) = 5)
    have h2 : (∑ g : Equiv.Perm (Fin 3), ((Equiv.Perm.sign g : ℤ) : ℂ) * f g) = -1 := by
      simpa [f] using congrArg (Int.cast : ℤ → ℂ)
        (by decide : (∑ g : Equiv.Perm (Fin 3),
          (Equiv.Perm.sign g : ℤ) * (if g = 1 then (0 : ℤ) else 1)) = -1)
    rw [h1, h2]; norm_num
  have hZ : ∑ c ∈ Z, (s3AlternatingTraceDatum.centralizerVol c : ℂ) *
      orbitalIntegral (s3AlternatingTraceDatum.classRep c : Equiv.Perm (Fin 3))
        (s3AlternatingTraceDatum.orbMeasure c) f = 0 := by
    simp only [Z, Finset.sum_singleton]
    have hrep1 : (s3AlternatingTraceDatum.classRep (ConjClasses.mk 1) : Equiv.Perm (Fin 3)) = 1 :=
      rfl
    have hf1 : f (s3AlternatingTraceDatum.classRep (ConjClasses.mk 1) : Equiv.Perm (Fin 3)) = 0 :=
      by rw [hrep1]; simp [f]
    rw [orbitalIntegral_of_mem_center (hrep1 ▸ Subgroup.one_mem _), hf1, mul_zero, mul_zero]
  rw [hgeom, hZ, sub_zero]; norm_num

end RealizationAndSharpness

end PaperLib.NumberTheory.Automorphic.GlobalBessel

end
