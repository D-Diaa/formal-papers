module

public import Mathlib.MeasureTheory.Measure.Count

/-!
# Lower Densities, Measure Liftings, and Lifting Neighborhoods

This module defines lower densities and measure liftings on measurable spaces equipped with a
measure, together with their Boolean and measure-theoretic APIs and the directed family of lifting
neighborhoods at a point:

1. **Lower densities** (`PaperLib.MeasureTheory.LowerDensity`): maps $\theta : \mathcal{P}(\Omega)
   \to \mathcal{P}(\Omega)$ preserving measurability on measurable sets, agreeing $\mu$-almost
   everywhere with their input on measurable sets, respecting $\mu$-almost-everywhere equality of
   measurable sets, and preserving $\emptyset$, $\Omega$, and binary intersections of measurable
   sets.
2. **Measure liftings** (`PaperLib.MeasureTheory.MeasureLifting`): lower densities $\rho$ that
   additionally preserve binary unions of measurable sets, thereby acting as Boolean homomorphisms
   on measurable sets (`apply_compl`, `apply_diff`, `apply_symmDiff`).
3. **Lifting neighborhoods and directed sets** (`PaperLib.MeasureTheory.MeasureLifting.nhdsSets`,
   `PaperLib.MeasureTheory.MeasureLifting.LiftingSet`,
   `PaperLib.MeasureTheory.MeasureLifting.LiftingSet.sub`): at each point $t \in \Omega$, the
   family of sets $\rho(E)$ ($E$ measurable) containing $t$, equipped with the reverse-inclusion
   partial order $A \le B \iff B \subseteq A$, nonempty directed order structure, and upper
   sections $\mathrm{LiftingSet.sub}(\rho, t, A) = \mathrm{Ici}(A)$.
4. **Canonical witnesses** (`PaperLib.MeasureTheory.MeasureLifting.id`,
   `PaperLib.MeasureTheory.MeasureLifting.count`, `PaperLib.MeasureTheory.MeasureLifting.dirac`,
   `PaperLib.MeasureTheory.LowerDensity.diracAdd`): concrete non-degenerate instances on counting
   and Dirac measure spaces, including an explicit lower density that fails union preservation.

## Main definitions

- `PaperLib.MeasureTheory.LowerDensity`: structure of lower densities on `(Ω, μ)`, with `FunLike`
  instance and basic API.
- `PaperLib.MeasureTheory.MeasureLifting`: structure extending `LowerDensity μ` with binary union
  preservation, `FunLike` instance, and Boolean/measure API.
- `PaperLib.MeasureTheory.MeasureLifting.nhdsSets`,
  `PaperLib.MeasureTheory.MeasureLifting.LiftingSet`,
  `PaperLib.MeasureTheory.MeasureLifting.LiftingSet.sub`: lifting neighborhood family at `t : Ω`
  and its directed reverse-inclusion partial order and upper sections.
- `PaperLib.MeasureTheory.MeasureLifting.id`, `PaperLib.MeasureTheory.MeasureLifting.count`,
  `PaperLib.MeasureTheory.MeasureLifting.dirac`, `PaperLib.MeasureTheory.LowerDensity.diracAdd`:
  canonical non-degenerate witnesses and separation of lower densities from liftings.

## Main results

- `PaperLib.MeasureTheory.LowerDensity.apply_mono`, `apply_subset_compl`, `measure_apply`,
  `real_measure_apply`, `idem`, `measure_pos_of_mem_range_ne_empty`,
  `real_measure_pos_of_mem_range_ne_empty`: monotonicity, sub-complementation, measure invariance,
  idempotence, and positivity on nonempty range sets.
- `PaperLib.MeasureTheory.MeasureLifting.apply_compl`, `apply_diff`, `apply_symmDiff`: Boolean
  homomorphism laws for measure liftings.
- `PaperLib.MeasureTheory.MeasureLifting.LiftingSet.tendsto_coe_sub_atTop`: cofinality of upper
  lifting sections.
- `PaperLib.MeasureTheory.LowerDensity.not_apply_union_diracAdd`: separation of lower densities
  from measure liftings.

## References

- A. Ionescu Tulcea and C. Ionescu Tulcea, *Topics in the Theory of Lifting*, Springer, 1969,
  `doi:10.1007/978-3-642-88507-5`.
- D. Maharam, *On a Theorem of Von Neumann*, Proc. Amer. Math. Soc. 9 (1958), 987–994,
  `doi:10.1090/s0002-9939-1958-0105479-6`.
- D. H. Fremlin, *Measure Theory, Vol. 4*, Torres Fremlin, 2003.
- V. I. Bogachev, *Measure Theory, Vol. I, II*, Springer, 2007, `doi:10.1007/978-3-540-34514-5`.
-/

public section

open Set Filter MeasureTheory
open scoped ENNReal symmDiff

namespace PaperLib.MeasureTheory

section LowerDensity

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- A lower density on a measurable space `Ω` with respect to a measure `μ`: a set map
$\theta : \mathcal{P}(\Omega) \to \mathcal{P}(\Omega)$ preserving measurability on measurable sets,
agreeing $\mu$-almost everywhere with its input on measurable sets, invariant under
$\mu$-almost-everywhere equality of measurable sets, and preserving $\emptyset$, $\Omega$, and
finite intersections of measurable sets. -/
structure LowerDensity (μ : Measure Ω) where
  /-- Underlying set map $\theta : \mathcal{P}(\Omega) \to \mathcal{P}(\Omega)$. -/
  toFun : Set Ω → Set Ω
  /-- Preservation of measurability on measurable sets. -/
  measurableSet_apply' : ∀ ⦃A : Set Ω⦄, MeasurableSet A → MeasurableSet (toFun A)
  /-- Agreement $\mu$-almost everywhere with the input on measurable sets. -/
  ae_eq' : ∀ ⦃A : Set Ω⦄, MeasurableSet A → (toFun A : Set Ω) =ᵐ[μ] A
  /-- Congruence with respect to $\mu$-almost-everywhere equality of measurable sets. -/
  eq_of_ae_eq' :
    ∀ ⦃A B : Set Ω⦄, MeasurableSet A → MeasurableSet B → (A : Set Ω) =ᵐ[μ] B → toFun A = toFun B
  /-- Preservation of the empty set. -/
  apply_empty' : toFun ∅ = ∅
  /-- Preservation of the whole space. -/
  apply_univ' : toFun Set.univ = Set.univ
  /-- Preservation of finite intersections of measurable sets. -/
  apply_inter' :
    ∀ ⦃A B : Set Ω⦄, MeasurableSet A → MeasurableSet B → toFun (A ∩ B) = toFun A ∩ toFun B

namespace LowerDensity

/-- `FunLike` instance identifying a `LowerDensity μ` with its underlying map
`Set Ω → Set Ω`. -/
@[macro_inline]
instance instFunLike : FunLike (LowerDensity μ) (Set Ω) (Set Ω) where
  coe := LowerDensity.toFun
  coe_injective θ₁ θ₂ h := by cases θ₁; cases θ₂; congr

/-- Two lower densities are equal when they agree on every subset of `Ω`. -/
@[ext]
theorem ext {θ₁ θ₂ : LowerDensity μ} (h : ∀ A, θ₁ A = θ₂ A) : θ₁ = θ₂ := DFunLike.ext θ₁ θ₂ h

/-- Evaluating a constructor expression `LowerDensity.mk` recovers the underlying set map. -/
@[simp]
theorem coe_mk (f : Set Ω → Set Ω)
    (hm : ∀ ⦃A : Set Ω⦄, MeasurableSet A → MeasurableSet (f A))
    (hae : ∀ ⦃A : Set Ω⦄, MeasurableSet A → (f A : Set Ω) =ᵐ[μ] A)
    (heq :
      ∀ ⦃A B : Set Ω⦄, MeasurableSet A → MeasurableSet B → (A : Set Ω) =ᵐ[μ] B → f A = f B)
    (hempty : f ∅ = ∅) (huniv : f Set.univ = Set.univ)
    (hinter : ∀ ⦃A B : Set Ω⦄, MeasurableSet A → MeasurableSet B → f (A ∩ B) = f A ∩ f B) :
    ((mk f hm hae heq hempty huniv hinter : LowerDensity μ) : Set Ω → Set Ω) = f := rfl

/-- A lower density maps the empty set to the empty set. -/
@[simp]
theorem apply_empty (θ : LowerDensity μ) : θ ∅ = ∅ := θ.apply_empty'

/-- A lower density maps the whole space `Set.univ` to `Set.univ`. -/
@[simp]
theorem apply_univ (θ : LowerDensity μ) : θ Set.univ = Set.univ := θ.apply_univ'

/-- A lower density preserves binary intersections of measurable sets. -/
theorem apply_inter (θ : LowerDensity μ) {A B : Set Ω}
    (hA : MeasurableSet A) (hB : MeasurableSet B) : θ (A ∩ B) = θ A ∩ θ B :=
  θ.apply_inter' hA hB

/-- A lower density sends measurable sets to measurable sets. -/
theorem measurableSet_apply (θ : LowerDensity μ) {A : Set Ω} (hA : MeasurableSet A) :
    MeasurableSet (θ A) := θ.measurableSet_apply' hA

/-- For any measurable set `A`, `θ A` agrees `μ`-almost everywhere with `A`. -/
theorem ae_eq (θ : LowerDensity μ) {A : Set Ω} (hA : MeasurableSet A) : (θ A : Set Ω) =ᵐ[μ] A :=
  θ.ae_eq' hA

/-- A lower density takes equal values on `μ`-almost-everywhere equal measurable sets. -/
theorem eq_of_ae_eq (θ : LowerDensity μ) {A B : Set Ω}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (h : (A : Set Ω) =ᵐ[μ] B) : θ A = θ B :=
  θ.eq_of_ae_eq' hA hB h

/-- Monotonicity of a lower density on measurable sets. -/
theorem apply_mono (θ : LowerDensity μ) {A B : Set Ω}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : A ⊆ B) : θ A ⊆ θ B := by
  have hinter : θ A = θ A ∩ θ B := by
    rw [← θ.apply_inter hA hB, Set.inter_eq_left.mpr hAB]
  exact hinter ▸ Set.inter_subset_right

/-- Sub-complementation property $\theta(A) \subseteq \theta(A^{\mathrm{c}})^{\mathrm{c}}$ for
measurable sets `A`. -/
theorem apply_subset_compl (θ : LowerDensity μ) {A : Set Ω} (hA : MeasurableSet A) :
    θ A ⊆ (θ Aᶜ)ᶜ := by
  have hdisj : Disjoint (θ A) (θ Aᶜ) := by
    rw [Set.disjoint_iff_inter_eq_empty, ← θ.apply_inter hA hA.compl, Set.inter_compl_self,
      θ.apply_empty]
  exact hdisj.subset_compl_right

/-- Measure invariance $\mu(\theta(A)) = \mu(A)$ on measurable sets. -/
theorem measure_apply (θ : LowerDensity μ) {A : Set Ω} (hA : MeasurableSet A) : μ (θ A) = μ A :=
  measure_congr (θ.ae_eq hA)

/-- Real-valued measure invariance $\mu_{\mathbb{R}}(\theta(A)) = \mu_{\mathbb{R}}(A)$ on
measurable sets. -/
theorem real_measure_apply (θ : LowerDensity μ) {A : Set Ω} (hA : MeasurableSet A) :
    μ.real (θ A) = μ.real A := congrArg ENNReal.toReal (θ.measure_apply hA)

/-- Idempotence $\theta(\theta(A)) = \theta(A)$ on measurable sets. -/
theorem idem (θ : LowerDensity μ) {A : Set Ω} (hA : MeasurableSet A) : θ (θ A) = θ A :=
  θ.eq_of_ae_eq (θ.measurableSet_apply hA) hA (θ.ae_eq hA)

/-- Every nonempty set in the measurable range of a lower density has strictly positive measure. -/
theorem measure_pos_of_mem_range_ne_empty (θ : LowerDensity μ) {A : Set Ω}
    (hA : ∃ E, MeasurableSet E ∧ θ E = A) (hne : A ≠ ∅) : 0 < μ A := by
  rcases hA with ⟨E, hE, rfl⟩
  rw [pos_iff_ne_zero]
  intro hμ
  have hempty : θ (θ E) = θ ∅ :=
    θ.eq_of_ae_eq (θ.measurableSet_apply hE) MeasurableSet.empty (ae_eq_empty.mpr hμ)
  rw [θ.idem hE, θ.apply_empty] at hempty
  exact hne hempty

/-- On a finite measure space, every nonempty set in the measurable range of a lower density has
strictly positive real measure. -/
theorem real_measure_pos_of_mem_range_ne_empty [IsFiniteMeasure μ] (θ : LowerDensity μ)
    {A : Set Ω} (hA : ∃ E, MeasurableSet E ∧ θ E = A) (hne : A ≠ ∅) : 0 < μ.real A := by
  rw [Measure.real_def]
  exact ENNReal.toReal_pos (θ.measure_pos_of_mem_range_ne_empty hA hne).ne' (measure_ne_top μ A)

end LowerDensity

end LowerDensity

section MeasureLifting

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- A measure lifting on `(Ω, μ)`: a lower density that additionally preserves binary unions of
measurable sets, thereby acting as a Boolean homomorphism on measurable sets. -/
structure MeasureLifting (μ : Measure Ω) extends LowerDensity μ where
  /-- Preservation of binary unions of measurable sets. -/
  apply_union' :
    ∀ ⦃A B : Set Ω⦄, MeasurableSet A → MeasurableSet B → toFun (A ∪ B) = toFun A ∪ toFun B

namespace MeasureLifting

/-- `FunLike` instance identifying a `MeasureLifting μ` with its underlying map
`Set Ω → Set Ω`. -/
@[macro_inline]
instance instFunLike : FunLike (MeasureLifting μ) (Set Ω) (Set Ω) where
  coe ρ := ρ.toFun
  coe_injective ρ₁ ρ₂ h := by
    cases ρ₁; cases ρ₂; congr 1
    exact DFunLike.coe_injective h

/-- Two measure liftings are equal when they agree on every subset of `Ω`. -/
@[ext]
theorem ext {ρ₁ ρ₂ : MeasureLifting μ} (h : ∀ A, ρ₁ A = ρ₂ A) : ρ₁ = ρ₂ := DFunLike.ext ρ₁ ρ₂ h

/-- Evaluating a constructor expression `MeasureLifting.mk` recovers the underlying `LowerDensity`
map. -/
@[simp]
theorem coe_mk (θ : LowerDensity μ)
    (hunion : ∀ ⦃A B : Set Ω⦄, MeasurableSet A → MeasurableSet B → θ (A ∪ B) = θ A ∪ θ B) :
    ((mk θ hunion : MeasureLifting μ) : Set Ω → Set Ω) = θ := rfl

/-- Coercing `ρ.toLowerDensity` to a function agrees with coercing `ρ` directly. -/
@[simp]
theorem coe_toLowerDensity (ρ : MeasureLifting μ) :
    ((ρ.toLowerDensity : LowerDensity μ) : Set Ω → Set Ω) = ρ := rfl

/-- A measure lifting maps the empty set to the empty set. -/
@[simp]
theorem apply_empty (ρ : MeasureLifting μ) : ρ ∅ = ∅ := ρ.toLowerDensity.apply_empty

/-- A measure lifting maps `Set.univ` to `Set.univ`. -/
@[simp]
theorem apply_univ (ρ : MeasureLifting μ) : ρ Set.univ = Set.univ := ρ.toLowerDensity.apply_univ

/-- A measure lifting preserves binary intersections of measurable sets. -/
theorem apply_inter (ρ : MeasureLifting μ) {A B : Set Ω}
    (hA : MeasurableSet A) (hB : MeasurableSet B) : ρ (A ∩ B) = ρ A ∩ ρ B :=
  ρ.toLowerDensity.apply_inter hA hB

/-- A measure lifting preserves binary unions of measurable sets. -/
theorem apply_union (ρ : MeasureLifting μ) {A B : Set Ω}
    (hA : MeasurableSet A) (hB : MeasurableSet B) : ρ (A ∪ B) = ρ A ∪ ρ B :=
  ρ.apply_union' hA hB

/-- A measure lifting preserves complements of measurable sets. -/
theorem apply_compl (ρ : MeasureLifting μ) {A : Set Ω} (hA : MeasurableSet A) :
    ρ Aᶜ = (ρ A)ᶜ := by
  have hinter : ρ A ∩ ρ Aᶜ = ∅ := by
    rw [← ρ.apply_inter hA hA.compl, Set.inter_compl_self, ρ.apply_empty]
  have hunion : ρ A ∪ ρ Aᶜ = Set.univ := by
    rw [← ρ.apply_union hA hA.compl, Set.union_compl_self, ρ.apply_univ]
  ext x
  have h1 : x ∉ ρ A ∩ ρ Aᶜ := fun hx ↦ by rw [hinter] at hx; exact hx
  have h2 : x ∈ ρ A ∪ ρ Aᶜ := hunion ▸ Set.mem_univ x
  simp only [Set.mem_inter_iff, not_and, Set.mem_union, Set.mem_compl_iff] at h1 h2 ⊢
  tauto

/-- A measure lifting preserves set differences of measurable sets. -/
theorem apply_diff (ρ : MeasureLifting μ) {A B : Set Ω}
    (hA : MeasurableSet A) (hB : MeasurableSet B) : ρ (A \ B) = ρ A \ ρ B := by
  rw [Set.sdiff_eq, ρ.apply_inter hA hB.compl, ρ.apply_compl hB, ← Set.sdiff_eq]

/-- A measure lifting preserves symmetric differences of measurable sets. -/
theorem apply_symmDiff (ρ : MeasureLifting μ) {A B : Set Ω}
    (hA : MeasurableSet A) (hB : MeasurableSet B) : ρ (A ∆ B) = ρ A ∆ ρ B := by
  rw [symmDiff_def, symmDiff_def, ρ.apply_union (hA.diff hB) (hB.diff hA),
    ρ.apply_diff hA hB, ρ.apply_diff hB hA]

/-- A measure lifting sends measurable sets to measurable sets. -/
theorem measurableSet_apply (ρ : MeasureLifting μ) {A : Set Ω} (hA : MeasurableSet A) :
    MeasurableSet (ρ A) := ρ.toLowerDensity.measurableSet_apply hA

/-- For any measurable set `A`, `ρ A` agrees `μ`-almost everywhere with `A`. -/
theorem ae_eq (ρ : MeasureLifting μ) {A : Set Ω} (hA : MeasurableSet A) : (ρ A : Set Ω) =ᵐ[μ] A :=
  ρ.toLowerDensity.ae_eq hA

/-- A measure lifting takes equal values on `μ`-almost-everywhere equal measurable sets. -/
theorem eq_of_ae_eq (ρ : MeasureLifting μ) {A B : Set Ω}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (h : (A : Set Ω) =ᵐ[μ] B) : ρ A = ρ B :=
  ρ.toLowerDensity.eq_of_ae_eq hA hB h

/-- Monotonicity of a measure lifting on measurable sets. -/
theorem apply_mono (ρ : MeasureLifting μ) {A B : Set Ω}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : A ⊆ B) : ρ A ⊆ ρ B :=
  ρ.toLowerDensity.apply_mono hA hB hAB

/-- Measure invariance $\mu(\rho(A)) = \mu(A)$ on measurable sets. -/
theorem measure_apply (ρ : MeasureLifting μ) {A : Set Ω} (hA : MeasurableSet A) : μ (ρ A) = μ A :=
  ρ.toLowerDensity.measure_apply hA

/-- Real-valued measure invariance $\mu_{\mathbb{R}}(\rho(A)) = \mu_{\mathbb{R}}(A)$ on
measurable sets. -/
theorem real_measure_apply (ρ : MeasureLifting μ) {A : Set Ω} (hA : MeasurableSet A) :
    μ.real (ρ A) = μ.real A := ρ.toLowerDensity.real_measure_apply hA

/-- Idempotence $\rho(\rho(A)) = \rho(A)$ on measurable sets. -/
theorem idem (ρ : MeasureLifting μ) {A : Set Ω} (hA : MeasurableSet A) : ρ (ρ A) = ρ A :=
  ρ.toLowerDensity.idem hA

/-- Every nonempty set in the measurable range of a measure lifting has strictly positive
measure. -/
theorem measure_pos_of_mem_range_ne_empty (ρ : MeasureLifting μ) {A : Set Ω}
    (hA : ∃ E, MeasurableSet E ∧ ρ E = A) (hne : A ≠ ∅) : 0 < μ A :=
  ρ.toLowerDensity.measure_pos_of_mem_range_ne_empty hA hne

/-- On a finite measure space, every nonempty set in the measurable range of a measure lifting has
strictly positive real measure. -/
theorem real_measure_pos_of_mem_range_ne_empty [IsFiniteMeasure μ] (ρ : MeasureLifting μ)
    {A : Set Ω} (hA : ∃ E, MeasurableSet E ∧ ρ E = A) (hne : A ≠ ∅) : 0 < μ.real A :=
  ρ.toLowerDensity.real_measure_pos_of_mem_range_ne_empty hA hne

end MeasureLifting

end MeasureLifting

section LiftingNeighborhoods

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

namespace MeasureLifting

/-- The lifting neighborhood family at `t : Ω` associated with a measure lifting `ρ`: all sets
of the form `ρ E` (`E` measurable) that contain `t`. -/
def nhdsSets (ρ : MeasureLifting μ) (t : Ω) : Set (Set Ω) :=
  {A : Set Ω | (∃ E, MeasurableSet E ∧ ρ E = A) ∧ t ∈ A}

/-- Definitional unfolding of `MeasureLifting.nhdsSets`. -/
theorem nhdsSets_def (ρ : MeasureLifting μ) (t : Ω) :
    ρ.nhdsSets t = {A : Set Ω | (∃ E, MeasurableSet E ∧ ρ E = A) ∧ t ∈ A} := by rfl

/-- Membership characterization for `MeasureLifting.nhdsSets`. -/
theorem mem_nhdsSets_iff (ρ : MeasureLifting μ) (t : Ω) (A : Set Ω) :
    A ∈ ρ.nhdsSets t ↔ (∃ E, MeasurableSet E ∧ ρ E = A) ∧ t ∈ A := by rfl

/-- The whole space `Set.univ` belongs to `ρ.nhdsSets t` for every `t : Ω`. -/
theorem univ_mem_nhdsSets (ρ : MeasureLifting μ) (t : Ω) : Set.univ ∈ ρ.nhdsSets t :=
  ⟨⟨Set.univ, MeasurableSet.univ, ρ.apply_univ⟩, Set.mem_univ t⟩

/-- The lifting neighborhood family `ρ.nhdsSets t` is closed under binary intersections. -/
theorem inter_mem_nhdsSets (ρ : MeasureLifting μ) (t : Ω) {A B : Set Ω}
    (hA : A ∈ ρ.nhdsSets t) (hB : B ∈ ρ.nhdsSets t) : A ∩ B ∈ ρ.nhdsSets t := by
  rcases hA with ⟨⟨E₁, hE₁, rfl⟩, htA⟩
  rcases hB with ⟨⟨E₂, hE₂, rfl⟩, htB⟩
  exact ⟨⟨E₁ ∩ E₂, hE₁.inter hE₂, ρ.apply_inter hE₁ hE₂⟩, htA, htB⟩

/-- Every lifting neighborhood `A ∈ ρ.nhdsSets t` is measurable. -/
theorem measurableSet_of_mem_nhdsSets (ρ : MeasureLifting μ) {t : Ω} {A : Set Ω}
    (hA : A ∈ ρ.nhdsSets t) : MeasurableSet A := by
  rcases hA with ⟨⟨E, hE, rfl⟩, _⟩
  exact ρ.measurableSet_apply hE

/-- Every lifting neighborhood `A ∈ ρ.nhdsSets t` has strictly positive `μ`-measure. -/
theorem measure_pos_of_mem_nhdsSets (ρ : MeasureLifting μ) {t : Ω} {A : Set Ω}
    (hA : A ∈ ρ.nhdsSets t) : 0 < μ A :=
  ρ.measure_pos_of_mem_range_ne_empty hA.1 (Set.nonempty_of_mem hA.2).ne_empty

/-- On a finite measure space, every lifting neighborhood `A ∈ ρ.nhdsSets t` has strictly positive
real measure. -/
theorem real_measure_pos_of_mem_nhdsSets [IsFiniteMeasure μ] (ρ : MeasureLifting μ)
    {t : Ω} {A : Set Ω} (hA : A ∈ ρ.nhdsSets t) : 0 < μ.real A :=
  ρ.real_measure_pos_of_mem_range_ne_empty hA.1 (Set.nonempty_of_mem hA.2).ne_empty

/-- The subtype of lifting neighborhoods of `t : Ω` with respect to a measure lifting `ρ`. -/
@[expose]
def LiftingSet (ρ : MeasureLifting μ) (t : Ω) : Type _ :=
  {A : Set Ω // A ∈ ρ.nhdsSets t}

namespace LiftingSet

/-- Reverse-inclusion partial order on `ρ.LiftingSet t`: $A \le B \iff B \subseteq A$. -/
instance instPartialOrder (ρ : MeasureLifting μ) (t : Ω) :
    PartialOrder (ρ.LiftingSet t) where
  le A B := B.1 ⊆ A.1
  le_refl _ := Subset.rfl
  le_trans _ _ _ hab hbc := hbc.trans hab
  le_antisymm _ _ hab hba := Subtype.ext (Subset.antisymm hba hab)

/-- Characterization of the reverse-inclusion order on `ρ.LiftingSet t`. -/
@[simp]
theorem le_iff {ρ : MeasureLifting μ} {t : Ω} {A B : ρ.LiftingSet t} :
    A ≤ B ↔ B.1 ⊆ A.1 := Iff.rfl

/-- Two elements of `ρ.LiftingSet t` are equal when their underlying sets agree. -/
@[ext]
theorem ext {ρ : MeasureLifting μ} {t : Ω} {A B : ρ.LiftingSet t} (h : A.1 = B.1) : A = B :=
  Subtype.ext h

/-- `ρ.LiftingSet t` is nonempty, inhabited by `Set.univ`. -/
instance instNonempty (ρ : MeasureLifting μ) (t : Ω) : Nonempty (ρ.LiftingSet t) :=
  ⟨⟨Set.univ, ρ.univ_mem_nhdsSets t⟩⟩

/-- `ρ.LiftingSet t` is directed under reverse inclusion via binary intersections. -/
instance instIsDirected (ρ : MeasureLifting μ) (t : Ω) :
    IsDirected (ρ.LiftingSet t) (· ≤ ·) where
  directed A B :=
    ⟨⟨A.1 ∩ B.1, ρ.inter_mem_nhdsSets t A.2 B.2⟩,
      Set.inter_subset_left, Set.inter_subset_right⟩

/-- The upper section `{B : ρ.LiftingSet t // B.1 ⊆ A.1}` of lifting neighborhoods contained
in `A`, identified with `Set.Ici A` under reverse inclusion. -/
abbrev sub (ρ : MeasureLifting μ) (t : Ω) (A : ρ.LiftingSet t) : Type _ :=
  Set.Ici A

/-- Characterization of membership in `Set.Ici A` for `ρ.LiftingSet t`. -/
@[grind =]
theorem mem_Ici_iff {ρ : MeasureLifting μ} {t : Ω} {A B : ρ.LiftingSet t} :
    B ∈ Set.Ici A ↔ B.1 ⊆ A.1 := Iff.rfl

/-- The upper section `LiftingSet.sub ρ t A` is nonempty, inhabited by `A` itself. -/
instance instNonemptySub (ρ : MeasureLifting μ) (t : Ω) (A : ρ.LiftingSet t) :
    Nonempty (LiftingSet.sub ρ t A) :=
  ⟨⟨A, Subset.rfl⟩⟩

/-- The upper section `LiftingSet.sub ρ t A` is directed under reverse inclusion. -/
instance instIsDirectedSub (ρ : MeasureLifting μ) (t : Ω) (A : ρ.LiftingSet t) :
    IsDirected (LiftingSet.sub ρ t A) (· ≤ ·) where
  directed B₁ B₂ :=
    ⟨⟨⟨B₁.1.1 ∩ B₂.1.1, ρ.inter_mem_nhdsSets t B₁.1.2 B₂.1.2⟩,
      Set.inter_subset_left.trans B₁.2⟩,
      Set.inter_subset_left, Set.inter_subset_right⟩

/-- The subtype inclusion `LiftingSet.sub ρ t A → ρ.LiftingSet t` is cofinal (`Tendsto` from
`Filter.atTop` to `Filter.atTop`). -/
theorem tendsto_coe_sub_atTop (ρ : MeasureLifting μ) (t : Ω) (A : ρ.LiftingSet t) :
    Filter.Tendsto (Subtype.val : LiftingSet.sub ρ t A → ρ.LiftingSet t)
      Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop.mpr fun C ↦ ?_
  refine Filter.eventually_atTop.mpr
    ⟨⟨⟨A.1 ∩ C.1, ρ.inter_mem_nhdsSets t A.2 C.2⟩, Set.inter_subset_left⟩, ?_⟩
  intro B hB
  exact Set.Subset.trans hB Set.inter_subset_right

end LiftingSet

end MeasureLifting

end LiftingNeighborhoods

section Witnesses

private lemma mem_iff_of_dirac_ae_eq {Ω : Type*} [MeasurableSpace Ω] {x : Ω} {μ : Measure Ω}
    (hμ : Measure.dirac x ≤ μ) {A B : Set Ω} (hab : (A : Set Ω) =ᵐ[μ] B) :
    x ∈ A ↔ x ∈ B := by
  by_contra hne
  have hxmem : x ∈ {z | ¬ (z ∈ A ↔ z ∈ B)} := hne
  have h0 : Measure.dirac x {z | ¬ (z ∈ A ↔ z ∈ B)} = 0 :=
    nonpos_iff_eq_zero.mp ((hμ _).trans (ae_iff.mp hab).le)
  rw [Measure.dirac_apply_of_mem hxmem] at h0
  exact one_ne_zero h0

/-- On any measurable space whose nonempty measurable sets all have strictly positive measure, the
identity map `id` is a `MeasureLifting`. -/
def MeasureLifting.id {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (hpos : ∀ ⦃A : Set Ω⦄, MeasurableSet A → μ A = 0 → A = ∅) :
    MeasureLifting μ where
  toFun := _root_.id
  measurableSet_apply' _ hA := hA
  ae_eq' _ _ := .rfl
  eq_of_ae_eq' A B hA hB hab := by
    have hsd : μ (A ∆ B) = 0 := measure_symmDiff_eq_zero_iff.mpr hab
    exact symmDiff_eq_empty.mp (hpos ((hA.diff hB).union (hB.diff hA)) hsd)
  apply_empty' := rfl
  apply_univ' := rfl
  apply_inter' _ _ _ _ := rfl
  apply_union' _ _ _ _ := rfl

/-- Canonical measure lifting on any discrete space equipped with counting measure. -/
noncomputable def MeasureLifting.count (Ω : Type*) [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] :
    MeasureLifting (Measure.count : Measure Ω) :=
  MeasureLifting.id Measure.count fun A _ hA ↦ by
    by_contra hne
    obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.mpr hne
    have hle : (1 : ℝ≥0∞) ≤ (Measure.count : Measure Ω) A := by
      simpa using measure_mono (μ := (Measure.count : Measure Ω))
        (Set.singleton_subset_iff.mpr hx)
    rw [hA] at hle
    exact absurd hle (by simp)

/-- Canonical measure lifting for a Dirac measure `Measure.dirac x` on any measurable space. -/
def MeasureLifting.dirac {Ω : Type*} [MeasurableSpace Ω] (x : Ω) :
    MeasureLifting (Measure.dirac x) where
  toFun A := {_y | x ∈ A}
  measurableSet_apply' A _ := by classical by_cases hx : x ∈ A <;> simp [hx]
  ae_eq' A hA := by
    classical
    by_cases hx : x ∈ A
    · have hset : ({_y | x ∈ A} : Set Ω) = Set.univ := by ext y; simp [hx]
      exact hset ▸ (ae_eq_univ.mpr (by rw [Measure.dirac_apply' _ hA.compl]; simp [hx])).symm
    · have hset : ({_y | x ∈ A} : Set Ω) = ∅ := by ext y; simp [hx]
      exact hset ▸ (ae_eq_empty.mpr (by rw [Measure.dirac_apply' _ hA]; simp [hx])).symm
  eq_of_ae_eq' A B _ _ hab := by
    have hx : x ∈ A ↔ x ∈ B := mem_iff_of_dirac_ae_eq le_rfl hab
    ext y; simp [hx]
  apply_empty' := by ext y; simp
  apply_univ' := by ext y; simp
  apply_inter' A B _ _ := by ext y; simp
  apply_union' A B _ _ := by ext y; simp

/-- Evaluation formula for `MeasureLifting.dirac`. -/
@[simp]
theorem MeasureLifting.dirac_apply {Ω : Type*} [MeasurableSpace Ω] (x : Ω) (A : Set Ω) :
    MeasureLifting.dirac x A = {_y | x ∈ A} := by rfl

/-- Lower density for `Measure.dirac x + Measure.dirac y` (`x ≠ y`) mapping `{x, y}` to `Set.univ`
and singletons `{x}`, `{y}` to themselves. -/
def LowerDensity.diracAdd {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {x y : Ω} (hxy : x ≠ y) :
    LowerDensity (Measure.dirac x + Measure.dirac y) where
  toFun A := {z | (x ∈ A ∧ y ∈ A) ∨ (x ∈ A ∧ z = x) ∨ (y ∈ A ∧ z = y)}
  measurableSet_apply' A _ := by
    classical
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
    · exact (by ext z; simp [hx, hy] :
        {z | (x ∈ A ∧ y ∈ A) ∨ (x ∈ A ∧ z = x) ∨ (y ∈ A ∧ z = y)} = Set.univ) ▸
        MeasurableSet.univ
    · exact (by ext z; simp [hx, hy] :
        {z | (x ∈ A ∧ y ∈ A) ∨ (x ∈ A ∧ z = x) ∨ (y ∈ A ∧ z = y)} = {x}) ▸
        MeasurableSet.singleton x
    · exact (by ext z; simp [hx, hy] :
        {z | (x ∈ A ∧ y ∈ A) ∨ (x ∈ A ∧ z = x) ∨ (y ∈ A ∧ z = y)} = {y}) ▸
        MeasurableSet.singleton y
    · exact (by ext z; simp [hx, hy] :
        {z | (x ∈ A ∧ y ∈ A) ∨ (x ∈ A ∧ z = x) ∨ (y ∈ A ∧ z = y)} = ∅) ▸
        MeasurableSet.empty
  ae_eq' A _ := by
    classical
    change ∀ᵐ z ∂(Measure.dirac x + Measure.dirac y),
      z ∈ ({z | (x ∈ A ∧ y ∈ A) ∨ (x ∈ A ∧ z = x) ∨ (y ∈ A ∧ z = y)} : Set Ω) ↔ z ∈ A
    rw [ae_iff, add_apply]
    simp only [Measure.dirac_apply, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;> simp [hx, hy, hxy, hxy.symm]
  eq_of_ae_eq' A B _ _ hab := by
    have hx := mem_iff_of_dirac_ae_eq (Measure.le_add_right le_rfl) hab
    have hy := mem_iff_of_dirac_ae_eq (Measure.le_add_left le_rfl) hab
    ext z; simp [hx, hy]
  apply_empty' := by ext z; simp
  apply_univ' := by ext z; simp
  apply_inter' A B _ _ := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    by_cases hzx : z = x <;> by_cases hzy : z = y <;> simp [hzx, hzy, hxy, hxy.symm] <;> tauto

/-- Evaluation formula for `LowerDensity.diracAdd`. -/
@[simp]
theorem LowerDensity.diracAdd_apply {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {x y : Ω} (hxy : x ≠ y) (A : Set Ω) :
    LowerDensity.diracAdd hxy A =
      {z | (x ∈ A ∧ y ∈ A) ∨ (x ∈ A ∧ z = x) ∨ (y ∈ A ∧ z = y)} := by rfl

/-- When `Ω` has a third point `z ∉ ({x, y} : Set Ω)`, `LowerDensity.diracAdd hxy` does not
preserve binary unions, separating lower densities from measure liftings. -/
theorem LowerDensity.not_apply_union_diracAdd {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {x y z : Ω} (hxy : x ≠ y) (hzx : z ≠ x) (hzy : z ≠ y) :
    LowerDensity.diracAdd hxy ({x} ∪ {y}) ≠
      LowerDensity.diracAdd hxy {x} ∪ LowerDensity.diracAdd hxy {y} := by
  intro heq
  have hz : z ∈ LowerDensity.diracAdd hxy ({x} ∪ {y}) := by simp [hxy]
  rw [heq] at hz
  simp [hxy, hxy.symm, hzx, hzy] at hz

end Witnesses

end PaperLib.MeasureTheory
