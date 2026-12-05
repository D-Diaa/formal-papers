module

/-
Copyright (c) 2026 The PaperLib contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import PaperLib.AlgebraicGeometry.DeformationTheory.ObstructionTheory
public import PaperLib.NumberTheory.ModularityLifting.SchlessingerCriterion.CompleteLocalAlg
public import PaperLib.NumberTheory.ModularityLifting.SchlessingerCriterion.PowerSeriesQuotient
public import Mathlib.RingTheory.Filtration
public import Mathlib.RingTheory.Nakayama

/-!
# Obstruction-Space Relation Bounds and Power-Series Quotient Presentations

Under standard Lean axioms, this module proves the obstruction presentation theorem for complete
Noetherian local hulls $R = \mathcal{O}[\![X_1, \dots, X_{d_1}]\!] / J$ of covariant deformation
functors $D : \mathcal{C}_{\mathcal{O}} \to \mathbf{Set}$ equipped with a complete linear
obstruction theory $(V, \mathrm{ob})$, following B. Mazur (*Deforming Galois representations*, in
*Galois Groups over $\mathbb{Q}$*, MSRI Publ. **16**, Springer, 1989, Section 1.6, Proposition 2)
and G. Böckle (*Deformations of Galois representations*, in *Elliptic Curves, Hilbert Modular Forms
and Galois Deformations*, Birkhäuser, 2013, Proposition 2.2, Theorem 2.4, and Corollary 2.5):
1. **Power-series `CNLAlg` objects and reduced relation space**: `presMvPowerSeriesCNLAlg`,
   `presMvPowerSeriesQuotCNLAlg`, `presQuotientEqCNLEquiv`, `presQuotientBotCNLEquiv`, and the
   finite-dimensional $k$-vector space `RelationsCotangent O k J` modeling $J / \mathfrak{m}_S J$.
2. **Artin–Rees truncation and cotangent-of-relations bound**: combining Artin–Rees, completeness of
   $(V, \mathrm{ob})$, formal smoothness of $\eta : h_R \to D$, `mvPowerSeriesAutOfCotangentId`, and
   the Artinian condition on $S / \mathfrak{m}_S^n$ gives
   `finrank_relationsCotangent_le_obstruction`.
3. **Nakayama minimal generation and unobstructed smoothness**: Nakayama's lemma yields
   `spanFinrank_eq_finrank_relationsCotangent`, `exists_relations_span_le_obstruction`,
   `exists_obstruction_presentation_cnlEquiv`, and `ideal_eq_bot_of_subsingleton_obstruction`.
4. **Concrete witnesses**: explicit instantiations on `maxIdealDefFunctor O k` (over $\mathbb{Z}_p$
   and $k$, with $V = 0$, $J = 0$, $R \cong \mathcal{O}[\![X_0]\!]$) and obstructed
   `sqZeroMaxIdealDefFunctor k k` ($d_1 = 1$, $d_2 = 1$, $J = (X_0^2)$, $k[\![X_0]\!] / (X_0^2)$).

## Main declarations
- `SchlessingerHull.presMvPowerSeriesCNLAlg`, `SchlessingerHull.presMvPowerSeriesQuotCNLAlg`,
  `SchlessingerHull.RelationsCotangent`,
  `SchlessingerHull.spanFinrank_eq_finrank_relationsCotangent`,
  `SchlessingerHull.finrank_relationsCotangent_le_obstruction`,
  `SchlessingerHull.exists_relations_span_le_obstruction`,
  `SchlessingerHull.exists_obstruction_presentation_cnlEquiv`.
- `SchlessingerHull.ideal_eq_bot_of_subsingleton_obstruction`,
  `SchlessingerHull.unobstructedQuotientCNLEquiv`, `SchlessingerHull.unobstructedFunctorCNLEquiv`,
  `SchlessingerHull.ideal_eq_bot_of_finrank_obstruction_eq_zero`,
  `SchlessingerHull.ideal_eq_bot_of_isUnobstructedFunctor`,
  `SchlessingerHull.padic_maxIdealDefFunctor_presentation_witness`,
  `SchlessingerHull.field_maxIdealDefFunctor_presentation_witness`,
  `SchlessingerHull.finrank_relationsCotangent_sqZeroRelIdeal`,
  `SchlessingerHull.sqZeroMaxIdealDefFunctor_presentation_witness`.
-/
@[expose] public section
open CategoryTheory IsLocalRing
open scoped TensorProduct
universe u w z
namespace SchlessingerHull
open TauCeti.Deformation TauCeti.Deformation.ArtinLocalAlg

/-! ### 1. Power-Series `CNLAlg` Objects and Quotient Equivalences -/
section PowerSeriesCNLAlg
/-- Every indeterminate `MvPowerSeries.X i` lies in `maximalIdeal (MvPowerSeries (Fin d) O)`. -/
theorem presX_mem_maximalIdeal {O : Type u} [CommRing O] [IsLocalRing O] {d : ℕ} (i : Fin d) :
    (MvPowerSeries.X i : MvPowerSeries (Fin d) O) ∈ maximalIdeal (MvPowerSeries (Fin d) O) := by
  rw [maximalIdeal_mvPowerSeries_eq_comap_constantCoeff, Ideal.mem_comap,
    MvPowerSeries.constantCoeff_X]
  exact zero_mem _

section CNLWrappers
variable (O k : Type u) [CommRing O] [IsNoetherianRing O] [IsLocalRing O]
  [IsAdicComplete (maximalIdeal O) O] [Field k] [Algebra O k] [IsResidueAlgebra O k]
/-- Complete Noetherian local augmented `O`-algebra `O⟦X₁, …, X_d⟧ ∈ Ĉ_O`. -/
noncomputable def presMvPowerSeriesCNLAlg (d : ℕ) : CNLAlg O k :=
  let _ : IsNoetherianRing (MvPowerSeries (Fin d) O) := isNoetherianRing_mvPowerSeries d
  let _ : IsAdicComplete (maximalIdeal (MvPowerSeries (Fin d) O)) (MvPowerSeries (Fin d) O) :=
    isAdicComplete_mvPowerSeries_maximalIdeal d
  ⟨MvPowerSeries (Fin d) O, mvPowAug O k d,
    mvPowAug_surjective (IsResidueAlgebra.surjective (O := O) (k := k)) d⟩

/-- Complete Noetherian local power-series quotient `O⟦X₁, …, X_d⟧ ⧸ J ∈ Ĉ_O`. -/
noncomputable def presMvPowerSeriesQuotCNLAlg (d : ℕ) (J : Ideal (MvPowerSeries (Fin d) O))
    (hJ : J ≤ maximalIdeal (MvPowerSeries (Fin d) O)) : CNLAlg O k :=
  (presMvPowerSeriesCNLAlg O k d).quotient J hJ
end CNLWrappers
section QuotientEquivs
variable {O k : Type u} [CommRing O] [Field k] [Algebra O k]
/-- Canonical `CNLEquiv` between `R.quotient J₁ h₁` and `R.quotient J₂ h₂` when `J₁ = J₂`. -/
def presQuotientEqCNLEquiv (R : CNLAlg O k) {J₁ J₂ : Ideal R.carrier}
    {h₁ : J₁ ≤ maximalIdeal R.carrier} {h₂ : J₂ ≤ maximalIdeal R.carrier} (heq : J₁ = J₂) :
    CNLEquiv (R.quotient J₁ h₁) (R.quotient J₂ h₂) where
  equiv := Ideal.quotientEquivAlgOfEq O heq
  aug_comp := AlgHom.ext fun x ↦ by
    obtain ⟨_, rfl⟩ := Ideal.Quotient.mk_surjective (I := J₁) x
    subst heq
    rfl

/-- Canonical `CNLEquiv` identifying the zero-ideal quotient `R.quotient ⊥ bot_le` with `R`. -/
def presQuotientBotCNLEquiv (R : CNLAlg O k) : CNLEquiv (R.quotient ⊥ bot_le) R :=
  CNLEquiv.ofCNLHomInv
    ⟨Ideal.Quotient.liftₐ (⊥ : Ideal R.carrier) (AlgHom.id O R.carrier) fun _ hx ↦
        Ideal.mem_bot.mp hx, AlgHom.ext fun x ↦ by
      obtain ⟨_, rfl⟩ := Ideal.Quotient.mk_surjective (I := (⊥ : Ideal R.carrier)) x
      rfl⟩
    (CNLHom.quotientMk R ⊥ bot_le)
    (CNLHom.ext <| AlgHom.ext fun x ↦ by
      obtain ⟨_, rfl⟩ := Ideal.Quotient.mk_surjective (I := (⊥ : Ideal R.carrier)) x
      rfl)
    (CNLHom.ext <| AlgHom.ext fun _ ↦ rfl)
end QuotientEquivs
end PowerSeriesCNLAlg

/-! ### 2. The Reduced Relation Space `J / 𝔪_S J` (`RelationsCotangent`) -/
section RelationsCotangent
/-- Submodule `(𝔪_S • J)` pulled back into `↥J` for an ideal `J` of `MvPowerSeries (Fin d) O`. -/
noncomputable def relationsSubmodule {O : Type u} [CommRing O] [IsLocalRing O] {d : ℕ}
    (J : Ideal (MvPowerSeries (Fin d) O)) : Submodule (MvPowerSeries (Fin d) O) ↥J :=
  Submodule.comap J.subtype (maximalIdeal (MvPowerSeries (Fin d) O) • J)

/-- Membership in `relationsSubmodule J` is membership of the underlying series in `𝔪_S * J`. -/
@[scoped simp] theorem mem_relationsSubmodule_iff {O : Type u} [CommRing O] [IsLocalRing O]
    {d : ℕ} {J : Ideal (MvPowerSeries (Fin d) O)} {x : ↥J} :
    x ∈ relationsSubmodule J ↔ x.1 ∈ maximalIdeal (MvPowerSeries (Fin d) O) * J := by
  rw [relationsSubmodule, Submodule.mem_comap, Submodule.subtype_apply, smul_eq_mul]

/-- The *reduced relation space* `J / 𝔪_S J` of an ideal `J` of `MvPowerSeries (Fin d) O`. -/
def RelationsCotangent (O _k : Type u) [CommRing O] [IsLocalRing O]
    {d : ℕ} (J : Ideal (MvPowerSeries (Fin d) O)) : Type u := ↥J ⧸ relationsSubmodule J
section QuotientAPI
variable {O k : Type u} [CommRing O] [IsLocalRing O] {d : ℕ}
/-- Additive group structure on the reduced relation space `RelationsCotangent O k J`. -/
noncomputable scoped instance instAddCommGroupRelationsCotangent
    (J : Ideal (MvPowerSeries (Fin d) O)) :
    AddCommGroup (RelationsCotangent O k J) :=
  Submodule.Quotient.addCommGroup (relationsSubmodule J)

variable (O k) in
/-- Quotient projection `↥J → RelationsCotangent O k J`. -/
noncomputable def RelationsCotangent.mk (J : Ideal (MvPowerSeries (Fin d) O)) (x : ↥J) :
    RelationsCotangent O k J := Quotient.mk'' x

variable (O k) in
/-- Surjectivity of `RelationsCotangent.mk O k J`. -/
theorem RelationsCotangent.mk_surjective (J : Ideal (MvPowerSeries (Fin d) O)) :
    Function.Surjective (RelationsCotangent.mk O k J) :=
  fun q ↦ Quotient.inductionOn' q fun x ↦ ⟨x, rfl⟩

/-- `RelationsCotangent.mk O k J` preserves `0`. -/
@[simp, grind =] theorem RelationsCotangent.mk_zero (J : Ideal (MvPowerSeries (Fin d) O)) :
    RelationsCotangent.mk O k J 0 = 0 := rfl

/-- Additivity of `RelationsCotangent.mk O k J`. -/
@[simp, grind =] theorem RelationsCotangent.mk_add (J : Ideal (MvPowerSeries (Fin d) O))
    (x y : ↥J) : RelationsCotangent.mk O k J (x + y) =
      RelationsCotangent.mk O k J x + RelationsCotangent.mk O k J y := rfl

/-- Subtraction compatibility of `RelationsCotangent.mk O k J`. -/
@[simp, grind =] theorem RelationsCotangent.mk_sub (J : Ideal (MvPowerSeries (Fin d) O))
    (x y : ↥J) : RelationsCotangent.mk O k J (x - y) =
      RelationsCotangent.mk O k J x - RelationsCotangent.mk O k J y := rfl

/-- `RelationsCotangent.mk O k J x = 0` iff `x.1 ∈ 𝔪_S * J`. -/
@[simp, grind =] theorem RelationsCotangent.mk_eq_zero_iff {J : Ideal (MvPowerSeries (Fin d) O)}
    {x : ↥J} :
    RelationsCotangent.mk O k J x = 0 ↔ x.1 ∈ maximalIdeal (MvPowerSeries (Fin d) O) * J := by
  rw [RelationsCotangent.mk, Submodule.Quotient.mk''_eq_mk]
  exact (Submodule.Quotient.mk_eq_zero (relationsSubmodule J)).trans mem_relationsSubmodule_iff

/-- Equality criterion for classes in `RelationsCotangent O k J`. -/
theorem RelationsCotangent.mk_eq_mk_iff {J : Ideal (MvPowerSeries (Fin d) O)} {x y : ↥J} :
    RelationsCotangent.mk O k J x = RelationsCotangent.mk O k J y ↔
      (x - y).1 ∈ maximalIdeal (MvPowerSeries (Fin d) O) * J := by
  rw [← sub_eq_zero, ← RelationsCotangent.mk_sub, RelationsCotangent.mk_eq_zero_iff]

/-- Eliminator out of `RelationsCotangent O k J` from a function invariant modulo `𝔪_S * J`. -/
noncomputable def RelationsCotangent.lift (J : Ideal (MvPowerSeries (Fin d) O)) {α : Sort*}
    (f : ↥J → α)
    (hf : ∀ x₁ x₂ : ↥J, (x₁ - x₂).1 ∈ maximalIdeal (MvPowerSeries (Fin d) O) * J → f x₁ = f x₂)
    (q : RelationsCotangent O k J) : α :=
  Quotient.liftOn' q f fun x₁ x₂ h ↦
    hf x₁ x₂ (mem_relationsSubmodule_iff.mp ((Submodule.quotientRel_def _).mp h))

/-- Evaluation of `RelationsCotangent.lift` on `RelationsCotangent.mk O k J x`. -/
@[simp, grind =] theorem RelationsCotangent.lift_mk (J : Ideal (MvPowerSeries (Fin d) O))
    {α : Sort*} (f : ↥J → α)
    (hf : ∀ x₁ x₂ : ↥J, (x₁ - x₂).1 ∈ maximalIdeal (MvPowerSeries (Fin d) O) * J → f x₁ = f x₂)
    (x : ↥J) :
    RelationsCotangent.lift (O := O) (k := k) J f hf (RelationsCotangent.mk O k J x) = f x := rfl
end QuotientAPI
section ModuleStructure
variable {O k : Type u} [CommRing O] [IsLocalRing O] [Field k] [Algebra O k]
  [IsResidueAlgebra O k] {d : ℕ}
/-- Congruence of `MvPowerSeries`-scaling modulo `𝔪_S * J` under equal residue augmentation. -/
theorem RelationsCotangent.smul_sub_mem_maximalIdeal_mul {J : Ideal (MvPowerSeries (Fin d) O)}
    {s₁ s₂ : MvPowerSeries (Fin d) O} (hs : mvPowAug O k d s₁ = mvPowAug O k d s₂) {x₁ x₂ : ↥J}
    (hx : (x₁ - x₂).1 ∈ maximalIdeal (MvPowerSeries (Fin d) O) * J) :
    (s₁ • x₁ - s₂ • x₂).1 ∈ maximalIdeal (MvPowerSeries (Fin d) O) * J := by
  have hker := ker_mvPowAug_eq_maximalIdeal (IsResidueAlgebra.ker_eq (O := O) (k := k)) d
  have hdiff : s₁ - s₂ ∈ maximalIdeal (MvPowerSeries (Fin d) O) := by
    rw [← hker, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, hs, sub_self]
  have hid : (s₁ • x₁ - s₂ • x₂).1 = (s₁ - s₂) * x₁.1 + s₂ * (x₁.1 - x₂.1) := by
    change s₁ * x₁.1 - s₂ * x₂.1 = (s₁ - s₂) * x₁.1 + s₂ * (x₁.1 - x₂.1)
    ring
  rw [hid]
  exact add_mem (Ideal.mul_mem_mul hdiff x₁.2) (Ideal.mul_mem_left _ s₂ hx)

/-- Scaling `RelationsCotangent.mk O k J x` depends only on `mvPowAug O k d s`. -/
theorem RelationsCotangent.mk_smul_eq_of_mvPowAug_eq {J : Ideal (MvPowerSeries (Fin d) O)}
    {s₁ s₂ : MvPowerSeries (Fin d) O} (hs : mvPowAug O k d s₁ = mvPowAug O k d s₂) (x : ↥J) :
    RelationsCotangent.mk O k J (s₁ • x) = RelationsCotangent.mk O k J (s₂ • x) :=
  RelationsCotangent.mk_eq_mk_iff.mpr
    (RelationsCotangent.smul_sub_mem_maximalIdeal_mul hs (by simp))

variable (O k d) in
/-- Chosen lift in `MvPowerSeries (Fin d) O` of a residue scalar `c : k`. -/
noncomputable def RelationsCotangent.scalarLift (c : k) : MvPowerSeries (Fin d) O :=
  (mvPowAug_surjective (IsResidueAlgebra.surjective (O := O) (k := k)) d c).choose

variable (O k d) in
/-- Right-inverse property `mvPowAug O k d (scalarLift O k d c) = c`. -/
@[grind =] theorem RelationsCotangent.mvPowAug_scalarLift (c : k) :
    mvPowAug O k d (RelationsCotangent.scalarLift O k d c) = c :=
  (mvPowAug_surjective (IsResidueAlgebra.surjective (O := O) (k := k)) d c).choose_spec

/-- Scalar action of `k` on `RelationsCotangent O k J` via lifted power-series scalars. -/
noncomputable def RelationsCotangent.smul (J : Ideal (MvPowerSeries (Fin d) O)) (c : k)
    (q : RelationsCotangent O k J) : RelationsCotangent O k J :=
  RelationsCotangent.lift (O := O) (k := k) J
    (fun x ↦ RelationsCotangent.mk O k J (RelationsCotangent.scalarLift O k d c • x))
    (fun _ _ hx ↦ RelationsCotangent.mk_eq_mk_iff.mpr
      (RelationsCotangent.smul_sub_mem_maximalIdeal_mul (k := k) rfl hx)) q

/-- Evaluation of `RelationsCotangent.smul` on `RelationsCotangent.mk O k J x`. -/
@[simp, grind =] theorem RelationsCotangent.smul_mk (J : Ideal (MvPowerSeries (Fin d) O))
    (c : k) (x : ↥J) : RelationsCotangent.smul J c (RelationsCotangent.mk O k J x) =
      RelationsCotangent.mk O k J (RelationsCotangent.scalarLift O k d c • x) := rfl

/-- Canonical `k`-vector space structure on `RelationsCotangent O k J` (`J / 𝔪_S J`). -/
noncomputable scoped instance instModuleRelationsCotangent (J : Ideal (MvPowerSeries (Fin d) O)) :
    Module k (RelationsCotangent O k J) where
  smul := RelationsCotangent.smul J
  one_smul q := by
    obtain ⟨x, rfl⟩ := RelationsCotangent.mk_surjective O k J q
    refine (RelationsCotangent.mk_smul_eq_of_mvPowAug_eq (s₂ := 1) ?_ x).trans
      (congrArg (RelationsCotangent.mk O k J) (one_smul _ x))
    rw [RelationsCotangent.mvPowAug_scalarLift, map_one]
  mul_smul a b q := by
    obtain ⟨x, rfl⟩ := RelationsCotangent.mk_surjective O k J q
    refine (RelationsCotangent.mk_smul_eq_of_mvPowAug_eq
      (s₂ := RelationsCotangent.scalarLift O k d a * RelationsCotangent.scalarLift O k d b)
      ?_ x).trans (congrArg (RelationsCotangent.mk O k J) (mul_smul _ _ x))
    rw [RelationsCotangent.mvPowAug_scalarLift, map_mul, RelationsCotangent.mvPowAug_scalarLift,
      RelationsCotangent.mvPowAug_scalarLift]
  smul_zero c := by
    change RelationsCotangent.mk O k J (RelationsCotangent.scalarLift O k d c • 0) = 0
    rw [smul_zero, RelationsCotangent.mk_zero]
  smul_add c q₁ q₂ := by
    obtain ⟨x, rfl⟩ := RelationsCotangent.mk_surjective O k J q₁
    obtain ⟨y, rfl⟩ := RelationsCotangent.mk_surjective O k J q₂
    change RelationsCotangent.smul J c (RelationsCotangent.mk O k J x +
        RelationsCotangent.mk O k J y) =
      RelationsCotangent.smul J c (RelationsCotangent.mk O k J x) +
        RelationsCotangent.smul J c (RelationsCotangent.mk O k J y)
    rw [← RelationsCotangent.mk_add, RelationsCotangent.smul_mk, RelationsCotangent.smul_mk,
      RelationsCotangent.smul_mk, smul_add, RelationsCotangent.mk_add]
  add_smul a b q := by
    obtain ⟨x, rfl⟩ := RelationsCotangent.mk_surjective O k J q
    change RelationsCotangent.smul J (a + b) (RelationsCotangent.mk O k J x) =
      RelationsCotangent.smul J a (RelationsCotangent.mk O k J x) +
        RelationsCotangent.smul J b (RelationsCotangent.mk O k J x)
    rw [RelationsCotangent.smul_mk, RelationsCotangent.smul_mk, RelationsCotangent.smul_mk,
      ← RelationsCotangent.mk_add, ← add_smul]
    refine RelationsCotangent.mk_smul_eq_of_mvPowAug_eq
      (s₂ := RelationsCotangent.scalarLift O k d a + RelationsCotangent.scalarLift O k d b) ?_ x
    rw [RelationsCotangent.mvPowAug_scalarLift, map_add, RelationsCotangent.mvPowAug_scalarLift,
      RelationsCotangent.mvPowAug_scalarLift]
  zero_smul q := by
    obtain ⟨x, rfl⟩ := RelationsCotangent.mk_surjective O k J q
    change RelationsCotangent.smul J 0 (RelationsCotangent.mk O k J x) = 0
    rw [RelationsCotangent.smul_mk]
    refine (RelationsCotangent.mk_smul_eq_of_mvPowAug_eq (s₂ := 0) ?_ x).trans ?_
    · rw [RelationsCotangent.mvPowAug_scalarLift, map_zero]
    · rw [zero_smul, RelationsCotangent.mk_zero]

/-- Power-series scalar compatibility `(mvPowAug O k d s) • mk x = mk (s • x)` on `J / 𝔪_S J`. -/
@[grind =] theorem RelationsCotangent.mvPowAug_smul_mk
    (J : Ideal (MvPowerSeries (Fin d) O)) (s : MvPowerSeries (Fin d) O) (x : ↥J) :
    mvPowAug O k d s • RelationsCotangent.mk O k J x = RelationsCotangent.mk O k J (s • x) :=
  RelationsCotangent.mk_smul_eq_of_mvPowAug_eq
    (RelationsCotangent.mvPowAug_scalarLift O k d (mvPowAug O k d s)) x

/-- Over a Noetherian local ring `O`, `RelationsCotangent O k J` is finite-dimensional over `k`. -/
scoped instance instModuleFiniteRelationsCotangent [IsNoetherianRing O]
    (J : Ideal (MvPowerSeries (Fin d) O)) : Module.Finite k (RelationsCotangent O k J) := by
  classical
  let _ : IsNoetherianRing (MvPowerSeries (Fin d) O) := isNoetherianRing_mvPowerSeries d
  obtain ⟨s, hs⟩ : (⊤ : Submodule (MvPowerSeries (Fin d) O) ↥J).FG := IsNoetherian.noetherian _
  let t : Finset (RelationsCotangent O k J) := s.image (RelationsCotangent.mk O k J)
  let K : Submodule k (RelationsCotangent O k J) :=
    Submodule.span k (t : Set (RelationsCotangent O k J))
  refine ⟨⟨t, eq_top_iff.mpr fun q _ ↦ ?_⟩⟩
  obtain ⟨x, rfl⟩ := RelationsCotangent.mk_surjective O k J q
  have hx : x ∈ Submodule.span (MvPowerSeries (Fin d) O) (s : Set ↥J) := hs.symm ▸ Submodule.mem_top
  exact Submodule.span_induction (p := fun y _ ↦ RelationsCotangent.mk O k J y ∈ K)
    (fun y hy ↦ Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hy)))
    K.zero_mem
    (fun u v _ _ hu hv ↦ (RelationsCotangent.mk_add (O := O) (k := k) J u v).symm ▸ K.add_mem hu hv)
    (fun r _ _ hu ↦ by
      rw [← RelationsCotangent.mvPowAug_smul_mk]
      exact K.smul_mem (mvPowAug O k d r) hu) hx
end ModuleStructure
end RelationsCotangent

/-! ### 3. Nilpotent Power-Series Evaluation Points and Artin–Rees Truncation -/
section ArtinReesTruncation
section NilpotentEvalPoint
variable {O k : Type u} [CommRing O] [IsNoetherianRing O] [IsLocalRing O]
  [IsAdicComplete (maximalIdeal O) O] [Field k] [Algebra O k] [IsResidueAlgebra O k] {d : ℕ}
/-- Point in `(proRepFunctor (presMvPowerSeriesCNLAlg O k d)).obj A` evaluating `X i ↦ a i`. -/
noncomputable def presMvPowEvalPoint {A : ArtinLocalAlg O k}
    (a : Fin d → A.obj.left) (ha : ∀ i, a i ∈ maximalIdeal A.obj.left) :
    (proRepFunctor (presMvPowerSeriesCNLAlg O k d)).obj A :=
  let ψ := mvPowerSeriesEvalOfNilpotent (Λ := O) (exists_maximalIdeal_pow_eq_bot A).choose_spec a ha
  ⟨ψ, by
    have hk_bot : maximalIdeal k ^ 1 = (⊥ : Ideal k) := by
      rw [pow_one, IsLocalRing.maximalIdeal_eq_bot]
    have hzero : ∀ _ : Fin d, (0 : k) ∈ maximalIdeal k := fun _ ↦ zero_mem _
    have h1 := mvPowerSeriesEvalOfNilpotent_unique (Λ := O) hk_bot (fun _ ↦ (0 : k)) hzero
      (A.augmentation.comp ψ) fun i ↦ by
        change A.augmentation (ψ (MvPowerSeries.X i)) = 0
        rw [mvPowerSeriesEvalOfNilpotent_X]
        exact ArtinLocalAlg.augmentation_eq_zero_iff.mpr (ha i)
    have h2 := mvPowerSeriesEvalOfNilpotent_unique (Λ := O) hk_bot (fun _ ↦ (0 : k)) hzero
      (mvPowAug O k d) fun i ↦ by
        change mvPowAug O k d (MvPowerSeries.X i) = 0
        simp
    exact h1.trans h2.symm⟩

/-- `presMvPowEvalPoint a ha` sends `MvPowerSeries.X i` to `a i`. -/
@[scoped simp, grind =] theorem presMvPowEvalPoint_apply_X {A : ArtinLocalAlg O k}
    (a : Fin d → A.obj.left) (ha : ∀ i, a i ∈ maximalIdeal A.obj.left) (i : Fin d) :
    (presMvPowEvalPoint (k := k) a ha).1 (MvPowerSeries.X i) = a i :=
  mvPowerSeriesEvalOfNilpotent_X (exists_maximalIdeal_pow_eq_bot A).choose_spec a ha i

/-- Uniqueness of `presMvPowEvalPoint a ha` from its values on `MvPowerSeries.X i`. -/
theorem presMvPowEvalPoint_eq_of_apply_X {A : ArtinLocalAlg O k}
    (a : Fin d → A.obj.left) (ha : ∀ i, a i ∈ maximalIdeal A.obj.left)
    (φ : (proRepFunctor (presMvPowerSeriesCNLAlg O k d)).obj A)
    (hφ : ∀ i, φ.1 (MvPowerSeries.X i) = a i) : presMvPowEvalPoint (k := k) a ha = φ :=
  Subtype.ext (mvPowerSeriesEvalOfNilpotent_unique (Λ := O)
    (exists_maximalIdeal_pow_eq_bot A).choose_spec a ha φ.1 hφ).symm

/-- Functoriality of `presMvPowEvalPoint` along morphisms `g : A ⟶ B` in `ArtinLocalAlg O k`. -/
theorem proRepFunctor_map_presMvPowEvalPoint {A B : ArtinLocalAlg O k} (g : A ⟶ B)
    (a : Fin d → A.obj.left) (ha : ∀ i, a i ∈ maximalIdeal A.obj.left)
    (hb : ∀ i, g.hom.left.hom (a i) ∈ maximalIdeal B.obj.left) :
    (proRepFunctor (presMvPowerSeriesCNLAlg O k d)).map g (presMvPowEvalPoint (k := k) a ha) =
      presMvPowEvalPoint (k := k) (fun i ↦ g.hom.left.hom (a i)) hb :=
  (presMvPowEvalPoint_eq_of_apply_X (fun i ↦ g.hom.left.hom (a i)) hb _ fun i ↦ by
    change g.hom.left.hom ((presMvPowEvalPoint (k := k) a ha).1 (MvPowerSeries.X i)) = _
    rw [presMvPowEvalPoint_apply_X]).symm

private noncomputable def mvPowEndNatTrans (Y : Fin d → MvPowerSeries (Fin d) O)
    (hY : ∀ i : Fin d, Y i ∈ maximalIdeal (MvPowerSeries (Fin d) O)) :
    proRepFunctor (presMvPowerSeriesCNLAlg O k d) ⟶
      proRepFunctor (presMvPowerSeriesCNLAlg O k d) where
  app _ := TypeCat.ofHom fun φ ↦ presMvPowEvalPoint (k := k) (fun i ↦ φ.1 (Y i))
    (fun i ↦ proRepFunctor_mem_maximalIdeal φ (hY i))
  naturality _ _ g := ConcreteCategory.hom_ext _ _ fun φ ↦
    (proRepFunctor_map_presMvPowEvalPoint g (fun i ↦ φ.1 (Y i))
      (fun i ↦ proRepFunctor_mem_maximalIdeal φ (hY i))
      (fun i ↦ proRepFunctor_mem_maximalIdeal
        ((proRepFunctor (presMvPowerSeriesCNLAlg O k d)).map g φ) (hY i))).symm

private noncomputable def mvPowerSeriesEndOfMaximalIdeal (Y : Fin d → MvPowerSeries (Fin d) O)
    (hY : ∀ i : Fin d, Y i ∈ maximalIdeal (MvPowerSeries (Fin d) O)) :
    CNLHom (presMvPowerSeriesCNLAlg O k d) (presMvPowerSeriesCNLAlg O k d) :=
  cnlHomOfNatTrans (mvPowEndNatTrans (k := k) Y hY)

private lemma mvPowerSeriesEndOfMaximalIdeal_X (Y : Fin d → MvPowerSeries (Fin d) O)
    (hY : ∀ i : Fin d, Y i ∈ maximalIdeal (MvPowerSeries (Fin d) O)) (i : Fin d) :
    (mvPowerSeriesEndOfMaximalIdeal (O := O) (k := k) Y hY).hom (MvPowerSeries.X i) = Y i := by
  let P := presMvPowerSeriesCNLAlg O k d
  refine P.eq_of_mk_pow_succ_eq fun n ↦ ?_
  let p_n := cnlPowQuotPoint P (n + 1) (Nat.succ_pos n)
  exact (cnlHomOfNatTrans_mk_pow_succ (mvPowEndNatTrans (k := k) Y hY) (MvPowerSeries.X i) n).trans
    ((presMvPowEvalPoint_apply_X (k := k) (fun j ↦ p_n.1 (Y j))
      (fun j ↦ proRepFunctor_mem_maximalIdeal p_n (hY j)) i).trans
      (cnlPowQuotPoint_apply P (n + 1) (Nat.succ_pos n) (Y i)))

private lemma comp_mvPowerSeriesEndOfMaximalIdeal_eq (Y : Fin d → MvPowerSeries (Fin d) O)
    (hY : ∀ i : Fin d, Y i ∈ maximalIdeal (MvPowerSeries (Fin d) O)) (A : ArtinLocalAlg O k)
    (φ : (proRepFunctor (presMvPowerSeriesCNLAlg O k d)).obj A)
    (α : MvPowerSeries (Fin d) O →ₐ[O] A.obj.left)
    (hα : ∀ i : Fin d, α (MvPowerSeries.X i) = φ.1 (Y i)) :
    φ.1.comp (mvPowerSeriesEndOfMaximalIdeal (O := O) (k := k) Y hY).hom = α := by
  let Φ : MvPowerSeries (Fin d) O →ₐ[O] MvPowerSeries (Fin d) O :=
    (mvPowerSeriesEndOfMaximalIdeal (O := O) (k := k) Y hY).hom
  have hpow := (exists_maximalIdeal_pow_eq_bot A).choose_spec
  have hmem : ∀ i : Fin d, φ.1 (Y i) ∈ maximalIdeal A.obj.left :=
    fun i ↦ proRepFunctor_mem_maximalIdeal φ (hY i)
  have h1 := mvPowerSeriesEvalOfNilpotent_unique (Λ := O) hpow (fun i ↦ φ.1 (Y i)) hmem
    (φ.1.comp Φ) fun i ↦ congrArg φ.1 (mvPowerSeriesEndOfMaximalIdeal_X Y hY i)
  exact h1.trans (mvPowerSeriesEvalOfNilpotent_unique (Λ := O) hpow _ hmem α hα).symm
end NilpotentEvalPoint
private lemma exists_pow_inf_le_maximalIdeal_mul {O : Type u} [CommRing O] [IsNoetherianRing O]
    [IsLocalRing O] {d : ℕ} (J : Ideal (MvPowerSeries (Fin d) O)) :
    ∃ n : ℕ, 2 ≤ n ∧ maximalIdeal (MvPowerSeries (Fin d) O) ^ n ⊓ J ≤
      maximalIdeal (MvPowerSeries (Fin d) O) * J := by
  let S := MvPowerSeries (Fin d) O
  let 𝔪 := maximalIdeal S
  let _ : IsNoetherianRing S := isNoetherianRing_mvPowerSeries d
  obtain ⟨k₀, hk₀⟩ := Ideal.exists_pow_inf_eq_pow_smul 𝔪 (J : Submodule S S)
  let n : ℕ := max (k₀ + 1) 2
  have hnk : k₀ ≤ n := (Nat.le_succ k₀).trans (le_max_left (k₀ + 1) 2)
  have hsub_pos : 1 ≤ n - k₀ := by omega
  refine ⟨n, le_max_right (k₀ + 1) 2, fun x hx ↦ ?_⟩
  have hx' : x ∈ 𝔪 ^ n • (⊤ : Submodule S S) ⊓ (J : Submodule S S) := by
    rwa [smul_eq_mul, Ideal.mul_top]
  rw [hk₀ n hnk] at hx'
  have hpow_le : 𝔪 ^ (n - k₀) ≤ 𝔪 := (Ideal.pow_le_pow_right hsub_pos).trans (pow_one 𝔪).le
  have hmem := Submodule.smul_mono hpow_le inf_le_right hx'
  rwa [smul_eq_mul] at hmem

private lemma sup_pow_inf_eq_maximalIdeal_mul {S : Type u} [CommRing S] [IsLocalRing S]
    {J : Ideal S} {n : ℕ} (hAR : maximalIdeal S ^ n ⊓ J ≤ maximalIdeal S * J) :
    (maximalIdeal S * J ⊔ maximalIdeal S ^ n) ⊓ J = maximalIdeal S * J := by
  refine le_antisymm (fun x ⟨hx_sup, hxJ⟩ ↦ ?_) (le_inf le_sup_left Ideal.mul_le_right)
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx_sup
  have hbJ : b ∈ J := by
    have hsub : a + b - a ∈ J := sub_mem hxJ (Ideal.mul_le_right ha)
    rwa [add_sub_cancel_left] at hsub
  exact add_mem ha (hAR ⟨hb, hbJ⟩)

private lemma mul_sup_pow_le_maximalIdeal_mul_sup_pow {S : Type u} [CommRing S] [IsLocalRing S]
    (J : Ideal S) (n : ℕ) :
    maximalIdeal S * (J ⊔ maximalIdeal S ^ n) ≤ maximalIdeal S * J ⊔ maximalIdeal S ^ n := by
  rw [Ideal.mul_sup]
  refine sup_le le_sup_left ?_
  rw [← pow_succ']
  exact (Ideal.pow_le_pow_right (Nat.le_succ n)).trans le_sup_right
section ArtinReesQuotients
variable {O k : Type u} [CommRing O] [IsNoetherianRing O] [IsLocalRing O] [Field k] [Algebra O k]
  {d : ℕ}
private lemma mvPowQuotArtinHom_mem_ker_iff {hπ : Function.Surjective (algebraMap O k)}
    {I₁ I₂ : Ideal (MvPowerSeries (Fin d) O)} {h₁ : I₁ ≤ maximalIdeal (MvPowerSeries (Fin d) O)}
    {hp₁ : ∃ N : ℕ, maximalIdeal (MvPowerSeries (Fin d) O) ^ N ≤ I₁}
    {h₂ : I₂ ≤ maximalIdeal (MvPowerSeries (Fin d) O)}
    {hp₂ : ∃ N : ℕ, maximalIdeal (MvPowerSeries (Fin d) O) ^ N ≤ I₂}
    (hle : I₁ ≤ I₂) (s : MvPowerSeries (Fin d) O) :
    (Ideal.Quotient.mk I₁ s : MvPowerSeries (Fin d) O ⧸ I₁) ∈
      RingHom.ker (mvPowQuotArtinHom (O := O) (k := k) (hπ := hπ) (h₁ := h₁) (hp₁ := hp₁)
        (h₂ := h₂) (hp₂ := hp₂) hle).hom.left.hom ↔ s ∈ I₂ := by
  have h : ((mvPowQuotArtinHom (O := O) (k := k) (hπ := hπ) (h₁ := h₁) (hp₁ := hp₁)
      (h₂ := h₂) (hp₂ := hp₂) hle).hom.left.hom (Ideal.Quotient.mk I₁ s) :
      MvPowerSeries (Fin d) O ⧸ I₂) = Ideal.Quotient.mk I₂ s := mvPowQuotArtinHom_apply_mk hle s
  exact ⟨fun hk ↦ Ideal.Quotient.eq_zero_iff_mem.mp (h.symm.trans hk),
    fun hs ↦ h.trans (Ideal.Quotient.eq_zero_iff_mem.mpr hs)⟩

private lemma isAnnihilatedHom_mvPowQuotArtinHom {hπ : Function.Surjective (algebraMap O k)}
    {I₁ I₂ : Ideal (MvPowerSeries (Fin d) O)} {h₁ : I₁ ≤ maximalIdeal (MvPowerSeries (Fin d) O)}
    {hp₁ : ∃ N : ℕ, maximalIdeal (MvPowerSeries (Fin d) O) ^ N ≤ I₁}
    {h₂ : I₂ ≤ maximalIdeal (MvPowerSeries (Fin d) O)}
    {hp₂ : ∃ N : ℕ, maximalIdeal (MvPowerSeries (Fin d) O) ^ N ≤ I₂}
    (hle : I₁ ≤ I₂) (hann : maximalIdeal (MvPowerSeries (Fin d) O) * I₂ ≤ I₁) :
    IsAnnihilatedHom (mvPowQuotArtinHom (O := O) (k := k) (hπ := hπ) (h₁ := h₁) (hp₁ := hp₁)
      (h₂ := h₂) (hp₂ := hp₂) hle) where
  surjective := mvPowQuotArtinHom_surjective hle
  maximalIdeal_mul_ker := by
    let E := mvPowQuotArtin O k hπ d I₁ h₁ hp₁
    rw [eq_bot_iff, Ideal.mul_le]
    intro u hu v hv
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective (I := I₁) u
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective (I := I₁) v
    have ha_max : a ∈ maximalIdeal (MvPowerSeries (Fin d) O) := by
      have haug0 : E.augmentation (Ideal.Quotient.mk I₁ a) = 0 :=
        ArtinLocalAlg.augmentation_eq_zero_iff.mpr hu
      rw [mvPowQuotArtin_augmentation_mk] at haug0
      rw [← ker_mvPowAug_eq_maximalIdeal_of_surjective hπ d]
      exact haug0
    have hb_I₂ : b ∈ I₂ := (mvPowQuotArtinHom_mem_ker_iff hle b).mp hv
    rw [Ideal.mem_bot]
    change (Ideal.Quotient.mk I₁ a * Ideal.Quotient.mk I₁ b : MvPowerSeries (Fin d) O ⧸ I₁) = 0
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]
    exact hann (Ideal.mul_mem_mul ha_max hb_I₂)
variable [IsResidueAlgebra O k]
private noncomputable def artinReesBase {J : Ideal (MvPowerSeries (Fin d) O)}
    (hJ_max : J ≤ maximalIdeal (MvPowerSeries (Fin d) O)) {n : ℕ} (hn1 : 1 ≤ n) :
    ArtinLocalAlg O k :=
  mvPowQuotArtin O k (IsResidueAlgebra.surjective (O := O) (k := k)) d
    (J ⊔ maximalIdeal (MvPowerSeries (Fin d) O) ^ n)
    (sup_le hJ_max (Ideal.pow_le_self (by omega))) ⟨n, le_sup_right⟩

private noncomputable def artinReesTotal (J : Ideal (MvPowerSeries (Fin d) O)) {n : ℕ}
    (hn1 : 1 ≤ n) : ArtinLocalAlg O k :=
  mvPowQuotArtin O k (IsResidueAlgebra.surjective (O := O) (k := k)) d
    (maximalIdeal (MvPowerSeries (Fin d) O) * J ⊔ maximalIdeal (MvPowerSeries (Fin d) O) ^ n)
    (sup_le Ideal.mul_le_left (Ideal.pow_le_self (by omega))) ⟨n, le_sup_right⟩

private noncomputable def artinReesExtHom {J : Ideal (MvPowerSeries (Fin d) O)}
    (hJ_max : J ≤ maximalIdeal (MvPowerSeries (Fin d) O)) {n : ℕ} (hn1 : 1 ≤ n) :
    artinReesTotal (k := k) J hn1 ⟶ artinReesBase (k := k) hJ_max hn1 :=
  mvPowQuotArtinHom (sup_le_sup_right Ideal.mul_le_right _)

private instance instIsAnnihilatedHomArtinReesExtHom {J : Ideal (MvPowerSeries (Fin d) O)}
    (hJ_max : J ≤ maximalIdeal (MvPowerSeries (Fin d) O)) {n : ℕ} (hn1 : 1 ≤ n) :
    IsAnnihilatedHom (artinReesExtHom (k := k) hJ_max hn1) :=
  isAnnihilatedHom_mvPowQuotArtinHom (sup_le_sup_right Ideal.mul_le_right _)
    (mul_sup_pow_le_maximalIdeal_mul_sup_pow J n)

private noncomputable def relationsToAnnihilatedKerEquiv {J : Ideal (MvPowerSeries (Fin d) O)}
    (hJ_max : J ≤ maximalIdeal (MvPowerSeries (Fin d) O)) {n : ℕ} (hn1 : 1 ≤ n)
    (hAR : maximalIdeal (MvPowerSeries (Fin d) O) ^ n ⊓ J ≤
      maximalIdeal (MvPowerSeries (Fin d) O) * J) :
    RelationsCotangent O k J ≃ₗ[k] AnnihilatedKer (artinReesExtHom (k := k) hJ_max hn1) := by
  let p_n := artinReesExtHom (k := k) hJ_max hn1
  let I_E : Ideal (MvPowerSeries (Fin d) O) :=
    maximalIdeal (MvPowerSeries (Fin d) O) * J ⊔ maximalIdeal (MvPowerSeries (Fin d) O) ^ n
  have hmem_ker : ∀ s ∈ J,
      (Ideal.Quotient.mk I_E s : MvPowerSeries (Fin d) O ⧸ I_E) ∈ RingHom.ker p_n.hom.left.hom :=
    fun s hs ↦ (mvPowQuotArtinHom_mem_ker_iff _ s).mpr (Ideal.mem_sup_left hs)
  let toKer : RelationsCotangent O k J →ₗ[k] AnnihilatedKer p_n :=
    { toFun := RelationsCotangent.lift (O := O) (k := k) J
        (fun x ↦ ⟨Ideal.Quotient.mk I_E x.1, hmem_ker x.1 x.2⟩)
        fun _ _ hx ↦ AnnihilatedKer.ext <| Ideal.Quotient.eq.mpr (Ideal.mem_sup_left hx)
      map_add' := fun q₁ q₂ ↦ by
        obtain ⟨x, rfl⟩ := RelationsCotangent.mk_surjective O k J q₁
        obtain ⟨y, rfl⟩ := RelationsCotangent.mk_surjective O k J q₂
        rw [← RelationsCotangent.mk_add, RelationsCotangent.lift_mk, RelationsCotangent.lift_mk,
          RelationsCotangent.lift_mk]
        exact AnnihilatedKer.ext (map_add (Ideal.Quotient.mk I_E) x.1 y.1)
      map_smul' := fun c q ↦ by
        obtain ⟨x, rfl⟩ := RelationsCotangent.mk_surjective O k J q
        obtain ⟨s, rfl⟩ := mvPowAug_surjective (IsResidueAlgebra.surjective (O := O) (k := k)) d c
        rw [RingHom.id_apply, RelationsCotangent.mvPowAug_smul_mk, RelationsCotangent.lift_mk,
          RelationsCotangent.lift_mk]
        apply AnnihilatedKer.ext
        have haug : (artinReesTotal (k := k) J hn1).augmentation
            (Ideal.Quotient.mk I_E s : MvPowerSeries (Fin d) O ⧸ I_E) = mvPowAug O k d s :=
          mvPowQuotArtin_augmentation_mk _ d I_E _ ⟨n, le_sup_right⟩ s
        rw [AnnihilatedKer.smul_val_of_augmentation p_n haug]
        exact map_mul (Ideal.Quotient.mk I_E) s x.1 }
  refine LinearEquiv.ofBijective toKer ⟨fun q₁ q₂ hq ↦ ?_, fun z ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := RelationsCotangent.mk_surjective O k J q₁
    obtain ⟨y, rfl⟩ := RelationsCotangent.mk_surjective O k J q₂
    have hdiff_E : x.1 - y.1 ∈ I_E := Ideal.Quotient.eq.mp (congrArg AnnihilatedKer.val hq)
    exact RelationsCotangent.mk_eq_mk_iff.mpr
      ((sup_pow_inf_eq_maximalIdeal_mul hAR) ▸ ⟨hdiff_E, sub_mem x.2 y.2⟩)
  · obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (I := I_E) z.val
    obtain ⟨j, hj, m, hm, rfl⟩ :=
      Submodule.mem_sup.mp ((mvPowQuotArtinHom_mem_ker_iff _ b).mp (hb.symm ▸ z.property))
    refine ⟨RelationsCotangent.mk O k J ⟨j, hj⟩, AnnihilatedKer.ext ?_⟩
    change Ideal.Quotient.mk I_E j = z.val
    rw [← hb, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_sup_right hm), add_zero]
end ArtinReesQuotients
private lemma false_of_ideal_map_lt_artinian_ringEquiv {A : Type*} [CommRing A]
    [IsArtinianRing A] (e : A ≃+* A) {M : Ideal A} (hlt : M.map e.toRingHom < M) : False := by
  have hcomp : e.symm.toRingHom.comp e.toRingHom = RingHom.id A := RingHom.ext e.symm_apply_apply
  have hleft_inv : ∀ K : Ideal A, (K.map e.toRingHom).map e.symm.toRingHom = K := fun K ↦ by
    rw [Ideal.map_map, hcomp, Ideal.map_id]
  have hstrict : StrictMono (Ideal.map e.toRingHom) := fun K₁ K₂ h12 ↦
    lt_of_le_of_ne (Ideal.map_mono h12.le) fun heq ↦
      h12.ne ((hleft_inv K₁).symm.trans ((congrArg (Ideal.map e.symm.toRingHom) heq).trans
        (hleft_inv K₂)))
  let chain : ℕ → Ideal A := fun m ↦ Nat.rec M (fun _ Km ↦ Km.map e.toRingHom) m
  have hstep : ∀ m : ℕ, chain (m + 1) < chain m := fun m ↦ Nat.rec hlt (fun _ ih ↦ hstrict ih) m
  let f : ℕ →o (Ideal A)ᵒᵈ := ⟨fun m ↦ OrderDual.toDual (chain m),
    fun _ _ h ↦ (strictAnti_nat_of_succ_lt hstep).antitone h⟩
  obtain ⟨ν, hν⟩ := IsArtinian.monotone_stabilizes f
  exact (hstep ν).ne (congrArg OrderDual.ofDual (hν (ν + 1) (Nat.le_succ ν))).symm

private lemma map_maximalIdeal_pow_ringEquiv {S : Type*} [CommRing S] [IsLocalRing S]
    (e : S ≃+* S) (n : ℕ) : (maximalIdeal S ^ n).map e.toRingHom = maximalIdeal S ^ n := by
  have hker : RingHom.ker e.toRingHom ≤ maximalIdeal S := by
    rw [(RingHom.injective_iff_ker_eq_bot e.toRingHom).mp e.injective]
    exact bot_le
  have hmax : (maximalIdeal S).map e.toRingHom = maximalIdeal S :=
    IsLocalRing.eq_maximalIdeal
      (Ideal.IsMaximal.map_of_surjective_of_ker_le (f := e.toRingHom) e.surjective hker)
  rw [Ideal.map_pow, hmax]

private lemma false_of_mvPowerSeriesAut_map_ideal_lt {O : Type u} [CommRing O] [IsNoetherianRing O]
    [IsLocalRing O] {d : ℕ} (Φ_aut : MvPowerSeries (Fin d) O ≃ₐ[O] MvPowerSeries (Fin d) O)
    {J I_ℓ : Ideal (MvPowerSeries (Fin d) O)} {n : ℕ} (hn1 : 1 ≤ n)
    (hpow_ℓ : maximalIdeal (MvPowerSeries (Fin d) O) ^ n ≤ I_ℓ)
    (hle_ℓR : I_ℓ ≤ J ⊔ maximalIdeal (MvPowerSeries (Fin d) O) ^ n)
    (hmapJ : J.map Φ_aut.toRingEquiv.toRingHom ≤ I_ℓ) {t₀ : MvPowerSeries (Fin d) O}
    (ht₀_R : t₀ ∈ J ⊔ maximalIdeal (MvPowerSeries (Fin d) O) ^ n) (ht₀_not_ℓ : t₀ ∉ I_ℓ) :
    False := by
  let S := MvPowerSeries (Fin d) O
  let 𝔪 := maximalIdeal S
  let _ : IsNoetherianRing S := isNoetherianRing_mvPowerSeries d
  let _ : IsArtinianRing (S ⧸ 𝔪 ^ n) :=
    isArtinianRing_quotient_of_pow_le (Ideal.pow_le_self (by omega)) ⟨n, le_rfl⟩
  let e : S ≃+* S := Φ_aut.toRingEquiv
  let eBar : (S ⧸ 𝔪 ^ n) ≃+* (S ⧸ 𝔪 ^ n) :=
    Ideal.quotientEquiv (𝔪 ^ n) (𝔪 ^ n) e (map_maximalIdeal_pow_ringEquiv e n).symm
  let mk_n : S →+* S ⧸ 𝔪 ^ n := Ideal.Quotient.mk (𝔪 ^ n)
  have heBar_comp : eBar.toRingHom.comp mk_n = mk_n.comp e.toRingHom := RingHom.ext fun _ ↦ rfl
  let M : Ideal (S ⧸ 𝔪 ^ n) := (J ⊔ 𝔪 ^ n).map mk_n
  let N : Ideal (S ⧸ 𝔪 ^ n) := I_ℓ.map mk_n
  have hmap_R : (J ⊔ 𝔪 ^ n).map e.toRingHom ≤ I_ℓ := by
    rw [Ideal.map_sup, map_maximalIdeal_pow_ringEquiv e n]
    exact sup_le hmapJ hpow_ℓ
  have hMe_le_N : M.map eBar.toRingHom ≤ N := by
    dsimp only [M, N]
    rw [Ideal.map_map, heBar_comp, ← Ideal.map_map]
    exact Ideal.map_mono hmap_R
  have hN_lt_M : N < M := lt_of_le_of_ne (Ideal.map_mono hle_ℓR) fun hNM ↦ ht₀_not_ℓ <| by
    obtain ⟨u, hu, hut⟩ := (Ideal.mem_map_iff_of_surjective mk_n Ideal.Quotient.mk_surjective).mp
      (Eq.mp (congrArg (mk_n t₀ ∈ ·) hNM.symm) (Ideal.mem_map_of_mem mk_n ht₀_R))
    have hsum : t₀ = u + (t₀ - u) := by ring
    rw [hsum]
    exact add_mem hu (hpow_ℓ (Ideal.Quotient.eq.mp hut.symm))
  exact false_of_ideal_map_lt_artinian_ringEquiv eBar (lt_of_le_of_lt hMe_le_N hN_lt_M)
end ArtinReesTruncation

/-! ### 4. Tensor-Dual Pairing and the Cotangent-of-Relations Bound -/
section RelationsBound
section TensorDual
variable {k : Type u} [Field k] {V : Type z} [AddCommGroup V] [Module k V]
  {K : Type u} [AddCommGroup K] [Module k K]
private noncomputable def tensorDualPairing (ω : V ⊗[k] K) : Module.Dual k V →ₗ[k] K where
  toFun φ := TensorProduct.lid k K (LinearMap.rTensor K φ ω)
  map_add' _ _ := by
    induction ω using TensorProduct.inductionOn with
    | tmul _ _ => simp
    | add _ _ ih₁ ih₂ =>
      simp only [map_add, ih₁, ih₂]
      abel
  map_smul' _ _ := by
    rw [RingHom.id_apply]
    induction ω using TensorProduct.inductionOn with
    | tmul _ _ => simp
    | add _ _ ih₁ ih₂ => simp only [map_add, smul_add, ih₁, ih₂]

private lemma eq_sum_basis_tmul_tensorDualPairing {r : ℕ} (b : Module.Basis (Fin r) k V)
    (ω : V ⊗[k] K) : ω = ∑ j : Fin r, b j ⊗ₜ[k] tensorDualPairing ω (b.coord j) := by
  induction ω using TensorProduct.inductionOn with
  | tmul v x =>
    have hterm : ∀ j : Fin r,
        b j ⊗ₜ[k] tensorDualPairing (v ⊗ₜ[k] x) (b.coord j) = ((b.coord j v) • b j) ⊗ₜ[k] x :=
      fun j ↦ (TensorProduct.smul_tmul (b.coord j v) (b j) x).symm
    simp_rw [hterm, ← TensorProduct.sum_tmul]
    have hv : (∑ j : Fin r, (b.coord j v) • b j) = v := b.sum_repr v
    rw [hv]
  | add ω₁ ω₂ ih₁ ih₂ =>
    have hpair : ∀ j : Fin r, tensorDualPairing (ω₁ + ω₂) (b.coord j) =
        tensorDualPairing ω₁ (b.coord j) + tensorDualPairing ω₂ (b.coord j) :=
      fun _ ↦ by simp [tensorDualPairing]
    simp_rw [hpair, TensorProduct.tmul_add, Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) ih₁ ih₂

private lemma finrank_le_of_forall_lTensor_eq_zero [Module.Finite k V]
    (ω : V ⊗[k] K) (hann : ∀ ℓ : Module.Dual k K, LinearMap.lTensor V ℓ ω = 0 → ℓ = 0) :
    Module.finrank k K ≤ Module.finrank k V := by
  let b : Module.Basis (Fin (Module.finrank k V)) k V := Module.finBasis k V
  let c : Fin (Module.finrank k V) → K := fun j ↦ tensorDualPairing ω (b.coord j)
  let W : Submodule k K := Submodule.span k (Set.range c)
  have hW_ann : W.dualAnnihilator = ⊥ := eq_bot_iff.mpr fun ℓ hℓ ↦ by
    rw [Submodule.mem_bot]
    apply hann ℓ
    rw [eq_sum_basis_tmul_tensorDualPairing b ω, map_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [LinearMap.lTensor_tmul,
      (Submodule.mem_dualAnnihilator ℓ).mp hℓ (c j) (Submodule.subset_span ⟨j, rfl⟩),
      TensorProduct.tmul_zero]
  calc
    Module.finrank k K = Module.finrank k (⊤ : Submodule k K) := (finrank_top k K).symm
    _ = Module.finrank k W := by rw [Submodule.dualAnnihilator_eq_bot_iff.mp hW_ann]
    _ ≤ Fintype.card (Fin (Module.finrank k V)) := finrank_range_le_card c
    _ = Module.finrank k V := Fintype.card_fin (Module.finrank k V)
end TensorDual
/-- Core obstruction-lifting step (Mazur 1989, §1.6, Prop. 2 and Böckle 2013, Thm. 2.4). -/
private lemma exists_ob_annihilatedKer_trivial_annihilator {O k : Type u} [CommRing O]
    [IsNoetherianRing O] [IsLocalRing O] [IsAdicComplete (maximalIdeal O) O]
    [Field k] [Algebra O k] [IsResidueAlgebra O k] {D : ArtinLocalAlg O k ⥤ Type u}
    {V : Type z} [AddCommGroup V] [Module k V] (O_D : ObstructionTheory D V) (hO : O_D.IsComplete)
    {d₁ : ℕ} {J : Ideal (MvPowerSeries (Fin d₁) O)} (hJ : J ≤ firstOrderMvIdeal O d₁)
    (η : proRepFunctor ((presMvPowerSeriesCNLAlg O k d₁).quotient J
      (hJ.trans (firstOrderMvIdeal_le_maximalIdeal O d₁))) ⟶ D)
    [hη : IsFormallySmoothNatTrans η] {n : ℕ} (hn2 : 2 ≤ n) :
    ∃ ω : V ⊗[k] AnnihilatedKer (artinReesExtHom (k := k)
      (hJ.trans (firstOrderMvIdeal_le_maximalIdeal O d₁)) (by omega : 1 ≤ n)),
      ∀ ℓ : Module.Dual k (AnnihilatedKer (artinReesExtHom (k := k)
        (hJ.trans (firstOrderMvIdeal_le_maximalIdeal O d₁)) (by omega : 1 ≤ n))),
        LinearMap.lTensor V ℓ ω = 0 → ℓ = 0 := by
  let hπ := IsResidueAlgebra.surjective (O := O) (k := k)
  let S := MvPowerSeries (Fin d₁) O
  let 𝔪 := maximalIdeal S
  have hJ_max : J ≤ 𝔪 := hJ.trans (firstOrderMvIdeal_le_maximalIdeal O d₁)
  have hn1 : 1 ≤ n := by omega
  let E_n := artinReesTotal (k := k) J hn1
  let R_n := artinReesBase (k := k) hJ_max hn1
  let p_n : E_n ⟶ R_n := artinReesExtHom (k := k) hJ_max hn1
  let R := (presMvPowerSeriesCNLAlg O k d₁).quotient J hJ_max
  let q_n : (proRepFunctor R).obj R_n :=
    ⟨(Ideal.Quotient.factorₐ O (le_sup_left : J ≤ J ⊔ 𝔪 ^ n) : (S ⧸ J) →ₐ[O] (S ⧸ (J ⊔ 𝔪 ^ n))),
      AlgHom.ext fun x ↦ by
        obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective (I := J) x
        exact mvPowQuotArtin_augmentation_mk hπ d₁ (J ⊔ 𝔪 ^ n) _ ⟨n, le_sup_right⟩ s⟩
  refine ⟨O_D.ob p_n (η.app R_n q_n), fun ℓ hℓ_ob ↦ ?_⟩
  by_contra hℓ_ne
  obtain ⟨u₀, hu₀⟩ : ∃ u : AnnihilatedKer p_n, ℓ u ≠ 0 := by
    by_contra! hall
    exact hℓ_ne (LinearMap.ext hall)
  let w₀ : AnnihilatedKer p_n := (ℓ u₀)⁻¹ • u₀
  have hℓ_w₀ : ℓ w₀ = 1 := by
    change ℓ ((ℓ u₀)⁻¹ • u₀) = 1
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hu₀]
  let I_E : Ideal S := 𝔪 * J ⊔ 𝔪 ^ n
  let I_R : Ideal S := J ⊔ 𝔪 ^ n
  have hmem_ker_of_R : ∀ s ∈ I_R,
      (Ideal.Quotient.mk I_E s : S ⧸ I_E) ∈ RingHom.ker p_n.hom.left.hom :=
    fun s hs ↦ (mvPowQuotArtinHom_mem_ker_iff _ s).mpr hs
  obtain ⟨t₀, ht₀_eq⟩ := Ideal.Quotient.mk_surjective (I := I_E) w₀.val
  have ht₀_R : t₀ ∈ I_R := (mvPowQuotArtinHom_mem_ker_iff _ t₀).mp (ht₀_eq.symm ▸ w₀.property)
  let I_ℓ : Ideal S :=
    { carrier := { s : S | ∃ hs : s ∈ I_R, ℓ ⟨Ideal.Quotient.mk I_E s, hmem_ker_of_R s hs⟩ = 0 }
      zero_mem' := ⟨zero_mem I_R, by
        have hz : (⟨Ideal.Quotient.mk I_E 0, hmem_ker_of_R 0 (zero_mem I_R)⟩ :
            AnnihilatedKer p_n) = 0 := AnnihilatedKer.ext (map_zero _)
        rw [hz, map_zero]⟩
      add_mem' := fun {a b} ⟨ha, hℓa⟩ ⟨hb, hℓb⟩ ↦ ⟨add_mem ha hb, by
        have hsum : (⟨Ideal.Quotient.mk I_E (a + b), hmem_ker_of_R _ (add_mem ha hb)⟩ :
            AnnihilatedKer p_n) = ⟨Ideal.Quotient.mk I_E a, hmem_ker_of_R a ha⟩ +
            ⟨Ideal.Quotient.mk I_E b, hmem_ker_of_R b hb⟩ := AnnihilatedKer.ext (map_add _ a b)
        rw [hsum, map_add, hℓa, hℓb, add_zero]⟩
      smul_mem' := fun r {s} ⟨hs, hℓs⟩ ↦ by
        rw [smul_eq_mul]
        refine ⟨Ideal.mul_mem_left I_R r hs, ?_⟩
        have haug : E_n.augmentation (Ideal.Quotient.mk I_E r : S ⧸ I_E) = mvPowAug O k d₁ r :=
          mvPowQuotArtin_augmentation_mk hπ d₁ I_E _ ⟨n, le_sup_right⟩ r
        let u_s : AnnihilatedKer p_n := ⟨Ideal.Quotient.mk I_E s, hmem_ker_of_R s hs⟩
        have hsmul : (⟨Ideal.Quotient.mk I_E (r * s),
            hmem_ker_of_R (r * s) (Ideal.mul_mem_left I_R r hs)⟩ : AnnihilatedKer p_n) =
            mvPowAug O k d₁ r • u_s := AnnihilatedKer.ext <| by
          rw [AnnihilatedKer.smul_val_of_augmentation p_n haug u_s]
          exact map_mul (Ideal.Quotient.mk I_E) r s
        rw [hsmul, map_smul, hℓs, smul_zero] }
  have hle_Eℓ : I_E ≤ I_ℓ := fun s hs ↦
    have hsR : s ∈ I_R := sup_le_sup_right Ideal.mul_le_right (𝔪 ^ n) hs
    ⟨hsR, by
      have hz : (⟨Ideal.Quotient.mk I_E s, hmem_ker_of_R s hsR⟩ : AnnihilatedKer p_n) = 0 :=
        AnnihilatedKer.ext (Ideal.Quotient.eq_zero_iff_mem.mpr hs)
      rw [hz, map_zero]⟩
  have hle_ℓR : I_ℓ ≤ I_R := fun _ ⟨hs, _⟩ ↦ hs
  have ht₀_not_ℓ : t₀ ∉ I_ℓ := fun ⟨_, h0⟩ ↦ one_ne_zero <| by
    have hw : (⟨Ideal.Quotient.mk I_E t₀, hmem_ker_of_R t₀ ht₀_R⟩ : AnnihilatedKer p_n) = w₀ :=
      AnnihilatedKer.ext ht₀_eq
    rwa [hw, hℓ_w₀] at h0
  have hpow_ℓ : 𝔪 ^ n ≤ I_ℓ := le_sup_right.trans hle_Eℓ
  have hI_ℓ_le : I_ℓ ≤ 𝔪 := hle_ℓR.trans (sup_le hJ_max (Ideal.pow_le_self (by omega)))
  let B_ℓ := mvPowQuotArtin O k hπ d₁ I_ℓ hI_ℓ_le ⟨n, hpow_ℓ⟩
  let π_ℓ : E_n ⟶ B_ℓ := mvPowQuotArtinHom hle_Eℓ
  let q_ℓ : B_ℓ ⟶ R_n := mvPowQuotArtinHom hle_ℓR
  let _ : IsAnnihilatedHom q_ℓ := isAnnihilatedHom_mvPowQuotArtinHom hle_ℓR
    ((mul_sup_pow_le_maximalIdeal_mul_sup_pow J n).trans hle_Eℓ)
  have hcomm : π_ℓ ≫ q_ℓ = p_n ≫ 𝟙 R_n :=
    (mvPowQuotArtinHom_comp hle_Eℓ hle_ℓR).trans (Category.comp_id p_n).symm
  let tBar : B_ℓ.obj.left := Ideal.Quotient.mk I_ℓ t₀
  have htBar_ne : tBar ≠ 0 := fun h0 ↦ ht₀_not_ℓ (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  have hdecomp : ∀ (s : S) (hs : s ∈ I_R) (r : S),
      mvPowAug O k d₁ r = ℓ ⟨Ideal.Quotient.mk I_E s, hmem_ker_of_R s hs⟩ →
        s - r * t₀ ∈ I_ℓ := fun s hs r hr ↦ by
    have hsub_R : s - r * t₀ ∈ I_R := sub_mem hs (Ideal.mul_mem_left I_R r ht₀_R)
    refine ⟨hsub_R, ?_⟩
    have haug : E_n.augmentation (Ideal.Quotient.mk I_E r : S ⧸ I_E) = mvPowAug O k d₁ r :=
      mvPowQuotArtin_augmentation_mk hπ d₁ I_E _ ⟨n, le_sup_right⟩ r
    have heq_ker : (⟨Ideal.Quotient.mk I_E (s - r * t₀), hmem_ker_of_R _ hsub_R⟩ :
        AnnihilatedKer p_n) =
        ⟨Ideal.Quotient.mk I_E s, hmem_ker_of_R s hs⟩ - mvPowAug O k d₁ r • w₀ := by
      apply AnnihilatedKer.ext
      rw [AnnihilatedKer.sub_val, AnnihilatedKer.smul_val_of_augmentation p_n haug w₀, ← ht₀_eq]
      change Ideal.Quotient.mk I_E (s - r * t₀) =
        Ideal.Quotient.mk I_E s - Ideal.Quotient.mk I_E r * Ideal.Quotient.mk I_E t₀
      rw [map_sub, map_mul]
    rw [heq_ker, map_sub, map_smul, hℓ_w₀, smul_eq_mul, mul_one, hr, sub_self]
  have hker_qℓ : RingHom.ker q_ℓ.hom.left.hom = Ideal.span {tBar} := by
    apply le_antisymm
    · intro y hy
      obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective (I := I_ℓ) y
      have hy0 : s ∈ I_R := (mvPowQuotArtinHom_mem_ker_iff hle_ℓR s).mp hy
      obtain ⟨r, hr⟩ := mvPowAug_surjective hπ d₁
        (ℓ ⟨Ideal.Quotient.mk I_E s, hmem_ker_of_R s hy0⟩)
      let rBar : B_ℓ.obj.left := Ideal.Quotient.mk I_ℓ r
      let sBar : B_ℓ.obj.left := Ideal.Quotient.mk I_ℓ s
      have heq_mk : sBar = rBar * tBar :=
        (Ideal.Quotient.eq.mpr (hdecomp s hy0 r hr)).trans (map_mul (Ideal.Quotient.mk I_ℓ) r t₀)
      change sBar ∈ Ideal.span {tBar}
      rw [heq_mk]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self tBar)
    · rw [Ideal.span_singleton_le_iff_mem]
      exact (mvPowQuotArtinHom_mem_ker_iff hle_ℓR t₀).mpr ht₀_R
  let e_ℓ : k ≃ₗ[k] AnnihilatedKer q_ℓ := smallExtKerLinearEquiv q_ℓ htBar_ne hker_qℓ
  have hkerMap_eq : annihilatedKerMap p_n q_ℓ π_ℓ (𝟙 R_n) hcomm = e_ℓ.toLinearMap.comp ℓ := by
    ext u
    obtain ⟨s, hs_eq⟩ := Ideal.Quotient.mk_surjective (I := I_E) u.val
    have hs_R : s ∈ I_R := (mvPowQuotArtinHom_mem_ker_iff _ s).mp (hs_eq.symm ▸ u.property)
    have hu_mk : (⟨Ideal.Quotient.mk I_E s, hmem_ker_of_R s hs_R⟩ : AnnihilatedKer p_n) = u :=
      AnnihilatedKer.ext hs_eq
    obtain ⟨r, hr⟩ := mvPowAug_surjective hπ d₁ (ℓ u)
    have hmem_ℓ := hdecomp s hs_R r (hr.trans (congrArg ℓ hu_mk.symm))
    have haugB : B_ℓ.augmentation (Ideal.Quotient.mk I_ℓ r : B_ℓ.obj.left) = ℓ u :=
      (mvPowQuotArtin_augmentation_mk hπ d₁ I_ℓ hI_ℓ_le ⟨n, hpow_ℓ⟩ r).trans hr
    rw [annihilatedKerMap_apply_val, LinearMap.comp_apply, LinearEquiv.coe_coe,
      smallExtKerLinearEquiv_apply_val, AnnihilatedKer.smul_val_of_augmentation q_ℓ haugB]
    have hπs : (π_ℓ.hom.left.hom u.val : S ⧸ I_ℓ) = Ideal.Quotient.mk I_ℓ s :=
      (congrArg π_ℓ.hom.left.hom hs_eq.symm).trans (mvPowQuotArtinHom_apply_mk hle_Eℓ s)
    exact hπs.trans ((Ideal.Quotient.eq.mpr hmem_ℓ).trans (map_mul (Ideal.Quotient.mk I_ℓ) r t₀))
  have hob_qℓ : O_D.ob q_ℓ (η.app R_n q_n) = 0 := by
    have hnat := O_D.naturality p_n q_ℓ π_ℓ (𝟙 R_n) hcomm (η.app R_n q_n)
    rw [Functor.map_id_apply, hkerMap_eq, LinearMap.lTensor_comp, LinearMap.comp_apply, hℓ_ob,
      map_zero] at hnat
    exact hnat
  obtain ⟨ξ_lift, hξ_lift⟩ := hO.exists_of_ob_eq_zero q_ℓ hob_qℓ
  obtain ⟨ψ, hψ⟩ := hη.surjective_relativeLiftingMap q_ℓ (mvPowQuotArtinHom_surjective hle_ℓR)
    ⟨(q_n, ξ_lift), hξ_lift.symm⟩
  have hψ_proj : (proRepFunctor R).map q_ℓ ψ = q_n := congrArg (fun z ↦ z.1.1) hψ
  choose Y hY_mk using fun i : Fin d₁ ↦ Ideal.Quotient.mk_surjective (I := I_ℓ)
    (ψ.1 (Ideal.Quotient.mk J (MvPowerSeries.X i) : R.carrier))
  have hIR_le_J0 : I_R ≤ firstOrderMvIdeal O d₁ :=
    sup_le hJ ((Ideal.pow_le_pow_right hn2).trans (maximalIdeal_sq_le_firstOrderMvIdeal O d₁))
  have hY_cot : ∀ i : Fin d₁, Y i - MvPowerSeries.X i ∈ firstOrderMvIdeal O d₁ := fun i ↦ by
    have hqY : (q_ℓ.hom.left.hom (Ideal.Quotient.mk I_ℓ (Y i)) : S ⧸ I_R) =
        Ideal.Quotient.mk I_R (MvPowerSeries.X i) := by
      rw [hY_mk i]
      exact DFunLike.congr_fun (congrArg Subtype.val hψ_proj)
        (Ideal.Quotient.mk J (MvPowerSeries.X i))
    exact hIR_le_J0
      (Ideal.Quotient.eq.mp ((mvPowQuotArtinHom_apply_mk hle_ℓR (Y i)).symm.trans hqY))
  have hY_max : ∀ i : Fin d₁, Y i ∈ 𝔪 := fun i ↦ by
    have hsum : Y i = MvPowerSeries.X i + (Y i - MvPowerSeries.X i) := by ring
    rw [hsum]
    exact add_mem (presX_mem_maximalIdeal i) (firstOrderMvIdeal_le_maximalIdeal O d₁ (hY_cot i))
  let Φ : S →ₐ[O] S := (mvPowerSeriesEndOfMaximalIdeal (O := O) (k := k) Y hY_max).hom
  have hΦ_cot : ∀ i : Fin d₁,
      Φ (MvPowerSeries.X i) - MvPowerSeries.X i ∈ firstOrderMvIdeal O d₁ := fun i ↦ by
    have hΦX : Φ (MvPowerSeries.X i) = Y i :=
      mvPowerSeriesEndOfMaximalIdeal_X (O := O) (k := k) Y hY_max i
    rw [hΦX]
    exact hY_cot i
  let Φ_aut : S ≃ₐ[O] S := mvPowerSeriesAutOfCotangentId Φ hΦ_cot
  let π_B : (proRepFunctor (presMvPowerSeriesCNLAlg O k d₁)).obj B_ℓ :=
    ⟨Ideal.Quotient.mkₐ O I_ℓ, AlgHom.ext fun s ↦
      mvPowQuotArtin_augmentation_mk hπ d₁ I_ℓ hI_ℓ_le ⟨n, hpow_ℓ⟩ s⟩
  have hπB_comp : π_B.1.comp Φ = ψ.1.comp (Ideal.Quotient.mkₐ O J) :=
    comp_mvPowerSeriesEndOfMaximalIdeal_eq Y hY_max B_ℓ π_B (ψ.1.comp (Ideal.Quotient.mkₐ O J))
      fun i ↦ (hY_mk i).symm
  have hmapJ : J.map Φ_aut.toRingEquiv.toRingHom ≤ I_ℓ :=
    Ideal.map_le_iff_le_comap.mpr fun f hf ↦ by
      rw [Ideal.mem_comap]
      change Φ f ∈ I_ℓ
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      have hev : (Ideal.Quotient.mk I_ℓ (Φ f) : B_ℓ.obj.left) =
          ψ.1 (Ideal.Quotient.mk J f : R.carrier) := DFunLike.congr_fun hπB_comp f
      exact (hev.trans (congrArg ψ.1 (Ideal.Quotient.eq_zero_iff_mem.mpr hf))).trans (map_zero ψ.1)
  exact false_of_mvPowerSeriesAut_map_ideal_lt Φ_aut hn1 hpow_ℓ hle_ℓR hmapJ ht₀_R ht₀_not_ℓ

/-- Equivalence between `IsFormallySmoothNatTrans` and `IsSmallExtSmoothNatTrans`. -/
theorem isFormallySmoothNatTrans_iff_isSmallExtSmoothNatTrans {O k : Type u} [CommRing O]
    [Field k] [Algebra O k] {F G : ArtinLocalAlg O k ⥤ Type w} (η : F ⟶ G) :
    IsFormallySmoothNatTrans η ↔ IsSmallExtSmoothNatTrans η := by
  rw [isFormallySmoothNatTrans_iff_forall_isSmallExtension, isSmallExtSmoothNatTrans_iff]
  refine ⟨fun h A' A p hp ⟨⟨x, y'⟩, hxy⟩ ↦ ?_, fun h A' A p hp ⟨⟨x, y'⟩, hxy⟩ ↦ ?_⟩
  · obtain ⟨x', hx'⟩ := h p hp ⟨(x, y'), hxy.symm⟩
    exact ⟨x', Subtype.ext (Prod.ext (congrArg (·.1.1) hx') (congrArg (·.1.2) hx'))⟩
  · obtain ⟨x', hx'⟩ := h p hp ⟨(x, y'), hxy.symm⟩
    exact ⟨x', Subtype.ext (Prod.ext (congrArg (·.1.1) hx') (congrArg (·.1.2) hx'))⟩

/-- **Obstruction Presentation Bound** (Mazur 1989, §1.6, Prop. 2 and Böckle 2013, Prop. 2.2 &
Thm. 2.4, `\label{thm:ml-sc-obstruction-presentation}` (1)). -/
theorem finrank_relationsCotangent_le_obstruction {O k : Type u} [CommRing O] [IsNoetherianRing O]
    [IsLocalRing O] [IsAdicComplete (maximalIdeal O) O] [Field k] [Algebra O k]
    [IsResidueAlgebra O k] {D : ArtinLocalAlg O k ⥤ Type u} {V : Type z} [AddCommGroup V]
    [Module k V] [Module.Finite k V] (O_D : ObstructionTheory D V) (hO : O_D.IsComplete)
    {d₁ : ℕ} (J : Ideal (MvPowerSeries (Fin d₁) O)) (hJ : J ≤ firstOrderMvIdeal O d₁)
    (η : proRepFunctor ((presMvPowerSeriesCNLAlg O k d₁).quotient J
      (hJ.trans (firstOrderMvIdeal_le_maximalIdeal O d₁))) ⟶ D) [IsFormallySmoothNatTrans η] :
    Module.finrank k (RelationsCotangent O k J) ≤ Module.finrank k V := by
  obtain ⟨n, hn2, hAR⟩ := exists_pow_inf_le_maximalIdeal_mul J
  have hJ_max : J ≤ maximalIdeal (MvPowerSeries (Fin d₁) O) :=
    hJ.trans (firstOrderMvIdeal_le_maximalIdeal O d₁)
  have hn1 : 1 ≤ n := by omega
  let eKer := relationsToAnnihilatedKerEquiv (k := k) hJ_max hn1 hAR
  obtain ⟨ω, hω⟩ := exists_ob_annihilatedKer_trivial_annihilator O_D hO hJ η hn2
  rw [eKer.finrank_eq]
  exact finrank_le_of_forall_lTensor_eq_zero ω hω
end RelationsBound

/-! ### 5. Nakayama Minimal Generation, `d₂`-Relation Presentations, and Unobstructedness -/
section NakayamaPresentation
/-- If every `f j` lies in `firstOrderMvIdeal O d₁`, so does `Ideal.span (Set.range f)`. -/
theorem span_range_le_firstOrderMvIdeal {O : Type u} [CommRing O] [IsLocalRing O] {d₁ d₂ : ℕ}
    {f : Fin d₂ → MvPowerSeries (Fin d₁) O} (hf : ∀ j, f j ∈ firstOrderMvIdeal O d₁) :
    Ideal.span (Set.range f) ≤ firstOrderMvIdeal O d₁ := by
  rw [Ideal.span_le]
  rintro _ ⟨j, rfl⟩
  exact hf j
section PureNakayama
variable {O k : Type u} [CommRing O] [IsNoetherianRing O] [IsLocalRing O] [Field k] [Algebra O k]
  [IsResidueAlgebra O k]
/-- **Nakayama minimal-generator lifting**: if `finrank k (RelationsCotangent O k J) ≤ d₂`, then
`J` is generated by `d₂` power series `f : Fin d₂ → MvPowerSeries (Fin d₁) O` belonging to `J`. -/
theorem exists_span_range_eq_of_finrank_relationsCotangent_le {d₁ d₂ : ℕ}
    (J : Ideal (MvPowerSeries (Fin d₁) O))
    (hrank : Module.finrank k (RelationsCotangent O k J) ≤ d₂) :
    ∃ f : Fin d₂ → MvPowerSeries (Fin d₁) O,
      (∀ j : Fin d₂, f j ∈ J) ∧ J = Ideal.span (Set.range f) := by
  let S := MvPowerSeries (Fin d₁) O
  let 𝔪 := maximalIdeal S
  let _ : IsNoetherianRing S := isNoetherianRing_mvPowerSeries d₁
  let m : ℕ := Module.finrank k (RelationsCotangent O k J)
  let b : Module.Basis (Fin m) k (RelationsCotangent O k J) :=
    Module.finBasis k (RelationsCotangent O k J)
  choose g₀ hg₀ using fun i : Fin m ↦ RelationsCotangent.mk_surjective O k J (b i)
  let f : Fin d₂ → S := fun j ↦ if hj : j.1 < m then (g₀ ⟨j.1, hj⟩).1 else 0
  have hf_mem : ∀ j : Fin d₂, f j ∈ J := fun j ↦ by
    dsimp only [f]
    split_ifs with hj
    · exact (g₀ ⟨j.1, hj⟩).2
    · exact zero_mem J
  refine ⟨f, hf_mem, le_antisymm ?_ (by
    rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    exact hf_mem j)⟩
  let N : Ideal S := Ideal.span (Set.range f)
  refine Submodule.le_of_le_smul_of_le_jacobson (IsNoetherian.noetherian J)
    (IsLocalRing.ringJacobson_eq_maximalIdeal S).ge fun x hx ↦ ?_
  let q : RelationsCotangent O k J := RelationsCotangent.mk O k J ⟨x, hx⟩
  choose c hc using fun i : Fin m ↦
    mvPowAug_surjective (IsResidueAlgebra.surjective (O := O) (k := k)) d₁ (b.repr q i)
  let y : ↥J := ∑ i : Fin m, c i • g₀ i
  have hy_N : y.1 ∈ N := by
    change J.subtype (∑ i : Fin m, c i • g₀ i) ∈ N
    rw [map_sum]
    refine Ideal.sum_mem N fun i _ ↦ ?_
    let j : Fin d₂ := ⟨i.1, i.2.trans_le hrank⟩
    have hfj : f j = (g₀ i).1 := by simp [f, j, i.2]
    change c i * (g₀ i).1 ∈ N
    rw [← hfj]
    exact Ideal.mul_mem_left N (c i) (Ideal.subset_span ⟨j, rfl⟩)
  have hmk_y : RelationsCotangent.mk O k J y = q := by
    have hmap_sum : ∀ s : Finset (Fin m), RelationsCotangent.mk O k J (∑ i ∈ s, c i • g₀ i) =
        ∑ i ∈ s, mvPowAug O k d₁ (c i) • b i := fun s ↦ by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, RelationsCotangent.mk_add, ih,
          ← RelationsCotangent.mvPowAug_smul_mk, hg₀ a]
    rw [hmap_sum Finset.univ]
    simp_rw [hc]
    exact b.sum_repr q
  have hdiff_mul : x - y.1 ∈ 𝔪 • (J : Submodule S S) := by
    rw [smul_eq_mul]
    exact RelationsCotangent.mk_eq_mk_iff.mp hmk_y.symm
  have hdecomp : x = y.1 + (x - y.1) := by ring
  rw [hdecomp]
  exact Submodule.add_mem_sup hy_N hdiff_mul

/-- Nakayama identity: `J.spanFinrank = finrank k (RelationsCotangent O k J)`. -/
theorem spanFinrank_eq_finrank_relationsCotangent {d : ℕ} (J : Ideal (MvPowerSeries (Fin d) O)) :
    J.spanFinrank = Module.finrank k (RelationsCotangent O k J) := by
  let S := MvPowerSeries (Fin d) O
  let _ : IsNoetherianRing S := isNoetherianRing_mvPowerSeries d
  apply le_antisymm
  · classical
    obtain ⟨f, _, hspan⟩ := exists_span_range_eq_of_finrank_relationsCotangent_le (k := k) J le_rfl
    have hrange : Set.range f = ↑(Finset.univ.image f) := by
      ext x
      simp
    rw [congrArg Submodule.spanFinrank hspan]
    refine (Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_range f)).trans ?_
    rw [hrange, Set.ncard_coe_finset]
    exact Finset.card_image_le.trans (by simp)
  · classical
    let K := RelationsCotangent O k J
    obtain ⟨s, hs_card, hs_span⟩ :=
      Submodule.FG.exists_span_finset_card_eq_spanFinrank (IsNoetherian.noetherian J)
    let gen : { a : S // a ∈ s } → K :=
      fun a ↦ RelationsCotangent.mk O k J ⟨a.1, hs_span ▸ Ideal.subset_span a.2⟩
    have hspan_top : Submodule.span k (Set.range gen) = ⊤ := eq_top_iff.mpr fun q _ ↦ by
      obtain ⟨x, rfl⟩ := RelationsCotangent.mk_surjective O k J q
      refine Submodule.span_induction
        (p := fun y hy ↦
          RelationsCotangent.mk O k J ⟨y, hs_span ▸ hy⟩ ∈ Submodule.span k (Set.range gen))
        (fun y hy ↦ Submodule.subset_span ⟨⟨y, hy⟩, rfl⟩)
        (by
          change RelationsCotangent.mk O k J 0 ∈ _
          rw [RelationsCotangent.mk_zero]
          exact Submodule.zero_mem _)
        (fun u v hu hv ihu ihv ↦ by
          change RelationsCotangent.mk O k J (⟨u, hs_span ▸ hu⟩ + ⟨v, hs_span ▸ hv⟩) ∈ _
          rw [RelationsCotangent.mk_add]
          exact Submodule.add_mem _ ihu ihv)
        (fun r u hu ihu ↦ by
          change RelationsCotangent.mk O k J (r • ⟨u, hs_span ▸ hu⟩) ∈ _
          rw [← RelationsCotangent.mvPowAug_smul_mk]
          exact Submodule.smul_mem _ (mvPowAug O k d r) ihu) (hs_span.symm ▸ x.2)
    calc
      Module.finrank k K = Module.finrank k (⊤ : Submodule k K) := (finrank_top k K).symm
      _ = Module.finrank k (Submodule.span k (Set.range gen)) := by rw [hspan_top]
      _ ≤ Fintype.card { a : S // a ∈ s } := finrank_range_le_card gen
      _ = J.spanFinrank := (Fintype.card_coe s).trans hs_card
end PureNakayama
section ObstructionPresentations
variable {O k : Type u} [CommRing O] [IsNoetherianRing O] [IsLocalRing O]
  [IsAdicComplete (maximalIdeal O) O] [Field k] [Algebra O k] [IsResidueAlgebra O k]
  {D : ArtinLocalAlg O k ⥤ Type u}
/-- `d₂`-generator presentation via Nakayama (`\label{thm:ml-sc-obstruction-presentation}` (2)). -/
theorem exists_relations_span_le_obstruction {V : Type z} [AddCommGroup V] [Module k V]
    [Module.Finite k V] (O_D : ObstructionTheory D V) (hO : O_D.IsComplete) {d₁ : ℕ}
    (J : Ideal (MvPowerSeries (Fin d₁) O)) (hJ : J ≤ firstOrderMvIdeal O d₁)
    (η : proRepFunctor ((presMvPowerSeriesCNLAlg O k d₁).quotient J
      (hJ.trans (firstOrderMvIdeal_le_maximalIdeal O d₁))) ⟶ D) [IsFormallySmoothNatTrans η] :
    ∃ f : Fin (Module.finrank k V) → MvPowerSeries (Fin d₁) O,
      (∀ j, f j ∈ firstOrderMvIdeal O d₁) ∧ J = Ideal.span (Set.range f) := by
  obtain ⟨f, hfJ, hspan⟩ := exists_span_range_eq_of_finrank_relationsCotangent_le J
    (finrank_relationsCotangent_le_obstruction O_D hO J hJ η)
  exact ⟨f, fun j ↦ hJ (hfJ j), hspan⟩

/-- Explicit `Ĉ_O`-isomorphism packaging of `\label{thm:ml-sc-obstruction-presentation}` (2). -/
theorem exists_obstruction_presentation_cnlEquiv {V : Type z} [AddCommGroup V] [Module k V]
    [Module.Finite k V] (O_D : ObstructionTheory D V) (hO : O_D.IsComplete) {d₁ : ℕ}
    (J : Ideal (MvPowerSeries (Fin d₁) O)) (hJ : J ≤ firstOrderMvIdeal O d₁)
    (η : proRepFunctor ((presMvPowerSeriesCNLAlg O k d₁).quotient J
      (hJ.trans (firstOrderMvIdeal_le_maximalIdeal O d₁))) ⟶ D) [IsFormallySmoothNatTrans η] :
    ∃ (f : Fin (Module.finrank k V) → MvPowerSeries (Fin d₁) O)
      (hf : ∀ j, f j ∈ firstOrderMvIdeal O d₁), J = Ideal.span (Set.range f) ∧
        Nonempty (CNLEquiv ((presMvPowerSeriesCNLAlg O k d₁).quotient J
          (hJ.trans (firstOrderMvIdeal_le_maximalIdeal O d₁)))
          (presMvPowerSeriesQuotCNLAlg O k d₁ (Ideal.span (Set.range f))
            ((span_range_le_firstOrderMvIdeal hf).trans
              (firstOrderMvIdeal_le_maximalIdeal O d₁)))) := by
  obtain ⟨f, hf, hspan⟩ := exists_relations_span_le_obstruction O_D hO J hJ η
  exact ⟨f, hf, hspan, ⟨presQuotientEqCNLEquiv (presMvPowerSeriesCNLAlg O k d₁) hspan⟩⟩

/-- Unobstructed case (`\label{thm:ml-sc-obstruction-presentation}` (3), subsingleton): `J = ⊥`. -/
theorem ideal_eq_bot_of_subsingleton_obstruction {V : Type z} [AddCommGroup V] [Module k V]
    [Subsingleton V] (O_D : ObstructionTheory D V) (hO : O_D.IsComplete) {d₁ : ℕ}
    (J : Ideal (MvPowerSeries (Fin d₁) O)) (hJ : J ≤ firstOrderMvIdeal O d₁)
    (η : proRepFunctor ((presMvPowerSeriesCNLAlg O k d₁).quotient J
      (hJ.trans (firstOrderMvIdeal_le_maximalIdeal O d₁))) ⟶ D)
    [IsFormallySmoothNatTrans η] : J = ⊥ := by
  obtain ⟨f, _, hspan⟩ := exists_relations_span_le_obstruction O_D hO J hJ η
  have hd0 : Module.finrank k V = 0 := Module.finrank_zero_of_subsingleton
  rw [hspan, Ideal.span_eq_bot]
  rintro _ ⟨j, rfl⟩
  exact Fin.elim0 (hd0 ▸ j)

/-- Canonical `CNLEquiv` `R ≃ presMvPowerSeriesCNLAlg O k d₁` when `[Subsingleton V]`. -/
noncomputable def unobstructedQuotientCNLEquiv {V : Type z} [AddCommGroup V] [Module k V]
    [Subsingleton V] (O_D : ObstructionTheory D V) (hO : O_D.IsComplete) {d₁ : ℕ}
    (J : Ideal (MvPowerSeries (Fin d₁) O)) (hJ : J ≤ firstOrderMvIdeal O d₁)
    (η : proRepFunctor ((presMvPowerSeriesCNLAlg O k d₁).quotient J
      (hJ.trans (firstOrderMvIdeal_le_maximalIdeal O d₁))) ⟶ D) [IsFormallySmoothNatTrans η] :
    CNLEquiv ((presMvPowerSeriesCNLAlg O k d₁).quotient J
      (hJ.trans (firstOrderMvIdeal_le_maximalIdeal O d₁))) (presMvPowerSeriesCNLAlg O k d₁) :=
  (presQuotientEqCNLEquiv (presMvPowerSeriesCNLAlg O k d₁)
    (h₂ := bot_le) (ideal_eq_bot_of_subsingleton_obstruction O_D hO J hJ η)).trans
    (presQuotientBotCNLEquiv (presMvPowerSeriesCNLAlg O k d₁))

/-- Numerical `d₂ = 0` form of `\label{thm:ml-sc-obstruction-presentation}` (3). -/
theorem ideal_eq_bot_of_finrank_obstruction_eq_zero {V : Type z} [AddCommGroup V] [Module k V]
    [Module.Finite k V] (O_D : ObstructionTheory D V) (hO : O_D.IsComplete)
    (hd₂ : Module.finrank k V = 0) {d₁ : ℕ} (J : Ideal (MvPowerSeries (Fin d₁) O))
    (hJ : J ≤ firstOrderMvIdeal O d₁)
    (η : proRepFunctor ((presMvPowerSeriesCNLAlg O k d₁).quotient J
      (hJ.trans (firstOrderMvIdeal_le_maximalIdeal O d₁))) ⟶ D) [IsFormallySmoothNatTrans η] :
    J = ⊥ ∧ Nonempty (CNLEquiv ((presMvPowerSeriesCNLAlg O k d₁).quotient J
      (hJ.trans (firstOrderMvIdeal_le_maximalIdeal O d₁))) (presMvPowerSeriesCNLAlg O k d₁)) := by
  let _ : Subsingleton V := Module.finrank_zero_iff.mp hd₂
  exact ⟨ideal_eq_bot_of_subsingleton_obstruction O_D hO J hJ η,
    ⟨unobstructedQuotientCNLEquiv O_D hO J hJ η⟩⟩

/-- Intrinsic unobstructed-functor form of `\label{thm:ml-sc-obstruction-presentation}` (3). -/
theorem ideal_eq_bot_of_isUnobstructedFunctor [IsUnobstructedFunctor D] {d₁ : ℕ}
    (J : Ideal (MvPowerSeries (Fin d₁) O)) (hJ : J ≤ firstOrderMvIdeal O d₁)
    (η : proRepFunctor ((presMvPowerSeriesCNLAlg O k d₁).quotient J
      (hJ.trans (firstOrderMvIdeal_le_maximalIdeal O d₁))) ⟶ D)
    [IsFormallySmoothNatTrans η] : J = ⊥ :=
  ideal_eq_bot_of_subsingleton_obstruction (V := PUnit.{1})
    (ObstructionTheory.zero D : ObstructionTheory D PUnit.{1})
    ((ObstructionTheory.isComplete_zero_iff.{u, u, u, 0} D).mpr inferInstance) J hJ η

/-- Canonical `CNLEquiv` `R ≃ presMvPowerSeriesCNLAlg O k d₁` when `[IsUnobstructedFunctor D]`. -/
noncomputable def unobstructedFunctorCNLEquiv [IsUnobstructedFunctor D] {d₁ : ℕ}
    (J : Ideal (MvPowerSeries (Fin d₁) O)) (hJ : J ≤ firstOrderMvIdeal O d₁)
    (η : proRepFunctor ((presMvPowerSeriesCNLAlg O k d₁).quotient J
      (hJ.trans (firstOrderMvIdeal_le_maximalIdeal O d₁))) ⟶ D) [IsFormallySmoothNatTrans η] :
    CNLEquiv ((presMvPowerSeriesCNLAlg O k d₁).quotient J
      (hJ.trans (firstOrderMvIdeal_le_maximalIdeal O d₁))) (presMvPowerSeriesCNLAlg O k d₁) :=
  unobstructedQuotientCNLEquiv (V := PUnit.{1})
    (ObstructionTheory.zero D : ObstructionTheory D PUnit.{1})
    ((ObstructionTheory.isComplete_zero_iff.{u, u, u, 0} D).mpr inferInstance) J hJ η
end ObstructionPresentations
end NakayamaPresentation

/-! ### 6. Concrete Unobstructed and Obstructed Presentation Witnesses -/
section ConcreteWitnesses
section UnobstructedWitnesses
variable (O k : Type u) [CommRing O] [IsNoetherianRing O] [IsLocalRing O]
  [IsAdicComplete (maximalIdeal O) O] [Field k] [Algebra O k] [IsResidueAlgebra O k]
/-- Universal morphism `proRepFunctor (presMvPowerSeriesCNLAlg O k 1) ⟶ maxIdealDefFunctor O k`. -/
noncomputable def maxIdealPowNatTrans :
    proRepFunctor (presMvPowerSeriesCNLAlg O k 1) ⟶ maxIdealDefFunctor O k where
  app _ := TypeCat.ofHom fun φ ↦
    ⟨φ.1 (MvPowerSeries.X 0), proRepFunctor_mem_maximalIdeal φ (presX_mem_maximalIdeal 0)⟩
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ ↦ Subtype.ext rfl

/-- Isomorphism `proRepFunctor (presMvPowerSeriesCNLAlg O k 1) ≅ maxIdealDefFunctor O k`. -/
noncomputable def maxIdealPowNatIso :
    proRepFunctor (presMvPowerSeriesCNLAlg O k 1) ≅ maxIdealDefFunctor O k where
  hom := maxIdealPowNatTrans O k
  inv :=
    { app := fun _ ↦ TypeCat.ofHom fun m ↦
        presMvPowEvalPoint (k := k) (fun _ : Fin 1 ↦ m.1) (fun _ ↦ m.2)
      naturality := fun _ _ g ↦ ConcreteCategory.hom_ext _ _ fun m ↦
        (proRepFunctor_map_presMvPowEvalPoint g (fun _ : Fin 1 ↦ m.1) (fun _ ↦ m.2)
          (fun _ : Fin 1 ↦ ((maxIdealDefFunctor O k).map g m).2)).symm }
  hom_inv_id := NatTrans.ext <| funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun φ ↦
    presMvPowEvalPoint_eq_of_apply_X _ _ φ fun i ↦
      congrArg (fun j ↦ φ.1 (MvPowerSeries.X j)) (Subsingleton.elim i 0)
  inv_hom_id := NatTrans.ext <| funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun m ↦
    Subtype.ext <| presMvPowEvalPoint_apply_X (k := k) (fun _ : Fin 1 ↦ m.1) (fun _ ↦ m.2) 0
end UnobstructedWitnesses
/-- Mixed-characteristic unobstructed witness over `(O = ℤ_[p], k = ZMod p)` (`J = ⊥`). -/
theorem padic_maxIdealDefFunctor_presentation_witness (p : ℕ) [Fact p.Prime] :
    let P₁ := presMvPowerSeriesCNLAlg ℤ_[p] (ZMod p) 1
    let R₀ := P₁.quotient (⊥ : Ideal (MvPowerSeries (Fin 1) ℤ_[p])) bot_le
    let η₀ : proRepFunctor R₀ ⟶ maxIdealDefFunctor ℤ_[p] (ZMod p) :=
      ((natIsoOfCNLEquiv (presQuotientBotCNLEquiv P₁).symm).trans
        (maxIdealPowNatIso ℤ_[p] (ZMod p))).hom
    IsIso η₀ ∧ (∀ (J : Ideal (MvPowerSeries (Fin 1) ℤ_[p])) (hJ : J ≤ firstOrderMvIdeal ℤ_[p] 1)
      (η : proRepFunctor (P₁.quotient J (hJ.trans (firstOrderMvIdeal_le_maximalIdeal ℤ_[p] 1))) ⟶
        maxIdealDefFunctor ℤ_[p] (ZMod p)) [IsFormallySmoothNatTrans η],
      J = ⊥ ∧ Nonempty (CNLEquiv
        (P₁.quotient J (hJ.trans (firstOrderMvIdeal_le_maximalIdeal ℤ_[p] 1))) P₁)) :=
  ⟨Iso.isIso_hom _, fun J hJ η _ ↦
    ⟨ideal_eq_bot_of_isUnobstructedFunctor J hJ η, ⟨unobstructedFunctorCNLEquiv J hJ η⟩⟩⟩

/-- Equicharacteristic unobstructed witness over `(O = k, k = k)` (`J = ⊥`). -/
theorem field_maxIdealDefFunctor_presentation_witness (k : Type u) [Field k] :
    let P₁ := presMvPowerSeriesCNLAlg k k 1
    let R₀ := P₁.quotient (⊥ : Ideal (MvPowerSeries (Fin 1) k)) bot_le
    let η₀ : proRepFunctor R₀ ⟶ maxIdealDefFunctor k k :=
      ((natIsoOfCNLEquiv (presQuotientBotCNLEquiv P₁).symm).trans (maxIdealPowNatIso k k)).hom
    IsIso η₀ ∧ (∀ (J : Ideal (MvPowerSeries (Fin 1) k)) (hJ : J ≤ firstOrderMvIdeal k 1)
      (η : proRepFunctor (P₁.quotient J (hJ.trans (firstOrderMvIdeal_le_maximalIdeal k 1))) ⟶
        maxIdealDefFunctor k k) [IsFormallySmoothNatTrans η],
      J = ⊥ ∧ Nonempty (CNLEquiv
        (P₁.quotient J (hJ.trans (firstOrderMvIdeal_le_maximalIdeal k 1))) P₁)) :=
  ⟨Iso.isIso_hom _, fun J hJ η _ ↦
    ⟨ideal_eq_bot_of_isUnobstructedFunctor J hJ η, ⟨unobstructedFunctorCNLEquiv J hJ η⟩⟩⟩

/-- The defining quadratic relation ideal `(X_0^2)` inside `MvPowerSeries (Fin 1) k`. -/
noncomputable def sqZeroRelIdeal (k : Type u) [Field k] : Ideal (MvPowerSeries (Fin 1) k) :=
  Ideal.span {(MvPowerSeries.X (0 : Fin 1) : MvPowerSeries (Fin 1) k) ^ 2}

/-- Inclusion `sqZeroRelIdeal k ≤ firstOrderMvIdeal k 1`. -/
theorem sqZeroRelIdeal_le_firstOrderMvIdeal (k : Type u) [Field k] :
    sqZeroRelIdeal k ≤ firstOrderMvIdeal k 1 := by
  rw [sqZeroRelIdeal, Ideal.span_singleton_le_iff_mem, firstOrderMvIdeal_eq_map_sup_span_X_sq]
  exact Ideal.mem_sup_right
    (Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self (f := MvPowerSeries.X) 0)) 2)

/-- Obstructed complete local power-series quotient `k⟦X₀⟧ ⧸ (X₀²) ∈ Ĉ_k`. -/
noncomputable abbrev sqZeroQuotCNLAlg (k : Type u) [Field k] : CNLAlg k k :=
  (presMvPowerSeriesCNLAlg k k 1).quotient (sqZeroRelIdeal k)
    ((sqZeroRelIdeal_le_firstOrderMvIdeal k).trans (firstOrderMvIdeal_le_maximalIdeal k 1))

/-- Universal morphism `proRepFunctor (sqZeroQuotCNLAlg k) ⟶ sqZeroMaxIdealDefFunctor k k`. -/
noncomputable def sqZeroQuotNatTrans (k : Type u) [Field k] :
    proRepFunctor (sqZeroQuotCNLAlg k) ⟶ sqZeroMaxIdealDefFunctor k k where
  app _ := TypeCat.ofHom fun φ ↦
    ⟨φ.1 (Ideal.Quotient.mk (sqZeroRelIdeal k) (MvPowerSeries.X 0)),
      ⟨proRepFunctor_mem_maximalIdeal φ <| by
          let xBar : (sqZeroQuotCNLAlg k).carrier :=
            Ideal.Quotient.mk (sqZeroRelIdeal k) (MvPowerSeries.X 0)
          change xBar ∈ maximalIdeal (sqZeroQuotCNLAlg k).carrier
          rw [← CNLAlg.aug_eq_zero_iff]
          change mvPowAug k k 1 (MvPowerSeries.X 0) = 0
          simp,
        by
          let xBar : MvPowerSeries (Fin 1) k ⧸ sqZeroRelIdeal k :=
            Ideal.Quotient.mk (sqZeroRelIdeal k) (MvPowerSeries.X 0)
          have hx_sq : xBar * xBar = 0 := by
            rw [← map_mul, ← pow_two, Ideal.Quotient.eq_zero_iff_mem]
            exact Ideal.mem_span_singleton_self _
          exact (map_mul φ.1 xBar xBar).symm.trans ((congrArg φ.1 hx_sq).trans (map_zero φ.1))⟩⟩
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ ↦ Subtype.ext rfl

/-- Isomorphism `proRepFunctor (sqZeroQuotCNLAlg k) ≅ sqZeroMaxIdealDefFunctor k k`. -/
noncomputable def sqZeroQuotNatIso (k : Type u) [Field k] :
    proRepFunctor (sqZeroQuotCNLAlg k) ≅ sqZeroMaxIdealDefFunctor k k where
  hom := sqZeroQuotNatTrans k
  inv :=
    { app := fun A ↦ TypeCat.ofHom fun x ↦
        let pt := presMvPowEvalPoint (O := k) (k := k) (fun _ : Fin 1 ↦ x.1) (fun _ ↦ x.2.1)
        let ψ₀ : MvPowerSeries (Fin 1) k →ₐ[k] A.obj.left := pt.1
        have hker : sqZeroRelIdeal k ≤ RingHom.ker ψ₀.toRingHom := by
          rw [sqZeroRelIdeal, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
          have hX0 : ψ₀ (MvPowerSeries.X 0) = x.1 :=
            presMvPowEvalPoint_apply_X (O := k) (k := k) (fun _ : Fin 1 ↦ x.1) (fun _ ↦ x.2.1) 0
          change ψ₀ ((MvPowerSeries.X 0) ^ 2) = 0
          rw [pow_two, map_mul, hX0, x.2.2]
        ⟨Ideal.Quotient.liftₐ (sqZeroRelIdeal k) ψ₀ fun _ hs ↦ hker hs, AlgHom.ext fun q ↦ by
          obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective (I := sqZeroRelIdeal k) q
          exact DFunLike.congr_fun pt.2 s⟩
      naturality := fun _ _ g ↦ ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext <| by
        ext q
        obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective (I := sqZeroRelIdeal k) q
        have hpt := proRepFunctor_map_presMvPowEvalPoint g (fun _ : Fin 1 ↦ x.1) (fun _ ↦ x.2.1)
          (fun _ : Fin 1 ↦ ((sqZeroMaxIdealDefFunctor k k).map g x).2.1)
        exact DFunLike.congr_fun (congrArg Subtype.val hpt.symm) s }
  hom_inv_id := NatTrans.ext <| funext fun A ↦ ConcreteCategory.hom_ext _ _ fun φ ↦
    Subtype.ext <| by
      ext q
      obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective (I := sqZeroRelIdeal k) q
      let mkAlg : MvPowerSeries (Fin 1) k →ₐ[k] (MvPowerSeries (Fin 1) k ⧸ sqZeroRelIdeal k) :=
        Ideal.Quotient.mkₐ k (sqZeroRelIdeal k)
      let φ₀ : (proRepFunctor (presMvPowerSeriesCNLAlg k k 1)).obj A :=
        ⟨φ.1.comp mkAlg, AlgHom.ext fun f ↦ DFunLike.congr_fun φ.2 (mkAlg f)⟩
      have hpt := presMvPowEvalPoint_eq_of_apply_X
        (fun _ : Fin 1 ↦ ((sqZeroQuotNatTrans k).app A φ).1)
        (fun _ ↦ ((sqZeroQuotNatTrans k).app A φ).2.1) φ₀ fun i ↦
          congrArg (fun j ↦ φ.1 (Ideal.Quotient.mk (sqZeroRelIdeal k) (MvPowerSeries.X j)))
            (Subsingleton.elim i 0)
      exact DFunLike.congr_fun (congrArg Subtype.val hpt) s
  inv_hom_id := NatTrans.ext <| funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun x ↦
    Subtype.ext <| presMvPowEvalPoint_apply_X (O := k) (k := k)
      (fun _ : Fin 1 ↦ x.1) (fun _ ↦ x.2.1) 0

/-- Identification `(sqZeroQuotNatIso k).hom = sqZeroQuotNatTrans k`. -/
@[scoped simp, grind =] theorem sqZeroQuotNatIso_hom (k : Type u) [Field k] :
    (sqZeroQuotNatIso k).hom = sqZeroQuotNatTrans k := rfl

/-- `IsIso` instance on `sqZeroQuotNatTrans k`. -/
scoped instance instIsIsoSqZeroQuotNatTrans
    (k : Type u) [Field k] : IsIso (sqZeroQuotNatTrans k) := by
  rw [← sqZeroQuotNatIso_hom]
  infer_instance

/-- Sharpness of `\ref{thm:ml-sc-obstruction-presentation}` (1): `finrank = 1` on `(X₀²)`. -/
theorem finrank_relationsCotangent_sqZeroRelIdeal (k : Type u) [Field k] :
    Module.finrank k (RelationsCotangent k k (sqZeroRelIdeal k)) = 1 := by
  have _ : IsFormallySmoothNatTrans (sqZeroQuotNatTrans k) :=
    isFormallySmoothNatTrans_of_isIso (sqZeroQuotNatTrans k)
  have hle : Module.finrank k (RelationsCotangent k k (sqZeroRelIdeal k)) ≤ 1 := by
    have hbound := finrank_relationsCotangent_le_obstruction
      (sqZeroMaxIdealObstructionTheory k k) (isComplete_sqZeroMaxIdealObstructionTheory k k)
      (sqZeroRelIdeal k) (sqZeroRelIdeal_le_firstOrderMvIdeal k) (sqZeroQuotNatTrans k)
    rwa [Module.finrank_self k] at hbound
  have hne : Module.finrank k (RelationsCotangent k k (sqZeroRelIdeal k)) ≠ 0 := fun h0 ↦ by
    obtain ⟨f, _, hspan⟩ := exists_span_range_eq_of_finrank_relationsCotangent_le
      (sqZeroRelIdeal k) h0.le
    have hbot : sqZeroRelIdeal k = ⊥ := by
      rw [hspan, Ideal.span_eq_bot]
      rintro _ ⟨j, rfl⟩
      exact Fin.elim0 j
    let eCNL : CNLEquiv (sqZeroQuotCNLAlg k) (presMvPowerSeriesCNLAlg k k 1) :=
      (presQuotientEqCNLEquiv (presMvPowerSeriesCNLAlg k k 1) (h₂ := bot_le) hbot).trans
        (presQuotientBotCNLEquiv (presMvPowerSeriesCNLAlg k k 1))
    let isoF : maxIdealDefFunctor k k ≅ sqZeroMaxIdealDefFunctor k k :=
      (maxIdealPowNatIso k k).symm ≪≫ natIsoOfCNLEquiv eCNL ≪≫ sqZeroQuotNatIso k
    have _ : IsSmallExtSmoothNatTrans isoF.hom :=
      (isFormallySmoothNatTrans_iff_isSmallExtSmoothNatTrans isoF.hom).mp
        (isFormallySmoothNatTrans_of_isIso isoF.hom)
    exact not_isUnobstructedFunctor_sqZeroMaxIdealDefFunctor k k
      (isUnobstructedFunctor_of_isFormallySmoothNatTrans isoF.hom)
  omega

/-- Packaged obstructed witness on `sqZeroMaxIdealDefFunctor k k` (`d₁ = 1, d₂ = 1, V = k`). -/
theorem sqZeroMaxIdealDefFunctor_presentation_witness (k : Type u) [Field k] :
    IsIso (sqZeroQuotNatTrans k) ∧
      Module.finrank k (RelationsCotangent k k (sqZeroRelIdeal k)) = 1 ∧
      (sqZeroRelIdeal k).spanFinrank = 1 ∧
      ∃ f : Fin 1 → MvPowerSeries (Fin 1) k,
        (∀ j, f j ∈ firstOrderMvIdeal k 1) ∧ sqZeroRelIdeal k = Ideal.span (Set.range f) := by
  have _ : IsFormallySmoothNatTrans (sqZeroQuotNatTrans k) :=
    isFormallySmoothNatTrans_of_isIso (sqZeroQuotNatTrans k)
  have hfin := finrank_relationsCotangent_sqZeroRelIdeal k
  have hspan_rk : (sqZeroRelIdeal k).spanFinrank = 1 :=
    (spanFinrank_eq_finrank_relationsCotangent (k := k) (sqZeroRelIdeal k)).trans hfin
  have hex := exists_relations_span_le_obstruction
    (sqZeroMaxIdealObstructionTheory k k) (isComplete_sqZeroMaxIdealObstructionTheory k k)
    (sqZeroRelIdeal k) (sqZeroRelIdeal_le_firstOrderMvIdeal k) (sqZeroQuotNatTrans k)
  rw [Module.finrank_self k] at hex
  exact ⟨inferInstance, hfin, hspan_rk, hex⟩
end ConcreteWitnesses

end SchlessingerHull
