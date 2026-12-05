module

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Noetherian.Defs
public import Mathlib.RingTheory.OreLocalization.Ring
public import Mathlib.RingTheory.TwoSidedIdeal.Operations

import Mathlib.Algebra.Module.ULift
import Mathlib.Order.Zorn

/-!
# Gabriel Topologies, Torsion Theories, and Relative Injectivity

This file develops filters of left ideals (linear topologies), Gabriel topologies (idempotent
filters of left ideals), torsion preradicals and radicals, $\kappa$-injective and
$\kappa$-closed modules, $\kappa$-closure of submodules, and canonical Gabriel topologies from
descending chains of two-sided ideals in left Noetherian rings and from left Ore sets. All
results are proved under standard Lean axioms.

## Main declarations

- `TorsionTheory.leftResidual`, `TorsionTheory.LeftIdealFilter`, `TorsionTheory.IsIdempotent`,
  `TorsionTheory.GabrielTopology`: left ideal filters, idempotence, and Gabriel topologies.
- `TorsionTheory.leftAnnihilator`, `TorsionTheory.torsionSubmodule`, `TorsionTheory.IsTorsion`,
  `TorsionTheory.IsTorsionFree`: torsion preradicals, radicals, and closure properties.
- `TorsionTheory.IsKappaInjective`, `TorsionTheory.IsKappaClosed`,
  `TorsionTheory.isKappaInjective_iff_ideal_extend`,
  `TorsionTheory.isKappaClosed_submodule_iff`, `TorsionTheory.kappaClosure`: relative
  injectivity, Goldman's Baer-type criterion, Stenström's closed-submodule theorem, and
  $\kappa$-closure.
- `TorsionTheory.descendingChainGabrielTopology`, `TorsionTheory.oreGabrielTopology`,
  `TorsionTheory.isKappaClosed_of_module_oreLocalization`: descending-chain and left-Ore
  Gabriel topologies.

Section `sec:gabriel-topologies-torsion`: Definitions `def:gabriel-left-residual`,
`def:gabriel-topology`, `def:gabriel-torsion`, `def:gabriel-kappa-closed`,
`def:gabriel-kappa-closure`; Propositions `prop:gabriel-idempotent-closure`,
`prop:gabriel-torsion-radical`, `prop:gabriel-kappa-closed-iff`,
`prop:gabriel-stenstrom-closed-submodule`, `prop:gabriel-kappa-closure`,
`prop:gabriel-descending-chain`, `prop:gabriel-ore-topology`;
Theorem `thm:gabriel-goldman-baer`. Classical references: O. Goldman, *Rings and modules of
quotients*, J. Algebra 13 (1969), 10–47 (Prop. 3.2); B. Stenström, *Rings of Quotients*,
Grundlehren 217, Springer (1975), Ch. VI and Ch. IX (Prop. 4.2).
-/

universe u v w

public section

namespace TorsionTheory

section LeftResidual

variable {R : Type u} [Ring R]

/-- The left residual ideal `(I : a) = {r : R | r * a ∈ I}` of a left ideal `I` by `a : R`. -/
def leftResidual (I : Ideal R) (a : R) : Ideal R where
  carrier := {r : R | r * a ∈ I}
  add_mem' {x y} hx hy := by simpa [add_mul] using I.add_mem hx hy
  zero_mem' := by simp
  smul_mem' c {x} hx := by change (c * x) * a ∈ I; rw [mul_assoc]; exact I.mul_mem_left c hx

theorem leftResidual_def (I : Ideal R) (a : R) :
    (leftResidual I a : Set R) = {r : R | r * a ∈ I} := by rfl

@[simp]
theorem mem_leftResidual_iff {I : Ideal R} {a r : R} : r ∈ leftResidual I a ↔ r * a ∈ I := Iff.rfl

theorem leftResidual_mono {I J : Ideal R} (h : I ≤ J) (a : R) :
    leftResidual I a ≤ leftResidual J a := fun _ hr ↦ h hr

@[simp]
theorem leftResidual_top (a : R) : leftResidual (⊤ : Ideal R) a = ⊤ := by ext r; simp

theorem leftResidual_inf (I J : Ideal R) (a : R) :
    leftResidual (I ⊓ J) a = leftResidual I a ⊓ leftResidual J a := by ext r; simp

theorem leftResidual_mul (I : Ideal R) (a b : R) :
    leftResidual (leftResidual I a) b = leftResidual I (b * a) := by ext r; simp [mul_assoc]

theorem le_leftResidual_of_isTwoSided (I : Ideal R) [I.IsTwoSided] (a : R) :
    I ≤ leftResidual I a := fun _ hr ↦ Ideal.mul_mem_right a I hr

end LeftResidual

/-- A filter of left ideals of `R` (linear topology on `R`): an upward-closed collection of
left ideals containing `⊤` and closed under binary intersections and left residuals. -/
structure LeftIdealFilter (R : Type u) [Ring R] where
  /-- The underlying set of left ideals in the filter. -/
  carrier : Set (Ideal R)
  /-- The improper ideal `⊤` belongs to the filter. -/
  top_mem' : (⊤ : Ideal R) ∈ carrier
  /-- The filter is upward-closed. -/
  le_mem' : ∀ {I J : Ideal R}, I ∈ carrier → I ≤ J → J ∈ carrier
  /-- The filter is closed under binary intersections. -/
  inf_mem' : ∀ {I J : Ideal R}, I ∈ carrier → J ∈ carrier → I ⊓ J ∈ carrier
  /-- The filter is closed under left residuals `(I : a)`. -/
  leftResidual_mem' : ∀ {I : Ideal R}, I ∈ carrier → ∀ a : R, leftResidual I a ∈ carrier

section LeftIdealFilterAPI

variable {R : Type u} [Ring R]

/-- `SetLike` instance for left ideal filters. -/
instance instSetLikeLeftIdealFilter : SetLike (LeftIdealFilter R) (Ideal R) where
  coe := LeftIdealFilter.carrier
  coe_injective 𝓛₁ 𝓛₂ h := by cases 𝓛₁; cases 𝓛₂; congr

/-- Inclusion partial order on left ideal filters. -/
instance instPartialOrderLeftIdealFilter : PartialOrder (LeftIdealFilter R) :=
  PartialOrder.lift (fun 𝓛 ↦ (𝓛 : Set (Ideal R))) SetLike.coe_injective

@[ext]
theorem LeftIdealFilter.ext {𝓛₁ 𝓛₂ : LeftIdealFilter R} (h : ∀ I, I ∈ 𝓛₁ ↔ I ∈ 𝓛₂) : 𝓛₁ = 𝓛₂ :=
  SetLike.ext h

theorem LeftIdealFilter.top_mem (𝓛 : LeftIdealFilter R) : (⊤ : Ideal R) ∈ 𝓛 := 𝓛.top_mem'

theorem LeftIdealFilter.le_mem (𝓛 : LeftIdealFilter R) {I J : Ideal R}
    (hI : I ∈ 𝓛) (h : I ≤ J) : J ∈ 𝓛 := 𝓛.le_mem' hI h

theorem LeftIdealFilter.inf_mem (𝓛 : LeftIdealFilter R) {I J : Ideal R}
    (hI : I ∈ 𝓛) (hJ : J ∈ 𝓛) : I ⊓ J ∈ 𝓛 := 𝓛.inf_mem' hI hJ

theorem LeftIdealFilter.leftResidual_mem (𝓛 : LeftIdealFilter R) {I : Ideal R}
    (hI : I ∈ 𝓛) (a : R) : leftResidual I a ∈ 𝓛 := 𝓛.leftResidual_mem' hI a

theorem LeftIdealFilter.biInf_mem (𝓛 : LeftIdealFilter R) {ι : Type*} (s : Finset ι)
    {f : ι → Ideal R} (hf : ∀ i ∈ s, f i ∈ 𝓛) : (⨅ i ∈ s, f i) ∈ 𝓛 := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using 𝓛.top_mem
  | @insert a s _ ih =>
    rw [Finset.iInf_insert]
    exact 𝓛.inf_mem (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- The intersection of an indexed family of left ideal filters. -/
def LeftIdealFilter.iInf {ι : Sort*} (f : ι → LeftIdealFilter R) : LeftIdealFilter R where
  carrier := {I : Ideal R | ∀ i, I ∈ f i}
  top_mem' i := (f i).top_mem
  le_mem' hI h i := (f i).le_mem (hI i) h
  inf_mem' hI hJ i := (f i).inf_mem (hI i) (hJ i)
  leftResidual_mem' hI a i := (f i).leftResidual_mem (hI i) a

theorem LeftIdealFilter.iInf_def {ι : Sort*} (f : ι → LeftIdealFilter R) :
    (LeftIdealFilter.iInf f : Set (Ideal R)) = {I : Ideal R | ∀ i, I ∈ f i} := by rfl

@[simp]
theorem LeftIdealFilter.mem_iInf_iff {ι : Sort*} {f : ι → LeftIdealFilter R} {I : Ideal R} :
    I ∈ LeftIdealFilter.iInf f ↔ ∀ i, I ∈ f i := Iff.rfl

/-- The intersection of a finite family of left ideal filters indexed by a `Finset`. -/
def LeftIdealFilter.biInf {ι : Type*} (s : Finset ι) (f : ι → LeftIdealFilter R) :
    LeftIdealFilter R where
  carrier := {I : Ideal R | ∀ i ∈ s, I ∈ f i}
  top_mem' i _ := (f i).top_mem
  le_mem' hI h i hi := (f i).le_mem (hI i hi) h
  inf_mem' hI hJ i hi := (f i).inf_mem (hI i hi) (hJ i hi)
  leftResidual_mem' hI a i hi := (f i).leftResidual_mem (hI i hi) a

theorem LeftIdealFilter.biInf_def {ι : Type*} (s : Finset ι) (f : ι → LeftIdealFilter R) :
    (LeftIdealFilter.biInf s f : Set (Ideal R)) = {I : Ideal R | ∀ i ∈ s, I ∈ f i} := by rfl

@[simp]
theorem LeftIdealFilter.mem_biInf_iff {ι : Type*} {s : Finset ι}
    {f : ι → LeftIdealFilter R} {I : Ideal R} :
    I ∈ LeftIdealFilter.biInf s f ↔ ∀ i ∈ s, I ∈ f i := Iff.rfl

/-- A left ideal filter `𝓛` is idempotent (axiom T4) if whenever `J ∈ 𝓛` and
`(I : a) ∈ 𝓛` for all `a ∈ J`, then `I ∈ 𝓛`. -/
def IsIdempotent (𝓛 : LeftIdealFilter R) : Prop :=
  ∀ I : Ideal R, (∃ J ∈ 𝓛, ∀ a ∈ J, leftResidual I a ∈ 𝓛) → I ∈ 𝓛

theorem isIdempotent_def (𝓛 : LeftIdealFilter R) :
    IsIdempotent 𝓛 ↔ ∀ I : Ideal R, (∃ J ∈ 𝓛, ∀ a ∈ J, leftResidual I a ∈ 𝓛) → I ∈ 𝓛 := Iff.rfl

theorem isIdempotent_iff {𝓛 : LeftIdealFilter R} :
    IsIdempotent 𝓛 ↔ ∀ I : Ideal R, (∃ J ∈ 𝓛, ∀ a ∈ J, leftResidual I a ∈ 𝓛) → I ∈ 𝓛 := Iff.rfl

theorem IsIdempotent.mul_mem {𝓛 : LeftIdealFilter R} (hIdem : IsIdempotent 𝓛)
    {I J : Ideal R} (hI : I ∈ 𝓛) (hJ : J ∈ 𝓛) : I * J ∈ 𝓛 :=
  hIdem (I * J) ⟨J, hJ, fun _ ha ↦ 𝓛.le_mem hI fun _ hr ↦ Ideal.mul_mem_mul hr ha⟩

theorem IsIdempotent.comap_mem {𝓛 : LeftIdealFilter R} (hIdem : IsIdempotent 𝓛)
    {I J : Ideal R} (hI : I ∈ 𝓛) (hJ : J ∈ 𝓛) (f : I →ₗ[R] R) :
    (J.comap f).map I.subtype ∈ 𝓛 := by
  refine hIdem _ ⟨I, hI, fun a ha ↦ 𝓛.le_mem (𝓛.leftResidual_mem hJ (f ⟨a, ha⟩)) fun r hr ↦ ?_⟩
  refine ⟨⟨r * a, I.mul_mem_left r ha⟩, ?_, rfl⟩
  change f (r • ⟨a, ha⟩) ∈ J; rw [map_smul]; exact hr

end LeftIdealFilterAPI

/-- A Gabriel topology on `R` is an idempotent filter of left ideals of `R`. -/
structure GabrielTopology (R : Type u) [Ring R] extends LeftIdealFilter R where
  /-- Idempotence (axiom T4). -/
  idempotent' : IsIdempotent toLeftIdealFilter

section GabrielTopologyAPI

variable {R : Type u} [Ring R]

/-- `SetLike` instance for Gabriel topologies. -/
instance instSetLikeGabrielTopology : SetLike (GabrielTopology R) (Ideal R) where
  coe 𝓛 := 𝓛.toLeftIdealFilter.carrier
  coe_injective 𝓛₁ 𝓛₂ h := by cases 𝓛₁; cases 𝓛₂; congr; exact SetLike.coe_injective h

/-- Inclusion partial order on Gabriel topologies. -/
instance instPartialOrderGabrielTopology : PartialOrder (GabrielTopology R) :=
  PartialOrder.lift (fun 𝓛 ↦ (𝓛 : Set (Ideal R))) SetLike.coe_injective

@[simp]
theorem GabrielTopology.mem_toLeftIdealFilter_iff {𝓛 : GabrielTopology R} {I : Ideal R} :
    I ∈ 𝓛.toLeftIdealFilter ↔ I ∈ 𝓛 := Iff.rfl

@[ext]
theorem GabrielTopology.ext {𝓛₁ 𝓛₂ : GabrielTopology R} (h : ∀ I, I ∈ 𝓛₁ ↔ I ∈ 𝓛₂) : 𝓛₁ = 𝓛₂ :=
  SetLike.ext h

theorem GabrielTopology.top_mem (𝓛 : GabrielTopology R) : (⊤ : Ideal R) ∈ 𝓛 :=
  𝓛.toLeftIdealFilter.top_mem

theorem GabrielTopology.le_mem (𝓛 : GabrielTopology R) {I J : Ideal R}
    (hI : I ∈ 𝓛) (h : I ≤ J) : J ∈ 𝓛 := 𝓛.toLeftIdealFilter.le_mem hI h

theorem GabrielTopology.inf_mem (𝓛 : GabrielTopology R) {I J : Ideal R}
    (hI : I ∈ 𝓛) (hJ : J ∈ 𝓛) : I ⊓ J ∈ 𝓛 := 𝓛.toLeftIdealFilter.inf_mem hI hJ

theorem GabrielTopology.leftResidual_mem (𝓛 : GabrielTopology R) {I : Ideal R}
    (hI : I ∈ 𝓛) (a : R) : leftResidual I a ∈ 𝓛 := 𝓛.toLeftIdealFilter.leftResidual_mem hI a

theorem GabrielTopology.biInf_mem (𝓛 : GabrielTopology R) {ι : Type*} (s : Finset ι)
    {f : ι → Ideal R} (hf : ∀ i ∈ s, f i ∈ 𝓛) : (⨅ i ∈ s, f i) ∈ 𝓛 :=
  𝓛.toLeftIdealFilter.biInf_mem s hf

theorem GabrielTopology.idempotent (𝓛 : GabrielTopology R) {I : Ideal R}
    (h : ∃ J ∈ 𝓛, ∀ a ∈ J, leftResidual I a ∈ 𝓛) : I ∈ 𝓛 := 𝓛.idempotent' I h

theorem GabrielTopology.mul_mem (𝓛 : GabrielTopology R) {I J : Ideal R}
    (hI : I ∈ 𝓛) (hJ : J ∈ 𝓛) : I * J ∈ 𝓛 := 𝓛.idempotent'.mul_mem hI hJ

theorem GabrielTopology.preimage_mem (𝓛 : GabrielTopology R) {I J : Ideal R}
    (hI : I ∈ 𝓛) (hJ : J ∈ 𝓛) (f : I →ₗ[R] R) : (J.comap f).map I.subtype ∈ 𝓛 :=
  𝓛.idempotent'.comap_mem hI hJ f

/-- The intersection of an indexed family of Gabriel topologies is a Gabriel topology. -/
def GabrielTopology.iInf {ι : Sort*} (f : ι → GabrielTopology R) : GabrielTopology R where
  toLeftIdealFilter := LeftIdealFilter.iInf fun i ↦ (f i).toLeftIdealFilter
  idempotent' _ := fun ⟨J, hJ, hRes⟩ i ↦ (f i).idempotent ⟨J, hJ i, fun a ha ↦ hRes a ha i⟩

@[simp]
theorem GabrielTopology.mem_iInf_iff {ι : Sort*} {f : ι → GabrielTopology R} {I : Ideal R} :
    I ∈ GabrielTopology.iInf f ↔ ∀ i, I ∈ f i := Iff.rfl

end GabrielTopologyAPI

/-- The left annihilator ideal `{r : R | r • m = 0}` of an element `m` in a left `R`-module. -/
def leftAnnihilator (R : Type u) [Ring R] {M : Type v} [AddCommGroup M] [Module R M]
    (m : M) : Ideal R where
  carrier := {r : R | r • m = 0}
  add_mem' {x y} hx hy := by change (x + y) • m = 0; rw [add_smul, hx, hy, add_zero]
  zero_mem' := by simp
  smul_mem' c {x} hx := by change (c * x) • m = 0; rw [mul_smul, hx, smul_zero]

section Torsion

variable {R : Type u} [Ring R]

private lemma mk_smul_eq_zero_iff {M : Type v} [AddCommGroup M] [Module R M]
    {N : Submodule R M} {r : R} {x : M} :
    r • (Submodule.Quotient.mk x : M ⧸ N) = 0 ↔ r • x ∈ N := by
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]

section TorsionCore

section LeftAnnihilatorApi

variable {M : Type v} [AddCommGroup M] [Module R M]

theorem leftAnnihilator_def (m : M) : (leftAnnihilator R m : Set R) = {r : R | r • m = 0} := by rfl

@[simp]
theorem mem_leftAnnihilator_iff {m : M} {r : R} : r ∈ leftAnnihilator R m ↔ r • m = 0 := Iff.rfl

theorem leftAnnihilator_smul (a : R) (m : M) :
    leftAnnihilator R (a • m) = leftResidual (leftAnnihilator R m) a := by ext r; simp [mul_smul]

end LeftAnnihilatorApi

/-- The torsion submodule `κ(M) = {m ∈ M | ∃ I ∈ 𝓛, ∀ r ∈ I, r • m = 0}` associated to a
left ideal filter `𝓛`. -/
def torsionSubmodule (𝓛 : LeftIdealFilter R) (M : Type v) [AddCommGroup M] [Module R M] :
    Submodule R M where
  carrier := {m : M | ∃ I ∈ 𝓛, ∀ r ∈ I, r • m = 0}
  zero_mem' := ⟨⊤, 𝓛.top_mem, fun _ _ ↦ smul_zero _⟩
  add_mem' := fun ⟨I, hI, hx⟩ ⟨J, hJ, hy⟩ ↦
    ⟨I ⊓ J, 𝓛.inf_mem hI hJ, fun r hr ↦ by rw [smul_add, hx r hr.1, hy r hr.2, add_zero]⟩
  smul_mem' a _ := fun ⟨I, hI, hx⟩ ↦
    ⟨leftResidual I a, 𝓛.leftResidual_mem hI a, fun r hr ↦ by rw [← mul_smul]; exact hx _ hr⟩

theorem torsionSubmodule_def (𝓛 : LeftIdealFilter R) (M : Type v) [AddCommGroup M] [Module R M] :
    (torsionSubmodule 𝓛 M : Set M) = {m : M | ∃ I ∈ 𝓛, ∀ r ∈ I, r • m = 0} := by rfl

@[simp]
theorem mem_torsionSubmodule_iff {𝓛 : LeftIdealFilter R} {M : Type v} [AddCommGroup M]
    [Module R M] {m : M} :
    m ∈ torsionSubmodule 𝓛 M ↔ ∃ I ∈ 𝓛, ∀ r ∈ I, r • m = 0 := Iff.rfl

theorem mem_torsionSubmodule_iff_leftAnnihilator {𝓛 : LeftIdealFilter R} {M : Type v}
    [AddCommGroup M] [Module R M] {m : M} :
    m ∈ torsionSubmodule 𝓛 M ↔ leftAnnihilator R m ∈ 𝓛 :=
  ⟨fun ⟨_, hI, hm⟩ ↦ 𝓛.le_mem hI fun r hr ↦ hm r hr, fun h ↦ ⟨leftAnnihilator R m, h, fun _ ↦ id⟩⟩

theorem torsionSubmodule_mono {𝓛₁ 𝓛₂ : LeftIdealFilter R} (h : 𝓛₁ ≤ 𝓛₂)
    (M : Type v) [AddCommGroup M] [Module R M] :
    torsionSubmodule 𝓛₁ M ≤ torsionSubmodule 𝓛₂ M := fun _ ⟨I, hI, hm⟩ ↦ ⟨I, h hI, hm⟩

theorem torsionSubmodule_iInf {ι : Sort*} (f : ι → LeftIdealFilter R)
    (M : Type v) [AddCommGroup M] [Module R M] :
    torsionSubmodule (LeftIdealFilter.iInf f) M = ⨅ i, torsionSubmodule (f i) M := by
  ext m
  simp only [mem_torsionSubmodule_iff_leftAnnihilator, LeftIdealFilter.mem_iInf_iff,
    Submodule.mem_iInf]

theorem torsionSubmodule_biInf {ι : Type*} (s : Finset ι) (f : ι → LeftIdealFilter R)
    (M : Type v) [AddCommGroup M] [Module R M] :
    torsionSubmodule (LeftIdealFilter.biInf s f) M = ⨅ i ∈ s, torsionSubmodule (f i) M := by
  ext m
  simp only [mem_torsionSubmodule_iff_leftAnnihilator, LeftIdealFilter.mem_biInf_iff,
    Submodule.mem_iInf]

/-- A left `R`-module `M` is `𝓛`-torsion if `torsionSubmodule 𝓛 M = ⊤`. -/
def IsTorsion (𝓛 : LeftIdealFilter R) (M : Type v) [AddCommGroup M] [Module R M] : Prop :=
  torsionSubmodule 𝓛 M = ⊤

theorem isTorsion_def (𝓛 : LeftIdealFilter R) (M : Type v) [AddCommGroup M] [Module R M] :
    IsTorsion 𝓛 M ↔ torsionSubmodule 𝓛 M = ⊤ := Iff.rfl

theorem isTorsion_iff {𝓛 : LeftIdealFilter R} {M : Type v} [AddCommGroup M] [Module R M] :
    IsTorsion 𝓛 M ↔ ∀ m : M, ∃ I ∈ 𝓛, ∀ r ∈ I, r • m = 0 := by
  simp [IsTorsion, Submodule.eq_top_iff']

/-- A left `R`-module `M` is `𝓛`-torsion-free if `torsionSubmodule 𝓛 M = ⊥`. -/
def IsTorsionFree (𝓛 : LeftIdealFilter R) (M : Type v) [AddCommGroup M] [Module R M] : Prop :=
  torsionSubmodule 𝓛 M = ⊥

theorem isTorsionFree_def (𝓛 : LeftIdealFilter R) (M : Type v) [AddCommGroup M] [Module R M] :
    IsTorsionFree 𝓛 M ↔ torsionSubmodule 𝓛 M = ⊥ := Iff.rfl

theorem isTorsionFree_iff {𝓛 : LeftIdealFilter R} {M : Type v} [AddCommGroup M] [Module R M] :
    IsTorsionFree 𝓛 M ↔ ∀ m : M, (∃ I ∈ 𝓛, ∀ r ∈ I, r • m = 0) → m = 0 := by
  simp [IsTorsionFree, Submodule.eq_bot_iff]

end TorsionCore

theorem map_torsionSubmodule_le (𝓛 : LeftIdealFilter R) {M : Type v} {N : Type w}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) :
    (torsionSubmodule 𝓛 M).map f ≤ torsionSubmodule 𝓛 N := by
  rintro _ ⟨m, ⟨I, hI, hm⟩, rfl⟩
  exact ⟨I, hI, fun r hr ↦ by rw [← map_smul, hm r hr, map_zero]⟩

theorem isTorsion_of_surjective {𝓛 : LeftIdealFilter R} {M : Type v} {N : Type w}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) (hf : Function.Surjective f) (hM : IsTorsion 𝓛 M) : IsTorsion 𝓛 N := by
  rw [isTorsion_iff] at hM ⊢; intro n; rcases hf n with ⟨m, rfl⟩; rcases hM m with ⟨I, hI, hm⟩
  exact ⟨I, hI, fun r hr ↦ by rw [← map_smul, hm r hr, map_zero]⟩

theorem isTorsion_quotient {𝓛 : LeftIdealFilter R} {M : Type v} [AddCommGroup M] [Module R M]
    (N : Submodule R M) (hM : IsTorsion 𝓛 M) : IsTorsion 𝓛 (M ⧸ N) :=
  isTorsion_of_surjective (Submodule.mkQ N) (Submodule.Quotient.mk_surjective N) hM

theorem isTorsion_submodule {𝓛 : LeftIdealFilter R} {M : Type v} [AddCommGroup M] [Module R M]
    (N : Submodule R M) (hM : IsTorsion 𝓛 M) : IsTorsion 𝓛 N := by
  rw [isTorsion_iff] at hM ⊢; intro ⟨m, _⟩; rcases hM m with ⟨I, hI, hm⟩
  exact ⟨I, hI, fun r hr ↦ Subtype.ext (hm r hr)⟩

theorem isTorsion_quotient_ideal_iff {𝓛 : LeftIdealFilter R} {I : Ideal R} :
    IsTorsion 𝓛 (R ⧸ I) ↔ I ∈ 𝓛 := by
  rw [isTorsion_iff]
  refine ⟨fun h ↦ ?_, fun hI x ↦ ?_⟩
  · rcases h (Submodule.Quotient.mk 1) with ⟨J, hJ, hJr⟩
    exact 𝓛.le_mem hJ fun r hr ↦ by simpa [mk_smul_eq_zero_iff] using hJr r hr
  · induction x using Submodule.Quotient.induction_on with
    | _ a => exact ⟨leftResidual I a, 𝓛.leftResidual_mem hI a,
        fun r hr ↦ mk_smul_eq_zero_iff.mpr hr⟩

theorem isTorsionFree_of_injective {𝓛 : LeftIdealFilter R} {M : Type v} {N : Type w}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) (hf : Function.Injective f) (hN : IsTorsionFree 𝓛 N) :
    IsTorsionFree 𝓛 M := by
  rw [isTorsionFree_iff] at hN ⊢; intro m ⟨I, hI, hm⟩; apply hf; rw [map_zero]
  exact hN (f m) ⟨I, hI, fun r hr ↦ by rw [← map_smul, hm r hr, map_zero]⟩

theorem isTorsionFree_submodule {𝓛 : LeftIdealFilter R} {M : Type v} [AddCommGroup M] [Module R M]
    (N : Submodule R M) (hM : IsTorsionFree 𝓛 M) : IsTorsionFree 𝓛 N :=
  isTorsionFree_of_injective N.subtype Subtype.val_injective hM

theorem isTorsionFree_pi {𝓛 : LeftIdealFilter R} {ι : Type*} {M : ι → Type*}
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] (hM : ∀ i, IsTorsionFree 𝓛 (M i)) :
    IsTorsionFree 𝓛 (∀ i, M i) := by
  rw [isTorsionFree_iff]; intro f ⟨I, hI, hf⟩; funext i
  exact (isTorsionFree_iff.mp (hM i)) (f i) ⟨I, hI, fun r hr ↦ congr_fun (hf r hr) i⟩

theorem linearMap_eq_zero_of_isTorsion_of_isTorsionFree {𝓛 : LeftIdealFilter R}
    {M : Type v} {N : Type w} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (hM : IsTorsion 𝓛 M) (hN : IsTorsionFree 𝓛 N) (f : M →ₗ[R] N) : f = 0 := by
  ext m
  have hm : m ∈ torsionSubmodule 𝓛 M := by rw [hM]; trivial
  have hfm : f m ∈ torsionSubmodule 𝓛 N := map_torsionSubmodule_le 𝓛 f ⟨m, hm, rfl⟩
  rw [hN] at hfm; simpa using hfm

/-- For a Gabriel topology `𝓛`, the torsion submodule functor is a radical: `κ(M / κ(M)) = ⊥`. -/
theorem torsionSubmodule_quotient_eq_bot (𝓛 : GabrielTopology R) (M : Type v)
    [AddCommGroup M] [Module R M] :
    torsionSubmodule 𝓛.toLeftIdealFilter (M ⧸ torsionSubmodule 𝓛.toLeftIdealFilter M) = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro q hq
  induction q using Submodule.Quotient.induction_on with
  | _ x =>
    rcases hq with ⟨J, hJ, hJx⟩
    rw [Submodule.Quotient.mk_eq_zero, mem_torsionSubmodule_iff_leftAnnihilator]
    refine 𝓛.idempotent ⟨J, hJ, fun a ha ↦ ?_⟩
    have hax := mk_smul_eq_zero_iff.mp (hJx a ha)
    rwa [mem_torsionSubmodule_iff_leftAnnihilator, leftAnnihilator_smul] at hax

theorem isTorsionFree_quotient_torsionSubmodule (𝓛 : GabrielTopology R) (M : Type v)
    [AddCommGroup M] [Module R M] :
    IsTorsionFree 𝓛.toLeftIdealFilter (M ⧸ torsionSubmodule 𝓛.toLeftIdealFilter M) :=
  torsionSubmodule_quotient_eq_bot 𝓛 M

/-- For a Gabriel topology `𝓛`, the torsion class is closed under extensions. -/
theorem isTorsion_extension (𝓛 : GabrielTopology R) {M : Type v} [AddCommGroup M] [Module R M]
    (N : Submodule R M) (hN : IsTorsion 𝓛.toLeftIdealFilter N)
    (hQ : IsTorsion 𝓛.toLeftIdealFilter (M ⧸ N)) : IsTorsion 𝓛.toLeftIdealFilter M := by
  rw [isTorsion_iff] at hN hQ ⊢; intro x
  rw [← mem_torsionSubmodule_iff, mem_torsionSubmodule_iff_leftAnnihilator]
  rcases hQ (Submodule.Quotient.mk x) with ⟨J, hJ, hJx⟩
  refine 𝓛.idempotent ⟨J, hJ, fun a ha ↦ ?_⟩
  rcases hN ⟨a • x, mk_smul_eq_zero_iff.mp (hJx a ha)⟩ with ⟨I, hI, hIax⟩
  refine 𝓛.le_mem hI fun r hr ↦ ?_
  have := congr_arg Subtype.val (hIax r hr)
  change r • (a • x) = 0 at this; rwa [← mul_smul] at this

end Torsion

section KappaClosed

variable {R : Type u} [Ring R]

/-- A left `R`-module `E` is `κ`-injective with respect to `𝓛` if every `R`-linear map from
a submodule `N ≤ M` with `M / N` `𝓛`-torsion extends to `M`. -/
def IsKappaInjective (𝓛 : LeftIdealFilter R) (E : Type v) [AddCommGroup E] [Module R E] : Prop :=
  ∀ (M : Type max u v) [AddCommGroup M] [Module R M] (N : Submodule R M),
    IsTorsion 𝓛 (M ⧸ N) → ∀ f : N →ₗ[R] E, ∃ g : M →ₗ[R] E, g.comp N.subtype = f

theorem isKappaInjective_def (𝓛 : LeftIdealFilter R) (E : Type v) [AddCommGroup E] [Module R E] :
    IsKappaInjective 𝓛 E ↔
      ∀ (M : Type max u v) [AddCommGroup M] [Module R M] (N : Submodule R M),
        IsTorsion 𝓛 (M ⧸ N) → ∀ f : N →ₗ[R] E, ∃ g : M →ₗ[R] E, g.comp N.subtype = f := Iff.rfl

/-- A left `R`-module `E` is `κ`-closed with respect to `𝓛` if every `R`-linear map from
a submodule `N ≤ M` with `M / N` `𝓛`-torsion extends uniquely to `M`. -/
def IsKappaClosed (𝓛 : LeftIdealFilter R) (E : Type v) [AddCommGroup E] [Module R E] : Prop :=
  ∀ (M : Type max u v) [AddCommGroup M] [Module R M] (N : Submodule R M),
    IsTorsion 𝓛 (M ⧸ N) → ∀ f : N →ₗ[R] E, ∃! g : M →ₗ[R] E, g.comp N.subtype = f

theorem isKappaClosed_def (𝓛 : LeftIdealFilter R) (E : Type v) [AddCommGroup E] [Module R E] :
    IsKappaClosed 𝓛 E ↔
      ∀ (M : Type max u v) [AddCommGroup M] [Module R M] (N : Submodule R M),
        IsTorsion 𝓛 (M ⧸ N) → ∀ f : N →ₗ[R] E, ∃! g : M →ₗ[R] E, g.comp N.subtype = f := Iff.rfl

private theorem isTorsion_ulift_quotient {𝓛 : LeftIdealFilter R} {I : Ideal R} (hI : I ∈ 𝓛) :
    IsTorsion 𝓛 (ULift.{v} R ⧸ I.comap (ULift.moduleEquiv (R := R) (M := R)).toLinearMap) := by
  have hT : IsTorsion 𝓛 (R ⧸ I) := isTorsion_quotient_ideal_iff.mpr hI
  let e : (ULift.{v} R ⧸ I.comap (ULift.moduleEquiv (R := R) (M := R)).toLinearMap) →ₗ[R]
      (R ⧸ I) :=
    Submodule.liftQ _ ((Submodule.mkQ I).comp (ULift.moduleEquiv (R := R) (M := R)).toLinearMap)
      fun _ hx ↦ by simpa [Submodule.Quotient.mk_eq_zero] using hx
  have he : Function.Injective e := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro q hq
    induction q using Submodule.Quotient.induction_on with
    | _ x =>
      change Submodule.Quotient.mk x.down = (0 : R ⧸ I) at hq
      rw [Submodule.Quotient.mk_eq_zero] at hq; exact (Submodule.Quotient.mk_eq_zero _).mpr hq
  rw [isTorsion_iff] at hT ⊢; intro q; rcases hT (e q) with ⟨J, hJ, hJq⟩
  exact ⟨J, hJ, fun r hr ↦ he (by rw [map_smul, map_zero]; exact hJq r hr)⟩

private lemma eq_of_comp_subtype_eq_of_isTorsionFree {𝓛 : LeftIdealFilter R}
    {M : Type w} {E : Type v} [AddCommGroup M] [Module R M] [AddCommGroup E] [Module R E]
    {N : Submodule R M} (hT : IsTorsion 𝓛 (M ⧸ N)) (hTF : IsTorsionFree 𝓛 E)
    {g₁ g₂ : M →ₗ[R] E} (h : g₁.comp N.subtype = g₂.comp N.subtype) : g₁ = g₂ := by
  let d : (M ⧸ N) →ₗ[R] E :=
    Submodule.liftQ N (g₁ - g₂) fun x hx ↦ sub_eq_zero.mpr (LinearMap.congr_fun h ⟨x, hx⟩)
  have hd : d = 0 := linearMap_eq_zero_of_isTorsion_of_isTorsionFree hT hTF d
  ext m; exact sub_eq_zero.mp (LinearMap.congr_fun hd (Submodule.Quotient.mk m))

/-- A module is `κ`-closed if and only if it is both `κ`-injective and `𝓛`-torsion-free. -/
theorem isKappaClosed_iff {𝓛 : LeftIdealFilter R} {E : Type v} [AddCommGroup E] [Module R E] :
    IsKappaClosed 𝓛 E ↔ IsKappaInjective 𝓛 E ∧ IsTorsionFree 𝓛 E := by
  constructor
  · intro hC
    refine ⟨fun M _ _ N hT f ↦ (hC M N hT f).exists, ?_⟩
    rw [isTorsionFree_iff]; intro e ⟨I, hI, he⟩
    let N : Submodule R (ULift.{v} R) :=
      I.comap (ULift.moduleEquiv (R := R) (M := R)).toLinearMap
    let g₂ : ULift.{v} R →ₗ[R] E :=
      (LinearMap.toSpanSingleton R E e).comp (ULift.moduleEquiv (R := R) (M := R)).toLinearMap
    have hg₂ : g₂.comp N.subtype = 0 := by ext ⟨x, hx⟩; exact he x.down hx
    have huniq := (hC (ULift.{v} R) N (isTorsion_ulift_quotient.{u, v} hI) 0).unique hg₂
      (LinearMap.zero_comp N.subtype)
    simpa [g₂] using LinearMap.congr_fun huniq (ULift.up 1)
  · rintro ⟨hInj, hTF⟩ M _ _ N hT f
    rcases hInj M N hT f with ⟨g, hg⟩
    exact ⟨g, hg, fun g' hg' ↦ eq_of_comp_subtype_eq_of_isTorsionFree hT hTF (hg'.trans hg.symm)⟩

private structure PartialExt {M : Type w} {E : Type v}
    [AddCommGroup M] [Module R M] [AddCommGroup E] [Module R E]
    (N : Submodule R M) (f : N →ₗ[R] E) where
  sub : Submodule R M
  le_sub : N ≤ sub
  hom : sub →ₗ[R] E
  ext_eq : ∀ x : N, hom ⟨x.1, le_sub x.2⟩ = f x

private instance instPartialOrderPartialExt {M : Type w} {E : Type v}
    [AddCommGroup M] [Module R M] [AddCommGroup E] [Module R E]
    (N : Submodule R M) (f : N →ₗ[R] E) : PartialOrder (PartialExt N f) where
  le p q := ∃ h : p.sub ≤ q.sub, ∀ x : p.sub, q.hom ⟨x.1, h x.2⟩ = p.hom x
  le_refl p := ⟨le_rfl, fun _ ↦ rfl⟩
  le_trans _ _ _ hpq hqr :=
    ⟨hpq.1.trans hqr.1, fun x ↦ (hqr.2 ⟨x.1, hpq.1 x.2⟩).trans (hpq.2 x)⟩
  le_antisymm p q hpq hqp := by
    have hsub : p.sub = q.sub := le_antisymm hpq.1 hqp.1
    cases p; cases q; dsimp only at hsub hpq hqp; subst hsub
    congr 1; ext x; exact (hpq.2 x).symm

private lemma extend_from_ideal_criterion {𝓛 : LeftIdealFilter R} {E : Type v}
    [AddCommGroup E] [Module R E]
    (hExt : ∀ I ∈ 𝓛, ∀ φ : I →ₗ[R] E, ∃ ψ : R →ₗ[R] E, ψ.comp I.subtype = φ)
    {M : Type w} [AddCommGroup M] [Module R M] (N : Submodule R M)
    (hT : IsTorsion 𝓛 (M ⧸ N)) (f : N →ₗ[R] E) :
    ∃ g : M →ₗ[R] E, g.comp N.subtype = f := by
  classical
  have hchain : ∀ c ⊆ (Set.univ : Set (PartialExt N f)),
      IsChain (· ≤ ·) c → ∀ y ∈ c, ∃ ub ∈ (Set.univ : Set (PartialExt N f)), ∀ z ∈ c, z ≤ ub := by
    intro c _ hc y hy
    let U : Submodule R M :=
      { carrier := ⋃ p ∈ c, (p.sub : Set M)
        zero_mem' := Set.mem_biUnion hy (Submodule.zero_mem _)
        add_mem' := fun {a b} ha hb ↦ by
          rcases Set.mem_iUnion₂.mp ha with ⟨p, hp, hap⟩
          rcases Set.mem_iUnion₂.mp hb with ⟨q, hq, hbq⟩
          rcases hc.total hp hq with hpq | hqp
          · exact Set.mem_biUnion hq (q.sub.add_mem (hpq.1 hap) hbq)
          · exact Set.mem_biUnion hp (p.sub.add_mem hap (hqp.1 hbq))
        smul_mem' := fun r {a} ha ↦ by
          rcases Set.mem_iUnion₂.mp ha with ⟨p, hp, hap⟩
          exact Set.mem_biUnion hp (p.sub.smul_mem r hap) }
    have hmemU : ∀ p ∈ c, p.sub ≤ U := fun p hp _ hx ↦ Set.mem_biUnion hp hx
    have hval_eq : ∀ {p q : PartialExt N f} (_ : p ∈ c) (_ : q ∈ c) {x : M}
        (hxp : x ∈ p.sub) (hxq : x ∈ q.sub), p.hom ⟨x, hxp⟩ = q.hom ⟨x, hxq⟩ := by
      intro p q hp hq x hxp hxq
      exact (hc.total hp hq).elim (fun h ↦ (h.2 ⟨x, hxp⟩).symm) (fun h ↦ h.2 ⟨x, hxq⟩)
    let val : U → E := fun x ↦
      (Classical.choose (Set.mem_iUnion₂.mp x.2)).hom
        ⟨x.1, Classical.choose_spec (Classical.choose_spec (Set.mem_iUnion₂.mp x.2))⟩
    have hval : ∀ {p : PartialExt N f} (_ : p ∈ c) (x : U) (hx : x.1 ∈ p.sub),
        val x = p.hom ⟨x.1, hx⟩ := fun hp x hx ↦
      hval_eq (Classical.choose (Classical.choose_spec (Set.mem_iUnion₂.mp x.2))) hp _ hx
    let gU : U →ₗ[R] E :=
      { toFun := val
        map_add' := fun a b ↦ by
          rcases Set.mem_iUnion₂.mp a.2 with ⟨p, hp, hap⟩
          rcases Set.mem_iUnion₂.mp b.2 with ⟨q, hq, hbq⟩
          rcases hc.total hp hq with hpq | hqp
          · have haq := hpq.1 hap
            rw [hval hq (a + b) (q.sub.add_mem haq hbq), hval hq a haq, hval hq b hbq, ← map_add]
            rfl
          · have hbp := hqp.1 hbq
            rw [hval hp (a + b) (p.sub.add_mem hap hbp), hval hp a hap, hval hp b hbp, ← map_add]
            rfl
        map_smul' := fun r a ↦ by
          rcases Set.mem_iUnion₂.mp a.2 with ⟨p, hp, hap⟩
          dsimp only [RingHom.id_apply]
          rw [hval hp (r • a) (p.sub.smul_mem r hap), hval hp a hap, ← map_smul]; rfl }
    refine ⟨⟨U, y.le_sub.trans (hmemU y hy), gU,
      fun x ↦ (hval hy ⟨x.1, hmemU y hy (y.le_sub x.2)⟩ (y.le_sub x.2)).trans (y.ext_eq x)⟩,
      trivial, fun z hz ↦ ⟨hmemU z hz, fun x ↦ hval hz ⟨x.1, hmemU z hz x.2⟩ x.2⟩⟩
  rcases zorn_le_nonempty₀ Set.univ hchain (⟨N, le_rfl, f, fun _ ↦ rfl⟩ : PartialExt N f) trivial
    with ⟨m, _, hm⟩
  have htop : m.sub = ⊤ := by
    by_contra hne
    have hnot : ¬ ∀ x : M, x ∈ m.sub := fun h ↦ hne (Submodule.eq_top_iff'.mpr h)
    push Not at hnot; rcases hnot with ⟨x, hx⟩
    let I : Ideal R :=
      { carrier := {r : R | r • x ∈ m.sub}
        add_mem' := fun {a b} ha hb ↦ by
          change (a + b) • x ∈ m.sub; rw [add_smul]; exact m.sub.add_mem ha hb
        zero_mem' := by change (0 : R) • x ∈ m.sub; rw [zero_smul]; exact m.sub.zero_mem
        smul_mem' := fun c {a} ha ↦ by
          change (c * a) • x ∈ m.sub; rw [mul_smul]; exact m.sub.smul_mem c ha }
    have hI : I ∈ 𝓛 := by
      rcases (isTorsion_iff.mp hT) (Submodule.Quotient.mk x) with ⟨J, hJ, hJx⟩
      exact 𝓛.le_mem hJ fun r hr ↦ m.le_sub (mk_smul_eq_zero_iff.mp (hJx r hr))
    let φ : I →ₗ[R] E :=
      { toFun := fun r ↦ m.hom ⟨r.1 • x, r.2⟩
        map_add' := fun a b ↦ by
          rw [show (⟨(a + b).1 • x, (a + b).2⟩ : m.sub) = ⟨a.1 • x, a.2⟩ + ⟨b.1 • x, b.2⟩ from
            Subtype.ext (add_smul a.1 b.1 x), map_add]
        map_smul' := fun c a ↦ by
          rw [show (⟨(c • a).1 • x, (c • a).2⟩ : m.sub) = c • ⟨a.1 • x, a.2⟩ from
            Subtype.ext (mul_smul c a.1 x), map_smul]; rfl }
    rcases hExt I hI φ with ⟨ψ, hψ⟩
    let e : E := ψ 1
    have he : ∀ r (hr : r ∈ I), r • e = m.hom ⟨r • x, hr⟩ := fun r hr ↦ by
      rw [← show ψ r = r • e by simpa [e] using ψ.map_smul r (1 : R)]
      exact LinearMap.congr_fun hψ ⟨r, hr⟩
    let K' : Submodule R M := m.sub ⊔ Submodule.span R {x}
    let α : (m.sub × R) →ₗ[R] K' :=
      { toFun := fun p ↦ ⟨p.1.1 + p.2 • x, Submodule.add_mem_sup p.1.2
          (Submodule.smul_mem _ p.2 (Submodule.subset_span rfl))⟩
        map_add' := fun _ _ ↦ Subtype.ext (by simp [add_smul]; abel)
        map_smul' := fun _ _ ↦ Subtype.ext (by simp [smul_add, mul_smul]) }
    have hα_surj : Function.Surjective α := fun ⟨_, hy⟩ ↦ by
      rcases Submodule.mem_sup.mp hy with ⟨k, hk, _, hz, rfl⟩
      rcases Submodule.mem_span_singleton.mp hz with ⟨r, rfl⟩; exact ⟨(⟨k, hk⟩, r), rfl⟩
    let β : (m.sub × R) →ₗ[R] E :=
      m.hom.comp (LinearMap.fst R m.sub R) +
        (LinearMap.toSpanSingleton R E e).comp (LinearMap.snd R m.sub R)
    have hker : LinearMap.ker α ≤ LinearMap.ker β := by
      rintro ⟨⟨k, hk⟩, r⟩ hp
      have hrx : r • x = -k := eq_neg_of_add_eq_zero_right (congr_arg Subtype.val hp)
      have hrI : r ∈ I := by change r • x ∈ m.sub; rw [hrx]; exact m.sub.neg_mem hk
      change m.hom ⟨k, hk⟩ + r • e = 0
      rw [he r hrI, show (⟨r • x, hrI⟩ : m.sub) = -⟨k, hk⟩ from Subtype.ext hrx,
        map_neg, add_neg_cancel]
    let eQ : ((m.sub × R) ⧸ LinearMap.ker α) ≃ₗ[R] K' :=
      LinearEquiv.ofBijective (Submodule.liftQ (LinearMap.ker α) α le_rfl)
        ⟨LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl),
          fun y ↦ let ⟨p, hp⟩ := hα_surj y; ⟨Submodule.Quotient.mk p, hp⟩⟩
    let g' : K' →ₗ[R] E := (Submodule.liftQ (LinearMap.ker α) β hker).comp eQ.symm.toLinearMap
    have hg'_ext : ∀ k : m.sub, g' ⟨k.1, Submodule.mem_sup_left k.2⟩ = m.hom k := fun k ↦ by
      have hk : (⟨k.1, Submodule.mem_sup_left k.2⟩ : K') = α (k, 0) := Subtype.ext (by simp [α])
      have hq : eQ.symm (α (k, 0)) = Submodule.Quotient.mk (k, 0) :=
        eQ.injective (by rw [LinearEquiv.apply_symm_apply]; rfl)
      rw [hk]; simp [g', hq, β]
    let m' : PartialExt N f :=
      ⟨K', m.le_sub.trans le_sup_left, g',
        fun y ↦ (hg'_ext ⟨y.1, m.le_sub y.2⟩).trans (m.ext_eq y)⟩
    have hge : m' ≤ m := hm.le_of_ge trivial ⟨le_sup_left, hg'_ext⟩
    exact hx (hge.1 (Submodule.mem_sup_right (Submodule.subset_span rfl)))
  exact ⟨m.hom.comp (LinearEquiv.ofTop m.sub htop).symm.toLinearMap, by ext x; exact m.ext_eq x⟩

/-- Goldman's Baer-type criterion for a left ideal filter: a module `E` is `κ`-injective if and
only if every `R`-linear map from an ideal `I ∈ 𝓛` into `E` extends to `R`. -/
theorem LeftIdealFilter.isKappaInjective_iff_ideal_extend (𝓛 : LeftIdealFilter R) (E : Type v)
    [AddCommGroup E] [Module R E] :
    IsKappaInjective 𝓛 E ↔
      ∀ I ∈ 𝓛, ∀ f : I →ₗ[R] E, ∃ g : R →ₗ[R] E, g.comp I.subtype = f := by
  refine ⟨fun hInj I hI f ↦ ?_, fun hExt _ _ _ N hT f ↦ extend_from_ideal_criterion hExt N hT f⟩
  let N : Submodule R (ULift.{v} R) := I.comap (ULift.moduleEquiv (R := R) (M := R)).toLinearMap
  let eI : N →ₗ[R] I :=
    { toFun := fun x ↦ ⟨x.1.down, x.2⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  rcases hInj (ULift.{v} R) N (isTorsion_ulift_quotient.{u, v} hI) (f.comp eI) with ⟨g, hg⟩
  refine ⟨g.comp (ULift.moduleEquiv (R := R) (M := R)).symm.toLinearMap, ?_⟩
  ext ⟨r, hr⟩; exact LinearMap.congr_fun hg ⟨ULift.up r, hr⟩

/-- Goldman's Baer-type criterion for a Gabriel topology. -/
theorem isKappaInjective_iff_ideal_extend (𝓛 : GabrielTopology R) (E : Type v)
    [AddCommGroup E] [Module R E] :
    IsKappaInjective 𝓛.toLeftIdealFilter E ↔
      ∀ I ∈ 𝓛, ∀ f : I →ₗ[R] E, ∃ g : R →ₗ[R] E, g.comp I.subtype = f :=
  𝓛.toLeftIdealFilter.isKappaInjective_iff_ideal_extend E

/-- Universe-polymorphic extension property for `κ`-injective modules. -/
theorem IsKappaInjective.extend_any {𝓛 : LeftIdealFilter R} {E : Type v}
    [AddCommGroup E] [Module R E] (hE : IsKappaInjective 𝓛 E)
    {M : Type w} [AddCommGroup M] [Module R M] (N : Submodule R M)
    (hT : IsTorsion 𝓛 (M ⧸ N)) (f : N →ₗ[R] E) :
    ∃ g : M →ₗ[R] E, g.comp N.subtype = f :=
  extend_from_ideal_criterion ((𝓛.isKappaInjective_iff_ideal_extend E).mp hE) N hT f

/-- Universe-polymorphic unique extension property for `κ`-closed modules. -/
theorem IsKappaClosed.extend_unique_any {𝓛 : LeftIdealFilter R} {E : Type v}
    [AddCommGroup E] [Module R E] (hE : IsKappaClosed 𝓛 E)
    {M : Type w} [AddCommGroup M] [Module R M] (N : Submodule R M)
    (hT : IsTorsion 𝓛 (M ⧸ N)) (f : N →ₗ[R] E) :
    ∃! g : M →ₗ[R] E, g.comp N.subtype = f := by
  rcases isKappaClosed_iff.mp hE with ⟨hInj, hTF⟩
  rcases hInj.extend_any N hT f with ⟨g, hg⟩
  exact ⟨g, hg, fun g' hg' ↦ eq_of_comp_subtype_eq_of_isTorsionFree hT hTF (hg'.trans hg.symm)⟩

section KappaClosure

variable {M : Type v} [AddCommGroup M] [Module R M]

/-- Stenström's characterization of closed submodules: a submodule `N` of a `κ`-closed module
`M` is `κ`-closed if and only if `M ⧸ N` is `𝓛`-torsion-free. -/
theorem isKappaClosed_submodule_iff (𝓛 : GabrielTopology R)
    (hM : IsKappaClosed 𝓛.toLeftIdealFilter M) (N : Submodule R M) :
    IsKappaClosed 𝓛.toLeftIdealFilter N ↔ IsTorsionFree 𝓛.toLeftIdealFilter (M ⧸ N) := by
  rcases isKappaClosed_iff.mp hM with ⟨hMInj, hMTF⟩
  constructor
  · intro hN; rw [isTorsionFree_iff]; intro q ⟨I, hI, hIq⟩
    induction q using Submodule.Quotient.induction_on with
    | _ x =>
      rw [Submodule.Quotient.mk_eq_zero]
      have hIx : ∀ r ∈ I, r • x ∈ N := fun r hr ↦ mk_smul_eq_zero_iff.mp (hIq r hr)
      let K : Submodule R M := N ⊔ Submodule.span R {x}
      let N' : Submodule R K := N.comap K.subtype
      have hT : IsTorsion 𝓛.toLeftIdealFilter (K ⧸ N') := by
        rw [isTorsion_iff]; intro y
        induction y using Submodule.Quotient.induction_on with
        | _ k =>
          rcases Submodule.mem_sup.mp k.2 with ⟨n, hn, _, hz, hkz⟩
          rcases Submodule.mem_span_singleton.mp hz with ⟨a, rfl⟩
          refine ⟨leftResidual I a, 𝓛.leftResidual_mem hI a, fun r hr ↦ mk_smul_eq_zero_iff.mpr ?_⟩
          change r • k.1 ∈ N; rw [← hkz, smul_add, ← mul_smul]
          exact N.add_mem (N.smul_mem r hn) (hIx (r * a) hr)
      let f : N' →ₗ[R] N :=
        { toFun := fun y ↦ ⟨y.1.1, y.2⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      rcases (hN.extend_unique_any N' hT f).exists with ⟨g, hg⟩
      have heq : N.subtype.comp g = K.subtype :=
        eq_of_comp_subtype_eq_of_isTorsionFree hT hMTF
          (by ext ⟨⟨y, hyK⟩, hyN⟩; exact congr_arg Subtype.val (LinearMap.congr_fun hg _))
      have hxK : x ∈ K := Submodule.mem_sup_right (Submodule.subset_span rfl)
      rw [← show (g ⟨x, hxK⟩ : M) = x from LinearMap.congr_fun heq ⟨x, hxK⟩]; exact (g ⟨x, hxK⟩).2
  · intro hQ; rw [isKappaClosed_iff]
    refine ⟨(isKappaInjective_iff_ideal_extend 𝓛 N).mpr fun I hI f ↦ ?_,
      isTorsionFree_submodule N hMTF⟩
    rcases (isKappaInjective_iff_ideal_extend 𝓛 M).mp hMInj I hI (N.subtype.comp f) with ⟨g, hg⟩
    have hg1 : g 1 ∈ N := by
      rw [← Submodule.Quotient.mk_eq_zero]
      refine (isTorsionFree_iff.mp hQ) (Submodule.Quotient.mk (g 1))
        ⟨I, hI, fun r hr ↦ mk_smul_eq_zero_iff.mpr ?_⟩
      rw [← map_smul, smul_eq_mul, mul_one,
        show g r = (f ⟨r, hr⟩ : M) from LinearMap.congr_fun hg ⟨r, hr⟩]
      exact (f ⟨r, hr⟩).2
    refine ⟨LinearMap.toSpanSingleton R N ⟨g 1, hg1⟩, ?_⟩
    ext ⟨r, hr⟩; change r • g 1 = (f ⟨r, hr⟩ : M)
    rw [show r • g 1 = g r by simpa using (g.map_smul r (1 : R)).symm]
    exact LinearMap.congr_fun hg ⟨r, hr⟩

/-- The `κ`-closure `N^c` of a submodule `N ≤ M` with respect to a Gabriel topology `𝓛`:
`N^c = {x ∈ M | ∃ I ∈ 𝓛, ∀ r ∈ I, r • x ∈ N}`. -/
def kappaClosure (𝓛 : GabrielTopology R) (N : Submodule R M) : Submodule R M :=
  (torsionSubmodule 𝓛.toLeftIdealFilter (M ⧸ N)).comap (Submodule.mkQ N)

theorem kappaClosure_def (𝓛 : GabrielTopology R) (N : Submodule R M) :
    kappaClosure 𝓛 N = (torsionSubmodule 𝓛.toLeftIdealFilter (M ⧸ N)).comap (Submodule.mkQ N) := by
  rfl

@[simp]
theorem mem_kappaClosure_iff {𝓛 : GabrielTopology R} {N : Submodule R M} {x : M} :
    x ∈ kappaClosure 𝓛 N ↔ ∃ I ∈ 𝓛, ∀ r ∈ I, r • x ∈ N := by
  simp only [kappaClosure, Submodule.mem_comap, Submodule.mkQ_apply, mem_torsionSubmodule_iff,
    GabrielTopology.mem_toLeftIdealFilter_iff, mk_smul_eq_zero_iff]

theorem le_kappaClosure (𝓛 : GabrielTopology R) (N : Submodule R M) : N ≤ kappaClosure 𝓛 N :=
  fun _ hx ↦ mem_kappaClosure_iff.mpr ⟨⊤, 𝓛.top_mem, fun r _ ↦ N.smul_mem r hx⟩

theorem isTorsionFree_quotient_kappaClosure (𝓛 : GabrielTopology R) (N : Submodule R M) :
    IsTorsionFree 𝓛.toLeftIdealFilter (M ⧸ kappaClosure 𝓛 N) := by
  rw [isTorsionFree_iff]; intro q ⟨J, hJ, hJq⟩
  induction q using Submodule.Quotient.induction_on with
  | _ x =>
    rw [Submodule.Quotient.mk_eq_zero]
    change Submodule.Quotient.mk x ∈ torsionSubmodule 𝓛.toLeftIdealFilter (M ⧸ N)
    rw [mem_torsionSubmodule_iff_leftAnnihilator]
    refine 𝓛.idempotent ⟨J, hJ, fun a ha ↦ ?_⟩
    have hax : Submodule.Quotient.mk (a • x) ∈ torsionSubmodule 𝓛.toLeftIdealFilter (M ⧸ N) :=
      mk_smul_eq_zero_iff.mp (hJq a ha)
    rwa [Submodule.Quotient.mk_smul, mem_torsionSubmodule_iff_leftAnnihilator,
      leftAnnihilator_smul] at hax

theorem isKappaClosed_kappaClosure (𝓛 : GabrielTopology R)
    (hM : IsKappaClosed 𝓛.toLeftIdealFilter M) (N : Submodule R M) :
    IsKappaClosed 𝓛.toLeftIdealFilter (kappaClosure 𝓛 N) :=
  (isKappaClosed_submodule_iff 𝓛 hM (kappaClosure 𝓛 N)).mpr
    (isTorsionFree_quotient_kappaClosure 𝓛 N)

theorem kappaClosure_eq_top_iff (𝓛 : GabrielTopology R) (N : Submodule R M) :
    kappaClosure 𝓛 N = ⊤ ↔ IsTorsion 𝓛.toLeftIdealFilter (M ⧸ N) := by
  rw [Submodule.eq_top_iff', isTorsion_iff]
  refine ⟨fun h q ↦ ?_, fun h x ↦ ?_⟩
  · induction q using Submodule.Quotient.induction_on with
    | _ x =>
      rcases mem_kappaClosure_iff.mp (h x) with ⟨I, hI, hx⟩
      exact ⟨I, hI, fun r hr ↦ mk_smul_eq_zero_iff.mpr (hx r hr)⟩
  · rcases h (Submodule.Quotient.mk x) with ⟨I, hI, hx⟩
    exact mem_kappaClosure_iff.mpr ⟨I, hI, fun r hr ↦ mk_smul_eq_zero_iff.mp (hx r hr)⟩

theorem kappaClosure_minimal (𝓛 : GabrielTopology R) {N K : Submodule R M}
    (hNK : N ≤ K) (hK : IsTorsionFree 𝓛.toLeftIdealFilter (M ⧸ K)) : kappaClosure 𝓛 N ≤ K := by
  intro x hx; rcases mem_kappaClosure_iff.mp hx with ⟨I, hI, hIx⟩
  rw [← Submodule.Quotient.mk_eq_zero]
  exact (isTorsionFree_iff.mp hK) (Submodule.Quotient.mk x)
    ⟨I, hI, fun r hr ↦ mk_smul_eq_zero_iff.mpr (hNK (hIx r hr))⟩

theorem kappaClosure_idempotent (𝓛 : GabrielTopology R) (N : Submodule R M) :
    kappaClosure 𝓛 (kappaClosure 𝓛 N) = kappaClosure 𝓛 N :=
  le_antisymm (kappaClosure_minimal 𝓛 le_rfl (isTorsionFree_quotient_kappaClosure 𝓛 N))
    (le_kappaClosure 𝓛 (kappaClosure 𝓛 N))

end KappaClosure

end KappaClosed

section CanonicalTopologies

variable {R : Type u} [Ring R]

/-- The Gabriel topology generated by all powers of a descending chain of two-sided ideals
in a left Noetherian ring `R`: `I ∈ 𝓛 ↔ ∃ n m : ℕ, (J m).asIdeal ^ n ≤ I`. -/
def descendingChainGabrielTopology [IsNoetherianRing R]
    (J : ℕ → TwoSidedIdeal R) (hJ : Antitone J) : GabrielTopology R where
  carrier := {I : Ideal R | ∃ n m : ℕ, (J m).asIdeal ^ n ≤ I}
  top_mem' := ⟨0, 0, le_top⟩
  le_mem' := fun ⟨n, m, h⟩ hle ↦ ⟨n, m, h.trans hle⟩
  inf_mem' := by
    rintro I₁ I₂ ⟨n₁, m₁, h₁⟩ ⟨n₂, m₂, h₂⟩
    refine ⟨max n₁ n₂, max m₁ m₂, le_inf ?_ ?_⟩
    · exact ((Ideal.pow_right_mono (hJ (le_max_left m₁ m₂)) _).trans
        (Ideal.pow_le_pow_right (le_max_left n₁ n₂))).trans h₁
    · exact ((Ideal.pow_right_mono (hJ (le_max_right m₁ m₂)) _).trans
        (Ideal.pow_le_pow_right (le_max_right n₁ n₂))).trans h₂
  leftResidual_mem' := fun ⟨n, m, h⟩ a ↦
    ⟨n, m, (le_leftResidual_of_isTwoSided ((J m).asIdeal ^ n) a).trans (leftResidual_mono h a)⟩
  idempotent' := by
    classical
    rintro I ⟨K, ⟨n₀, m₀, hK⟩, hRes⟩
    obtain ⟨s, hs⟩ := Ideal.fg_of_isNoetherianRing ((J m₀).asIdeal ^ n₀)
    have hmem : ∀ a : s, ∃ p : ℕ × ℕ, (J p.2).asIdeal ^ p.1 ≤ leftResidual I a.1 := by
      intro ⟨a, ha⟩
      rcases hRes a (hK (by rw [← hs]; exact Submodule.subset_span ha)) with ⟨na, ma, hma⟩
      exact ⟨(na, ma), hma⟩
    choose f hf using hmem
    let N : ℕ := s.attach.sup fun a ↦ (f a).1
    let M : ℕ := max m₀ (s.attach.sup fun a ↦ (f a).2)
    refine ⟨N + n₀, M, ?_⟩
    rw [Ideal.IsTwoSided.pow_add]
    have hpow : (J M).asIdeal ^ n₀ ≤ Ideal.span (s : Set R) := by
      rw [hs]; exact Ideal.pow_right_mono (hJ (le_max_left m₀ _)) n₀
    refine (Ideal.mul_mono_right hpow).trans ?_
    rw [Ideal.mul_le]; intro r hr b hb; revert r hr
    refine Submodule.span_induction (p := fun b _ ↦ ∀ r ∈ (J M).asIdeal ^ N, r * b ∈ I)
      ?_ ?_ ?_ ?_ hb
    · intro a ha r hr
      let a' : s := ⟨a, ha⟩
      have hN : (f a').1 ≤ N := Finset.le_sup (f := fun x : s ↦ (f x).1) (Finset.mem_attach s a')
      have hM : (f a').2 ≤ M :=
        (Finset.le_sup (f := fun x : s ↦ (f x).2) (Finset.mem_attach s a')).trans (le_max_right _ _)
      exact (((Ideal.pow_right_mono (hJ hM) N).trans (Ideal.pow_le_pow_right hN)).trans (hf a')) hr
    · intro r _; simp
    · intro _ _ _ _ hx hy r hr; rw [mul_add]; exact I.add_mem (hx r hr) (hy r hr)
    · intro c _ _ hx r hr
      change r * (c * _) ∈ I; rw [← mul_assoc]; exact hx (r * c) (Ideal.mul_mem_right c _ hr)

@[simp]
theorem mem_descendingChainGabrielTopology_iff [IsNoetherianRing R]
    {J : ℕ → TwoSidedIdeal R} {hJ : Antitone J} {I : Ideal R} :
    I ∈ descendingChainGabrielTopology J hJ ↔ ∃ n m : ℕ, (J m).asIdeal ^ n ≤ I := Iff.rfl

/-- The Gabriel topology associated to a left Ore submonoid `S` of `R`:
`I ∈ 𝓛 ↔ ∃ s ∈ S, s ∈ I`. -/
def oreGabrielTopology (S : Submonoid R) [OreLocalization.OreSet S] : GabrielTopology R where
  carrier := {I : Ideal R | ∃ s ∈ S, s ∈ I}
  top_mem' := ⟨1, S.one_mem, trivial⟩
  le_mem' := fun ⟨s, hs, hI⟩ hle ↦ ⟨s, hs, hle hI⟩
  inf_mem' := by
    rintro I₁ I₂ ⟨s₁, hs₁, hI₁⟩ ⟨s₂, hs₂, hI₂⟩
    let t : S := OreLocalization.oreDenom s₁ ⟨s₂, hs₂⟩
    refine ⟨(t : R) * s₁, S.mul_mem t.2 hs₁, I₁.mul_mem_left t.1 hI₁, ?_⟩
    rw [OreLocalization.ore_eq s₁ ⟨s₂, hs₂⟩]; exact I₂.mul_mem_left _ hI₂
  leftResidual_mem' := by
    rintro I ⟨s, hs, hI⟩ a
    let t : S := OreLocalization.oreDenom a ⟨s, hs⟩
    refine ⟨t.1, t.2, ?_⟩
    change (t : R) * a ∈ I
    rw [OreLocalization.ore_eq a ⟨s, hs⟩]; exact I.mul_mem_left _ hI
  idempotent' := fun _ ⟨_, ⟨s, hs, hsJ⟩, hRes⟩ ↦
    let ⟨t, ht, hts⟩ := hRes s hsJ
    ⟨t * s, S.mul_mem ht hs, hts⟩

@[simp]
theorem mem_oreGabrielTopology_iff (S : Submonoid R) [OreLocalization.OreSet S] {I : Ideal R} :
    I ∈ oreGabrielTopology S ↔ ∃ s ∈ S, s ∈ I := Iff.rfl

theorem mem_torsionSubmodule_oreGabrielTopology_iff (S : Submonoid R) [OreLocalization.OreSet S]
    {M : Type v} [AddCommGroup M] [Module R M] {m : M} :
    m ∈ torsionSubmodule (oreGabrielTopology S).toLeftIdealFilter M ↔ ∃ s ∈ S, s • m = 0 := by
  rw [mem_torsionSubmodule_iff_leftAnnihilator, GabrielTopology.mem_toLeftIdealFilter_iff,
    mem_oreGabrielTopology_iff]; rfl

private lemma oreDiv_one_smul_eq (S : Submonoid R) [OreLocalization.OreSet S]
    {N : Type v} [AddCommGroup N] [Module R N] [Module (OreLocalization S R) N]
    [IsScalarTower R (OreLocalization S R) N] (r : R) (n : N) :
    (r /ₒ (1 : S)) • n = r • n := by
  have h1 : r • (1 : OreLocalization S R) = r /ₒ (1 : S) := by
    rw [OreLocalization.one_def, OreLocalization.smul_oreDiv_one, smul_eq_mul, mul_one]
  rw [← h1, smul_assoc, one_smul]

/-- Every module over the Ore localization `R[S⁻¹]` (with compatible `R`-scalar tower) is
`κ`-closed with respect to the Ore Gabriel topology `oreGabrielTopology S`. -/
theorem isKappaClosed_of_module_oreLocalization (S : Submonoid R) [OreLocalization.OreSet S]
    (N : Type v) [AddCommGroup N] [Module R N] [Module (OreLocalization S R) N]
    [IsScalarTower R (OreLocalization S R) N] :
    IsKappaClosed (oreGabrielTopology S).toLeftIdealFilter N := by
  have hcancel : ∀ (s : S) (x : N), ((1 : R) /ₒ s) • ((s : R) • x) = x := fun s x ↦ by
    rw [← oreDiv_one_smul_eq S (s : R) x, ← mul_smul]
    change (((((1 : S) : R) /ₒ s) * ((s : R) /ₒ (1 : S))) • x) = x
    rw [OreLocalization.mul_inv (1 : S) s, one_smul]
  have hcancel' : ∀ (s : S) (x : N), (s : R) • (((1 : R) /ₒ s) • x) = x := fun s x ↦ by
    rw [← oreDiv_one_smul_eq S (s : R), ← mul_smul]
    change ((((s : R) /ₒ (1 : S)) * (((1 : S) : R) /ₒ s)) • x) = x
    rw [OreLocalization.mul_inv s (1 : S), one_smul]
  rw [isKappaClosed_iff]
  refine ⟨(isKappaInjective_iff_ideal_extend _ N).mpr fun I hI f ↦ ?_, ?_⟩
  · rcases (mem_oreGabrielTopology_iff S).mp hI with ⟨s, hs, hsI⟩
    let s' : S := ⟨s, hs⟩
    let e : N := ((1 : R) /ₒ s') • f ⟨s, hsI⟩
    refine ⟨LinearMap.toSpanSingleton R N e, ?_⟩
    ext ⟨r, hr⟩; change r • e = f ⟨r, hr⟩
    let t : S := OreLocalization.oreDenom r s'
    have heq : (t : R) * r = OreLocalization.oreNum r s' * s := OreLocalization.ore_eq r s'
    have ht_eq : (t : R) • (r • e) = (t : R) • f ⟨r, hr⟩ := by
      rw [← mul_smul, heq, mul_smul, hcancel' s' (f ⟨s, hsI⟩), ← map_smul, ← map_smul]
      congr 1; exact Subtype.ext heq.symm
    simpa only [hcancel] using congr_arg (fun y ↦ ((1 : R) /ₒ t) • y) ht_eq
  · rw [isTorsionFree_iff]; intro n hn
    rcases (mem_torsionSubmodule_oreGabrielTopology_iff S).mp hn with ⟨s, hs, hsn⟩
    simpa only [hcancel, smul_zero] using congr_arg (fun y ↦ ((1 : R) /ₒ (⟨s, hs⟩ : S)) • y) hsn

end CanonicalTopologies

end TorsionTheory
