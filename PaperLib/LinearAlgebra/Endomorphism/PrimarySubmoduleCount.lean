module

public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Combinatorics.Young.YoungDiagram
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.Ideal.Quotient.Operations

import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Primary Modules and Birkhoff--Macdonald Submodule Counting

This module develops $f$-primary torsion modules $M_{f, \lambda}$ over $F[X]$ indexed by Young
diagrams $\lambda$ and proves the Birkhoff--Macdonald polynomial formula counting
$F[X]$-submodules of $M_{f, \lambda}$ isomorphic to $M_{f, \mu}$ over a finite field $F$.

## Main declarations

- `Module.End.PrimaryModule`: the canonical $f$-primary $F[X]$-module
  $\prod_{i < \lambda'_1} F[X] / (f^{\lambda_i})$.
- `Module.End.PrimaryModule.equivPi`, `Module.End.PrimaryModule.finrank_eq`,
  `Module.End.PrimaryModule.finiteDimensional`, `Module.End.PrimaryModule.isTorsion`,
  `Module.End.PrimaryModule.smul_pow_rowLen_eq_zero`, `Module.End.PrimaryModule.le_of_injective`,
  `Module.End.PrimaryModule.eq_of_linearEquiv`: structural API and uniqueness of partitions.
- `Module.End.primarySubmodPoly`, `Module.End.card_primarySubmod_eq_eval`: the universal
  Birkhoff--Macdonald polynomial $\alpha_\lambda(\mu; X) \in \mathbb{Z}[X]$ and the finite-field
  counting theorem $|F|^{\deg f} \mapsto \alpha_\lambda(\mu; |F|^{\deg f})$.
-/

@[expose] public section

open scoped Polynomial

namespace Module.End

section PrimaryModuleDefs

/-- The canonical $f$-primary $F[X]$-module associated to a polynomial $f \in F[X]$ and a Young
diagram $\mu$, defined as the finite product $\prod_{i < \mu'_1} F[X] / (f^{\mu_i})$ where
$\mu_i = \mu.\mathrm{rowLen}\, i$ are the positive row lengths of $\mu$. -/
def PrimaryModule (F : Type*) [Field F] (f : Polynomial F) (μ : YoungDiagram) : Type _ :=
  ∀ i : Fin (μ.colLen 0), Polynomial F ⧸ Ideal.span {f ^ (μ.rowLen i)}

variable {F : Type*} [Field F]

namespace PrimaryModule

/-- Additive commutative group structure on `PrimaryModule F f μ`. -/
noncomputable instance instAddCommGroup (f : Polynomial F) (μ : YoungDiagram) :
    AddCommGroup (PrimaryModule F f μ) :=
  inferInstanceAs (AddCommGroup (∀ i : Fin (μ.colLen 0), F[X] ⧸ Ideal.span {f ^ (μ.rowLen i)}))

/-- $F[X]$-module structure on `PrimaryModule F f μ`. -/
noncomputable instance instModulePolynomial (f : Polynomial F) (μ : YoungDiagram) :
    Module F[X] (PrimaryModule F f μ) :=
  inferInstanceAs (Module F[X] (∀ i : Fin (μ.colLen 0), F[X] ⧸ Ideal.span {f ^ (μ.rowLen i)}))

/-- $F$-vector space structure on `PrimaryModule F f μ`. -/
noncomputable instance instModuleField (f : Polynomial F) (μ : YoungDiagram) :
    Module F (PrimaryModule F f μ) :=
  inferInstanceAs (Module F (∀ i : Fin (μ.colLen 0), F[X] ⧸ Ideal.span {f ^ (μ.rowLen i)}))

/-- Compatibility of the $F$- and $F[X]$-scalar actions on `PrimaryModule F f μ`. -/
instance instIsScalarTower (f : Polynomial F) (μ : YoungDiagram) :
    IsScalarTower F F[X] (PrimaryModule F f μ) :=
  inferInstanceAs
    (IsScalarTower F F[X] (∀ i : Fin (μ.colLen 0), F[X] ⧸ Ideal.span {f ^ (μ.rowLen i)}))

@[ext] lemma ext {f : Polynomial F} {μ : YoungDiagram} {x y : PrimaryModule F f μ}
    (h : ∀ i : Fin (μ.colLen 0), x i = y i) : x = y := funext h

@[simp] lemma zero_apply {f : Polynomial F} {μ : YoungDiagram} (i : Fin (μ.colLen 0)) :
    (0 : PrimaryModule F f μ) i = 0 := rfl

@[simp] lemma add_apply {f : Polynomial F} {μ : YoungDiagram} (x y : PrimaryModule F f μ)
    (i : Fin (μ.colLen 0)) : (x + y) i = x i + y i := rfl

@[simp] lemma sub_apply {f : Polynomial F} {μ : YoungDiagram} (x y : PrimaryModule F f μ)
    (i : Fin (μ.colLen 0)) : (x - y) i = x i - y i := rfl

@[simp] lemma smul_apply {f : Polynomial F} {μ : YoungDiagram} (r : F[X]) (x : PrimaryModule F f μ)
    (i : Fin (μ.colLen 0)) : (r • x) i = r • x i := rfl

/-- Canonical $F[X]$-linear equivalence identifying `PrimaryModule F f μ` with its underlying
product of cyclic quotient modules. -/
noncomputable def equivPi (f : Polynomial F) (μ : YoungDiagram) :
    PrimaryModule F f μ ≃ₗ[F[X]]
      ∀ i : Fin (μ.colLen 0), Polynomial F ⧸ Ideal.span {f ^ (μ.rowLen i)} :=
  LinearEquiv.refl F[X] _

@[simp] lemma equivPi_apply (f : Polynomial F) (μ : YoungDiagram) (x : PrimaryModule F f μ)
    (i : Fin (μ.colLen 0)) : equivPi f μ x i = x i := rfl

@[simp] lemma equivPi_symm_apply (f : Polynomial F) (μ : YoungDiagram)
    (x : ∀ i : Fin (μ.colLen 0), Polynomial F ⧸ Ideal.span {f ^ (μ.rowLen i)})
    (i : Fin (μ.colLen 0)) : (equivPi f μ).symm x i = x i := rfl

@[simp] lemma sum_apply {ι : Type*} {f : Polynomial F} {μ : YoungDiagram} (s : Finset ι)
    (g : ι → PrimaryModule F f μ) (i : Fin (μ.colLen 0)) :
    (∑ j ∈ s, g j) i = ∑ j ∈ s, g j i :=
  map_sum ((LinearMap.proj i).comp (equivPi f μ).toLinearMap) g s

/-- Over a field $F$, for any nonzero polynomial $f \in F[X]$ and any Young diagram $\mu$, the
primary module `PrimaryModule F f μ` is finite-dimensional over $F$. -/
theorem finiteDimensional {f : Polynomial F} (hf : f ≠ 0) (μ : YoungDiagram) :
    FiniteDimensional F (PrimaryModule F f μ) := by
  have : ∀ i : Fin (μ.colLen 0), FiniteDimensional F (F[X] ⧸ Ideal.span {f ^ (μ.rowLen i)}) :=
    fun i ↦ (AdjoinRoot.powerBasis (pow_ne_zero (μ.rowLen i) hf)).finite
  exact ((equivPi f μ).restrictScalars F).symm.finiteDimensional

/-- Over a field $F$, for any nonzero polynomial $f \in F[X]$ and any Young diagram $\mu$,
$\dim_F(\mathrm{PrimaryModule}\, F\, f\, \mu) = \deg(f) \cdot |\mu|$. -/
theorem finrank_eq {f : Polynomial F} (hf : f ≠ 0) (μ : YoungDiagram) :
    Module.finrank F (PrimaryModule F f μ) = f.natDegree * μ.card := by
  have : ∀ i : Fin (μ.colLen 0), FiniteDimensional F (F[X] ⧸ Ideal.span {f ^ (μ.rowLen i)}) :=
    fun i ↦ (AdjoinRoot.powerBasis (pow_ne_zero (μ.rowLen i) hf)).finite
  rw [((equivPi f μ).restrictScalars F).finrank_eq, Module.finrank_pi_fintype,
    Finset.sum_congr rfl fun i _ ↦ by
      rw [finrank_quotient_span_eq_natDegree, Polynomial.natDegree_pow, mul_comm],
    ← Finset.mul_sum, ← List.sum_ofFn,
    show List.ofFn (fun i : Fin (μ.colLen 0) ↦ μ.rowLen i) = μ.rowLens by
      refine List.ext_getElem (by simp) fun i h₁ h₂ ↦ by simp,
    μ.sum_rowLens_eq_card]

/-- Every element of `PrimaryModule F f μ` is annihilated by $f^{\mu_0}$ where
$\mu_0 = \mu.\mathrm{rowLen}\, 0$ is the largest row length of $\mu$. -/
theorem smul_pow_rowLen_eq_zero (f : Polynomial F) (μ : YoungDiagram)
    (x : PrimaryModule F f μ) : f ^ (μ.rowLen 0) • x = 0 := by
  ext i; rw [smul_apply, zero_apply]
  obtain ⟨g, hg⟩ := Ideal.Quotient.mk_surjective (x i); rw [← hg]
  change Ideal.Quotient.mk (Ideal.span {f ^ (μ.rowLen i)}) (f ^ (μ.rowLen 0) * g) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  exact dvd_mul_of_dvd_left (pow_dvd_pow f (μ.rowLen_anti 0 i (Nat.zero_le _))) g

/-- Every primary module `PrimaryModule F f μ` is $f$-power torsion over $F[X]$. -/
theorem isTorsion (f : Polynomial F) (μ : YoungDiagram) :
    Module.IsTorsion' (PrimaryModule F f μ) (Submonoid.powers f) := fun x ↦
  ⟨⟨f ^ μ.rowLen 0, μ.rowLen 0, rfl⟩, smul_pow_rowLen_eq_zero f μ x⟩

end PrimaryModule

end PrimaryModuleDefs

section PrimarySubmodPolyDef

/-- The universal Birkhoff--Macdonald polynomial $\alpha_\lambda(\mu; X) \in \mathbb{Z}[X]$
counting submodules of type $\mu$ inside a primary module of type $\lambda$ over a residue field
of cardinality $X$. -/
noncomputable def primarySubmodPoly (lam μ : YoungDiagram) : Polynomial ℤ :=
  @ite _ (μ ≤ lam) (Classical.propDecidable _)
    (Polynomial.X ^ (∑ k ∈ Finset.range (lam.rowLen 0), μ.colLen (k + 1) *
        (lam.colLen k - μ.colLen k)) *
      ∏ k ∈ Finset.range (lam.rowLen 0), QAnalogue.polyQBinom ℤ
        (lam.colLen k - μ.colLen (k + 1)) (μ.colLen k - μ.colLen (k + 1))) 0

/-- Unfolding identity for `primarySubmodPoly`. -/
lemma primarySubmodPoly_def (lam μ : YoungDiagram) :
    primarySubmodPoly lam μ =
      @ite _ (μ ≤ lam) (Classical.propDecidable _)
        (Polynomial.X ^ (∑ k ∈ Finset.range (lam.rowLen 0), μ.colLen (k + 1) *
            (lam.colLen k - μ.colLen k)) *
          ∏ k ∈ Finset.range (lam.rowLen 0), QAnalogue.polyQBinom ℤ
            (lam.colLen k - μ.colLen (k + 1)) (μ.colLen k - μ.colLen (k + 1))) 0 := rfl

@[simp] lemma primarySubmodPoly_of_not_le {lam μ : YoungDiagram} (h : ¬ μ ≤ lam) :
    primarySubmodPoly lam μ = 0 := by
  let : Decidable (μ ≤ lam) := Classical.propDecidable _; rw [primarySubmodPoly_def]; simp [h]

lemma primarySubmodPoly_of_le {lam μ : YoungDiagram} (h : μ ≤ lam) :
    primarySubmodPoly lam μ =
      Polynomial.X ^ (∑ k ∈ Finset.range (lam.rowLen 0), μ.colLen (k + 1) *
          (lam.colLen k - μ.colLen k)) *
        ∏ k ∈ Finset.range (lam.rowLen 0), QAnalogue.polyQBinom ℤ
          (lam.colLen k - μ.colLen (k + 1)) (μ.colLen k - μ.colLen (k + 1)) := by
  let : Decidable (μ ≤ lam) := Classical.propDecidable _; rw [primarySubmodPoly_def]; simp [h]

@[simp] lemma primarySubmodPoly_self (lam : YoungDiagram) : primarySubmodPoly lam lam = 1 := by
  rw [primarySubmodPoly_of_le le_rfl]; simp [QAnalogue.polyQBinom_def]

@[simp] lemma primarySubmodPoly_bot (lam : YoungDiagram) : primarySubmodPoly lam ⊥ = 1 := by
  rw [primarySubmodPoly_of_le bot_le]
  have hcol : ∀ k, (⊥ : YoungDiagram).colLen k = 0 := fun k ↦ by
    rw [YoungDiagram.colLen, Nat.find_eq_zero]; exact YoungDiagram.notMem_bot (0, k)
  simp [hcol]

end PrimarySubmodPolyDef

section YoungHelpers

private lemma young_le_iff_colLen_le {μ lam : YoungDiagram} :
    μ ≤ lam ↔ ∀ k, μ.colLen k ≤ lam.colLen k :=
  ⟨fun h _ ↦ le_of_not_gt fun hlt ↦ (lt_irrefl _)
      (YoungDiagram.mem_iff_lt_colLen.mp (h (YoungDiagram.mem_iff_lt_colLen.mpr hlt))),
   fun h ⟨_, j⟩ hij ↦ YoungDiagram.mem_iff_lt_colLen.mpr
      ((YoungDiagram.mem_iff_lt_colLen.mp hij).trans_le (h j))⟩

private lemma young_rowLen_pos {μ : YoungDiagram} (i : Fin (μ.colLen 0)) : 0 < μ.rowLen i :=
  YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr i.isLt)

private lemma young_rowLen_le_of_le {μ lam : YoungDiagram} (h : μ ≤ lam) (i : ℕ) :
    μ.rowLen i ≤ lam.rowLen i := le_of_not_gt fun hlt ↦ (lt_irrefl _)
  (YoungDiagram.mem_iff_lt_rowLen.mp (h (YoungDiagram.mem_iff_lt_rowLen.mpr hlt)))

private lemma young_rowLen_sub_one_eq_iff {μ : YoungDiagram} (i : Fin (μ.colLen 0)) (k : ℕ) :
    μ.rowLen i - 1 = k ↔ μ.colLen (k + 1) ≤ i.val ∧ i.val < μ.colLen k := by
  have := young_rowLen_pos i
  have h1 : k + 1 ≤ μ.rowLen i ↔ i.val < μ.colLen k := by
    rw [← YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_rowLen]; omega
  have h2 : k + 2 ≤ μ.rowLen i ↔ i.val < μ.colLen (k + 1) := by
    rw [← YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_rowLen]; omega
  omega

private lemma young_card_lt_colLen (μ : YoungDiagram) (k : ℕ) :
    (Finset.univ.filter fun i : Fin (μ.colLen 0) ↦ i.val < μ.colLen k).card = μ.colLen k := by
  have hle : μ.colLen k ≤ μ.colLen 0 := μ.colLen_anti 0 k (Nat.zero_le _)
  refine (Finset.card_bij (t := Finset.range (μ.colLen k)) (fun i _ ↦ i.val)
    (fun _ hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2) (fun _ _ _ _ h ↦ Fin.ext h)
    (fun n hn ↦ ⟨⟨n, (Finset.mem_range.mp hn).trans_le hle⟩,
      by simp [Finset.mem_range.mp hn], rfl⟩)).trans (Finset.card_range _)

private lemma young_sum_range_colLen_eq (lam μ : YoungDiagram) (h : μ ≤ lam) :
    (∑ i : Fin (μ.colLen 0), ∑ j ∈ Finset.range (μ.rowLen i - 1), lam.colLen j) =
      ∑ k ∈ Finset.range (lam.rowLen 0), μ.colLen (k + 1) * lam.colLen k := by
  rw [Finset.sum_congr rfl fun (i : Fin (μ.colLen 0)) _ ↦
        show (∑ j ∈ Finset.range (μ.rowLen i - 1), lam.colLen j) =
          ∑ k ∈ Finset.range (lam.rowLen 0), if k < μ.rowLen i - 1 then lam.colLen k else 0 by
      have hb : μ.rowLen i - 1 ≤ lam.rowLen 0 := by
        have := μ.rowLen_anti 0 i (Nat.zero_le _); have := young_rowLen_le_of_le h 0; omega
      rw [← Finset.sum_filter]; congr 1; ext k; simp only [Finset.mem_range, Finset.mem_filter]
      exact ⟨fun hk ↦ ⟨hk.trans_le hb, hk⟩, fun hk ↦ hk.2⟩, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]; congr 1
  simpa only [show ∀ i : Fin (μ.colLen 0), k < μ.rowLen i - 1 ↔ i.val < μ.colLen (k + 1) from
    fun i ↦ by rw [← YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_rowLen]
               have := young_rowLen_pos i; omega] using young_card_lt_colLen μ (k + 1)

end YoungHelpers

section SocleAndStructure

variable {F : Type*} [Field F]

private abbrev ResField (f : Polynomial F) := Polynomial F ⧸ Ideal.span {f ^ 1}

private lemma quot_smul_mk_eq_zero_of_le {f : Polynomial F} {e k : ℕ} (h : e ≤ k)
    (g : Polynomial F) : f ^ k • Ideal.Quotient.mk (Ideal.span {f ^ e}) g = 0 := by
  change Ideal.Quotient.mk (Ideal.span {f ^ e}) (f ^ k * g) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  exact dvd_mul_of_dvd_left (pow_dvd_pow f h) g

private noncomputable def cyclicPowMap (f : Polynomial F) {m e : ℕ} (hme : m ≤ e) :
    (Polynomial F ⧸ Ideal.span {f ^ m}) →ₗ[F[X]] (Polynomial F ⧸ Ideal.span {f ^ e}) :=
  Submodule.liftQ (Ideal.span {f ^ m})
    { toFun := fun g ↦ Ideal.Quotient.mk (Ideal.span {f ^ e}) (f ^ (e - m) * g)
      map_add' := fun a b ↦ by rw [mul_add, map_add]
      map_smul' := fun r a ↦ by
        simp only [smul_eq_mul, RingHom.id_apply]
        rw [show f ^ (e - m) * (r * a) = r * (f ^ (e - m) * a) by ring]; exact map_mul _ _ _ }
    (fun g hg ↦ by
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hg; rw [LinearMap.mem_ker]
      change Ideal.Quotient.mk (Ideal.span {f ^ e}) (f ^ (e - m) * (f ^ m * q)) = 0
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hme]
      exact quot_smul_mk_eq_zero_of_le le_rfl q)

private lemma cyclicPowMap_injective {f : Polynomial F} (hf : f ≠ 0) {m e : ℕ} (hme : m ≤ e) :
    Function.Injective (cyclicPowMap f hme) := by
  rw [injective_iff_map_eq_zero]; intro x hx
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hx)
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  rw [show f ^ e = f ^ (e - m) * f ^ m by rw [← pow_add, Nat.sub_add_cancel hme], mul_assoc] at hq
  exact ⟨q, mul_left_cancel₀ (pow_ne_zero (e - m) hf) hq⟩

private lemma mem_range_cyclicPowMap_iff {f : Polynomial F} (hf : f ≠ 0) {m e : ℕ} (hme : m ≤ e)
    (y : Polynomial F ⧸ Ideal.span {f ^ e}) :
    y ∈ LinearMap.range (cyclicPowMap f hme) ↔ f ^ m • y = 0 := by
  obtain ⟨h, rfl⟩ := Ideal.Quotient.mk_surjective y
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun hfy ↦ ?_⟩
  · obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective x; rw [← hx]
    change Ideal.Quotient.mk (Ideal.span {f ^ e}) (f ^ m * (f ^ (e - m) * g)) = 0
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hme]; exact quot_smul_mk_eq_zero_of_le le_rfl g
  · change Ideal.Quotient.mk (Ideal.span {f ^ e}) (f ^ m * h) = 0 at hfy
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hfy)
    rw [show f ^ e = f ^ m * f ^ (e - m) by rw [← pow_add, Nat.add_sub_of_le hme], mul_assoc] at hq
    exact ⟨Ideal.Quotient.mk (Ideal.span {f ^ m}) q,
      by change Ideal.Quotient.mk _ _ = _; rw [← mul_left_cancel₀ (pow_ne_zero m hf) hq]⟩

private lemma smul_pow_eq_zero_iff_min {f : Polynomial F} {e r : ℕ}
    (y : Polynomial F ⧸ Ideal.span {f ^ e}) : f ^ r • y = 0 ↔ f ^ min e r • y = 0 := by
  rcases le_or_gt e r with her | hre
  · rw [min_eq_left her]; obtain ⟨h, rfl⟩ := Ideal.Quotient.mk_surjective y
    simp [quot_smul_mk_eq_zero_of_le her h, quot_smul_mk_eq_zero_of_le le_rfl h]
  · rw [min_eq_right hre.le]

private noncomputable def primarySocleMap (f : Polynomial F) (μ : YoungDiagram) :
    (Fin (μ.colLen 0) → ResField f) →ₗ[F[X]] PrimaryModule F f μ where
  toFun w i := cyclicPowMap f (young_rowLen_pos i) (w i)
  map_add' w₁ w₂ := PrimaryModule.ext fun i ↦ map_add _ (w₁ i) (w₂ i)
  map_smul' r w := PrimaryModule.ext fun i ↦ map_smul _ r (w i)

private lemma primarySocleMap_injective {f : Polynomial F} (hf : f ≠ 0) (μ : YoungDiagram) :
    Function.Injective (primarySocleMap f μ) := fun _ _ h ↦
  funext fun i ↦ cyclicPowMap_injective hf (young_rowLen_pos i) (congrFun h i)

private lemma mem_range_primarySocleMap_iff {f : Polynomial F} (hf : f ≠ 0) (μ : YoungDiagram)
    (y : PrimaryModule F f μ) : y ∈ LinearMap.range (primarySocleMap f μ) ↔ f • y = 0 := by
  have h1 : ∀ i : Fin (μ.colLen 0),
      y i ∈ LinearMap.range (cyclicPowMap f (young_rowLen_pos i)) ↔ f • y i = 0 := fun i ↦ by
    simpa [pow_one] using mem_range_cyclicPowMap_iff hf (young_rowLen_pos i) (y i)
  refine ⟨fun ⟨w, hw⟩ ↦ PrimaryModule.ext fun i ↦ (h1 i).mp ⟨w i, congrFun hw i⟩, fun hfy ↦ ?_⟩
  have hc : ∀ i : Fin (μ.colLen 0), ∃ c, cyclicPowMap f (young_rowLen_pos i) c = y i :=
    fun i ↦ (h1 i).mpr (by simpa using congrFun hfy i)
  exact ⟨fun i ↦ (hc i).choose, PrimaryModule.ext fun i ↦ (hc i).choose_spec⟩

private def socleSubspace (f : Polynomial F) (lam : YoungDiagram) (k : ℕ) :
    Submodule (ResField f) (Fin (lam.colLen 0) → ResField f) where
  carrier := {w | ∀ i : Fin (lam.colLen 0), lam.colLen k ≤ i.val → w i = 0}
  add_mem' ha hb i hi := by simp [ha i hi, hb i hi]
  zero_mem' _ _ := rfl
  smul_mem' _ _ ha i hi := by simp [ha i hi]

private lemma socleSubspace_anti (f : Polynomial F) (lam : YoungDiagram)
    {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) : socleSubspace f lam k₂ ≤ socleSubspace f lam k₁ :=
  fun _ hw i hi ↦ hw i ((lam.colLen_anti k₁ k₂ h).trans hi)

private lemma finrank_socleSubspace (f : Polynomial F) (lam : YoungDiagram) (k : ℕ)
    [Field (ResField f)] : Module.finrank (ResField f) (socleSubspace f lam k) = lam.colLen k := by
  have hle : lam.colLen k ≤ lam.colLen 0 := lam.colLen_anti 0 k (Nat.zero_le _)
  let e : socleSubspace f lam k ≃ₗ[ResField f] (Fin (lam.colLen k) → ResField f) :=
    { toFun := fun w j ↦ w.1 ⟨j.val, j.isLt.trans_le hle⟩
      invFun := fun u ↦ ⟨fun i ↦ if hi : i.val < lam.colLen k then u ⟨i.val, hi⟩ else 0,
        fun i hi ↦ dite_eq_right_iff.mpr fun hlt ↦ (not_lt.mpr hi hlt).elim⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun w ↦ Subtype.ext <| funext fun i ↦ by
        by_cases hi : i.val < lam.colLen k
        · simp [hi]
        · simpa [hi] using (w.2 i (not_lt.mp hi)).symm
      right_inv := fun _ ↦ funext fun j ↦ by simp [j.isLt] }
  rw [e.finrank_eq, Module.finrank_fin_fun]

private lemma mem_socleSubspace_iff_exists_pow_smul {f : Polynomial F} (hf : f ≠ 0)
    (lam : YoungDiagram) (k : ℕ) (w : Fin (lam.colLen 0) → ResField f) :
    w ∈ socleSubspace f lam k ↔
      ∃ x : PrimaryModule F f lam, f ^ (k + 1) • x = 0 ∧ f ^ k • x = primarySocleMap f lam w := by
  refine ⟨fun hw ↦ ?_, fun ⟨x, _, hfx⟩ i hi ↦ ?_⟩
  · have hex : ∀ i : Fin (lam.colLen 0), ∃ x : F[X] ⧸ Ideal.span {f ^ lam.rowLen i},
        f ^ (k + 1) • x = 0 ∧ f ^ k • x = primarySocleMap f lam w i := fun i ↦ by
      by_cases hi : i.val < lam.colLen k
      · have hrow : k + 1 ≤ lam.rowLen i :=
          YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hi)
        obtain ⟨g, hg⟩ := Ideal.Quotient.mk_surjective (w i)
        refine ⟨Ideal.Quotient.mk _ (f ^ (lam.rowLen i - (k + 1)) * g), ?_, ?_⟩
        · change Ideal.Quotient.mk (Ideal.span {f ^ lam.rowLen i})
            (f ^ (k + 1) * (f ^ (lam.rowLen i - (k + 1)) * g)) = 0
          rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hrow]
          exact quot_smul_mk_eq_zero_of_le le_rfl g
        · change Ideal.Quotient.mk (Ideal.span {f ^ lam.rowLen i})
            (f ^ k * (f ^ (lam.rowLen i - (k + 1)) * g)) =
              cyclicPowMap f (young_rowLen_pos i) (w i)
          rw [← hg]; change Ideal.Quotient.mk _ _ = Ideal.Quotient.mk _ _
          congr 1; rw [← mul_assoc, ← pow_add,
            show k + (lam.rowLen i - (k + 1)) = lam.rowLen i - 1 by omega]
      · exact ⟨0, by simp, by
          rw [smul_zero]; change 0 = cyclicPowMap f (young_rowLen_pos i) (w i)
          rw [hw i (not_lt.mp hi), map_zero]⟩
    exact ⟨fun i ↦ (hex i).choose, PrimaryModule.ext fun i ↦ (hex i).choose_spec.1,
      PrimaryModule.ext fun i ↦ (hex i).choose_spec.2⟩
  · have hrow : lam.rowLen i ≤ k := le_of_not_gt fun hlt ↦
      not_lt_of_ge hi (YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr hlt))
    obtain ⟨g, hg⟩ := Ideal.Quotient.mk_surjective (x i)
    have h0 : (f ^ k • x) i = 0 := by
      rw [PrimaryModule.smul_apply, ← hg]; exact quot_smul_mk_eq_zero_of_le hrow g
    exact cyclicPowMap_injective hf (young_rowLen_pos i)
      (((congrFun hfx i).symm.trans h0).trans (map_zero _).symm)

private lemma injective_iff_comp_primarySocleMap_injective {f : Polynomial F} (hf : f ≠ 0)
    {M : Type*} [AddCommGroup M] [Module F[X] M] {μ : YoungDiagram}
    (φ : PrimaryModule F f μ →ₗ[F[X]] M) :
    Function.Injective φ ↔ Function.Injective (φ.comp (primarySocleMap f μ)) := by
  refine ⟨fun hφ ↦ hφ.comp (primarySocleMap_injective hf μ), fun hsoc ↦ ?_⟩
  rw [injective_iff_map_eq_zero] at hsoc ⊢
  intro x hx; by_contra hx0
  have hex : ∃ n : ℕ, f ^ n • x = 0 := ⟨μ.rowLen 0, PrimaryModule.smul_pow_rowLen_eq_zero f μ x⟩
  classical
  let n := Nat.find hex
  have hn : f ^ n • x = 0 := Nat.find_spec hex
  have hn_pos : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ hx0 (by simpa [h0] using hn)
  obtain ⟨w, hw⟩ := (mem_range_primarySocleMap_iff hf μ _).mpr
    (by rw [smul_smul, ← pow_succ', Nat.sub_add_cancel hn_pos, hn])
  have hw0 : w = 0 :=
    hsoc w (by change φ (primarySocleMap f μ w) = 0; rw [hw, map_smul, hx, smul_zero])
  exact Nat.find_min hex (by omega : n - 1 < n) (by rw [← hw, hw0, map_zero])

/-- For an irreducible polynomial $f \in F[X]$, if there exists an injective $F[X]$-linear map
`PrimaryModule F f μ →ₗ[F[X]] PrimaryModule F f lam`, then $\mu \le \lambda$. -/
theorem PrimaryModule.le_of_injective {f : Polynomial F} (hf : Irreducible f)
    {μ lam : YoungDiagram} (φ : PrimaryModule F f μ →ₗ[F[X]] PrimaryModule F f lam)
    (hφ : Function.Injective φ) : μ ≤ lam := by
  have : (Ideal.span {f ^ 1}).IsMaximal := by
    rw [pow_one]; exact PrincipalIdealRing.isMaximal_of_irreducible hf
  let : Field (ResField f) := Ideal.Quotient.field (Ideal.span {f ^ 1})
  rw [young_le_iff_colLen_le]; intro k
  have himg : ∀ w, ∃ u, primarySocleMap f lam u = φ (primarySocleMap f μ w) := fun w ↦ by
    rw [← LinearMap.mem_range, mem_range_primarySocleMap_iff hf.ne_zero lam, ← map_smul,
      (mem_range_primarySocleMap_iff hf.ne_zero μ _).mp ⟨w, rfl⟩, map_zero]
  let ψ : (Fin (μ.colLen 0) → ResField f) →ₗ[ResField f] (Fin (lam.colLen 0) → ResField f) :=
    { toFun := fun w ↦ (himg w).choose
      map_add' := fun w₁ w₂ ↦ primarySocleMap_injective hf.ne_zero lam <| by
        rw [(himg _).choose_spec, map_add, map_add, map_add,
          (himg w₁).choose_spec, (himg w₂).choose_spec]
      map_smul' := fun c w ↦ primarySocleMap_injective hf.ne_zero lam <| by
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
        have hs : ∀ (ν : YoungDiagram) (v : Fin (ν.colLen 0) → ResField f),
            primarySocleMap f ν (Ideal.Quotient.mk (Ideal.span {f ^ 1}) r • v) =
              r • primarySocleMap f ν v := fun ν v ↦ map_smul (primarySocleMap f ν) r v
        simp only [RingHom.id_apply]
        rw [(himg _).choose_spec, hs, map_smul, hs, (himg w).choose_spec] }
  have hψ_inj : Function.Injective ψ := fun w₁ w₂ heq ↦ primarySocleMap_injective hf.ne_zero μ <|
    hφ (by rw [← (himg w₁).choose_spec, ← (himg w₂).choose_spec]; exact congrArg _ heq)
  rw [← finrank_socleSubspace f μ k, ← finrank_socleSubspace f lam k,
    (Submodule.equivMapOfInjective ψ hψ_inj (socleSubspace f μ k)).finrank_eq]
  refine Submodule.finrank_mono fun _ ⟨w, hw, hw'⟩ ↦ hw' ▸ ?_
  obtain ⟨x, hx1, hx2⟩ := (mem_socleSubspace_iff_exists_pow_smul hf.ne_zero μ k w).mp hw
  exact (mem_socleSubspace_iff_exists_pow_smul hf.ne_zero lam k (ψ w)).mpr
    ⟨φ x, by rw [← map_smul, hx1, map_zero],
      by rw [← map_smul, hx2, ← (himg w).choose_spec]; rfl⟩

/-- Two primary modules `PrimaryModule F f μ` and `PrimaryModule F f lam` for an irreducible
polynomial $f \in F[X]$ are $F[X]$-linearly isomorphic if and only if $\mu = \lambda$. -/
theorem PrimaryModule.eq_of_linearEquiv {f : Polynomial F} (hf : Irreducible f)
    {μ lam : YoungDiagram} (e : PrimaryModule F f μ ≃ₗ[F[X]] PrimaryModule F f lam) : μ = lam :=
  le_antisymm (PrimaryModule.le_of_injective hf e.toLinearMap e.injective)
    (PrimaryModule.le_of_injective hf e.symm.toLinearMap e.symm.injective)

end SocleAndStructure

section BirkhoffMacdonaldCounting

variable {F : Type*} [Field F]

private lemma linearIndependent_fin_snoc_iff {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {n : ℕ} (w : Fin n → V) (v : V) :
    LinearIndependent K (Fin.snoc (α := fun _ ↦ V) w v) ↔
      LinearIndependent K w ∧ v ∉ Submodule.span K (Set.range w) := by
  refine ⟨fun h ↦ ?_, fun ⟨hw, hv⟩ ↦ ?_⟩
  · have hcomp : Fin.snoc (α := fun _ ↦ V) w v ∘ Fin.castSucc = w := funext fun _ ↦ by simp
    refine ⟨hcomp ▸ h.comp Fin.castSucc (Fin.castSucc_injective n), fun hv ↦ ?_⟩
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hv
    have h0 := Fintype.linearIndependent_iff.mp h (Fin.snoc (α := fun _ ↦ K) c (-1))
      (by rw [Fin.sum_univ_castSucc]; simp [hc]) (Fin.last n)
    simp at h0
  · rw [Fintype.linearIndependent_iff]; intro g hsum
    rw [Fin.sum_univ_castSucc] at hsum; simp only [Fin.snoc_castSucc, Fin.snoc_last] at hsum
    have hglast : g (Fin.last n) = 0 := by
      by_contra hg0; apply hv
      have hv_eq : v = ∑ i : Fin n, (-(g (Fin.last n))⁻¹ * g i.castSucc) • w i := by
        rw [← inv_smul_smul₀ hg0 v, eq_neg_of_add_eq_zero_right hsum, smul_neg, Finset.smul_sum,
          ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul, neg_mul, neg_smul]
      rw [hv_eq]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    rw [hglast, zero_smul, add_zero] at hsum
    exact fun i ↦ Fin.lastCases hglast (fun j ↦ Fintype.linearIndependent_iff.mp hw _ hsum j) i

private lemma natCard_linearIndependent_mem_monotone {K V : Type*} [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] {n : ℕ}
    (U : Fin n → Submodule K V) (hU : Monotone U) :
    Nat.card {w : Fin n → V // (∀ i, w i ∈ U i) ∧ LinearIndependent K w} =
      ∏ i : Fin n, (Fintype.card K ^ Module.finrank K (U i) - Fintype.card K ^ i.val) := by
  have : _root_.Finite V := Module.finite_of_finite K
  induction n with
  | zero =>
    rw [Finset.univ_eq_empty, Finset.prod_empty]
    have : Unique {w : Fin 0 → V // (∀ i, w i ∈ U i) ∧ LinearIndependent K w} :=
      ⟨⟨⟨Fin.elim0, fun i ↦ i.elim0, linearIndependent_empty_type⟩⟩,
       fun ⟨_, _⟩ ↦ Subtype.ext (funext fun i ↦ i.elim0)⟩
    exact Nat.card_unique
  | succ n ih =>
    rw [Fin.prod_univ_castSucc]
    classical
    cases nonempty_fintype V
    let U' : Fin n → Submodule K V := fun i ↦ U i.castSucc
    have hU' : Monotone U' := fun _ _ hij ↦ hU (Fin.castSucc_le_castSucc_iff.mpr hij)
    let S_prev := {w : Fin n → V // (∀ i, w i ∈ U' i) ∧ LinearIndependent K w}
    let S_curr := {w : Fin (n + 1) → V // (∀ i, w i ∈ U i) ∧ LinearIndependent K w}
    let proj : S_curr → S_prev := fun x ↦ ⟨fun i ↦ x.1 i.castSucc, fun i ↦ x.2.1 i.castSucc,
      x.2.2.comp Fin.castSucc (Fin.castSucc_injective n)⟩
    have hfiber : ∀ w : S_prev, (Finset.univ.filter fun x : S_curr ↦ proj x = w).card =
        Fintype.card K ^ Module.finrank K (U (Fin.last n)) - Fintype.card K ^ n := fun w ↦ by
      let W := Submodule.span K (Set.range w.1)
      have hW_le : W ≤ U (Fin.last n) := Submodule.span_le.mpr
        (by rintro _ ⟨i, rfl⟩; exact hU (Fin.le_last i.castSucc) (w.2.1 i))
      have hbij : (Finset.univ.filter fun x : S_curr ↦ proj x = w).card =
          (Finset.univ.filter (· ∈ U (Fin.last n)) \ Finset.univ.filter (· ∈ W)).card :=
        Finset.card_bij' (fun x _ ↦ x.1 (Fin.last n))
          (fun v hv ↦ ⟨Fin.snoc (α := fun _ ↦ V) w.1 v,
            fun i ↦ Fin.lastCases (by simpa using (Finset.mem_filter.mp
              (Finset.mem_sdiff.mp hv).1).2) (fun j ↦ by simpa using w.2.1 j) i,
            (linearIndependent_fin_snoc_iff w.1 v).mpr
              ⟨w.2.2, by simpa using (Finset.mem_sdiff.mp hv).2⟩⟩)
          (fun x hx ↦ by
            have hpx := (Finset.mem_filter.mp hx).2
            have hxeq : x.1 = Fin.snoc (α := fun _ ↦ V) w.1 (x.1 (Fin.last n)) := funext fun i ↦
              Fin.lastCases (by simp)
                (fun j ↦ by simpa [proj] using congrFun (congrArg Subtype.val hpx) j) i
            exact Finset.mem_sdiff.mpr ⟨by simp [x.2.1 (Fin.last n)], by
              simpa [W] using ((linearIndependent_fin_snoc_iff w.1 _).mp (hxeq ▸ x.2.2)).2⟩)
          (fun _ _ ↦ Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, Subtype.ext (funext fun _ ↦ by simp [proj])⟩)
          (fun x hx ↦ Subtype.ext (funext fun i ↦ Fin.lastCases (by simp) (fun j ↦ by
            simpa [proj] using (congrFun (congrArg Subtype.val (Finset.mem_filter.mp hx).2) j).symm)
            i))
          (fun _ _ ↦ by simp)
      rw [hbij, Finset.card_sdiff_of_subset fun _ hv ↦
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hW_le (Finset.mem_filter.mp hv).2⟩,
        ← Fintype.card_subtype, ← Fintype.card_subtype,
        Module.card_eq_pow_finrank (K := K) (V := U (Fin.last n)),
        Module.card_eq_pow_finrank (K := K) (V := W), finrank_span_eq_card w.2.2, Fintype.card_fin]
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ, Finset.card_eq_sum_card_fiberwise
      (f := proj) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
    simp_rw [hfiber]
    rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card, ih U' hU']
    rfl

private lemma finite_primaryModule [_root_.Finite F] {f : Polynomial F} (hf : f ≠ 0)
    (μ : YoungDiagram) : _root_.Finite (PrimaryModule F f μ) := by
  have := PrimaryModule.finiteDimensional hf μ; exact Module.finite_of_finite F

private lemma natCard_ker_pow_smul [Fintype F] {f : Polynomial F} (hf : f ≠ 0)
    (lam : YoungDiagram) (r : ℕ) :
    Nat.card {x : PrimaryModule F f lam // f ^ r • x = 0} =
      (Fintype.card F ^ f.natDegree) ^ (∑ j ∈ Finset.range r, lam.colLen j) := by
  have := finite_primaryModule hf lam
  let eCoord : {x : PrimaryModule F f lam // f ^ r • x = 0} ≃
      ∀ i : Fin (lam.colLen 0), {y : F[X] ⧸ Ideal.span {f ^ lam.rowLen i} // f ^ r • y = 0} :=
    ⟨fun x i ↦ ⟨x.1 i, congrFun x.2 i⟩,
     fun y ↦ ⟨fun i ↦ (y i).1, PrimaryModule.ext fun i ↦ (y i).2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hsingle : ∀ (e : ℕ), Nat.card {y : F[X] ⧸ Ideal.span {f ^ e} // f ^ r • y = 0} =
      (Fintype.card F ^ f.natDegree) ^ min e r := fun e ↦ by
    let eKer := (LinearEquiv.ofInjective (cyclicPowMap f (min_le_left e r))
      (cyclicPowMap_injective hf (min_le_left e r))).toEquiv.trans (Equiv.subtypeEquivRight fun y ↦
        (mem_range_cyclicPowMap_iff hf (min_le_left e r) y).trans (smul_pow_eq_zero_iff_min y).symm)
    rw [← Nat.card_congr eKer]
    have : FiniteDimensional F (F[X] ⧸ Ideal.span {f ^ min e r}) :=
      (AdjoinRoot.powerBasis (pow_ne_zero _ hf)).finite
    have : _root_.Finite (F[X] ⧸ Ideal.span {f ^ min e r}) := Module.finite_of_finite F
    cases nonempty_fintype (F[X] ⧸ Ideal.span {f ^ min e r})
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F),
      finrank_quotient_span_eq_natDegree, Polynomial.natDegree_pow, mul_comm, pow_mul]
  rw [Nat.card_congr eCoord, Nat.card_pi]; simp_rw [hsingle]; rw [Finset.prod_pow_eq_pow_sum]
  congr 1
  simp_rw [show ∀ i : Fin (lam.colLen 0), min (lam.rowLen i) r =
      ((Finset.range r).filter fun j ↦ j < lam.rowLen i).card from fun i ↦ by
    rw [show (Finset.range r).filter (fun j ↦ j < lam.rowLen i) =
        Finset.range (min (lam.rowLen i) r) by
      ext j; simp only [Finset.mem_filter, Finset.mem_range, lt_min_iff]; tauto, Finset.card_range],
    Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]
  simpa only [show ∀ i : Fin (lam.colLen 0), j < lam.rowLen i ↔ i.val < lam.colLen j from fun i ↦ by
    rw [← YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_colLen]]
    using young_card_lt_colLen lam j

private noncomputable def primaryGen (f : Polynomial F) (μ : YoungDiagram)
    (i : Fin (μ.colLen 0)) : PrimaryModule F f μ :=
  fun j ↦ if h : j = i then h ▸ Ideal.Quotient.mk (Ideal.span {f ^ μ.rowLen i}) 1 else 0

private lemma primaryGen_smul_eq_zero (f : Polynomial F) (μ : YoungDiagram)
    (i : Fin (μ.colLen 0)) : f ^ (μ.rowLen i) • primaryGen f μ i = 0 := by
  ext j; rw [PrimaryModule.smul_apply, PrimaryModule.zero_apply]
  by_cases h : j = i
  · subst h; simp only [primaryGen, ↓reduceDIte]; exact quot_smul_mk_eq_zero_of_le le_rfl 1
  · simp [primaryGen, h]

private noncomputable def primaryHomEquiv (f : Polynomial F) (μ lam : YoungDiagram) :
    (PrimaryModule F f μ →ₗ[F[X]] PrimaryModule F f lam) ≃
      ∀ i : Fin (μ.colLen 0), {v : PrimaryModule F f lam // f ^ μ.rowLen i • v = 0} where
  toFun φ i := ⟨φ (primaryGen f μ i), by rw [← map_smul, primaryGen_smul_eq_zero, map_zero]⟩
  invFun v :=
    { toFun := fun x ↦ ∑ i : Fin (μ.colLen 0), (Submodule.liftQ (Ideal.span {f ^ μ.rowLen i})
        (LinearMap.toSpanSingleton F[X] (PrimaryModule F f lam) (v i).1) fun g hg ↦ by
          obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hg
          rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, mul_comm, mul_smul, (v i).2,
            smul_zero]) (x i)
      map_add' := fun _ _ ↦ by
        simp_rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ map_add _ _ _
      map_smul' := fun r _ ↦ by
        simp only [RingHom.id_apply, Finset.smul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ map_smul _ r _ }
  left_inv φ := LinearMap.ext fun x ↦ by
    have hx : x = ∑ i : Fin (μ.colLen 0),
        (Ideal.Quotient.mk_surjective (x i)).choose • primaryGen f μ i := by
      ext j; rw [PrimaryModule.sum_apply, Finset.sum_eq_single j]
      · simp only [PrimaryModule.smul_apply, primaryGen, ↓reduceDIte]; symm
        change Ideal.Quotient.mk (Ideal.span {f ^ μ.rowLen j})
          ((Ideal.Quotient.mk_surjective (x j)).choose * 1) = x j
        rw [mul_one]; exact (Ideal.Quotient.mk_surjective (x j)).choose_spec
      · intro i _ hij; simp [primaryGen, hij.symm]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    change (∑ i : Fin (μ.colLen 0), _) = φ x; conv_rhs => rw [hx, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul]; conv_lhs => rw [← (Ideal.Quotient.mk_surjective (x i)).choose_spec]
    exact Submodule.liftQ_apply _ _ _
  right_inv v := funext fun i ↦ Subtype.ext <| by
    change (∑ j : Fin (μ.colLen 0), _) = (v i).1
    rw [Finset.sum_eq_single i]
    · simp only [primaryGen, ↓reduceDIte]
      exact (Submodule.liftQ_apply _ _ (1 : F[X])).trans (one_smul _ _)
    · intro j _ hji; simp [primaryGen, hji]
    · intro hi; exact (hi (Finset.mem_univ i)).elim

private noncomputable def toSocle {f : Polynomial F} (hf : f ≠ 0)
    (lam μ : YoungDiagram) (i : Fin (μ.colLen 0))
    (v : {v : PrimaryModule F f lam // f ^ μ.rowLen i • v = 0}) :
    socleSubspace f lam (μ.rowLen i - 1) :=
  have hfy : f • (f ^ (μ.rowLen i - 1) • v.1) = 0 := by
    rw [smul_smul, ← pow_succ', Nat.sub_add_cancel (young_rowLen_pos i), v.2]
  let w := ((mem_range_primarySocleMap_iff hf lam _).mpr hfy).choose
  ⟨w, (mem_socleSubspace_iff_exists_pow_smul hf lam (μ.rowLen i - 1) w).mpr
    ⟨v.1, by rw [Nat.sub_add_cancel (young_rowLen_pos i)]; exact v.2,
      ((mem_range_primarySocleMap_iff hf lam _).mpr hfy).choose_spec.symm⟩⟩

private lemma primarySocleMap_toSocle {f : Polynomial F} (hf : f ≠ 0)
    (lam μ : YoungDiagram) (i : Fin (μ.colLen 0))
    (v : {v : PrimaryModule F f lam // f ^ μ.rowLen i • v = 0}) :
    primarySocleMap f lam (toSocle hf lam μ i v).1 = f ^ (μ.rowLen i - 1) • v.1 :=
  ((mem_range_primarySocleMap_iff hf lam _).mpr
    (by rw [smul_smul, ← pow_succ', Nat.sub_add_cancel (young_rowLen_pos i), v.2])).choose_spec

private lemma natCard_fiber_toSocle [Fintype F] {f : Polynomial F} (hf : f ≠ 0)
    (lam μ : YoungDiagram) (i : Fin (μ.colLen 0))
    (w : socleSubspace f lam (μ.rowLen i - 1)) :
    Nat.card {v : {v : PrimaryModule F f lam // f ^ μ.rowLen i • v = 0} //
      toSocle hf lam μ i v = w} =
      (Fintype.card F ^ f.natDegree) ^ (∑ j ∈ Finset.range (μ.rowLen i - 1), lam.colLen j) := by
  obtain ⟨x₀, hx1, hx2⟩ :=
    (mem_socleSubspace_iff_exists_pow_smul hf lam (μ.rowLen i - 1) w.1).mp w.2
  let v₀ : {v : PrimaryModule F f lam // f ^ μ.rowLen i • v = 0} :=
    ⟨x₀, by rwa [Nat.sub_add_cancel (young_rowLen_pos i)] at hx1⟩
  have hv₀ : toSocle hf lam μ i v₀ = w :=
    Subtype.ext (primarySocleMap_injective hf lam (by rw [primarySocleMap_toSocle hf, hx2]))
  let eFib : {v : {v : PrimaryModule F f lam // f ^ μ.rowLen i • v = 0} //
      toSocle hf lam μ i v = w} ≃
      {z : PrimaryModule F f lam // f ^ (μ.rowLen i - 1) • z = 0} :=
    { toFun := fun ⟨v, hv⟩ ↦ ⟨v.1 - v₀.1, by
        rw [smul_sub, ← primarySocleMap_toSocle hf, ← primarySocleMap_toSocle hf,
          hv, hv₀, sub_self]⟩
      invFun := fun ⟨z, hz⟩ ↦
        ⟨⟨v₀.1 + z, by rw [smul_add, v₀.2, zero_add, ← Nat.sub_add_cancel (young_rowLen_pos i),
            pow_succ', mul_smul, hz, smul_zero]⟩,
          Subtype.ext (primarySocleMap_injective hf lam (by
            rw [primarySocleMap_toSocle hf, smul_add, hz, add_zero,
              ← primarySocleMap_toSocle hf, hv₀]))⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ by ext; simp
      right_inv := fun ⟨_, _⟩ ↦ by ext; simp }
  rw [Nat.card_congr eFib, natCard_ker_pow_smul hf lam]

private lemma injective_iff_linearIndependent_toSocle {f : Polynomial F} (hf : f ≠ 0)
    {lam μ : YoungDiagram}
    (φ : PrimaryModule F f μ →ₗ[F[X]] PrimaryModule F f lam) :
    Function.Injective φ ↔
      LinearIndependent (ResField f)
        (fun i ↦ (toSocle hf lam μ i (primaryHomEquiv f μ lam φ i)).1) := by
  have hsoc_gen : ∀ (i : Fin (μ.colLen 0)) (g : Polynomial F),
      primarySocleMap f μ (Pi.single i (Ideal.Quotient.mk (Ideal.span {f ^ 1}) g)) =
        (f ^ (μ.rowLen i - 1) * g) • primaryGen f μ i := fun i g ↦ by
    ext j; rw [PrimaryModule.smul_apply]
    change cyclicPowMap f (young_rowLen_pos j) _ = _
    by_cases h : j = i
    · subst h; simp only [Pi.single_eq_same, primaryGen, ↓reduceDIte]
      change Ideal.Quotient.mk _ _ =
        Ideal.Quotient.mk (Ideal.span {f ^ μ.rowLen j}) ((f ^ (μ.rowLen j - 1) * g) * 1)
      rw [mul_one]
    · simp [primaryGen, h]
  have happly : ∀ c : Fin (μ.colLen 0) → ResField f,
      φ (primarySocleMap f μ c) = primarySocleMap f lam
        (∑ i : Fin (μ.colLen 0), c i • (toSocle hf lam μ i (primaryHomEquiv f μ lam φ i)).1) := by
    intro c
    have hc : c = ∑ i : Fin (μ.colLen 0), Pi.single i (c i) := funext fun j ↦ by
      rw [Finset.sum_apply, Finset.sum_eq_single j]
      · simp
      · intro b _ hbj; exact Pi.single_eq_of_ne hbj.symm _
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    conv_lhs => rw [hc]
    rw [map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    obtain ⟨g, hg⟩ := Ideal.Quotient.mk_surjective (c i)
    rw [← hg, hsoc_gen i g, map_smul, mul_comm, mul_smul]
    have hspec := primarySocleMap_toSocle hf lam μ i (primaryHomEquiv f μ lam φ i)
    change _ = primarySocleMap f lam _
    rw [← show primarySocleMap f lam (toSocle hf lam μ i (primaryHomEquiv f μ lam φ i)).1 =
      f ^ (μ.rowLen i - 1) • φ (primaryGen f μ i) from hspec]
    exact (map_smul (primarySocleMap f lam) g _).symm
  rw [injective_iff_comp_primarySocleMap_injective hf φ, injective_iff_map_eq_zero,
    Fintype.linearIndependent_iff]
  refine ⟨fun h c hsum i ↦ congrFun (h c (by
    change φ (primarySocleMap f μ c) = 0; rw [happly c, hsum, map_zero])) i,
    fun h c hc ↦ funext fun i ↦ h c (primarySocleMap_injective hf lam
      ((happly c).symm.trans (hc.trans (map_zero _).symm))) i⟩

private lemma natCard_injective_primaryModule [Fintype F] {f : Polynomial F}
    (hf : Irreducible f) {lam μ : YoungDiagram} (hμ : μ ≤ lam) :
    Nat.card {φ : PrimaryModule F f μ →ₗ[F[X]] PrimaryModule F f lam // Function.Injective φ} =
      (Fintype.card F ^ f.natDegree) ^
          (∑ k ∈ Finset.range (lam.rowLen 0), μ.colLen (k + 1) * lam.colLen k) *
        ∏ i : Fin (μ.colLen 0),
          ((Fintype.card F ^ f.natDegree) ^ (lam.colLen (μ.rowLen i - 1)) -
            (Fintype.card F ^ f.natDegree) ^ i.val) := by
  have : (Ideal.span {f ^ 1}).IsMaximal := by
    rw [pow_one]; exact PrincipalIdealRing.isMaximal_of_irreducible hf
  let : Field (ResField f) := Ideal.Quotient.field (Ideal.span {f ^ 1})
  have : FiniteDimensional F (ResField f) :=
    (AdjoinRoot.powerBasis (pow_ne_zero 1 hf.ne_zero)).finite
  have : _root_.Finite (ResField f) := Module.finite_of_finite F
  let : Fintype (ResField f) := Fintype.ofFinite _
  have hQ : Fintype.card (ResField f) = Fintype.card F ^ f.natDegree := by
    rw [Module.card_eq_pow_finrank (K := F) (V := ResField f), finrank_quotient_span_eq_natDegree,
      pow_one]
  have := finite_primaryModule hf.ne_zero lam; have := finite_primaryModule hf.ne_zero μ
  let U : Fin (μ.colLen 0) → Submodule (ResField f) (Fin (lam.colLen 0) → ResField f) :=
    fun i ↦ socleSubspace f lam (μ.rowLen i - 1)
  have hU_mono : Monotone U := fun _ _ hle ↦
    socleSubspace_anti f lam (Nat.sub_le_sub_right (μ.rowLen_anti _ _ hle) 1)
  let Base := {w : Fin (μ.colLen 0) → (Fin (lam.colLen 0) → ResField f) //
    (∀ i, w i ∈ U i) ∧ LinearIndependent (ResField f) w}
  let Inj := {φ : PrimaryModule F f μ →ₗ[F[X]] PrimaryModule F f lam // Function.Injective φ}
  let Φ : Inj → Base := fun ⟨φ, hφ⟩ ↦
    ⟨fun i ↦ (toSocle hf.ne_zero lam μ i (primaryHomEquiv f μ lam φ i)).1,
      fun i ↦ (toSocle hf.ne_zero lam μ i (primaryHomEquiv f μ lam φ i)).2,
      (injective_iff_linearIndependent_toSocle hf.ne_zero φ).mp hφ⟩
  classical
  have : _root_.Finite Inj := _root_.Finite.of_injective
    (fun x : Inj ↦ (x.1 : PrimaryModule F f μ → PrimaryModule F f lam))
    (fun _ _ h ↦ Subtype.ext (LinearMap.ext (congrFun h)))
  cases nonempty_fintype Inj; cases nonempty_fintype Base
  have hfiber : ∀ w : Base, (Finset.univ.filter fun x : Inj ↦ Φ x = w).card =
      (Fintype.card F ^ f.natDegree) ^
        (∑ k ∈ Finset.range (lam.rowLen 0), μ.colLen (k + 1) * lam.colLen k) := fun w ↦ by
    let eFib : {x : Inj // Φ x = w} ≃ ∀ i : Fin (μ.colLen 0),
        {v : {v : PrimaryModule F f lam // f ^ μ.rowLen i • v = 0} //
          toSocle hf.ne_zero lam μ i v = ⟨w.1 i, w.2.1 i⟩} :=
      ⟨fun ⟨⟨φ, _⟩, hΦ⟩ i ↦
          ⟨primaryHomEquiv f μ lam φ i, Subtype.ext (congrFun (congrArg Subtype.val hΦ) i)⟩,
        fun v ↦ ⟨⟨(primaryHomEquiv f μ lam).symm (fun i ↦ (v i).1),
            (injective_iff_linearIndependent_toSocle hf.ne_zero _).mpr (by
              convert w.2.2 using 1; funext i
              rw [(primaryHomEquiv f μ lam).apply_symm_apply]; exact congrArg Subtype.val (v i).2)⟩,
            Subtype.ext (funext fun i ↦ by
              change (toSocle hf.ne_zero lam μ i (primaryHomEquiv f μ lam
                ((primaryHomEquiv f μ lam).symm fun i ↦ (v i).1) i)).1 = w.1 i
              rw [(primaryHomEquiv f μ lam).apply_symm_apply]; exact congrArg Subtype.val (v i).2)⟩,
        fun ⟨⟨φ, _⟩, _⟩ ↦ Subtype.ext (Subtype.ext ((primaryHomEquiv f μ lam).symm_apply_apply φ)),
        fun v ↦ funext fun i ↦ Subtype.ext <| by
          change primaryHomEquiv f μ lam
            ((primaryHomEquiv f μ lam).symm fun j ↦ (v j).1) i = (v i).1
          rw [(primaryHomEquiv f μ lam).apply_symm_apply]⟩
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, Nat.card_congr eFib, Nat.card_pi]
    simp_rw [natCard_fiber_toSocle]
    rw [Finset.prod_pow_eq_pow_sum, young_sum_range_colLen_eq lam μ hμ]
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ, Finset.card_eq_sum_card_fiberwise
    (f := Φ) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  simp_rw [hfiber]
  rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card, mul_comm,
    natCard_linearIndependent_mem_monotone U hU_mono]
  congr 1; exact Finset.prod_congr rfl fun _ _ ↦ by rw [hQ, finrank_socleSubspace]

private lemma prod_qInt_mul_qFactorial (q : ℤ) {m r : ℕ} (hr : r ≤ m) :
    (∏ t ∈ Finset.range r, QAnalogue.qInt q (m - t)) * QAnalogue.qFactorial q (m - r) =
      QAnalogue.qFactorial q m := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.prod_range_succ, mul_assoc, mul_comm (QAnalogue.qInt q (m - r)),
      show m - r = m - (r + 1) + 1 by omega, ← QAnalogue.qFactorial_succ,
      show m - (r + 1) + 1 = m - r by omega]
    exact ih (Nat.le_of_succ_le hr)

private lemma qBinom_mul_prod_pow_sub_pow {q : ℤ} (hq : 1 ≤ q) {n r : ℕ} (hr : r ≤ n) :
    QAnalogue.qBinom q n r * (∏ t ∈ Finset.range r, (q ^ r - q ^ t)) =
      ∏ t ∈ Finset.range r, (q ^ n - q ^ t) := by
  have hfac_pos : ∀ k, (0 : ℤ) < QAnalogue.qFactorial q k := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [QAnalogue.qFactorial_succ, QAnalogue.qInt_def]
      exact mul_pos ih (lt_of_lt_of_le (by norm_num : (0 : ℤ) < q ^ 0)
        (Finset.single_le_sum (fun i _ ↦ pow_nonneg (by omega) i)
          (Finset.mem_range.mpr (Nat.succ_pos k))))
  have hprod : ∀ {m : ℕ}, r ≤ m → (∏ t ∈ Finset.range r, (q ^ m - q ^ t)) =
      (∏ t ∈ Finset.range r, q ^ t) * (q - 1) ^ r *
        ∏ t ∈ Finset.range r, QAnalogue.qInt q (m - t) := fun {m} hm ↦ by
    rw [Finset.prod_congr rfl fun t ht ↦ by
        have htm := (Finset.mem_range.mp ht).le.trans hm
        calc q ^ m - q ^ t = q ^ t * (q ^ (m - t) - 1) := by
              rw [mul_sub, mul_one, ← pow_add, Nat.add_sub_of_le htm]
          _ = q ^ t * (q - 1) * QAnalogue.qInt q (m - t) := by
              rw [← QAnalogue.qInt_mul_sub_one]; ring,
      Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  apply mul_right_cancel₀ (hfac_pos (n - r)).ne'
  rw [hprod le_rfl, hprod hr, show (∏ t ∈ Finset.range r, QAnalogue.qInt q (r - t)) =
      QAnalogue.qFactorial q r by simpa using prod_qInt_mul_qFactorial q (m := r) (r := r) le_rfl]
  have h1 := QAnalogue.qBinom_mul_qFactorial q hr
  have h2 := prod_qInt_mul_qFactorial q hr
  linear_combination ((∏ t ∈ Finset.range r, q ^ t) * (q - 1) ^ r) * (h1 - h2)

private lemma prod_primary_factors_grouped (Q : ℤ) {lam μ : YoungDiagram} (hμ : μ ≤ lam) :
    (∏ i : Fin (μ.colLen 0), (Q ^ lam.colLen (μ.rowLen i - 1) - Q ^ i.val)) =
      ∏ k ∈ Finset.range (lam.rowLen 0),
        Q ^ (μ.colLen (k + 1) * (μ.colLen k - μ.colLen (k + 1))) *
        ∏ t ∈ Finset.range (μ.colLen k - μ.colLen (k + 1)),
          (Q ^ (lam.colLen k - μ.colLen (k + 1)) - Q ^ t) := by
  rw [← Finset.prod_fiberwise_of_maps_to (g := fun i : Fin (μ.colLen 0) ↦ μ.rowLen i - 1)
    (t := Finset.range (lam.rowLen 0)) fun i _ ↦ Finset.mem_range.mpr (by
      have := young_rowLen_pos i; have := μ.rowLen_anti 0 i (Nat.zero_le _)
      have := young_rowLen_le_of_le hμ 0; omega)]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hle_col : μ.colLen k ≤ μ.colLen 0 := μ.colLen_anti 0 k (Nat.zero_le _)
  have hle_next : μ.colLen (k + 1) ≤ μ.colLen k := μ.colLen_anti k (k + 1) (Nat.le_succ k)
  have hle_lam : μ.colLen k ≤ lam.colLen k := young_le_iff_colLen_le.mp hμ k
  rw [Finset.prod_bij (t := Finset.range (μ.colLen k - μ.colLen (k + 1)))
      (g := fun t ↦ Q ^ lam.colLen k - Q ^ (μ.colLen (k + 1) + t))
      (fun i _ ↦ i.val - μ.colLen (k + 1))
      (fun i hi ↦ Finset.mem_range.mpr (by
        have := (young_rowLen_sub_one_eq_iff i k).mp (Finset.mem_filter.mp hi).2; omega))
      (fun i₁ hi₁ i₂ hi₂ heq ↦ Fin.ext (by
        have := (young_rowLen_sub_one_eq_iff i₁ k).mp (Finset.mem_filter.mp hi₁).2
        have := (young_rowLen_sub_one_eq_iff i₂ k).mp (Finset.mem_filter.mp hi₂).2; omega))
      (fun t ht ↦ by
        rw [Finset.mem_range] at ht; have hlt : μ.colLen (k + 1) + t < μ.colLen 0 := by omega
        exact ⟨⟨μ.colLen (k + 1) + t, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (young_rowLen_sub_one_eq_iff ⟨μ.colLen (k + 1) + t, hlt⟩ k).mpr
            ⟨by simp, by dsimp; omega⟩⟩, by simp⟩)
      (fun i hi ↦ by
        have hrow : μ.rowLen i - 1 = k := (Finset.mem_filter.mp hi).2
        rw [hrow, Nat.add_sub_of_le ((young_rowLen_sub_one_eq_iff i k).mp hrow).1]),
    Finset.prod_congr rfl fun t _ ↦ show Q ^ lam.colLen k - Q ^ (μ.colLen (k + 1) + t) =
        Q ^ μ.colLen (k + 1) * (Q ^ (lam.colLen k - μ.colLen (k + 1)) - Q ^ t) by
      rw [mul_sub, ← pow_add, ← pow_add, Nat.add_sub_of_le (hle_next.trans hle_lam)],
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, ← pow_mul]

/-- **Birkhoff--Macdonald Primary Submodule Counting Theorem**: over a finite field $F$ and an
irreducible polynomial $f \in F[X]$, the number of $F[X]$-submodules of `PrimaryModule F f lam`
isomorphic to `PrimaryModule F f μ` equals `(primarySubmodPoly lam μ).eval (|F|^{deg f})`. -/
theorem card_primarySubmod_eq_eval [Fintype F] {f : Polynomial F} (hf : Irreducible f)
    (lam μ : YoungDiagram) :
    (Nat.card {N : Submodule F[X] (PrimaryModule F f lam) //
      Nonempty (N ≃ₗ[F[X]] PrimaryModule F f μ)} : ℤ) =
      (primarySubmodPoly lam μ).eval ((Fintype.card F : ℤ) ^ f.natDegree) := by
  by_cases hμ : μ ≤ lam
  · have := finite_primaryModule hf.ne_zero μ; have := finite_primaryModule hf.ne_zero lam
    let SubType := {N : Submodule F[X] (PrimaryModule F f lam) //
      Nonempty (N ≃ₗ[F[X]] PrimaryModule F f μ)}
    let AutType := PrimaryModule F f μ ≃ₗ[F[X]] PrimaryModule F f μ
    let InjType := {φ : PrimaryModule F f μ →ₗ[F[X]] PrimaryModule F f lam // Function.Injective φ}
    let pick (N : SubType) : PrimaryModule F f μ ≃ₗ[F[X]] N.1 := (Classical.choice N.2).symm
    let eOrb : SubType × AutType ≃ InjType :=
      { toFun := fun ⟨N, α⟩ ↦ ⟨N.1.subtype.comp ((pick N).toLinearMap.comp α.toLinearMap),
          N.1.injective_subtype.comp ((pick N).injective.comp α.injective)⟩
        invFun := fun ⟨φ, hφ⟩ ↦
          let eRng := LinearEquiv.ofInjective φ hφ
          let N : SubType := ⟨LinearMap.range φ, ⟨eRng.symm⟩⟩
          ⟨N, eRng.trans (pick N).symm⟩
        left_inv := fun ⟨N, α⟩ ↦ by
          let φ := N.1.subtype.comp ((pick N).toLinearMap.comp α.toLinearMap)
          have hφ := N.1.injective_subtype.comp ((pick N).injective.comp α.injective)
          have hN : (⟨LinearMap.range φ, ⟨(LinearEquiv.ofInjective φ hφ).symm⟩⟩ : SubType) = N :=
            Subtype.ext <| Submodule.ext fun x ↦ by
              simp only [φ, LinearMap.mem_range, LinearMap.comp_apply, Submodule.coe_subtype]
              exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ (pick N (α y)).2,
                fun hx ↦ ⟨α.symm ((pick N).symm ⟨x, hx⟩), by simp⟩⟩
          refine Prod.ext hN (LinearEquiv.ext fun x ↦ ?_)
          have hval : ∀ (M : SubType), M = N → ∀ (e : PrimaryModule F f μ ≃ₗ[F[X]] M.1),
              (∀ y, (e y : PrimaryModule F f lam) = (pick N (α y) : PrimaryModule F f lam)) →
              (e.trans (pick M).symm) x = α x := by
            rintro _ rfl e he; have hsub : e x = pick _ (α x) := Subtype.ext (he x); simp [hsub]
          exact hval _ hN (LinearEquiv.ofInjective φ hφ) fun _ ↦ rfl
        right_inv := fun ⟨φ, hφ⟩ ↦ Subtype.ext <| LinearMap.ext fun x ↦ by
          change ((pick ⟨LinearMap.range φ, _⟩)
            ((pick ⟨LinearMap.range φ, _⟩).symm (LinearEquiv.ofInjective φ hφ x))).1 = φ x; simp }
    let eAut : AutType ≃
        {φ : PrimaryModule F f μ →ₗ[F[X]] PrimaryModule F f μ // Function.Injective φ} :=
      ⟨fun α ↦ ⟨α.toLinearMap, α.injective⟩,
       fun ⟨φ, hφ⟩ ↦ LinearEquiv.ofBijective φ (Finite.injective_iff_bijective.mp hφ),
       fun _ ↦ LinearEquiv.ext fun _ ↦ rfl, fun ⟨_, _⟩ ↦ Subtype.ext (LinearMap.ext fun _ ↦ rfl)⟩
    have haut_pos : 0 < Nat.card AutType := Nat.card_pos_iff.mpr
      ⟨⟨LinearEquiv.refl F[X] _⟩, _root_.Finite.of_injective
        (fun α : AutType ↦ (α : PrimaryModule F f μ → PrimaryModule F f μ))
        (fun _ _ h ↦ LinearEquiv.ext (congrFun h))⟩
    set Q : ℤ := (Fintype.card F : ℤ) ^ f.natDegree
    have hcast_inj : ∀ (ν : YoungDiagram), μ ≤ ν →
        (Nat.card {φ : PrimaryModule F f μ →ₗ[F[X]] PrimaryModule F f ν //
            Function.Injective φ} : ℤ) =
          Q ^ (∑ k ∈ Finset.range (ν.rowLen 0), μ.colLen (k + 1) * ν.colLen k) *
            ∏ i : Fin (μ.colLen 0), (Q ^ ν.colLen (μ.rowLen i - 1) - Q ^ i.val) := fun ν hν ↦ by
      rw [natCard_injective_primaryModule hf hν, Nat.cast_mul, Nat.cast_pow, Nat.cast_prod]
      simp only [Nat.cast_pow, Q]; congr 1
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hlt := ((young_rowLen_sub_one_eq_iff i (μ.rowLen i - 1)).mp rfl).2.trans_le
        (young_le_iff_colLen_le.mp hν _)
      simp only [Nat.cast_sub (Nat.pow_le_pow_right (pow_pos Fintype.card_pos _) hlt.le),
        Nat.cast_pow]
    have hcol0 : ∀ k, k ∉ Finset.range (μ.rowLen 0) → μ.colLen k = 0 := fun k hk ↦ by
      rw [YoungDiagram.colLen, Nat.find_eq_zero]
      exact fun hmem ↦ hk (Finset.mem_range.mpr (YoungDiagram.mem_iff_lt_rowLen.mp hmem))
    apply mul_right_cancel₀ (Int.natCast_ne_zero.mpr haut_pos.ne')
    rw [← Nat.cast_mul, ← Nat.card_prod, Nat.card_congr eOrb, hcast_inj lam hμ,
      Nat.card_congr eAut, hcast_inj μ le_rfl, prod_primary_factors_grouped Q hμ,
      prod_primary_factors_grouped Q le_rfl,
      Finset.sum_subset (Finset.range_mono (young_rowLen_le_of_le hμ 0))
        (f := fun k ↦ μ.colLen (k + 1) * μ.colLen k) fun k _ hk ↦ by simp [hcol0 k hk],
      Finset.prod_subset (Finset.range_mono (young_rowLen_le_of_le hμ 0))
        (f := fun k ↦ Q ^ (μ.colLen (k + 1) * (μ.colLen k - μ.colLen (k + 1))) *
          ∏ t ∈ Finset.range (μ.colLen k - μ.colLen (k + 1)),
            (Q ^ (μ.colLen k - μ.colLen (k + 1)) - Q ^ t)) fun k _ hk ↦ by simp [hcol0 k hk],
      primarySubmodPoly_of_le hμ, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_prod]
    simp_rw [QAnalogue.eval_polyQBinom]
    symm; rw [mul_mul_mul_comm, ← pow_add, ← Finset.sum_add_distrib,
      Finset.sum_congr rfl fun k _ ↦ by
        rw [← mul_add, Nat.sub_add_cancel (young_le_iff_colLen_le.mp hμ k)],
      ← Finset.prod_mul_distrib]
    congr 1; refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [← mul_left_comm, qBinom_mul_prod_pow_sub_pow
      (one_le_pow₀ (Nat.one_le_cast.mpr Fintype.card_pos))
      (Nat.sub_le_sub_right (young_le_iff_colLen_le.mp hμ k) _)]
  · rw [primarySubmodPoly_of_not_le hμ, Polynomial.eval_zero]
    have : IsEmpty {N : Submodule F[X] (PrimaryModule F f lam) //
        Nonempty (N ≃ₗ[F[X]] PrimaryModule F f μ)} :=
      ⟨fun ⟨N, ⟨e⟩⟩ ↦ hμ (PrimaryModule.le_of_injective hf
        (N.subtype.comp e.symm.toLinearMap) (N.injective_subtype.comp e.symm.injective))⟩
    have : Fintype {N : Submodule F[X] (PrimaryModule F f lam) //
        Nonempty (N ≃ₗ[F[X]] PrimaryModule F f μ)} := Fintype.ofIsEmpty
    simp [Nat.card_eq_fintype_card]

end BirkhoffMacdonaldCounting

end Module.End
