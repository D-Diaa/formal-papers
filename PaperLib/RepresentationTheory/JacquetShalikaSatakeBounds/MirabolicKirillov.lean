module

public import PaperLib.NumberTheory.LanglandsTrace.AdelicParabolic.BlockParabolic
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.NumberTheory.LocalField.Basic
public import Mathlib.RepresentationTheory.Intertwining
public import TauCeti.NumberTheory.LocalField.NormalizedValuation
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Cauchy
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Symmetric

/-!
# Mirabolic Subgroups, Hermitian Satake Tuples, and Kirillov Schur Series

This module collects the canonical definitions and algebraic foundations for local mirabolic
Kirillov theory on $\mathrm{GL}_n(F_v)$ over a non-Archimedean local field $F_v$:

1. **Mirabolic, modular, and representation predicates**: diagonal embeddings `mirabolicDiagUnit`,
   mirabolic subgroups `glMirabolicSubgroup`, determinant modulus `detModulusChar`, Borel modular
   character `glBorelModularChar`, one-dimensional representations `oneDimCharRep`,
   `RepCharHomSpace`, generic unipotent characters `genericUnipotentAddChar`,
   `GenericWhittakerSpace`, `IsGenericWhittakerRep`, and unitary representations `IsUnitaryRep`.
2. **Hermitian Satake tuples (`IsHermitianSatakeTuple`)**: nonzero Satake tuples
   $\alpha_0, \dots, \alpha_{n-1} \in \mathbb{C}^\times$ satisfying the contragredient symmetry
   $\{\overline{\alpha_i}^{-1}\} = \{\alpha_i\}$ as multisets, with central norm identity
   $\|\prod_i \alpha_i\| = 1$, reciprocal lower bounds, closure under conjugation, inversion,
   unit-circle twisting, and isobaric concatenation (`IsHermitianSatakeTuple.append`).
3. **Schur evaluations and Kirillov / local Rankin--Selberg series**: `satakeSchurEval`,
   `partitionYoungDiagrams`, the Cauchy identity `sum_satakeSchurEval_mul_eq_hsymm`,
   `domYoungDiagrams`, `kirillovLayerCoeff`, `localRSCauchyCoeff`, `kirillovL2Term`, and
   `localRSFactor`.

## Main declarations

- `JacquetShalika.mirabolicDiagUnit`, `JacquetShalika.glMirabolicSubgroup`,
  `JacquetShalika.detModulusChar`, `JacquetShalika.glBorelModularChar`,
  `JacquetShalika.oneDimCharRep`, `JacquetShalika.RepCharHomSpace`,
  `JacquetShalika.genericUnipotentAddChar`, `JacquetShalika.GenericWhittakerSpace`,
  `JacquetShalika.IsGenericWhittakerRep`, `JacquetShalika.IsUnitaryRep`
- `JacquetShalika.IsHermitianSatakeTuple`,
  `JacquetShalika.IsHermitianSatakeTuple.norm_prod_eq_one`,
  `JacquetShalika.IsHermitianSatakeTuple.inv_lt_norm_of_forall_lt`,
  `JacquetShalika.IsHermitianSatakeTuple.star`,
  `JacquetShalika.IsHermitianSatakeTuple.inv`,
  `JacquetShalika.IsHermitianSatakeTuple.smul_unitCircle`,
  `JacquetShalika.IsHermitianSatakeTuple.append`,
  `JacquetShalika.isHermitianSatakeTuple_of_norm_eq_one`,
  `JacquetShalika.isHermitianSatakeTuple_gl2_complementary`
- `JacquetShalika.satakeSchurEval`, `JacquetShalika.partitionYoungDiagrams`,
  `JacquetShalika.sum_satakeSchurEval_mul_eq_hsymm`, `JacquetShalika.domYoungDiagrams`,
  `JacquetShalika.kirillovLayerCoeff`, `JacquetShalika.localRSCauchyCoeff`,
  `JacquetShalika.kirillovL2Term`, `JacquetShalika.localRSFactor`

## Scope notes

Self-contained under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Upstream
`PaperLib.RepresentationTheory.PadicGL.{AntiDiagSymplectic,BlockParabolic,Defs}` and
`PaperLib.NumberTheory.AutomorphicForm.RankinSelbergSchur` do not currently build on `v4.36.0`,
so the needed mirabolic, modular, unitarity, and Schur-evaluation definitions are provided locally
inside `namespace JacquetShalika`.
-/

public section

namespace JacquetShalika

open Complex Finset ValuativeRel
open scoped NNReal BigOperators

universe u

/-! ### Section 1: Mirabolic Subgroups, Modular Characters, and Generic Unitary Forms -/

section PadicGLFoundations

/-- Diagonal matrix constructor $\mathrm{diag}(a_0, \dots, a_{r-1}) \in \mathrm{GL}_r(R)$. -/
@[expose] def mirabolicDiagUnit {R : Type*} [CommRing R] {r : ℕ} (a : Fin r →
  Rˣ) : GL (Fin r) R where
  val := Matrix.diagonal fun i ↦ (a i : R)
  inv := Matrix.diagonal fun i ↦ (((a i)⁻¹ : Rˣ) : R)
  val_inv := by
    ext i j
    simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs <;> simp
  inv_val := by
    ext i j
    simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs <;> simp

lemma mirabolicDiagUnit_def {R : Type*} [CommRing R] {r : ℕ} (a : Fin r → Rˣ) :
    (mirabolicDiagUnit a).val = Matrix.diagonal fun i ↦ (a i : R) := rfl

/-- The mirabolic subgroup $P_r(R) \le \mathrm{GL}_r(R)$: for $r = 0$ it is $\top$, and for
$r \ge 1$ it is the stabilizer of the last standard row $e_r^\top$. -/
@[expose] def glMirabolicSubgroup (R : Type*) [CommRing R] (r : ℕ) : Subgroup (GL (Fin r) R) where
  carrier := {g : GL (Fin r) R | ∀ (hr : 0 < r) (j : Fin r),
    g.val ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ j = if j.1 = r - 1 then 1 else 0}
  mul_mem' {a b} ha hb := by
    intro hr j
    simp only [Set.mem_ofPred_eq, Units.val_mul, Matrix.mul_apply] at ha hb ⊢
    rw [Finset.sum_eq_single ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩]
    · rw [ha hr ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩]; simp [hb hr j]
    · intro k _ hk
      have hne : k.1 ≠ r - 1 := fun h ↦ hk (Fin.ext h)
      rw [ha hr k]; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  one_mem' := fun _ _ ↦ by simp only [Units.val_one, Matrix.one_apply, Fin.ext_iff, eq_comm]
  inv_mem' {g} hg := by
    intro hr j
    simp only [Set.mem_ofPred_eq] at hg ⊢
    have hmul := congrArg (fun M : Matrix (Fin r) (Fin r) R ↦
      M ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ j) g.val_inv
    rw [Matrix.mul_apply, Matrix.one_apply,
      Finset.sum_eq_single ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩] at hmul
    · rw [hg hr ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩] at hmul
      simpa [Fin.ext_iff, eq_comm] using hmul
    · intro k _ hk
      have hne : k.1 ≠ r - 1 := fun h ↦ hk (Fin.ext h)
      rw [hg hr k]; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h

lemma glMirabolicSubgroup_def (R : Type*) [CommRing R] (r : ℕ) :
    (glMirabolicSubgroup R r : Set (GL (Fin r) R)) =
      {g : GL (Fin r) R | ∀ (hr : 0 < r) (j : Fin r),
        g.val ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ j = if j.1 = r - 1 then 1 else 0} := rfl

@[simp, grind =] lemma mem_glMirabolicSubgroup_iff {R : Type*} [CommRing R] {r : ℕ}
    {g : GL (Fin r) R} :
    g ∈ glMirabolicSubgroup R r ↔
      ∀ (hr : 0 < r) (j : Fin r),
        g.val ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ j = if j.1 = r - 1 then 1 else 0 := Iff.rfl

section LocalModular

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- Determinant modulus character $|\det g|_F \in \mathbb{R}_{\ge 0}$ on $\mathrm{GL}_r(F)$. -/
noncomputable def detModulusChar (r : ℕ) : GL (Fin r) F →* ℝ≥0 where
  toFun g := ((TauCeti.normalizedAbsoluteValue F (g.det : F) : ℚ≥0) : ℝ≥0)
  map_one' := by simp
  map_mul' g₁ g₂ := by
    simp only [map_mul, Units.val_mul, NNRat.cast_mul]

lemma detModulusChar_def (r : ℕ) (g : GL (Fin r) F) :
    detModulusChar F r g = ((TauCeti.normalizedAbsoluteValue F (g.det : F) : ℚ≥0) : ℝ≥0) := by rfl

@[simp, grind =] lemma detModulusChar_apply (r : ℕ) (g : GL (Fin r) F) :
    detModulusChar F r g = ((TauCeti.normalizedAbsoluteValue F (g.det : F) : ℚ≥0) : ℝ≥0) := by rfl

/-- Positivity of `JacquetShalika.detModulusChar`. -/
theorem detModulusChar_pos (r : ℕ) (g : GL (Fin r) F) : (0 : ℝ) < (detModulusChar F r g : ℝ) := by
  rw [detModulusChar_apply]
  have hq : (0 : ℚ≥0) < TauCeti.normalizedAbsoluteValue F (g.det : F) :=
    (TauCeti.normalizedAbsoluteValue F).pos g.det.ne_zero
  exact_mod_cast (show (0 : ℝ≥0) <
    ((TauCeti.normalizedAbsoluteValue F (g.det : F) : ℚ≥0) : ℝ≥0) by exact_mod_cast hq)

/-- Borel modular character $\delta_r(a) = \prod_{0 \le i < j < r} |a_i / a_j|_F$. -/
noncomputable def glBorelModularChar {r : ℕ} (a : Fin r → Fˣ) : ℝ≥0 :=
  ∏ i : Fin r, ∏ j ∈ Finset.univ.filter (fun j : Fin r ↦ i < j),
    ((TauCeti.normalizedAbsoluteValue F ((a i : F) / (a j : F)) : ℚ≥0) : ℝ≥0)

lemma glBorelModularChar_def {r : ℕ} (a : Fin r → Fˣ) :
    glBorelModularChar F a =
      ∏ i : Fin r, ∏ j ∈ Finset.univ.filter (fun j : Fin r ↦ i < j),
        ((TauCeti.normalizedAbsoluteValue F ((a i : F) / (a j : F)) : ℚ≥0) : ℝ≥0) := by rfl

/-- Positivity of `JacquetShalika.glBorelModularChar`. -/
theorem glBorelModularChar_pos {r : ℕ} (a : Fin r → Fˣ) :
    (0 : ℝ) < (glBorelModularChar F a : ℝ) := by
  rw [glBorelModularChar_def, NNReal.coe_prod]
  refine Finset.prod_pos fun i _ ↦ ?_
  rw [NNReal.coe_prod]
  refine Finset.prod_pos fun j _ ↦ ?_
  have hq : (0 : ℚ≥0) < TauCeti.normalizedAbsoluteValue F ((a i : F) / (a j : F)) :=
    (TauCeti.normalizedAbsoluteValue F).pos (div_ne_zero (a i).ne_zero (a j).ne_zero)
  exact_mod_cast (show (0 : ℝ≥0) <
    ((TauCeti.normalizedAbsoluteValue F ((a i : F) / (a j : F)) : ℚ≥0) : ℝ≥0) by
      exact_mod_cast hq)

end LocalModular

section RepresentationPredicates

variable {G V W : Type*} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- One-dimensional complex representation associated to $\chi \colon G \to \mathbb{C}$. -/
@[expose] def oneDimCharRep (χ : G →* ℂ) : Representation ℂ G ℂ where
  toFun g := χ g • LinearMap.id
  map_one' := by ext; simp
  map_mul' g₁ g₂ := by ext; simp [mul_comm]

lemma oneDimCharRep_def (χ : G →* ℂ) (g : G) : oneDimCharRep χ g = χ g • LinearMap.id := rfl

@[simp, grind =] lemma oneDimCharRep_apply (χ : G →* ℂ) (g : G) (z : ℂ) :
    oneDimCharRep χ g z = χ g * z := rfl

/-- The space $\mathrm{Hom}_H(\pi, \chi)$ of $H$-equivariant $\mathbb{C}$-linear functionals. -/
abbrev RepCharHomSpace (H : Subgroup G) (π : Representation ℂ G V) (χ : H →* ℂ) : Type _ :=
  Representation.IntertwiningMap (π.comp H.subtype) (oneDimCharRep χ)

/-- Standard generic unipotent character $\psi_r \colon N_r(R) \to \mathbb{C}$,
$u \mapsto \psi(\sum_{i=0}^{r-2} u_{i,i+1})$ (for `AddChar R ℂ`, which lacks a `CommGroup ℂ`
instance). -/
@[expose] def genericUnipotentAddChar (R : Type*) [CommRing R] (r : ℕ) (ψ : AddChar R ℂ) :
    AutomorphicForm.maxUnipotentSubgroup R r →* ℂ where
  toFun u := ψ (AutomorphicForm.superdiagSum u.1.val)
  map_one' := by
    change ψ (AutomorphicForm.superdiagSum (1 : Matrix (Fin r) (Fin r) R)) = 1
    rw [AutomorphicForm.superdiagSum_one, AddChar.map_zero_eq_one]
  map_mul' u v := by
    change ψ (AutomorphicForm.superdiagSum (u * v).1.val) =
      ψ (AutomorphicForm.superdiagSum u.1.val) * ψ (AutomorphicForm.superdiagSum v.1.val)
    rw [AutomorphicForm.superdiagSum_mul, AddChar.map_add_eq_mul]

@[simp, grind =] lemma genericUnipotentAddChar_apply (R : Type*) [CommRing R] (r : ℕ)
    (ψ : AddChar R ℂ) (u : AutomorphicForm.maxUnipotentSubgroup R r) :
    genericUnipotentAddChar R r ψ u = ψ (AutomorphicForm.superdiagSum u.1.val) := rfl

/-- The Whittaker space $\mathrm{Wh}_{\psi_r}(\pi) = \mathrm{Hom}_{N_r}(\pi, \psi_r)$. -/
abbrev GenericWhittakerSpace {R : Type*} [CommRing R] {r : ℕ}
    (ψ : AddChar R ℂ) (π : Representation ℂ (GL (Fin r) R) V) : Type _ :=
  RepCharHomSpace (AutomorphicForm.maxUnipotentSubgroup R r) π (genericUnipotentAddChar R r ψ)

/-- A representation $\pi$ of $\mathrm{GL}_r(R)$ is **$\psi$-generic** if
$\mathrm{Wh}_{\psi_r}(\pi)$ is nontrivial. -/
def IsGenericWhittakerRep {R : Type*} [CommRing R] {r : ℕ}
    (ψ : AddChar R ℂ) (π : Representation ℂ (GL (Fin r) R) V) : Prop :=
  Nontrivial (GenericWhittakerSpace ψ π)

/-- Definitional characterization of `IsGenericWhittakerRep ψ π` via nontriviality of
`GenericWhittakerSpace`. -/
@[simp, grind =] theorem isGenericWhittakerRep_iff {R : Type*} [CommRing R] {r : ℕ}
    (ψ : AddChar R ℂ) (π : Representation ℂ (GL (Fin r) R) V) :
    IsGenericWhittakerRep ψ π ↔ Nontrivial (GenericWhittakerSpace ψ π) := Iff.rfl

/-- A representation $\pi$ of $G$ on $V$ is **unitarizable** if $V$ admits a $G$-invariant
positive-definite Hermitian inner product (`InnerProductSpace.Core ℂ V`). -/
def IsUnitaryRep (π : Representation ℂ G V) : Prop :=
  ∃ core : InnerProductSpace.Core ℂ V, ∀ (g : G) (v w : V),
    core.inner (π g v) (π g w) = core.inner v w

/-- Definitional characterization of `IsUnitaryRep π`. -/
@[simp, grind =] theorem isUnitaryRep_iff (π : Representation ℂ G V) :
    IsUnitaryRep π ↔
      ∃ core : InnerProductSpace.Core ℂ V, ∀ (g : G) (v w : V),
        core.inner (π g v) (π g w) = core.inner v w := Iff.rfl

end RepresentationPredicates

end PadicGLFoundations

/-! ### Section 2: Hermitian Satake Tuples -/

section HermitianSatake

/-- Hermitian contragredient symmetry for a Satake $n$-tuple $\alpha \colon \mathrm{Fin}\,n \to
\mathbb{C}$: every parameter is nonzero and $\{\overline{\alpha_i}^{-1}\} = \{\alpha_i\}$ as
multisets. -/
def IsHermitianSatakeTuple {n : ℕ} (α : Fin n → ℂ) : Prop :=
  (∀ i : Fin n, α i ≠ 0) ∧
    (Finset.univ.val.map fun i ↦ (star (α i))⁻¹) = Finset.univ.val.map α

lemma isHermitianSatakeTuple_def {n : ℕ} (α : Fin n → ℂ) :
    IsHermitianSatakeTuple α =
      ((∀ i : Fin n, α i ≠ 0) ∧
        (Finset.univ.val.map fun i ↦ (star (α i))⁻¹) = Finset.univ.val.map α) := by
  rfl

@[simp, grind =]
lemma isHermitianSatakeTuple_iff {n : ℕ} (α : Fin n → ℂ) :
    IsHermitianSatakeTuple α ↔
      (∀ i : Fin n, α i ≠ 0) ∧
        (Finset.univ.val.map fun i ↦ (star (α i))⁻¹) = Finset.univ.val.map α :=
  Iff.rfl

/-- Every coordinate of a Hermitian Satake tuple is nonzero. -/
theorem IsHermitianSatakeTuple.ne_zero {n : ℕ} {α : Fin n → ℂ}
    (h : IsHermitianSatakeTuple α) (i : Fin n) : α i ≠ 0 :=
  h.1 i

/-- Multiset contragredient symmetry $\{\overline{\alpha_i}^{-1}\} = \{\alpha_i\}$ of a
Hermitian Satake tuple. -/
theorem IsHermitianSatakeTuple.multiset_eq {n : ℕ} {α : Fin n → ℂ}
    (h : IsHermitianSatakeTuple α) :
    (Finset.univ.val.map fun i ↦ (star (α i))⁻¹) = Finset.univ.val.map α :=
  h.2

/-- Contragredient symmetry $\{\overline{\alpha_i}^{-1}\} = \{\alpha_i\}$ forces unit modulus of
the central character $\left\|\prod_{i=0}^{n-1} \alpha_i\right\| = 1$. -/
theorem IsHermitianSatakeTuple.norm_prod_eq_one {n : ℕ} {α : Fin n → ℂ}
    (h : IsHermitianSatakeTuple α) : ‖∏ i : Fin n, α i‖ = 1 := by
  have hprod : ∏ i : Fin n, (Star.star (α i))⁻¹ = ∏ i : Fin n, α i := by
    rw [Finset.prod_eq_multiset_prod, Finset.prod_eq_multiset_prod]
    exact congrArg Multiset.prod h.2
  have hprod_ne : (∏ i : Fin n, α i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ h.1 i
  have hinv : (Star.star (∏ i : Fin n, α i))⁻¹ = ∏ i : Fin n, α i := by
    calc (Star.star (∏ i : Fin n, α i))⁻¹
        = (∏ i : Fin n, Star.star (α i))⁻¹ := by rw [star_prod]
      _ = ∏ i : Fin n, (Star.star (α i))⁻¹ := by rw [Finset.prod_inv_distrib]
      _ = ∏ i : Fin n, α i := hprod
  have hmul : (∏ i : Fin n, α i) * Star.star (∏ i : Fin n, α i) = 1 := by
    calc (∏ i : Fin n, α i) * Star.star (∏ i : Fin n, α i)
        = (Star.star (∏ i : Fin n, α i))⁻¹ * Star.star (∏ i : Fin n, α i) := by rw [hinv]
      _ = 1 := inv_mul_cancel₀ (star_ne_zero.mpr hprod_ne)
  have hsq : ‖∏ i : Fin n, α i‖ ^ 2 = 1 := by
    have hre := congrArg Complex.re hmul
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re,
      Complex.one_re] at hre
    exact hre
  nlinarith [norm_nonneg (∏ i : Fin n, α i)]

/-- From an upper bound $\|\alpha_j\| < R$ for all $j$, Hermitian symmetry yields the reciprocal
lower bound $R^{-1} < \|\alpha_i\|$ for all $i$. -/
theorem IsHermitianSatakeTuple.inv_lt_norm_of_forall_lt {n : ℕ} {α : Fin n → ℂ}
    (h : IsHermitianSatakeTuple α) {R : ℝ} (hR : ∀ j : Fin n, ‖α j‖ < R) (i : Fin n) :
    R⁻¹ < ‖α i‖ := by
  have hmem : (Star.star (α i))⁻¹ ∈ Finset.univ.val.map α := by
    rw [← h.2]
    exact Multiset.mem_map_of_mem _ (Finset.mem_univ i)
  obtain ⟨j, _, hj⟩ := Multiset.mem_map.mp hmem
  have hnorm_pos : 0 < ‖α i‖ := norm_pos_iff.mpr (h.1 i)
  have hnorm_inv : ‖α i‖⁻¹ = ‖α j‖ := by
    rw [← Complex.norm_conj, ← Complex.star_def, ← norm_inv, hj]
  have hlt : ‖α i‖⁻¹ < R := hnorm_inv ▸ hR j
  exact inv_lt_of_inv_lt₀ hnorm_pos hlt

/-- Complex conjugation preserves `IsHermitianSatakeTuple`. -/
theorem IsHermitianSatakeTuple.star {n : ℕ} {α : Fin n → ℂ}
    (h : IsHermitianSatakeTuple α) : IsHermitianSatakeTuple (fun i ↦ starRingEnd ℂ (α i)) := by
  refine ⟨fun i ↦ star_ne_zero.mpr (h.1 i), ?_⟩
  have hmap := congrArg (Multiset.map (starRingEnd ℂ : ℂ → ℂ)) h.2
  simpa [Multiset.map_map, Function.comp_def, star_inv₀] using hmap

/-- Reciprocal inversion preserves `IsHermitianSatakeTuple`. -/
theorem IsHermitianSatakeTuple.inv {n : ℕ} {α : Fin n → ℂ}
    (h : IsHermitianSatakeTuple α) : IsHermitianSatakeTuple (fun i ↦ (α i)⁻¹) := by
  refine ⟨fun i ↦ inv_ne_zero (h.1 i), ?_⟩
  have hmap := congrArg (Multiset.map Inv.inv) h.2
  simpa [Multiset.map_map, Function.comp_def, star_inv₀] using hmap

/-- Scaling by a unit-circle complex number preserves `IsHermitianSatakeTuple`. -/
theorem IsHermitianSatakeTuple.smul_unitCircle {n : ℕ} {α : Fin n → ℂ}
    (h : IsHermitianSatakeTuple α) {u : ℂ} (hu : ‖u‖ = 1) :
    IsHermitianSatakeTuple (fun i ↦ u * α i) := by
  have hu_ne : u ≠ 0 := norm_pos_iff.mp (by rw [hu]; exact one_pos)
  have hu_star_inv : (Star.star u)⁻¹ = u := by
    apply inv_eq_of_mul_eq_one_left
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu, one_pow,
      Complex.ofReal_one]
  refine ⟨fun i ↦ mul_ne_zero hu_ne (h.1 i), ?_⟩
  have hmap := congrArg (Multiset.map (fun z : ℂ ↦ u * z)) h.2
  have hL : (Finset.univ.val.map fun i ↦ (Star.star (u * α i))⁻¹) =
      (Finset.univ.val.map fun i ↦ (Star.star (α i))⁻¹).map (fun z : ℂ ↦ u * z) := by
    rw [Multiset.map_map]
    refine Multiset.map_congr rfl fun i _ ↦ ?_
    simp only [Function.comp_def, star_mul', mul_inv_rev, hu_star_inv, mul_comm]
  have hR : (Finset.univ.val.map fun i ↦ u * α i) =
      (Finset.univ.val.map α).map (fun z : ℂ ↦ u * z) := by
    rw [Multiset.map_map]; rfl
  rw [hL, hR, hmap]

/-- Isobaric concatenation `Fin.append` preserves `IsHermitianSatakeTuple`. -/
theorem IsHermitianSatakeTuple.append {m n : ℕ} {α : Fin m → ℂ} {β : Fin n → ℂ}
    (hα : IsHermitianSatakeTuple α) (hβ : IsHermitianSatakeTuple β) :
    IsHermitianSatakeTuple (Fin.append α β) := by
  refine ⟨fun i ↦ ?_, ?_⟩
  · induction i using Fin.addCases with
    | left a => simpa [Fin.append_left] using hα.1 a
    | right b => simpa [Fin.append_right] using hβ.1 b
  have hdisj : Disjoint ((Finset.univ : Finset (Fin m)).map (Fin.castAddEmb n))
      ((Finset.univ : Finset (Fin n)).map (Fin.natAddEmb m)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_map, Finset.mem_univ, Fin.castAddEmb_apply,
      Fin.natAddEmb_apply, true_and] at hx1 hx2
    rcases hx1 with ⟨a, rfl⟩
    rcases hx2 with ⟨b, hb⟩
    have hval := congrArg Fin.val hb
    simp only [Fin.val_natAdd, Fin.val_castAdd] at hval
    omega
  have hset : (Finset.univ : Finset (Fin (m + n))) =
      ((Finset.univ : Finset (Fin m)).map (Fin.castAddEmb n)).disjUnion
        ((Finset.univ : Finset (Fin n)).map (Fin.natAddEmb m)) hdisj := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_disjUnion, Finset.mem_map,
      Fin.castAddEmb_apply, Fin.natAddEmb_apply, true_and, true_iff]
    exact Fin.addCases (fun a ↦ Or.inl ⟨a, rfl⟩) (fun b ↦ Or.inr ⟨b, rfl⟩) x
  have huniv : (Finset.univ : Finset (Fin (m + n))).val =
      (Finset.univ : Finset (Fin m)).val.map (Fin.castAdd n) +
        (Finset.univ : Finset (Fin n)).val.map (Fin.natAdd m) := by
    rw [hset]
    rfl
  rw [huniv, Multiset.map_add, Multiset.map_add, Multiset.map_map, Multiset.map_map,
    Multiset.map_map, Multiset.map_map]
  have h1 : (Finset.univ.val.map
      (fun x : Fin m ↦ (Star.star (Fin.append α β (Fin.castAdd n x)))⁻¹)) =
      Finset.univ.val.map (fun x : Fin m ↦ (Star.star (α x))⁻¹) :=
    Multiset.map_congr rfl fun x _ ↦ by simp [Fin.append_left]
  have h2 : (Finset.univ.val.map
      (fun x : Fin n ↦ (Star.star (Fin.append α β (Fin.natAdd m x)))⁻¹)) =
      Finset.univ.val.map (fun x : Fin n ↦ (Star.star (β x))⁻¹) :=
    Multiset.map_congr rfl fun x _ ↦ by simp [Fin.append_right]
  have h3 : (Finset.univ.val.map (fun x : Fin m ↦ Fin.append α β (Fin.castAdd n x))) =
      Finset.univ.val.map α :=
    Multiset.map_congr rfl fun x _ ↦ by simp [Fin.append_left]
  have h4 : (Finset.univ.val.map (fun x : Fin n ↦ Fin.append α β (Fin.natAdd m x))) =
      Finset.univ.val.map β :=
    Multiset.map_congr rfl fun x _ ↦ by simp [Fin.append_right]
  change (Finset.univ.val.map
      (fun x : Fin m ↦ (Star.star (Fin.append α β (Fin.castAdd n x)))⁻¹)) +
      (Finset.univ.val.map
        (fun x : Fin n ↦ (Star.star (Fin.append α β (Fin.natAdd m x)))⁻¹)) =
    (Finset.univ.val.map (fun x : Fin m ↦ Fin.append α β (Fin.castAdd n x))) +
      (Finset.univ.val.map (fun x : Fin n ↦ Fin.append α β (Fin.natAdd m x)))
  rw [h1, h2, h3, h4, hα.2, hβ.2]

/-- Every unit-circle (tempered) Satake tuple satisfies `IsHermitianSatakeTuple`. -/
theorem isHermitianSatakeTuple_of_norm_eq_one {n : ℕ} {α : Fin n → ℂ}
    (h : ∀ i : Fin n, ‖α i‖ = 1) : IsHermitianSatakeTuple α := by
  refine ⟨fun i ↦ norm_pos_iff.mp (by rw [h i]; exact one_pos), ?_⟩
  refine Multiset.map_congr rfl fun i _ ↦ ?_
  have hmul : α i * Star.star (α i) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, h i, one_pow,
      Complex.ofReal_one]
  exact inv_eq_of_mul_eq_one_left hmul

/-- Every $\mathrm{GL}_2$ complementary-series Satake pair $\{q^\sigma, q^{-\sigma}\}$ ($q > 0$,
$\sigma \in \mathbb{R}$) satisfies `IsHermitianSatakeTuple`. -/
theorem isHermitianSatakeTuple_gl2_complementary {q : ℝ} (hq : 0 < q) (σ : ℝ) :
    IsHermitianSatakeTuple ![((q ^ σ : ℝ) : ℂ), ((q ^ (-σ) : ℝ) : ℂ)] := by
  refine ⟨fun i ↦ ?_, ?_⟩
  · fin_cases i <;> exact Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hq _).ne'
  · have h0 : (Star.star ((q ^ σ : ℝ) : ℂ))⁻¹ = ((q ^ (-σ) : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_inv, ← Real.rpow_neg hq.le]
    have h1 : (Star.star ((q ^ (-σ) : ℝ) : ℂ))⁻¹ = ((q ^ σ : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_inv, ← Real.rpow_neg hq.le,
        neg_neg]
    have hu : (Finset.univ : Finset (Fin 2)).val = {0, 1} := by decide
    simp only [hu, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [h0, h1]
    exact Multiset.pair_comm _ _

end HermitianSatake

/-! ### Section 3: Schur Evaluations and Kirillov / Rankin--Selberg Series Coefficients -/

section KirillovSchurDefs

/-- Complex evaluation $s_\mu(\alpha_0, \ldots, \alpha_{n-1})$ of the Schur polynomial of a Young
diagram `μ` at `α : Fin n → ℂ` (`0` whenever `μ` has strictly more than `n` rows). -/
noncomputable def satakeSchurEval (n : ℕ) (α : Fin n → ℂ) (μ : YoungDiagram) : ℂ :=
  MvPolynomial.aeval α (TauCeti.diagramSchurPoly n ℂ μ)

lemma satakeSchurEval_def (n : ℕ) (α : Fin n → ℂ) (μ : YoungDiagram) :
    satakeSchurEval n α μ = MvPolynomial.aeval α (TauCeti.diagramSchurPoly n ℂ μ) := by rfl

/-- Normalization at the empty Young diagram: $s_\perp(\alpha) = 1$. -/
@[simp, grind =]
theorem satakeSchurEval_bot (n : ℕ) (α : Fin n → ℂ) : satakeSchurEval n α ⊥ = 1 := by
  simp [satakeSchurEval]

/-- Row-length vanishing: if $\ell(\mu) = \mu.\mathrm{colLen}(0) > n$, then $s_\mu(\alpha) = 0$. -/
theorem satakeSchurEval_eq_zero_of_lt_colLen {n : ℕ} (α : Fin n → ℂ) {μ : YoungDiagram}
    (h : n < μ.colLen 0) : satakeSchurEval n α μ = 0 := by
  rw [satakeSchurEval, TauCeti.diagramSchurPoly_eq_zero_of_lt_colLen h, map_zero]

/-- Complex conjugation invariance: $s_\mu(\overline{\alpha}) = \overline{s_\mu(\alpha)}$. -/
theorem satakeSchurEval_star (n : ℕ) (α : Fin n → ℂ) (μ : YoungDiagram) :
    satakeSchurEval n (fun j ↦ star (α j)) μ = star (satakeSchurEval n α μ) := by
  simp only [satakeSchurEval, MvPolynomial.aeval_eq_eval, TauCeti.eval_diagramSchurPoly, star_sum,
    star_prod, star_pow]

/-- The finite set of all Young diagrams of cell count `k`, constructed as the embedding image of
`Finset.univ : Finset k.Partition` under `YoungDiagram.ofPartition`. -/
@[expose] def partitionYoungDiagrams (k : ℕ) : Finset YoungDiagram :=
  (Finset.univ : Finset k.Partition).map
    ⟨YoungDiagram.ofPartition, YoungDiagram.ofPartition_injective⟩

lemma partitionYoungDiagrams_def (k : ℕ) :
    partitionYoungDiagrams k =
      (Finset.univ : Finset k.Partition).map
        ⟨YoungDiagram.ofPartition, YoungDiagram.ofPartition_injective⟩ := rfl

/-- Membership characterization for `partitionYoungDiagrams k`: $\mu \in \mathcal{P}(k) \iff
|\mu| = k$. -/
@[simp, grind =]
theorem mem_partitionYoungDiagrams_iff (k : ℕ) (μ : YoungDiagram) :
    μ ∈ partitionYoungDiagrams k ↔ μ.card = k := by
  simp only [partitionYoungDiagrams, Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk,
    true_and]
  exact ⟨fun ⟨lam, h⟩ ↦ h ▸ YoungDiagram.card_ofPartition lam,
    fun h ↦ ⟨μ.toPartition h, YoungDiagram.ofPartition_toPartition h⟩⟩

/-- **Local Cauchy identity over `partitionYoungDiagrams k`**:
$\sum_{|\mu| = k} s_\mu(\alpha) s_\mu(\beta) = h_k((\alpha_i \beta_j)_{i, j})$. -/
theorem sum_satakeSchurEval_mul_eq_hsymm (n n' k : ℕ) (α : Fin n → ℂ) (β : Fin n' → ℂ) :
    ∑ μ ∈ partitionYoungDiagrams k, satakeSchurEval n α μ * satakeSchurEval n' β μ =
      MvPolynomial.aeval (fun p : Fin n × Fin n' ↦ α p.1 * β p.2)
        (MvPolynomial.hsymm (Fin n × Fin n') ℂ k) := by
  rw [partitionYoungDiagrams, Finset.sum_map,
    ← TauCeti.sum_aeval_schurPoly_mul_aeval_schurPoly α β k]
  simp only [Function.Embedding.coeFn_mk, satakeSchurEval_def, TauCeti.schurPoly_eq_rename,
    TauCeti.rename_diagramSchurPoly]

/-- Dominant Young diagrams of size `m` with at most `n` rows. -/
@[expose] def domYoungDiagrams (n m : ℕ) : Finset YoungDiagram :=
  (partitionYoungDiagrams m).filter fun μ ↦ μ.colLen 0 ≤ n

lemma domYoungDiagrams_def (n m : ℕ) :
    domYoungDiagrams n m =
      (partitionYoungDiagrams m).filter fun μ ↦ μ.colLen 0 ≤ n :=
  rfl

@[simp, grind =]
lemma mem_domYoungDiagrams_iff {n m : ℕ} {μ : YoungDiagram} :
    μ ∈ domYoungDiagrams n m ↔ μ.card = m ∧ μ.colLen 0 ≤ n := by
  simp [domYoungDiagrams_def, mem_partitionYoungDiagrams_iff]

/-- Mirabolic Kirillov $L^2$-coefficient at total degree `m`:
$\sum_{\lambda \vdash m,\, \ell(\lambda) \le n - 1} \|s_\lambda(\alpha)\|^2$. -/
noncomputable def kirillovLayerCoeff (n : ℕ) (α : Fin n → ℂ) (m : ℕ) : ℝ :=
  ∑ μ ∈ domYoungDiagrams (n - 1) m, ‖satakeSchurEval n α μ‖ ^ 2

lemma kirillovLayerCoeff_def (n : ℕ) (α : Fin n → ℂ) (m : ℕ) :
    kirillovLayerCoeff n α m =
      ∑ μ ∈ domYoungDiagrams (n - 1) m, ‖satakeSchurEval n α μ‖ ^ 2 := by rfl

lemma kirillovLayerCoeff_nonneg (n : ℕ) (α : Fin n → ℂ) (m : ℕ) :
    0 ≤ kirillovLayerCoeff n α m :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

@[simp, grind =]
lemma kirillovLayerCoeff_zero (n : ℕ) (α : Fin n → ℂ) :
    kirillovLayerCoeff n α 0 = 1 := by
  have hdom : domYoungDiagrams (n - 1) 0 = {⊥} := by
    ext μ
    rw [mem_domYoungDiagrams_iff, Finset.mem_singleton]
    exact ⟨fun ⟨hc, _⟩ ↦ YoungDiagram.ext (Finset.card_eq_zero.mp hc),
      fun h ↦ ⟨by simp [h], by rw [h, ← not_lt, ← YoungDiagram.mem_iff_lt_colLen]; simp⟩⟩
  simp [kirillovLayerCoeff_def, hdom]

/-- Full local Rankin--Selberg Cauchy coefficient at degree `m`:
$\sum_{\mu \vdash m,\, \ell(\mu) \le n} \|s_\mu(\alpha)\|^2$. -/
noncomputable def localRSCauchyCoeff (n : ℕ) (α : Fin n → ℂ) (m : ℕ) : ℝ :=
  ∑ μ ∈ domYoungDiagrams n m, ‖satakeSchurEval n α μ‖ ^ 2

lemma localRSCauchyCoeff_def (n : ℕ) (α : Fin n → ℂ) (m : ℕ) :
    localRSCauchyCoeff n α m =
      ∑ μ ∈ domYoungDiagrams n m, ‖satakeSchurEval n α μ‖ ^ 2 := by rfl

lemma localRSCauchyCoeff_nonneg (n : ℕ) (α : Fin n → ℂ) (m : ℕ) :
    0 ≤ localRSCauchyCoeff n α m :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

@[simp, grind =]
lemma localRSCauchyCoeff_zero (n : ℕ) (α : Fin n → ℂ) :
    localRSCauchyCoeff n α 0 = 1 := by
  have hdom : domYoungDiagrams n 0 = {⊥} := by
    ext μ
    rw [mem_domYoungDiagrams_iff, Finset.mem_singleton]
    exact ⟨fun ⟨hc, _⟩ ↦ YoungDiagram.ext (Finset.card_eq_zero.mp hc),
      fun h ↦ ⟨by simp [h], by rw [h, ← not_lt, ← YoungDiagram.mem_iff_lt_colLen]; simp⟩⟩
  simp [localRSCauchyCoeff_def, hdom]

/-- Individual $m$-th term $q^{-s m} \sum_{\ell(\lambda) \le n-1} \|s_\lambda(\alpha)\|^2$ of
the mirabolic Kirillov $L^2$-norm series. -/
noncomputable def kirillovL2Term (q s : ℝ) (n : ℕ) (α : Fin n → ℂ) (m : ℕ) : ℝ :=
  kirillovLayerCoeff n α m * q ^ (-s * (m : ℝ))

lemma kirillovL2Term_def (q s : ℝ) (n : ℕ) (α : Fin n → ℂ) (m : ℕ) :
    kirillovL2Term q s n α m = kirillovLayerCoeff n α m * q ^ (-s * (m : ℝ)) := by rfl

lemma kirillovL2Term_nonneg {q : ℝ} (hq : 0 ≤ q) (s : ℝ) (n : ℕ) (α : Fin n → ℂ) (m : ℕ) :
    0 ≤ kirillovL2Term q s n α m :=
  mul_nonneg (kirillovLayerCoeff_nonneg n α m) (Real.rpow_nonneg hq _)

/-- Local unramified self-dual Rankin--Selberg Euler factor
$\prod_{i, j} (1 - \alpha_i \overline{\alpha_j} X)^{-1}$. -/
noncomputable def localRSFactor {n : ℕ} (α : Fin n → ℂ) (X : ℂ) : ℂ :=
  ∏ i : Fin n, ∏ j : Fin n, (1 - α i * star (α j) * X)⁻¹

lemma localRSFactor_def {n : ℕ} (α : Fin n → ℂ) (X : ℂ) :
    localRSFactor α X = ∏ i : Fin n, ∏ j : Fin n, (1 - α i * star (α j) * X)⁻¹ := by rfl

@[simp, grind =]
lemma localRSFactor_zero {n : ℕ} (α : Fin n → ℂ) : localRSFactor α 0 = 1 := by
  simp [localRSFactor_def]

end KirillovSchurDefs

end JacquetShalika
