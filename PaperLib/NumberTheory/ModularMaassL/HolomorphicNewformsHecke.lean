module

public import PaperLib.Meta.Megatheorem
public import PaperLib.NumberTheory.ModularForms.DeligneBound
public import PaperLib.NumberTheory.ModularForms.DeligneRamanujan
public import PaperLib.NumberTheory.ModularityLifting.HidaFamily.FullHeckeAlgebra
public import TauCeti.NumberTheory.BinaryQuadraticForm.PrimitiveReduced
public import TauCeti.NumberTheory.ModularForms.CharacterDecomp
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic
public import TauCeti.NumberTheory.ModularForms.LevelOne.TraceFormula.EichlerSelberg
public import TauCeti.NumberTheory.ModularForms.Newforms.Decomposition
public import TauCeti.NumberTheory.ModularForms.Newforms.Hecke.Algebra
public import TauCeti.NumberTheory.ModularForms.Petersson.Unitary

import PaperLib.NumberTheory.ModularForms.RamanujanTau
import Mathlib.Algebra.Algebra.RestrictScalars
import TauCeti.NumberTheory.ArithmeticFunction.DivisorBounds
import TauCeti.NumberTheory.HeckeRing.GL2.Gamma1.AtkinLehner
import TauCeti.NumberTheory.ModularForms.Basic
import TauCeti.NumberTheory.ModularForms.HeckeSlash.Composition
import TauCeti.NumberTheory.ModularForms.LevelOne.TraceFormula.Values
import TauCeti.NumberTheory.ModularForms.SturmBound

/-!
# Holomorphic Modular Forms, Full Hecke Algebras, Petersson Pairings, and Eichler--Selberg Traces

Develops the reusable theory of holomorphic modular and cusp forms for $\Gamma_1(N)$ and
$\Gamma_0(N)$: full complex and rational cuspidal Hecke algebras, eigenform algebra characters,
general-index commutation of `heckeTCuspNat`, the index-normalized Petersson pairing (Nebentypus
orthogonality and level-change invariance), Atkin--Lehner--Li newform decomposition, Deligne's
$O_{g,\varepsilon}(n^{(k-1)/2+\varepsilon})$ bound for arbitrary weight-$k \ge 2$ cusp forms, and
the Hijikata--Cohen--Oesterlé Eichler--Selberg orbital weights with level-one trace specialization
and general-level odd-parity vanishing. All unmarked declarations are proved under standard Lean
axioms, while the `@[megatheorem_corollary]` `CuspForm.exists_norm_qExpansion_coeff_le_rpow`
deduces the general cusp-form bound from `HeckeRing.GL2.Newform.hasPureSatakeParameters`.

## Main declarations

- `ModularForm.fullHeckeAlgebraComplex`, `ModularForm.fullHeckeAlgebraRat`,
  `ModularForm.newspaceHeckeAlgebra`, `ModularForm.cuspidalEigenformAlgHom`,
  `ModularForm.cuspidalEigenformRatAlgHom`, `ModularForm.commute_heckeTCuspNat`
- `ModularForm.centerAdjoinedIndex`, `ModularForm.indexNormPeterssonInner`,
  `ModularForm.indexNormPeterssonInner_eq_zero_of_ne_char`,
  `ModularForm.indexNormPeterssonInner_restrict`
- `CuspForm.exists_norm_qExpansion_coeff_le_rpow`
- `ModularForm.dedekindPsi`, `ModularForm.extendDirichletChar`,
  `ModularForm.eichlerSelbergScalarTerm`, `ModularForm.eichlerSelbergWeightedClassNum`,
  `ModularForm.eichlerSelbergMu`, `ModularForm.eichlerSelbergEllipticTerm`,
  `ModularForm.eichlerSelbergHyperbolicTerm`, `ModularForm.eichlerSelbergWeightTwoCorr`,
  `ModularForm.eichlerSelbergTraceRHS`
- `ModularForm.eichlerSelbergTraceRHS_levelOne`,
  `ModularForm.trace_heckeTCuspLevelOne_eq_eichlerSelbergTraceRHS`,
  `ModularForm.cuspFormCharSpace_eq_bot_of_chi_neg_one_ne`,
  `ModularForm.trace_cuspFormCharSpace_eq_zero_of_chi_neg_one_ne`
-/

@[expose] public section

open Complex ComplexConjugate CongruenceSubgroup DoubleCoset HeckeRing.GL2 HeckeRing.GLn HidaFamily
open Matrix Matrix.SpecialLinearGroup Polynomial Subgroup TauCeti UpperHalfPlane
open scoped ArithmeticFunction.sigma HeckeCosetModule MatrixGroups ModularForm Pointwise

namespace ModularForm

/-! ### 1. Full Complex and Rational Hecke Algebras and Eigenform Characters -/

section FullHeckeAlgebras

variable (M : ℕ) [NeZero M] (k : ℤ)

/-- The **full complex cuspidal Hecke algebra** $\mathbb{T}_{\mathbb{C}}(M, k) \subseteq
\mathrm{End}_{\mathbb{C}}(S_k(\Gamma_1(M)))$ generated over $\mathbb{C}$ by all prime Hecke
operators $T_q$ and all diamond operators $\langle u \rangle$. -/
noncomputable def fullHeckeAlgebraComplex :
    Subalgebra ℂ (Module.End ℂ (CuspForm ((Gamma1 M).map (mapGL ℝ)) k)) :=
  Algebra.adjoin ℂ (HidaFamily.fullHeckeGenerators M k)

/-- Definitional unfolding of `ModularForm.fullHeckeAlgebraComplex`. -/
theorem fullHeckeAlgebraComplex_def :
    fullHeckeAlgebraComplex M k = Algebra.adjoin ℂ (HidaFamily.fullHeckeGenerators M k) := rfl

/-- Containment characterization for `ModularForm.fullHeckeAlgebraComplex`. -/
theorem fullHeckeAlgebraComplex_le_iff
    (A : Subalgebra ℂ (Module.End ℂ (CuspForm ((Gamma1 M).map (mapGL ℝ)) k))) :
    fullHeckeAlgebraComplex M k ≤ A ↔
      (∀ (q : ℕ) (hq : q.Prime), @heckeTCuspNat M _ k q ⟨hq.ne_zero⟩ ∈ A) ∧
        ∀ u : (ZMod M)ˣ, diamondOpCusp k u ∈ A := by
  rw [fullHeckeAlgebraComplex_def, HidaFamily.fullHeckeGenerators_def, Algebra.adjoin_le_iff,
    Set.union_subset_iff, Set.range_subset_iff, Set.range_subset_iff]
  simp

/-- Every prime Hecke operator $T_q$ ($q$ prime) belongs to `fullHeckeAlgebraComplex M k`. -/
@[simp]
theorem heckeTCuspNat_mem_fullHeckeAlgebraComplex {q : ℕ} (hq : q.Prime) :
    @heckeTCuspNat M _ k q ⟨hq.ne_zero⟩ ∈ fullHeckeAlgebraComplex M k :=
  Algebra.subset_adjoin (Or.inl ⟨⟨q, hq⟩, rfl⟩)

/-- Every diamond operator $\langle u \rangle$ belongs to `fullHeckeAlgebraComplex M k`. -/
@[simp]
theorem diamondOpCusp_mem_fullHeckeAlgebraComplex (u : (ZMod M)ˣ) :
    diamondOpCusp k u ∈ fullHeckeAlgebraComplex M k :=
  Algebra.subset_adjoin (Or.inr ⟨u, rfl⟩)

/-- Every element of `HidaFamily.fullHeckeAlgebraInt M k` lies in
`fullHeckeAlgebraComplex M k`. -/
theorem mem_fullHeckeAlgebraComplex_of_mem_int
    {T : Module.End ℂ (CuspForm ((Gamma1 M).map (mapGL ℝ)) k)}
    (hT : T ∈ HidaFamily.fullHeckeAlgebraInt M k) : T ∈ fullHeckeAlgebraComplex M k :=
  ((HidaFamily.fullHeckeAlgebraInt_le_iff M k
      ((fullHeckeAlgebraComplex M k).restrictScalars ℤ)).mpr
    ⟨fun _ hq ↦ heckeTCuspNat_mem_fullHeckeAlgebraComplex M k hq,
      fun u ↦ diamondOpCusp_mem_fullHeckeAlgebraComplex M k u⟩) hT

/-- For weight $k \ge 1$ and every $n \ge 1$, the classical composite Hecke operator
`HidaFamily.classicalHeckeTCusp M k n` belongs to `fullHeckeAlgebraComplex M (k : ℤ)`. -/
@[simp]
theorem classicalHeckeTCusp_mem_fullHeckeAlgebraComplex (k : ℕ) (n : ℕ) :
    HidaFamily.classicalHeckeTCusp M k n ∈ fullHeckeAlgebraComplex M (k : ℤ) :=
  mem_fullHeckeAlgebraComplex_of_mem_int M (k : ℤ)
    (HidaFamily.classicalHeckeTCusp_mem_fullHeckeAlgebraInt M k n)

/-- Every pair of elements in `fullHeckeAlgebraComplex M k` commutes, unconditionally at every
level $M \ge 1$ and every weight $k \in \mathbb{Z}$. -/
noncomputable instance instCommRingFullHeckeAlgebraComplex :
    CommRing (fullHeckeAlgebraComplex M k) where
  __ := (fullHeckeAlgebraComplex M k).toRing
  mul_comm a b := Subtype.ext <| by
    have hgen : ∀ x ∈ HidaFamily.fullHeckeGenerators M k,
        ∀ y ∈ HidaFamily.fullHeckeGenerators M k, x * y = y * x := fun x hx y hy ↦
      congrArg Subtype.val ((HidaFamily.instCommRingFullHeckeAlgebraInt M k).mul_comm
        ⟨x, Algebra.subset_adjoin hx⟩ ⟨y, Algebra.subset_adjoin hy⟩)
    have h1 : ∀ x ∈ HidaFamily.fullHeckeGenerators M k,
        ∀ y ∈ fullHeckeAlgebraComplex M k, x * y = y * x := fun x hx y hy ↦ by
      induction hy using Algebra.adjoin_induction with
      | mem z hz => exact hgen x hx z hz
      | algebraMap r => exact (Algebra.commutes r x).symm
      | add y₁ y₂ _ _ ih₁ ih₂ => rw [mul_add, add_mul, ih₁, ih₂]
      | mul y₁ y₂ _ _ ih₁ ih₂ => rw [← mul_assoc, ih₁, mul_assoc, ih₂, ← mul_assoc]
    have h2 : ∀ x ∈ fullHeckeAlgebraComplex M k,
        ∀ y ∈ fullHeckeAlgebraComplex M k, x * y = y * x := fun x hx y hy ↦ by
      induction hx using Algebra.adjoin_induction with
      | mem z hz => exact h1 z hz y hy
      | algebraMap r => exact Algebra.commutes r y
      | add x₁ x₂ _ _ ih₁ ih₂ => rw [add_mul, mul_add, ih₁, ih₂]
      | mul x₁ x₂ _ _ ih₁ ih₂ => rw [mul_assoc, ih₂, ← mul_assoc, ih₁, mul_assoc]
    exact h2 a.1 a.2 b.1 b.2

/-- The full complex cuspidal Hecke algebra `fullHeckeAlgebraComplex M k` is finite-dimensional
over $\mathbb{C}$ for every $M \ge 1$ and $k \in \mathbb{Z}$. -/
instance finiteDimensional_fullHeckeAlgebraComplex :
    FiniteDimensional ℂ (fullHeckeAlgebraComplex M k) := by
  have : Module.Finite ℂ (CuspForm ((Gamma1 M).map (mapGL ℝ)) k) :=
    TauCeti.finiteDimensional_cuspForm_finiteIndex
  exact Module.Finite.of_injective (fullHeckeAlgebraComplex M k).val.toLinearMap
    Subtype.val_injective

/-- Canonical ring embedding of `HidaFamily.fullHeckeAlgebraInt M k` into
`RestrictScalars ℚ ℂ (fullHeckeAlgebraComplex M k)`. -/
noncomputable def fullHeckeIntToRatAmbient :
    HidaFamily.fullHeckeAlgebraInt M k →+*
      RestrictScalars ℚ ℂ (fullHeckeAlgebraComplex M k) where
  toFun T := (RestrictScalars.ringEquiv ℚ ℂ _).symm
    ⟨T.1, mem_fullHeckeAlgebraComplex_of_mem_int M k T.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The **full rational cuspidal Hecke algebra** $\mathbb{T}_{\mathbb{Q}}(M, k)$ generated over
$\mathbb{Q}$ by `HidaFamily.fullHeckeAlgebraInt M k` inside `fullHeckeAlgebraComplex M k`. -/
noncomputable def fullHeckeAlgebraRat :
    Subalgebra ℚ (RestrictScalars ℚ ℂ (fullHeckeAlgebraComplex M k)) :=
  Algebra.adjoin ℚ (Set.range (fullHeckeIntToRatAmbient M k))

/-- Definitional unfolding of `ModularForm.fullHeckeAlgebraRat`. -/
theorem fullHeckeAlgebraRat_def :
    fullHeckeAlgebraRat M k = Algebra.adjoin ℚ (Set.range (fullHeckeIntToRatAmbient M k)) := rfl

/-- For weight $k \ge 2$, the rational full Hecke algebra `fullHeckeAlgebraRat M k` is
finite-dimensional over $\mathbb{Q}$. -/
theorem finiteDimensional_fullHeckeAlgebraRat (hk : 2 ≤ k) :
    Module.Finite ℚ (fullHeckeAlgebraRat M k) := by
  classical
  have : Module.Finite ℤ (HidaFamily.fullHeckeAlgebraInt M k) :=
    HidaFamily.moduleFinite_fullHeckeAlgebraInt M hk
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := ℤ) (M := HidaFamily.fullHeckeAlgebraInt M k)
  let S : Submodule ℚ (RestrictScalars ℚ ℂ (fullHeckeAlgebraComplex M k)) :=
    Submodule.span ℚ ((fullHeckeIntToRatAmbient M k) '' (s : Set _))
  have hact : ∀ (z : ℤ) (x : HidaFamily.fullHeckeAlgebraInt M k),
      fullHeckeIntToRatAmbient M k (z • x) = (z : ℚ) • fullHeckeIntToRatAmbient M k x := fun z x ↦
    (RestrictScalars.ringEquiv ℚ ℂ _).injective <| Subtype.ext <| by
      change z • x.1 = ((z : ℚ) : ℂ) • x.1
      simp [← Int.cast_smul_eq_zsmul ℂ]
  have hsub : Submodule.span ℚ (Set.range (fullHeckeIntToRatAmbient M k)) ≤ S := by
    rw [Submodule.span_le]; rintro _ ⟨T, rfl⟩
    have hT : T ∈ Submodule.span ℤ (s : Set _) := by rw [hs]; exact Submodule.mem_top
    obtain ⟨c, -, hc⟩ := Submodule.mem_span_finset.mp hT
    have hsum_fn : ∀ t : Finset (HidaFamily.fullHeckeAlgebraInt M k),
        fullHeckeIntToRatAmbient M k (∑ x ∈ t, c x • x) =
          ∑ x ∈ t, (c x : ℚ) • fullHeckeIntToRatAmbient M k x := fun t ↦ by
      induction t using Finset.induction_on with
      | empty => exact (fullHeckeIntToRatAmbient M k).map_zero.trans Finset.sum_empty.symm
      | insert a t ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha,
            (fullHeckeIntToRatAmbient M k).map_add, ih, hact]
    rw [← hc, hsum_fn s]
    exact Submodule.sum_mem _ fun x hx ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, hx, rfl⟩)
  have hclos : (Submonoid.closure (Set.range (fullHeckeIntToRatAmbient M k)) :
      Set (RestrictScalars ℚ ℂ (fullHeckeAlgebraComplex M k))) ⊆
      Set.range (fullHeckeIntToRatAmbient M k) := fun x hx ↦ by
    induction hx using Submonoid.closure_induction with
    | mem _ h => exact h
    | one => exact ⟨1, (fullHeckeIntToRatAmbient M k).map_one⟩
    | mul _ _ _ _ ha hb =>
        obtain ⟨a, rfl⟩ := ha; obtain ⟨b, rfl⟩ := hb
        exact ⟨a * b, (fullHeckeIntToRatAmbient M k).map_mul a b⟩
  have heq : (fullHeckeAlgebraRat M k).toSubmodule = S := by
    refine le_antisymm ?_ ?_ <;> rw [fullHeckeAlgebraRat_def, Algebra.adjoin_eq_span]
    · exact (Submodule.span_mono hclos).trans hsub
    · exact Submodule.span_mono ((Set.image_subset_range _ _).trans Submonoid.subset_closure)
  refine (Module.Finite.iff_fg (N := (fullHeckeAlgebraRat M k).toSubmodule)).mpr ?_
  rw [heq]; exact Submodule.fg_span (s.finite_toSet.image _)

variable {M k}

/-- Every full complex Hecke operator acts on any full Hecke eigenform by a complex scalar. -/
theorem exists_smul_fullHeckeAlgebraComplex (f : Eigenform M k)
    (T : fullHeckeAlgebraComplex M k) :
    ∃ c : ℂ, T.1 f.toCuspForm = c • f.toCuspForm := by
  let S : Subalgebra ℂ (Module.End ℂ (CuspForm ((Gamma1 M).map (mapGL ℝ)) k)) :=
    { carrier := {A | ∃ c : ℂ, A f.toCuspForm = c • f.toCuspForm}
      mul_mem' := fun {A₁ A₂} ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ ↦
        ⟨c₁ * c₂, by rw [mul_apply_eq_comp, hc₂, map_smul, hc₁, smul_smul, mul_comm c₂ c₁]⟩
      one_mem' := ⟨1, by simp⟩
      add_mem' := fun {A₁ A₂} ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ ↦
        ⟨c₁ + c₂, by rw [LinearMap.add_apply, hc₁, hc₂, add_smul]⟩
      zero_mem' := ⟨0, by simp⟩
      algebraMap_mem' := fun c ↦ ⟨c, by simp [Algebra.algebraMap_eq_smul_one]⟩ }
  have hle : fullHeckeAlgebraComplex M k ≤ S := by
    rw [fullHeckeAlgebraComplex_le_iff]
    exact ⟨fun q hq ↦ ⟨f.eigenvalue ⟨q, hq.pos⟩, f.heckeTCuspNat_eq_eigenvalue_smul hq⟩,
      fun u ↦ ⟨(f.χ u : ℂ), diamondOpCusp_apply_of_mem_cuspFormCharSpace k f.χ u f.mem_charSpace⟩⟩
  exact hle T.2

/-- The canonical $\mathbb{C}$-algebra character $\lambda_f : \mathbb{T}_{\mathbb{C}}(M, k) \to
\mathbb{C}$ associated to a full Hecke eigenform $f \in S_k(\Gamma_1(M), \chi)$. -/
noncomputable def cuspidalEigenformAlgHom (f : Eigenform M k) :
    fullHeckeAlgebraComplex M k →ₐ[ℂ] ℂ :=
  have eq_of_smul {a b : ℂ} (h : a • f.toCuspForm = b • f.toCuspForm) : a = b :=
    smul_left_injective ℂ f.ne_zero h
  { toFun := fun T ↦ (exists_smul_fullHeckeAlgebraComplex f T).choose
    map_one' := eq_of_smul <|
      ((exists_smul_fullHeckeAlgebraComplex f 1).choose_spec).symm.trans (one_smul ℂ _).symm
    map_mul' := fun T₁ T₂ ↦ eq_of_smul <| by
      set c₁ := (exists_smul_fullHeckeAlgebraComplex f T₁).choose
      set c₂ := (exists_smul_fullHeckeAlgebraComplex f T₂).choose
      have h12 := (exists_smul_fullHeckeAlgebraComplex f (T₁ * T₂)).choose_spec
      have h1 : T₁.1 f.toCuspForm = c₁ • f.toCuspForm :=
        (exists_smul_fullHeckeAlgebraComplex f T₁).choose_spec
      have h2 : T₂.1 f.toCuspForm = c₂ • f.toCuspForm :=
        (exists_smul_fullHeckeAlgebraComplex f T₂).choose_spec
      refine h12.symm.trans ?_
      change T₁.1 (T₂.1 f.toCuspForm) = (c₁ * c₂) • f.toCuspForm
      rw [h2, map_smul, h1, smul_smul, mul_comm c₂ c₁]
    map_zero' := eq_of_smul <|
      ((exists_smul_fullHeckeAlgebraComplex f 0).choose_spec).symm.trans (zero_smul ℂ _).symm
    map_add' := fun T₁ T₂ ↦ eq_of_smul <| by
      set c₁ := (exists_smul_fullHeckeAlgebraComplex f T₁).choose
      set c₂ := (exists_smul_fullHeckeAlgebraComplex f T₂).choose
      have h12 := (exists_smul_fullHeckeAlgebraComplex f (T₁ + T₂)).choose_spec
      have h1 : T₁.1 f.toCuspForm = c₁ • f.toCuspForm :=
        (exists_smul_fullHeckeAlgebraComplex f T₁).choose_spec
      have h2 : T₂.1 f.toCuspForm = c₂ • f.toCuspForm :=
        (exists_smul_fullHeckeAlgebraComplex f T₂).choose_spec
      refine h12.symm.trans ?_
      change T₁.1 f.toCuspForm + T₂.1 f.toCuspForm = (c₁ + c₂) • f.toCuspForm
      rw [h1, h2, add_smul]
    commutes' := fun c ↦ eq_of_smul <| by
      have hc := (exists_smul_fullHeckeAlgebraComplex f (algebraMap ℂ _ c)).choose_spec
      refine hc.symm.trans ?_
      simp [Algebra.algebraMap_eq_smul_one] }

/-- Defining action of `cuspidalEigenformAlgHom f`: $T f = \lambda_f(T) f$. -/
theorem cuspidalEigenformAlgHom_smul (f : Eigenform M k) (T : fullHeckeAlgebraComplex M k) :
    T.1 f.toCuspForm = cuspidalEigenformAlgHom f T • f.toCuspForm :=
  (exists_smul_fullHeckeAlgebraComplex f T).choose_spec

@[simp, grind =]
theorem cuspidalEigenformAlgHom_heckeTCuspNat (f : Eigenform M k) {q : ℕ} (hq : q.Prime) :
    cuspidalEigenformAlgHom f ⟨@heckeTCuspNat M _ k q ⟨hq.ne_zero⟩,
      heckeTCuspNat_mem_fullHeckeAlgebraComplex M k hq⟩ = f.eigenvalue ⟨q, hq.pos⟩ :=
  smul_left_injective ℂ f.ne_zero <|
    (cuspidalEigenformAlgHom_smul f _).symm.trans (f.heckeTCuspNat_eq_eigenvalue_smul hq)

@[simp, grind =]
theorem cuspidalEigenformAlgHom_diamondOpCusp (f : Eigenform M k) (u : (ZMod M)ˣ) :
    cuspidalEigenformAlgHom f ⟨diamondOpCusp k u, diamondOpCusp_mem_fullHeckeAlgebraComplex M k u⟩ =
      (f.χ u : ℂ) :=
  smul_left_injective ℂ f.ne_zero <|
    (cuspidalEigenformAlgHom_smul f _).symm.trans
      (diamondOpCusp_apply_of_mem_cuspFormCharSpace k f.χ u f.mem_charSpace)

/-- For weight $k \ge 1$ and any normalized full Hecke eigenform $f$ ($a_1(f) = 1$),
`cuspidalEigenformAlgHom f` sends `classicalHeckeTCusp M k n` to $a_n(f)$. -/
@[simp, grind =]
theorem cuspidalEigenformAlgHom_classicalHeckeTCusp {k : ℕ} (hk : 1 ≤ k)
    (f : Eigenform M (k : ℤ)) (hnorm : (qExpansion 1 f.toCuspForm).coeff 1 = 1) (n : ℕ+) :
    cuspidalEigenformAlgHom f ⟨HidaFamily.classicalHeckeTCusp M k n,
      classicalHeckeTCusp_mem_fullHeckeAlgebraComplex M k n⟩ =
      (qExpansion 1 f.toCuspForm).coeff n := by
  have hsmul := (cuspidalEigenformAlgHom_smul f ⟨HidaFamily.classicalHeckeTCusp M k n,
    classicalHeckeTCusp_mem_fullHeckeAlgebraComplex M k n⟩).symm.trans
    (HidaFamily.classicalHeckeTCusp_eigenform hk f n)
  rw [smul_left_injective ℂ f.ne_zero hsmul, f.qExpansion_coeff_eq_eigenvalue hnorm n]

/-- Rational Hecke character $\mathbb{T}_{\mathbb{Q}}(M, k) \to_{\mathbb{Q}} \mathbb{C}$
attached to a full Hecke eigenform $f$. -/
noncomputable def cuspidalEigenformRatAlgHom (f : Eigenform M k) :
    fullHeckeAlgebraRat M k →ₐ[ℚ] ℂ where
  toRingHom := ((cuspidalEigenformAlgHom f).toRingHom.comp
    (RestrictScalars.ringEquiv ℚ ℂ (fullHeckeAlgebraComplex M k)).toRingHom).comp
    (fullHeckeAlgebraRat M k).val.toRingHom
  commutes' q := by
    have hq : ((fullHeckeAlgebraRat M k).val (algebraMap ℚ (fullHeckeAlgebraRat M k) q)) =
        algebraMap ℚ (RestrictScalars ℚ ℂ (fullHeckeAlgebraComplex M k)) q := rfl
    change (cuspidalEigenformAlgHom f) (RestrictScalars.ringEquiv ℚ ℂ _
      ((fullHeckeAlgebraRat M k).val (algebraMap ℚ _ q))) = (q : ℂ)
    rw [hq]
    have halg : (RestrictScalars.ringEquiv ℚ ℂ (fullHeckeAlgebraComplex M k))
        (algebraMap ℚ _ q) = algebraMap ℂ (fullHeckeAlgebraComplex M k) (q : ℂ) := rfl
    rw [halg, AlgHom.commutes]
    rfl

/-- All cuspidal single-coset Hecke operators `heckeTCuspNat k m` and `heckeTCuspNat k n` commute
unconditionally for every $m, n \ge 1$ (including composite and bad-prime indices). -/
theorem commute_heckeTCuspNat (N : ℕ) [NeZero N] (k : ℤ) (m n : ℕ) [NeZero m] [NeZero n] :
    Commute (heckeTCuspNat (N := N) k m) (heckeTCuspNat (N := N) k n) := by
  classical
  let _ : ∀ D : HeckeCoset (Delta0 N) ((Gamma1 N).map (mapGL ℚ)) ((Gamma1 N).map (mapGL ℚ)),
      Fintype (DecompQuotient ((Gamma1 N).map (mapGL ℚ)) ((Gamma1 N).map (mapGL ℚ))
        (D.out : GL (Fin 2) ℚ)⁻¹) := fun _ ↦ Fintype.ofFinite _
  let f (E₁ E₂ D : HeckeCoset (Delta0 N) ((Gamma1 N).map (mapGL ℚ))
      ((Gamma1 N).map (mapGL ℚ))) :
      Module.End ℂ (CuspForm ((Gamma1 N).map (mapGL ℝ)) k) :=
    multiplicity ((Gamma1 N).map (mapGL ℚ)) ((Gamma1 N).map (mapGL ℚ))
        ((Gamma1 N).map (mapGL ℚ)) (E₂.out : GL (Fin 2) ℚ)⁻¹ (E₁.out : GL (Fin 2) ℚ)⁻¹
        (D.out : GL (Fin 2) ℚ)⁻¹ •
      heckeSlashGamma1CuspFormEnd k D
  have hcoe_sum : ∀ (S' : Finset _)
      (h : HeckeCoset (Delta0 N) ((Gamma1 N).map (mapGL ℚ)) ((Gamma1 N).map (mapGL ℚ)) →
        CuspForm ((Gamma1 N).map (mapGL ℝ)) k) (τ : ℍ),
      (⇑(∑ d ∈ S', h d)) τ = ∑ d ∈ S', (h d) τ := fun S' h τ ↦ by
    induction S' using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [ha, ih]
  have hcomp (E₁ E₂ : HeckeCoset (Delta0 N) ((Gamma1 N).map (mapGL ℚ))
      ((Gamma1 N).map (mapGL ℚ)))
      (S : Finset (HeckeCoset (Delta0 N) ((Gamma1 N).map (mapGL ℚ))
        ((Gamma1 N).map (mapGL ℚ))))
      (hS : Finset.univ.image (pairCoset E₁ E₂) ⊆ S) :
      heckeSlashGamma1CuspFormEnd k E₂ * heckeSlashGamma1CuspFormEnd k E₁ =
        ∑ D ∈ S, f E₁ E₂ D := by
    ext g τ
    have hg : ∀ γ ∈ (Gamma1 N).map (mapGL ℚ), ⇑g ∣[k] γ = ⇑g := fun _ hγ ↦
      SlashInvariantFormClass.slash_eq_of_mem_map_mapGL g hγ
    have hsum := heckeSlashSum_heckeSlashSum_eq_sum_nsmul k E₁ E₂ ⇑g hg
    have hfin : ∑ D ∈ Finset.univ.image (pairCoset E₁ E₂),
          multiplicity ((Gamma1 N).map (mapGL ℚ)) ((Gamma1 N).map (mapGL ℚ))
            ((Gamma1 N).map (mapGL ℚ)) (E₂.out : GL (Fin 2) ℚ)⁻¹ (E₁.out : GL (Fin 2) ℚ)⁻¹
            (D.out : GL (Fin 2) ℚ)⁻¹ • heckeSlashSum k D ⇑g =
        ∑ D ∈ S, ⇑(f E₁ E₂ D g) := by
      refine (Finset.sum_congr rfl fun D _ ↦ ?_).trans (Finset.sum_subset hS fun D _ hD ↦ ?_)
      · simp [f, coe_heckeSlashGamma1CuspFormEnd]
      · have : IsEmpty (PairCosetFiber E₁ E₂ D (D.out : GL (Fin 2) ℚ)) :=
          ⟨fun i ↦ hD (Finset.mem_image.mpr ⟨i.1.1, Finset.mem_univ _, i.1.2⟩)⟩
        have hm0 : multiplicity ((Gamma1 N).map (mapGL ℚ)) ((Gamma1 N).map (mapGL ℚ))
            ((Gamma1 N).map (mapGL ℚ)) (E₂.out : GL (Fin 2) ℚ)⁻¹ (E₁.out : GL (Fin 2) ℚ)⁻¹
            (D.out : GL (Fin 2) ℚ)⁻¹ = 0 := by
          rw [← card_pairs_pairCoset_rightCoset_eq_multiplicity (mem_doubleCoset_self _ _ _),
            Nat.card_of_isEmpty]
        simp [f, hm0]
    rw [mul_apply_eq_comp, coe_heckeSlashGamma1CuspFormEnd, coe_heckeSlashGamma1CuspFormEnd]
    have hτ := congrFun (hsum.trans hfin) τ
    rw [Finset.sum_apply] at hτ
    simpa only [LinearMap.sum_apply, hcoe_sum] using hτ
  rw [heckeTCuspNat_def, heckeTCuspNat_def, commute_iff_eq,
    hcomp _ _ _ (Finset.subset_union_left (s₂ := Finset.univ.image (pairCoset
      (diagCosetGamma1 N m) (diagCosetGamma1 N n)))),
    hcomp _ _ _ Finset.subset_union_right]
  refine Finset.sum_congr rfl fun D _ ↦ ?_
  simp only [f]
  rw [multiplicity_inv_comm_Gamma1 N (diagCosetGamma1 N m).out.2
    (diagCosetGamma1 N n).out.2 D.out.2]

end FullHeckeAlgebras

/-! ### 2. Index-Normalized Petersson Inner Product and Nebentypus Orthogonality -/

section PeterssonNormalized

variable {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] {k : ℤ}

/-- The center-adjoined index $\mu(\Gamma) = [\mathrm{SL}_2(\mathbb{Z}) : \overline{\Gamma}]$
where $\overline{\Gamma} = \Gamma \cdot \{\pm I\}$. -/
noncomputable def centerAdjoinedIndex (Γ : Subgroup SL(2, ℤ)) : ℕ :=
  Γ.withCenter.index

/-- Definitional unfolding of `ModularForm.centerAdjoinedIndex`. -/
theorem centerAdjoinedIndex_def (Γ : Subgroup SL(2, ℤ)) :
    centerAdjoinedIndex Γ = Γ.withCenter.index := rfl

/-- Positivity of `centerAdjoinedIndex Γ` for every finite-index subgroup $\Gamma \le
\mathrm{SL}_2(\mathbb{Z})$. -/
theorem centerAdjoinedIndex_pos (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] :
    0 < centerAdjoinedIndex Γ := Subgroup.index_pos (H := Γ.withCenter)

@[simp]
theorem centerAdjoinedIndex_top : centerAdjoinedIndex (⊤ : Subgroup SL(2, ℤ)) = 1 := by
  have htop : (⊤ : Subgroup SL(2, ℤ)).withCenter = ⊤ := eq_top_iff.mpr (Subgroup.le_withCenter _)
  rw [centerAdjoinedIndex_def, htop, Subgroup.index_top]

/-- The **index-normalized Petersson inner product** on $S_k(\Gamma)$:
$$\langle f, g \rangle_\Gamma^{\mathrm{norm}} := \frac{1}{\mu(\Gamma)}\,
\langle f, g \rangle_\Gamma.$$ -/
noncomputable def indexNormPeterssonInner (f g : CuspForm (Γ.map (mapGL ℝ)) k) : ℂ :=
  ((centerAdjoinedIndex Γ : ℂ)⁻¹) * CuspForm.peterssonInnerCosets f g

/-- Definitional unfolding of `ModularForm.indexNormPeterssonInner`. -/
theorem indexNormPeterssonInner_def (f g : CuspForm (Γ.map (mapGL ℝ)) k) :
    indexNormPeterssonInner f g =
      ((centerAdjoinedIndex Γ : ℂ)⁻¹) * CuspForm.peterssonInnerCosets f g := rfl

/-- Hermitian symmetry of `indexNormPeterssonInner`. -/
@[simp]
theorem indexNormPeterssonInner_conj_symm (f g : CuspForm (Γ.map (mapGL ℝ)) k) :
    conj (indexNormPeterssonInner g f) = indexNormPeterssonInner f g := by
  simp [indexNormPeterssonInner_def]

/-- Positive definiteness of `indexNormPeterssonInner`. -/
theorem indexNormPeterssonInner_self_eq_zero (f : CuspForm (Γ.map (mapGL ℝ)) k) :
    indexNormPeterssonInner f f = 0 ↔ f = 0 := by
  have hne : ((centerAdjoinedIndex Γ : ℂ)⁻¹) ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr (centerAdjoinedIndex_pos Γ).ne')
  rw [indexNormPeterssonInner_def, mul_eq_zero, or_iff_right hne,
    CuspForm.peterssonInnerCosets_self_eq_zero]

/-- Distinct Nebentypus character subspaces $S_k(\Gamma_0(N), \chi_1)$ and
$S_k(\Gamma_0(N), \chi_2)$ ($\chi_1 \neq \chi_2$) are mutually orthogonal with respect to
`indexNormPeterssonInner`. -/
theorem indexNormPeterssonInner_eq_zero_of_ne_char {N : ℕ} [NeZero N] {k : ℤ}
    {χ₁ χ₂ : (ZMod N)ˣ →* ℂˣ} (hχ : χ₁ ≠ χ₂)
    {f₁ f₂ : CuspForm ((Gamma1 N).map (mapGL ℝ)) k}
    (hf₁ : f₁ ∈ cuspFormCharSpace k χ₁) (hf₂ : f₂ ∈ cuspFormCharSpace k χ₂) :
    indexNormPeterssonInner f₁ f₂ = 0 := by
  rw [indexNormPeterssonInner_def,
    TauCeti.CuspForm.peterssonInnerCosets_eq_zero_of_mem_cuspFormCharSpace_of_ne hχ hf₁ hf₂,
    mul_zero]

/-- **Level-change invariance of the index-normalized Petersson inner product**: for finite-index
subgroups $\Gamma' \le \Gamma \le \mathrm{SL}_2(\mathbb{Z})$ and any $f, g \in S_k(\Gamma)$,
$$\langle f|_{\Gamma'}, g|_{\Gamma'} \rangle_{\Gamma'}^{\mathrm{norm}} =
\langle f, g \rangle_\Gamma^{\mathrm{norm}}.$$ -/
theorem indexNormPeterssonInner_restrict {Γ' : Subgroup SL(2, ℤ)} [Γ'.FiniteIndex]
    (hle : Γ'.map (mapGL ℝ) ≤ Γ.map (mapGL ℝ)) (f g : CuspForm (Γ.map (mapGL ℝ)) k) :
    indexNormPeterssonInner (CuspForm.restrict hle f) (CuspForm.restrict hle g) =
      indexNormPeterssonInner f g := by
  have hle' : Γ' ≤ Γ := (Subgroup.map_le_map_iff_of_injective mapGL_injective).mp hle
  have hwc : Γ'.withCenter ≤ Γ.withCenter :=
    Subgroup.withCenter_le_iff.mpr ⟨hle'.trans Γ.le_withCenter, Γ.center_le_withCenter⟩
  have hmul : Γ'.withCenter.relIndex Γ.withCenter * centerAdjoinedIndex Γ =
      centerAdjoinedIndex Γ' := Subgroup.relIndex_mul_index hwc
  have hpos_rel : (Γ'.withCenter.relIndex Γ.withCenter : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (left_ne_zero_of_mul (hmul ▸ (centerAdjoinedIndex_pos Γ').ne'))
  have hpos_idx : (centerAdjoinedIndex Γ : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (centerAdjoinedIndex_pos Γ).ne'
  rw [indexNormPeterssonInner_def, indexNormPeterssonInner_def,
    CuspForm.peterssonInnerCosets_restrict_restrict hle f g, ← hmul, Nat.cast_mul, mul_inv]
  field_simp [hpos_rel, hpos_idx]

end PeterssonNormalized

/-! ### 3. Atkin--Lehner--Li Decomposition and Deligne's Ramanujan--Petersson Bound -/

section AtkinLehnerAndDeligne

/-- The **newspace Hecke algebra** $\mathbb{T}_{\mathbb{C}}^{\mathrm{new}}(N, k) \subseteq
\mathrm{End}_{\mathbb{C}}(S_k^{\mathrm{new}}(\Gamma_1(N)))$, defined by TauCeti's
`TauCeti.heckeTDiamondCuspNewAlgebra N k`. -/
noncomputable abbrev newspaceHeckeAlgebra (N : ℕ) [NeZero N] (k : ℤ) :=
  TauCeti.heckeTDiamondCuspNewAlgebra N k

/-- **Atkin--Lehner--Li direct-sum decomposition** $S_k(\Gamma_1(N)) =
S_k^{\mathrm{old}}(\Gamma_1(N)) \oplus S_k^{\mathrm{new}}(\Gamma_1(N))$ with Petersson
orthogonality. -/
theorem isCompl_cuspFormsOld_cuspFormsNew (N : ℕ) [NeZero N] (k : ℤ) :
    IsCompl (TauCeti.cuspFormsOld N k) (TauCeti.cuspFormsNew N k) :=
  TauCeti.isCompl_cuspFormsOld_cuspFormsNew N k

/-- **Level-raised newforms span $S_k(\Gamma_1(N))$**. -/
theorem span_levelRaise_eq_top (N : ℕ) [NeZero N] (k : ℤ) :
    Submodule.span ℂ {F : CuspForm ((Gamma1 N).map (mapGL ℝ)) k |
      ∃ (M d : ℕ) (_ : NeZero M) (_ : NeZero d) (h : d * M ∣ N) (g : Newform M k),
        CuspForm.levelRaise d (Gamma1_map_le_conjAct_scaleGL_of_dvd h) g.toCuspForm = F} = ⊤ :=
  HeckeRing.GL2.Newform.span_levelRaise_eq_top N k

/-- **Newspace Hecke algebra isomorphism**: $\mathbb{T}_{\mathbb{C}}^{\mathrm{new}}(N, k)
\xrightarrow{\sim} \prod_{f \in \mathcal{N}_k(N)} \mathbb{C}$. -/
noncomputable def newspaceHeckeAlgebraEquiv (N : ℕ) [NeZero N] (k : ℤ) :
    newspaceHeckeAlgebra N k ≃ₐ[ℂ] (Newform N k → ℂ) :=
  TauCeti.Newform.heckeTDiamondCuspNewAlgebraEquiv

end AtkinLehnerAndDeligne

end ModularForm

namespace CuspForm

/-- **Deligne's $O_{g, \varepsilon}(n^{(k - 1)/2 + \varepsilon})$ bound for arbitrary cusp forms
in weight $k \ge 2$**: via the Atkin--Lehner--Li spanning theorem and
`HeckeRing.GL2.Newform.hasPureSatakeParameters`, every cusp form $g \in S_k(\Gamma_1(N))$ satisfies
$\|a_n(g)\| \le C_{g, \varepsilon}\, n^{(k - 1)/2 + \varepsilon}$ for every $n \ge 1$ and every
$\varepsilon > 0$. -/
@[megatheorem_corollary]
theorem exists_norm_qExpansion_coeff_le_rpow {N k : ℕ} [NeZero N] (hk : 2 ≤ k)
    (g : CuspForm ((Gamma1 N).map (mapGL ℝ)) (k : ℤ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      ‖(qExpansion 1 g).coeff n‖ ≤ C * (n : ℝ) ^ (((k : ℝ) - 1) / 2 + ε) := by
  have hg_mem : g ∈ Submodule.span ℂ {F : CuspForm ((Gamma1 N).map (mapGL ℝ)) (k : ℤ) |
      ∃ (M d : ℕ) (_ : NeZero M) (_ : NeZero d) (h : d * M ∣ N) (f : Newform M (k : ℤ)),
        CuspForm.levelRaise d (Gamma1_map_le_conjAct_scaleGL_of_dvd h) f.toCuspForm = F} := by
    rw [ModularForm.span_levelRaise_eq_top N (k : ℤ)]
    exact Submodule.mem_top
  rw [Submodule.mem_span_iff_exists_finset_subset] at hg_mem
  obtain ⟨c, S, hSsub, -, hsum⟩ := hg_mem
  obtain ⟨Cdiv, hCdiv, hdiv⟩ := TauCeti.exists_pos_card_divisors_le_rpow hε
  let C : ℝ := 1 + Cdiv * ∑ F ∈ S, ‖c F‖
  have hC : 0 < C := by
    have : 0 ≤ Cdiv * ∑ F ∈ S, ‖c F‖ :=
      mul_nonneg hCdiv.le (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    linarith
  refine ⟨C, hC, fun n hn ↦ ?_⟩
  have hcoeff_sum : (qExpansion 1 g).coeff n =
      ∑ F ∈ S, c F * (qExpansion 1 F).coeff n := by
    have hl := congrArg (CuspForm.qExpansionCoeffₗ one_pos (one_mem_strictPeriods_Gamma1_map N)
      (k : ℤ) n) hsum
    simp only [CuspForm.qExpansionCoeffₗ_apply, map_sum, map_smul, smul_eq_mul] at hl
    exact hl.symm
  have hterm : ∀ F ∈ S, ‖c F * (qExpansion 1 F).coeff n‖ ≤
      ‖c F‖ * (Cdiv * (n : ℝ) ^ (((k : ℝ) - 1) / 2 + ε)) := fun F hFS ↦ by
    obtain ⟨M, d, _, _, hdvd, f, rfl⟩ := hSsub hFS
    rw [norm_mul, CuspForm.qExpansion_levelRaise_coeff (one_mem_strictPeriods_Gamma1_map M)]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    by_cases hdn : d ∣ n
    · rw [ite_eq_left hdn]
      have hnd_pos : 1 ≤ n / d := Nat.div_pos (Nat.le_of_dvd hn hdn) (NeZero.pos d)
      have hnd_le : ((n / d : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.div_le_self n d
      have hdel := f.norm_qExpansion_coeff_le hk hnd_pos
      have hdiv_le : (((n / d).divisors.card : ℕ) : ℝ) ≤ (n.divisors.card : ℝ) := by
        exact_mod_cast Finset.card_le_card
          (Nat.divisors_subset_of_dvd (Nat.one_le_iff_ne_zero.mp hn) (Nat.div_dvd_of_dvd hdn))
      have hk_nonneg : 0 ≤ ((k : ℝ) - 1) / 2 := by
        have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        linarith
      have hrpow_le : ((n / d : ℕ) : ℝ) ^ (((k : ℝ) - 1) / 2) ≤
          (n : ℝ) ^ (((k : ℝ) - 1) / 2) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hnd_le hk_nonneg
      have hrpow_sum : (n : ℝ) ^ (((k : ℝ) - 1) / 2 + ε) =
          (n : ℝ) ^ ε * (n : ℝ) ^ (((k : ℝ) - 1) / 2) := by
        rw [Real.rpow_add (Nat.cast_pos.mpr hn), mul_comm]
      calc
        ‖(qExpansion 1 f.toCuspForm).coeff (n / d)‖
            ≤ ((n / d).divisors.card : ℝ) * ((n / d : ℕ) : ℝ) ^ (((k : ℝ) - 1) / 2) := hdel
        _ ≤ (n.divisors.card : ℝ) * (n : ℝ) ^ (((k : ℝ) - 1) / 2) :=
            mul_le_mul hdiv_le hrpow_le (by positivity) (Nat.cast_nonneg _)
        _ ≤ (Cdiv * (n : ℝ) ^ ε) * (n : ℝ) ^ (((k : ℝ) - 1) / 2) :=
            mul_le_mul_of_nonneg_right (hdiv n) (by positivity)
        _ = Cdiv * (n : ℝ) ^ (((k : ℝ) - 1) / 2 + ε) := by rw [hrpow_sum, mul_assoc]
    · rw [ite_eq_right hdn, norm_zero]
      positivity
  rw [hcoeff_sum]
  calc
    ‖∑ F ∈ S, c F * (qExpansion 1 F).coeff n‖
        ≤ ∑ F ∈ S, ‖c F * (qExpansion 1 F).coeff n‖ := norm_sum_le _ _
    _ ≤ ∑ F ∈ S, ‖c F‖ * (Cdiv * (n : ℝ) ^ (((k : ℝ) - 1) / 2 + ε)) := Finset.sum_le_sum hterm
    _ = (Cdiv * ∑ F ∈ S, ‖c F‖) * (n : ℝ) ^ (((k : ℝ) - 1) / 2 + ε) := by
        rw [← Finset.sum_mul]; ring
    _ ≤ C * (n : ℝ) ^ (((k : ℝ) - 1) / 2 + ε) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        dsimp [C]; linarith

end CuspForm

namespace ModularForm

/-! ### 4. Eichler--Selberg Orbital Weights, Level-One Specialization, and Parity Vanishing -/

section EichlerSelberg

/-- Zero-extension $\tilde{\chi} : \mathbb{Z}/N\mathbb{Z} \to \mathbb{C}$ of a Nebentypus
character $\chi : (\mathbb{Z}/N\mathbb{Z})^\times \to^\times \mathbb{C}^\times$. -/
noncomputable def extendDirichletChar (N : ℕ) (χ : (ZMod N)ˣ →* ℂˣ) (x : ZMod N) : ℂ :=
  by classical exact if hx : IsUnit x then (χ hx.unit : ℂ) else 0

@[simp, grind =]
theorem extendDirichletChar_one_left (χ : (ZMod 1)ˣ →* ℂˣ) (x : ZMod 1) :
    extendDirichletChar 1 χ x = 1 := by
  classical
  have hx : IsUnit x := by rw [Subsingleton.elim x 1]; exact isUnit_one
  rw [extendDirichletChar, dite_eq_left hx]
  simp [Subsingleton.elim hx.unit 1]

/-- The Dedekind $\psi$-function $\psi(N) = [\mathrm{SL}_2(\mathbb{Z}) : \Gamma_0(N)] =
N \prod_{p \mid N} (1 + p^{-1})$ over $\mathbb{Q}$. -/
noncomputable def dedekindPsi (N : ℕ) : ℚ :=
  (N : ℚ) * ∏ p ∈ N.primeFactors, (1 + (p : ℚ)⁻¹)

@[simp, grind =]
theorem dedekindPsi_one : dedekindPsi 1 = 1 := by
  simp [dedekindPsi]

/-- For every $N \in \mathbb{N}$, `dedekindPsi N` equals the subgroup index
`((CongruenceSubgroup.Gamma0 N).index : ℚ)`. -/
theorem dedekindPsi_eq_Gamma0_index (N : ℕ) :
    dedekindPsi N = ((CongruenceSubgroup.Gamma0 N).index : ℚ) := by
  have h := congrArg (Nat.cast (R := ℚ))
    (CongruenceSubgroup.Gamma0_index_mul_prod_primeFactors (N := N))
  have hprod_ne : (∏ p ∈ N.primeFactors, (p : ℚ)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro p hp
    exact Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero
  push_cast at h
  rw [dedekindPsi]
  have hmul : (∏ p ∈ N.primeFactors, (1 + (p : ℚ)⁻¹)) * (∏ p ∈ N.primeFactors, (p : ℚ)) =
      ∏ p ∈ N.primeFactors, ((p : ℚ) + 1) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero
    field_simp [hp0]
  apply mul_right_cancel₀ hprod_ne
  calc
    ((N : ℚ) * ∏ p ∈ N.primeFactors, (1 + (p : ℚ)⁻¹)) * ∏ p ∈ N.primeFactors, (p : ℚ)
        = (N : ℚ) * ((∏ p ∈ N.primeFactors, (1 + (p : ℚ)⁻¹)) * ∏ p ∈ N.primeFactors, (p : ℚ)) :=
          by ring
    _ = (N : ℚ) * ∏ p ∈ N.primeFactors, ((p : ℚ) + 1) := by rw [hmul]
    _ = ((CongruenceSubgroup.Gamma0 N).index : ℚ) * ∏ p ∈ N.primeFactors, (p : ℚ) := h.symm

/-- Eichler--Selberg scalar/identity orbital term $A_1(N, k, \chi; n)$. -/
noncomputable def eichlerSelbergScalarTerm (N k : ℕ) (χ : (ZMod N)ˣ →* ℂˣ) (n : ℕ) : ℂ :=
  by
    classical
    exact if IsSquare n then
      ((k : ℂ) - 1) / 12 * (dedekindPsi N : ℂ) *
        extendDirichletChar N χ (Nat.sqrt n) * ((Nat.sqrt n : ℂ) ^ (k - 2))
    else 0

/-- Weighted class number $h_w(m) = 2 h(m) / w(m)$ of primitive positive binary quadratic forms
of discriminant $-m$. -/
def eichlerSelbergWeightedClassNum (m : ℕ) : ℚ :=
  2 * ((TauCeti.primitiveReducedForms m).card : ℚ) /
    (if m = 3 then 6 else if m = 4 then 4 else 2 : ℚ)

/-- Local congruence selectivity count $\mu_\chi(t, f, n)$ in the Hijikata--Cohen--Oesterlé
elliptic term. -/
noncomputable def eichlerSelbergMu (N : ℕ) (χ : (ZMod N)ˣ →* ℂˣ) (t : ℤ) (f n : ℕ) : ℂ :=
  ((dedekindPsi N / dedekindPsi (N / Nat.gcd N f) : ℚ) : ℂ) *
    (∑ x ∈ Finset.range (N * Nat.gcd N f),
      if ((x : ℤ) ^ 2 - t * x + (n : ℤ)) % (N * Nat.gcd N f : ℤ) = 0 then
        extendDirichletChar N χ (x : ZMod N)
      else 0) /
    (Nat.gcd N f : ℂ)

@[simp, grind =]
theorem eichlerSelbergMu_one_left (χ : (ZMod 1)ˣ →* ℂˣ) (t : ℤ) (f n : ℕ) :
    eichlerSelbergMu 1 χ t f n = 1 := by
  simp [eichlerSelbergMu]

/-- Eichler--Selberg elliptic orbital term $A_2(N, k, \chi; n)$. -/
noncomputable def eichlerSelbergEllipticTerm (N k : ℕ) (χ : (ZMod N)ˣ →* ℂˣ) (n : ℕ) : ℂ :=
  -((1 : ℂ) / 2) *
    ∑ t ∈ (Finset.Icc (-4 * (n : ℤ)) (4 * (n : ℤ))).filter (fun t ↦ t ^ 2 < 4 * (n : ℤ)),
      (dickson 2 (n : ℂ) (k - 2)).eval (t : ℂ) *
        ∑ f ∈ (4 * n - t.natAbs ^ 2).divisors.filter (fun f ↦ f ^ 2 ∣ 4 * n - t.natAbs ^ 2),
          (eichlerSelbergWeightedClassNum ((4 * n - t.natAbs ^ 2) / f ^ 2) : ℂ) *
            eichlerSelbergMu N χ t f n

/-- Character evaluation $\tilde{\chi}(y_{c, d, n})$ on the hyperbolic cusp modulus
$L = \mathrm{lcm}(c, N/c)$, returning $0$ unless $\chi$ factors modulo $L$. -/
noncomputable def eichlerSelbergHyperbolicChar (N c d n : ℕ) (χ : (ZMod N)ˣ →* ℂˣ) : ℂ :=
  by
    classical
    exact if h : c ∣ N then
      if ∀ u : (ZMod N)ˣ,
          ZMod.unitsMap (Nat.lcm_dvd h (Nat.div_dvd_of_dvd h)) u = 1 → χ u = 1 then
        if hex : ∃ y : ZMod N,
            (y.val : ℤ) ≡ (d : ℤ) [ZMOD (c : ℤ)] ∧
            (y.val : ℤ) ≡ ((n / d : ℕ) : ℤ) [ZMOD ((N / c : ℕ) : ℤ)] then
          extendDirichletChar N χ hex.choose
        else 0
      else 0
    else 0

@[simp, grind =]
theorem eichlerSelbergHyperbolicChar_one_left (χ : (ZMod 1)ˣ →* ℂˣ) (c d n : ℕ) (hc : c ∣ 1) :
    eichlerSelbergHyperbolicChar 1 c d n χ = 1 := by
  classical
  obtain rfl : c = 1 := Nat.dvd_one.mp hc
  have h1 : (1 : ℕ) ∣ 1 := dvd_rfl
  have h2 : ∀ u : (ZMod 1)ˣ,
      ZMod.unitsMap (Nat.lcm_dvd h1 (Nat.div_dvd_of_dvd h1)) u = 1 → χ u = 1 := fun u _ ↦ by
    rw [Subsingleton.elim u 1, map_one]
  have h3 : ∃ y : ZMod 1,
      (y.val : ℤ) ≡ (d : ℤ) [ZMOD ((1 : ℕ) : ℤ)] ∧
      (y.val : ℤ) ≡ ((n / d : ℕ) : ℤ) [ZMOD ((1 / 1 : ℕ) : ℤ)] :=
    ⟨0, Int.modEq_one, by rw [show ((1 / 1 : ℕ) : ℤ) = 1 from by norm_num]; exact Int.modEq_one⟩
  rw [eichlerSelbergHyperbolicChar, dite_eq_left h1, ite_eq_left h2, dite_eq_left h3]
  exact extendDirichletChar_one_left χ _

/-- Eichler--Selberg hyperbolic/cuspidal orbital term $A_3(N, k, \chi; n)$. -/
noncomputable def eichlerSelbergHyperbolicTerm (N k : ℕ) (χ : (ZMod N)ˣ →* ℂˣ) (n : ℕ) : ℂ :=
  -((1 : ℂ) / 2) *
    ∑ d ∈ n.divisors, (((min d (n / d) : ℕ) : ℂ) ^ (k - 1)) *
      ∑ c ∈ N.divisors.filter
          (fun c ↦ (Nat.gcd c (N / c) : ℤ) ∣ ((n / d : ℕ) : ℤ) - (d : ℤ)),
        ((Nat.totient (Nat.gcd c (N / c)) : ℕ) : ℂ) * eichlerSelbergHyperbolicChar N c d n χ

/-- Weight-$2$ Eisenstein trace correction $A_4(N, k, \chi; n)$. -/
noncomputable def eichlerSelbergWeightTwoCorr (N k : ℕ) (χ : (ZMod N)ˣ →* ℂˣ) (n : ℕ) : ℂ :=
  by
    classical
    exact if k = 2 ∧ χ = 1 then
        (((n.divisors.filter (fun d ↦ (n / d).Coprime N)).sum id : ℕ) : ℂ)
      else 0

/-- Complete Hijikata--Cohen--Oesterlé Eichler--Selberg trace formula right-hand side
$A_1 + A_2 + A_3 + A_4$. -/
noncomputable def eichlerSelbergTraceRHS (N k : ℕ) (χ : (ZMod N)ˣ →* ℂˣ) (n : ℕ) : ℂ :=
  eichlerSelbergScalarTerm N k χ n + eichlerSelbergEllipticTerm N k χ n +
    eichlerSelbergHyperbolicTerm N k χ n + eichlerSelbergWeightTwoCorr N k χ n

private lemma sum_Icc_filter_sq_le_eq_filter_sq_lt_add (k : ℕ) (hk : Even k) (hk4 : 4 ≤ k)
    (n : ℕ) [NeZero n] :
    -(∑ t ∈ (Finset.Icc (-4 * (n : ℤ)) (4 * (n : ℤ))).filter (fun t ↦ t ^ 2 ≤ 4 * (n : ℤ)),
        (TauCeti.hurwitzClassNumber (4 * (n : ℤ) - t ^ 2).toNat : ℂ) *
          (dickson 2 (n : ℂ) (k - 2)).eval (t : ℂ)) / 2 =
      eichlerSelbergScalarTerm 1 k 1 n + eichlerSelbergEllipticTerm 1 k 1 n := by
  classical
  have hS_lt : ∀ t ∈ (Finset.Icc (-4 * (n : ℤ)) (4 * (n : ℤ))).filter (· ^ 2 < 4 * (n : ℤ)),
      (TauCeti.hurwitzClassNumber (4 * (n : ℤ) - t ^ 2).toNat : ℂ) =
        ∑ f ∈ (4 * n - t.natAbs ^ 2).divisors.filter (fun f ↦ f ^ 2 ∣ 4 * n - t.natAbs ^ 2),
          (eichlerSelbergWeightedClassNum ((4 * n - t.natAbs ^ 2) / f ^ 2) : ℂ) *
            eichlerSelbergMu 1 1 t f n := fun t ht ↦ by
    have hlt := (Finset.mem_filter.mp ht).2
    have hsq : (t.natAbs : ℤ) ^ 2 = t ^ 2 := Int.natAbs_sq t
    have hlt_nat : t.natAbs ^ 2 < 4 * n := by exact_mod_cast hsq.symm ▸ hlt
    have htoNat : (4 * (n : ℤ) - t ^ 2).toNat = 4 * n - t.natAbs ^ 2 := by
      apply Int.ofNat.inj
      change ((4 * (n : ℤ) - t ^ 2).toNat : ℤ) = ((4 * n - t.natAbs ^ 2 : ℕ) : ℤ)
      rw [Int.toNat_of_nonneg (by linarith), Nat.cast_sub hlt_nat.le]
      push_cast; rw [sq_abs]
    rw [htoNat]
    have hH := congrArg (Rat.cast (K := ℂ))
      (TauCeti.hurwitzClassNumber_eq_sum_card_primitiveReducedForms
        (Nat.sub_ne_zero_of_lt hlt_nat))
    push_cast at hH
    rw [hH]
    exact Finset.sum_congr rfl fun f _ ↦ by simp [eichlerSelbergWeightedClassNum]
  have hell : eichlerSelbergEllipticTerm 1 k 1 n =
      -(∑ t ∈ (Finset.Icc (-4 * (n : ℤ)) (4 * (n : ℤ))).filter (· ^ 2 < 4 * (n : ℤ)),
          (TauCeti.hurwitzClassNumber (4 * (n : ℤ) - t ^ 2).toNat : ℂ) *
            (dickson 2 (n : ℂ) (k - 2)).eval (t : ℂ)) / 2 := by
    rw [eichlerSelbergEllipticTerm]
    have hsum : ∑ t ∈ (Finset.Icc (-4 * (n : ℤ)) (4 * (n : ℤ))).filter (· ^ 2 < 4 * (n : ℤ)),
          (dickson 2 (n : ℂ) (k - 2)).eval (t : ℂ) *
            ∑ f ∈ (4 * n - t.natAbs ^ 2).divisors.filter
                (fun f ↦ f ^ 2 ∣ 4 * n - t.natAbs ^ 2),
              (eichlerSelbergWeightedClassNum ((4 * n - t.natAbs ^ 2) / f ^ 2) : ℂ) *
                eichlerSelbergMu 1 1 t f n =
        ∑ t ∈ (Finset.Icc (-4 * (n : ℤ)) (4 * (n : ℤ))).filter (· ^ 2 < 4 * (n : ℤ)),
          (TauCeti.hurwitzClassNumber (4 * (n : ℤ) - t ^ 2).toNat : ℂ) *
            (dickson 2 (n : ℂ) (k - 2)).eval (t : ℂ) :=
      Finset.sum_congr rfl fun t ht ↦ by rw [← hS_lt t ht, mul_comm]
    rw [hsum]; ring
  rw [hell]
  have hpart : (Finset.Icc (-4 * (n : ℤ)) (4 * (n : ℤ))).filter (· ^ 2 ≤ 4 * (n : ℤ)) =
      (Finset.Icc (-4 * (n : ℤ)) (4 * (n : ℤ))).filter (· ^ 2 < 4 * (n : ℤ)) ∪
        (Finset.Icc (-4 * (n : ℤ)) (4 * (n : ℤ))).filter (· ^ 2 = 4 * (n : ℤ)) := by
    ext t; simp only [Finset.mem_union, Finset.mem_filter]
    exact ⟨fun ⟨h1, h2⟩ ↦ h2.lt_or_eq.elim (fun h ↦ Or.inl ⟨h1, h⟩) (fun h ↦ Or.inr ⟨h1, h⟩),
      fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ ⟨h1, h2.le⟩) (fun ⟨h1, h2⟩ ↦ ⟨h1, h2.le⟩)⟩
  have hdisj : Disjoint
      ((Finset.Icc (-4 * (n : ℤ)) (4 * (n : ℤ))).filter (· ^ 2 < 4 * (n : ℤ)))
      ((Finset.Icc (-4 * (n : ℤ)) (4 * (n : ℤ))).filter (· ^ 2 = 4 * (n : ℤ))) := by
    rw [Finset.disjoint_filter]; intro t _ h1 h2; linarith
  rw [hpart, Finset.sum_union hdisj, eichlerSelbergScalarTerm]
  by_cases hsq : IsSquare n
  · rw [ite_eq_left hsq]; obtain ⟨m, rfl⟩ := hsq
    have hm0 : m ≠ 0 := by rintro rfl; exact NeZero.ne 0 rfl
    have hbd : (Finset.Icc (-4 * ((m * m : ℕ) : ℤ)) (4 * ((m * m : ℕ) : ℤ))).filter
        (fun t ↦ t ^ 2 = 4 * ((m * m : ℕ) : ℤ)) = {-(2 * (m : ℤ)), 2 * (m : ℤ)} := by
      ext t; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun ⟨_, ht⟩ ↦ ?_, fun h ↦ ?_⟩
      · have : (t - 2 * (m : ℤ)) * (t + 2 * (m : ℤ)) = 0 := by
          have : (t : ℤ) ^ 2 = (2 * (m : ℤ)) ^ 2 := by push_cast at ht; nlinarith
          linear_combination this
        rcases mul_eq_zero.mp this with h | h <;> [right; left] <;> omega
      · rcases h with rfl | rfl <;> refine ⟨⟨?_, ?_⟩, ?_⟩ <;> push_cast <;> nlinarith
    have hne : -(2 * (m : ℤ)) ≠ 2 * (m : ℤ) := by omega
    have hev : Even (k - 2) := (Nat.even_sub (by omega)).mpr (by simp [hk])
    have hk1 : ((k - 1 : ℕ) : ℂ) = (k : ℂ) - 1 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
    have hd_pos : (dickson 2 ((m * m : ℕ) : ℂ) (k - 2)).eval (2 * (m : ℂ)) =
        ((k : ℂ) - 1) * (m : ℂ) ^ (k - 2) := by
      rw [show ((m * m : ℕ) : ℂ) = (m : ℂ) ^ 2 by push_cast; ring, dickson_two_sq_eval_two_mul,
        show ((k - 2 : ℕ) : ℂ) + 1 = ((k - 1 : ℕ) : ℂ) by
          rw [Nat.cast_sub (by omega : 2 ≤ k), hk1]; push_cast; ring, hk1]
    have hd_neg : (dickson 2 ((m * m : ℕ) : ℂ) (k - 2)).eval (-(2 * (m : ℂ))) =
        ((k : ℂ) - 1) * (m : ℂ) ^ (k - 2) := by
      rw [dickson_eval_neg, hev.neg_one_pow, one_mul, hd_pos]
    rw [hbd, Finset.sum_pair hne, show 4 * ((m * m : ℕ) : ℤ) - (-(2 * (m : ℤ))) ^ 2 = 0 by
      push_cast; ring, show 4 * ((m * m : ℕ) : ℤ) - (2 * (m : ℤ)) ^ 2 = 0 by push_cast; ring,
      Int.toNat_zero, TauCeti.hurwitzClassNumber_zero, Nat.sqrt_eq, dedekindPsi_one,
      extendDirichletChar_one_left]
    simp only [Int.cast_neg, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Rat.cast_div,
      Rat.cast_neg, Rat.cast_one, Rat.cast_ofNat, hd_neg, hd_pos]; ring
  · rw [ite_eq_right hsq]
    have hbd : (Finset.Icc (-4 * (n : ℤ)) (4 * (n : ℤ))).filter
        (fun t ↦ t ^ 2 = 4 * (n : ℤ)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro t _ ht
      apply hsq
      have hsqt : t.natAbs ^ 2 = 4 * n := by exact_mod_cast (Int.natAbs_sq t).trans ht
      have hev : Even t.natAbs := by
        have h2 : 2 ∣ t.natAbs ^ 2 := ⟨2 * n, by omega⟩
        exact Nat.even_iff.mpr (Nat.mod_two_eq_zero_or_one t.natAbs |>.resolve_right fun h ↦ by
          have : t.natAbs ^ 2 % 2 = 1 := by rw [pow_two, Nat.mul_mod, h]
          omega)
      obtain ⟨m, hm⟩ := hev
      exact ⟨m, by nlinarith⟩
    rw [hbd, Finset.sum_empty, add_zero, zero_add]

/-- **Level-one specialization of the Eichler--Selberg trace formula**: at level $N = 1$, trivial
character $\chi = 1$, even weight $k \ge 4$, and any $n \ge 1$, `eichlerSelbergTraceRHS 1 k 1 n`
simplifies identically to Popa--Zagier's class-number sum. -/
theorem eichlerSelbergTraceRHS_levelOne {k : ℕ} (hk : Even k) (hk4 : 4 ≤ k) (n : ℕ) [NeZero n] :
    eichlerSelbergTraceRHS 1 k 1 n =
      -(∑ t ∈ (Finset.Icc (-4 * (n : ℤ)) (4 * (n : ℤ))).filter (fun t ↦ t ^ 2 ≤ 4 * (n : ℤ)),
          (TauCeti.hurwitzClassNumber (4 * (n : ℤ) - t ^ 2).toNat : ℂ) *
            (dickson 2 (n : ℂ) (k - 2)).eval (t : ℂ)) / 2 -
        (∑ p ∈ n.divisorsAntidiagonal, ((min p.1 p.2 : ℕ) : ℂ) ^ (k - 1)) / 2 := by
  have h12 := (sum_Icc_filter_sq_le_eq_filter_sq_lt_add k hk hk4 n).symm
  have hc1 : ∀ d ∈ n.divisors,
      ∑ c ∈ (1 : ℕ).divisors.filter
          (fun c ↦ (Nat.gcd c (1 / c) : ℤ) ∣ ((n / d : ℕ) : ℤ) - (d : ℤ)),
        ((Nat.totient (Nat.gcd c (1 / c)) : ℕ) : ℂ) *
          eichlerSelbergHyperbolicChar 1 c d n 1 = 1 := fun d _ ↦ by
    have hfil : (1 : ℕ).divisors.filter
        (fun c ↦ (Nat.gcd c (1 / c) : ℤ) ∣ ((n / d : ℕ) : ℤ) - (d : ℤ)) = {1} := by
      ext c
      simp only [Nat.divisors_one, Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by simp [h]⟩⟩
    rw [hfil, Finset.sum_singleton]
    have hgcd : Nat.gcd 1 (1 / 1) = 1 := rfl
    rw [hgcd, Nat.totient_one, Nat.cast_one, one_mul]
    exact eichlerSelbergHyperbolicChar_one_left 1 1 d n dvd_rfl
  have h3 : eichlerSelbergHyperbolicTerm 1 k 1 n =
      -(∑ p ∈ n.divisorsAntidiagonal, ((min p.1 p.2 : ℕ) : ℂ) ^ (k - 1)) / 2 := by
    rw [eichlerSelbergHyperbolicTerm]
    have hsum_d : ∑ d ∈ n.divisors, (((min d (n / d) : ℕ) : ℂ) ^ (k - 1)) *
          ∑ c ∈ (1 : ℕ).divisors.filter
              (fun c ↦ (Nat.gcd c (1 / c) : ℤ) ∣ ((n / d : ℕ) : ℤ) - (d : ℤ)),
            ((Nat.totient (Nat.gcd c (1 / c)) : ℕ) : ℂ) *
              eichlerSelbergHyperbolicChar 1 c d n 1 =
        ∑ p ∈ n.divisorsAntidiagonal, ((min p.1 p.2 : ℕ) : ℂ) ^ (k - 1) := by
      trans ∑ d ∈ n.divisors, ((min d (n / d) : ℕ) : ℂ) ^ (k - 1)
      · refine Finset.sum_congr rfl fun d hd ↦ ?_; rw [hc1 d hd, mul_one]
      · exact (Nat.sum_divisorsAntidiagonal
          (f := fun d e ↦ ((min d e : ℕ) : ℂ) ^ (k - 1))).symm
    rw [hsum_d]; ring
  have h4 : eichlerSelbergWeightTwoCorr 1 k 1 n = 0 := by
    rw [eichlerSelbergWeightTwoCorr, ite_eq_right (by omega)]
  rw [eichlerSelbergTraceRHS, ← h12, h3, h4]
  ring

/-- **Eichler--Selberg trace formula at level one**: for even weight $k \ge 4$ and $n \ge 1$,
$\mathrm{Tr}(T_n \mid S_k(\mathrm{SL}_2(\mathbb{Z})))$ equals
`eichlerSelbergTraceRHS 1 k 1 n`. -/
theorem trace_heckeTCuspLevelOne_eq_eichlerSelbergTraceRHS {k : ℕ} (hk : Even k) (hk4 : 4 ≤ k)
    (n : ℕ) [NeZero n] :
    LinearMap.trace ℂ _ (TauCeti.heckeTCuspLevelOne (k : ℤ) n) =
      eichlerSelbergTraceRHS 1 k 1 n := by
  let w := k - 2
  have hk_eq : (k : ℤ) = (w : ℤ) + 2 := by omega
  have hw : Even w := (Nat.even_sub (by omega)).mpr (by simp [hk])
  have hw0 : w ≠ 0 := by omega
  have htr := TauCeti.trace_heckeTCuspLevelOne_eq_neg_hurwitzClassNumber_sub_min hk_eq hw hw0 n
  have hw1 : w + 1 = k - 1 := by omega
  rw [hw1] at htr
  exact htr.trans (eichlerSelbergTraceRHS_levelOne hk hk4 n).symm

/-- **Odd-parity vanishing of Nebentypus cusp spaces**: whenever $\chi(-1) \neq (-1)^k$,
$S_k(\Gamma_0(N), \chi) = \{0\}$ for all $N \in \mathbb{N}$ and $k \in \mathbb{Z}$. -/
theorem cuspFormCharSpace_eq_bot_of_chi_neg_one_ne {N : ℕ} {k : ℤ}
    {χ : (ZMod N)ˣ →* ℂˣ} (hpar : χ (-1) ≠ (-1 : ℂˣ) ^ k) :
    cuspFormCharSpace (N := N) k χ = ⊥ := by
  rw [eq_bot_iff]
  intro f hf
  rw [Submodule.mem_bot]
  have hneg_mem : (-1 : SL(2, ℤ)) ∈ Gamma0 N := by rw [mem_Gamma0_iff_dvd]; simp
  have hunit : (Gamma0Map N).toHomUnits ⟨-1, hneg_mem⟩ = -1 := by
    ext; simp [Gamma0Map_apply]
  have h1 := (mem_cuspFormCharSpace_iff_nebentypus k χ f).mp hf ⟨-1, hneg_mem⟩
  rw [hunit] at h1
  have h2 : (⇑f) ∣[k] mapGL ℝ (-1 : SL(2, ℤ)) = (-1 : ℂ) ^ k • ⇑f := by
    change (⇑f) ∣[k] ((-1 : SL(2, ℤ))) = (-1 : ℂ) ^ k • ⇑f
    rw [TauCeti.ModularForm.SL_slash_neg, SlashAction.slash_one]
  have hdiff : ((χ (-1) : ℂ) - (-1 : ℂ) ^ k) • (⇑f : ℍ → ℂ) = 0 := by
    rw [sub_smul, ← h1, h2, sub_self]
  have hne : (χ (-1) : ℂ) - (-1 : ℂ) ^ k ≠ 0 := sub_ne_zero.mpr fun heq ↦ hpar <| Units.ext <| by
    simpa only [Units.val_zpow_eq_zpow_val, Units.val_neg, Units.val_one] using heq
  exact CuspForm.ext (congr_fun (smul_eq_zero.mp hdiff |>.resolve_left hne))

/-- Whenever $\chi(-1) \neq (-1)^k$, the trace of every endomorphism of $S_k(\Gamma_0(N), \chi)$
vanishes identically. -/
theorem trace_cuspFormCharSpace_eq_zero_of_chi_neg_one_ne {N : ℕ} {k : ℤ}
    {χ : (ZMod N)ˣ →* ℂˣ} (hpar : χ (-1) ≠ (-1 : ℂˣ) ^ k)
    (T : Module.End ℂ (cuspFormCharSpace (N := N) k χ)) :
    LinearMap.trace ℂ _ T = 0 := by
  have : Subsingleton (cuspFormCharSpace (N := N) k χ) := by
    rw [cuspFormCharSpace_eq_bot_of_chi_neg_one_ne hpar]
    infer_instance
  rw [Subsingleton.elim T 0, map_zero]

/-! ### 5. Base-Case Witnesses and Sharpness -/

/-- Base-case witness: at level $N = 1$, weight $k = 12$, $n = 2$,
`eichlerSelbergTraceRHS 1 12 1 2 = -24 = τ(2)`. -/
theorem eichlerSelbergTraceRHS_levelOne_twelve_two :
    eichlerSelbergTraceRHS 1 12 1 2 = (-24 : ℂ) := by
  rw [← trace_heckeTCuspLevelOne_eq_eichlerSelbergTraceRHS (by decide) (by omega) 2]
  exact TauCeti.trace_heckeTCuspLevelOne_twelve_two

/-- Base-case witness: at level $N = 1$, weight $k = 4$, $n = 1$,
`eichlerSelbergTraceRHS 1 4 1 1 = 0 = dim S₄(SL₂(ℤ))`. -/
theorem eichlerSelbergTraceRHS_levelOne_four_one :
    eichlerSelbergTraceRHS 1 4 1 1 = 0 := by
  rw [← trace_heckeTCuspLevelOne_eq_eichlerSelbergTraceRHS (by decide) (by omega) 1,
    TauCeti.heckeTCuspLevelOne_one]
  change LinearMap.trace ℂ (CuspForm 𝒮ℒ ((4 : ℕ) : ℤ)) LinearMap.id = 0
  rw [LinearMap.trace_id, CuspForm.dimension_level_one 4 (by decide)]
  norm_num

/-- Parity-vanishing witness: at level $N = 3$, even weight $k = 4$, and the quadratic
character $\chi(-1) = -1$, $S_4(\Gamma_0(3), \chi) = \bot$. -/
theorem cuspFormCharSpace_three_four_oddChar_eq_bot :
    let χ₀ : (ZMod 3)ˣ →* ℤˣ :=
      { toFun := fun u ↦ if u = 1 then 1 else -1
        map_one' := by decide
        map_mul' := by decide }
    let χ : (ZMod 3)ˣ →* ℂˣ := (Units.map (Int.castRingHom ℂ).toMonoidHom).comp χ₀
    cuspFormCharSpace (N := 3) 4 χ = ⊥ := by
  intro χ₀ χ
  refine cuspFormCharSpace_eq_bot_of_chi_neg_one_ne ?_
  intro h
  have hval := congrArg Units.val h
  have hne : (-1 : (ZMod 3)ˣ) ≠ 1 := by decide
  change ((Int.castRingHom ℂ) (if (-1 : (ZMod 3)ˣ) = 1 then (1 : ℤˣ) else -1 : ℤˣ) : ℂ) =
    (-1 : ℂ) ^ (4 : ℤ) at hval
  rw [ite_eq_right hne] at hval
  norm_num at hval

end EichlerSelberg

end ModularForm
