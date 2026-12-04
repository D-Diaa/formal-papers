module

public import PaperLib.AlgebraicGeometry.Cohomology.CastelnuovoMumford
public import PaperLib.AlgebraicGeometry.Modules.Coherent.Basic
public import PaperLib.AlgebraicGeometry.Modules.Coherent.Oka
public import PaperLib.AlgebraicGeometry.Modules.Coherent.WeakSerre
public import PaperLib.AlgebraicGeometry.ProjectiveEmbeddings.VeryAmple
public import TauCeti.AlgebraicGeometry.Cohomology.ClosedImmersion.Linear
public import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence
public import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.HigherCohomology
public import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.Vanishing
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.TensorProduct
public import TauCeti.AlgebraicGeometry.VectorBundle.ProjectionFormula

import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed
import TauCeti.AlgebraicGeometry.Cohomology.Affine
import TauCeti.AlgebraicGeometry.Cohomology.Biproduct
import TauCeti.AlgebraicGeometry.Modules.Biprod
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.FiniteType
import TauCeti.AlgebraicGeometry.Modules.Sections
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ClosedImmersion
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Quasicoherent

/-!
# Projective Cohomology, Serre's Theorem A, Coherent Finiteness, and Serre Vanishing

This module establishes (under standard Lean axioms) projective sheaf-cohomology foundations over an
arbitrary
field `K`:

1. **Serre's Theorem A on projective space** (`serre_thmA_projSym`): every quasi-coherent
   finite-type `𝒪_P`-module `F` on `P = Proj (Sym_K (Fin (N + 1) → K))` admits a finite global
   surjection `finSum 𝒪(-k) r ↠ F` for all sufficiently large `k : ℕ`.
2. **Coherent finiteness** (`finiteDimensional_cohomology_projSym_of_isCoherent`,
   `finiteDimensional_cohomology_of_isProjectiveOver`): every coherent sheaf `F` on a projective
   `K`-scheme `X` has finite-dimensional cohomology `H^q(X, F)` over `K` in every degree `q`.
3. **Serre vanishing** (`serre_vanishing_projSym_of_isCoherent`,
   `serre_vanishing_of_isVeryAmpleOver`): for every coherent sheaf `F` on a projective `K`-scheme
   `X` and every very ample invertible sheaf `L` over `K`, `H^q(X, F ⊗ L^{⊗ m}) = 0` for all
   sufficiently large `m : ℤ` and all `q > 0`.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite TopologicalSpace Module
open AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules (Cohomology cohomologyFunctor)
open scoped TensorProduct ZeroObject

universe u

namespace AlgebraicGeometry.K3Projective

/-! ### 1. Finite Direct Sums via Binary Biproducts -/

section FinSum

variable {X : Scheme.{u}}

/-- `r`-fold finite direct sum `L^{⊕ r}` in `X.Modules`, built recursively via binary biproducts.
-/
def finSum (L : X.Modules) : ℕ → X.Modules
  | 0 => 0
  | r + 1 => finSum L r ⊞ L

@[simp]
lemma finSum_zero (L : X.Modules) : finSum L 0 = 0 := by rfl

@[simp]
lemma finSum_succ (L : X.Modules) (r : ℕ) : finSum L (r + 1) = (finSum L r ⊞ L) := by rfl

/-- Canonical inclusion of the `q`-th summand `L ⟶ finSum L r`. -/
def finSum.ι (L : X.Modules) : {r : ℕ} → Fin r → (L ⟶ finSum L r)
  | 0, q => Fin.elim0 q
  | _ + 1, q => Fin.lastCases biprod.inr (fun q' ↦ finSum.ι L q' ≫ biprod.inl) q

/-- Universal copairing `finSum L r ⟶ F` from a family `Fin r → (L ⟶ F)`. -/
def finSum.desc {L F : X.Modules} : {r : ℕ} → (Fin r → (L ⟶ F)) → (finSum L r ⟶ F)
  | 0, _ => 0
  | _ + 1, g => biprod.desc (finSum.desc fun q ↦ g q.castSucc) (g (Fin.last _))

@[simp]
lemma finSum.ι_desc {L F : X.Modules} :
    ∀ {r : ℕ} (g : Fin r → (L ⟶ F)) (q : Fin r), finSum.ι L q ≫ finSum.desc g = g q
  | 0, _, q => Fin.elim0 q
  | n + 1, g, q =>
    Fin.lastCases
      (by
        change Fin.lastCases (motive := fun _ ↦ L ⟶ finSum L n ⊞ L)
            biprod.inr (fun q' ↦ finSum.ι L q' ≫ biprod.inl) (Fin.last n) ≫
          biprod.desc (finSum.desc fun q ↦ g q.castSucc) (g (Fin.last n)) = g (Fin.last n)
        rw [Fin.lastCases_last, biprod.inr_desc])
      (fun q' ↦ by
        change Fin.lastCases (motive := fun _ ↦ L ⟶ finSum L n ⊞ L)
            biprod.inr (fun q'' ↦ finSum.ι L q'' ≫ biprod.inl) q'.castSucc ≫
          biprod.desc (finSum.desc fun q ↦ g q.castSucc) (g (Fin.last n)) = g q'.castSucc
        rw [Fin.lastCases_castSucc, Category.assoc, biprod.inl_desc, finSum.ι_desc])
      q

lemma isQuasicoherent_finSum (L : X.Modules) [L.IsQuasicoherent] :
    ∀ r : ℕ, (finSum L r).IsQuasicoherent := by
  intro r
  induction r with
  | zero => exact (inferInstance : (0 : X.Modules).IsCoherent).toIsQuasicoherent
  | succ r ih => exact inferInstanceAs ((finSum L r ⊞ L).IsQuasicoherent)

lemma isCoherent_finSum (L : X.Modules) [L.IsCoherent] :
    ∀ r : ℕ, (finSum L r).IsCoherent := by
  intro r
  induction r with
  | zero => exact inferInstanceAs ((0 : X.Modules).IsCoherent)
  | succ r ih => exact inferInstanceAs ((finSum L r ⊞ L).IsCoherent)

/-- Cohomology of a binary biproduct splits `K`-linearly as a product. -/
def cohomologyBiprodLinearEquiv {K : Type u} [Field K] [X.Over (Spec (.of K))]
    (A B : X.Modules) (q : ℕ) :
    Cohomology (A ⊞ B) q ≃ₗ[K] Cohomology A q × Cohomology B q :=
  Scheme.Modules.cohomologyBiprodLinearEquiv K A B q

lemma subsingleton_cohomology_zero_obj {K : Type u} [Field K] [X.Over (Spec (.of K))]
    (q : ℕ) : Subsingleton (Cohomology (0 : X.Modules) q) := by
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  have h := congrArg (fun φ ↦ Scheme.Modules.cohomologyMapBaseLinear K X φ q x)
    (Subsingleton.elim (𝟙 (0 : X.Modules)) 0)
  simpa only [Scheme.Modules.cohomologyMapBaseLinear_id,
    Scheme.Modules.cohomologyMapBaseLinear_zero, LinearMap.id_apply, LinearMap.zero_apply] using h

lemma finiteDimensional_cohomology_finSum {K : Type u} [Field K] [X.Over (Spec (.of K))]
    (L : X.Modules) (q : ℕ) [FiniteDimensional K (Cohomology L q)] :
    ∀ r : ℕ, FiniteDimensional K (Cohomology (finSum L r) q) := by
  intro r
  induction r with
  | zero =>
    have := subsingleton_cohomology_zero_obj (K := K) (X := X) q
    exact inferInstanceAs (FiniteDimensional K (Cohomology (0 : X.Modules) q))
  | succ r ih =>
    exact Module.Finite.equiv
      (Scheme.Modules.cohomologyBiprodLinearEquiv K (finSum L r) L q).symm

lemma subsingleton_cohomology_finSum {K : Type u} [Field K] [X.Over (Spec (.of K))]
    (L : X.Modules) (q : ℕ) [Subsingleton (Cohomology L q)] :
    ∀ r : ℕ, Subsingleton (Cohomology (finSum L r) q) := by
  intro r
  induction r with
  | zero => exact subsingleton_cohomology_zero_obj (K := K) (X := X) q
  | succ r ih =>
    exact (Scheme.Modules.cohomologyBiprodLinearEquiv K (finSum L r) L q).toEquiv.subsingleton

private lemma monoidalPreadditive_modules (X : Scheme.{u}) : MonoidalPreadditive X.Modules :=
  TauCeti.monoidalPreadditive_of_isLeftAdjoint X.Modules

private lemma nonempty_zeroTensorIso (M : X.Modules) : Nonempty ((0 : X.Modules) ⊗ M ≅ 0) := by
  let _ : MonoidalPreadditive X.Modules := monoidalPreadditive_modules X
  refine ⟨{ hom := 0, inv := 0, hom_inv_id := ?_, inv_hom_id := Subsingleton.elim _ _ }⟩
  have h0 : (𝟙 (0 : X.Modules)) = 0 := Subsingleton.elim _ _
  have hid : 𝟙 ((0 : X.Modules) ⊗ M) = (0 : (0 : X.Modules) ⟶ 0) ▷ M := by
    rw [← h0, MonoidalCategory.id_whiskerRight]
  rw [Limits.comp_zero, hid, MonoidalPreadditive.zero_whiskerRight]

private lemma nonempty_biprodTensorIso (A B M : X.Modules) :
    Nonempty ((A ⊞ B) ⊗ M ≅ (A ⊗ M) ⊞ (B ⊗ M)) := by
  let _ : MonoidalPreadditive X.Modules := monoidalPreadditive_modules X
  refine ⟨{
    hom := biprod.lift (biprod.fst (X := A) (Y := B) ▷ M) (biprod.snd (X := A) (Y := B) ▷ M)
    inv := biprod.desc (biprod.inl (X := A) (Y := B) ▷ M) (biprod.inr (X := A) (Y := B) ▷ M)
    hom_inv_id := ?_
    inv_hom_id := ?_ }⟩
  · have htot : biprod.fst (X := A) (Y := B) ≫ biprod.inl +
        biprod.snd (X := A) (Y := B) ≫ biprod.inr = 𝟙 (A ⊞ B) := biprod.total
    have hcomp : biprod.lift (biprod.fst (X := A) (Y := B) ▷ M)
          (biprod.snd (X := A) (Y := B) ▷ M) ≫
        biprod.desc (biprod.inl (X := A) (Y := B) ▷ M) (biprod.inr (X := A) (Y := B) ▷ M) =
        (biprod.fst (X := A) (Y := B) ▷ M) ≫ (biprod.inl (X := A) (Y := B) ▷ M) +
          (biprod.snd (X := A) (Y := B) ▷ M) ≫ (biprod.inr (X := A) (Y := B) ▷ M) := by
      rw [← Category.comp_id (biprod.lift _ _), ← biprod.total (X := A ⊗ M) (Y := B ⊗ M)]
      simp only [Preadditive.comp_add, Preadditive.add_comp, Category.assoc,
        biprod.lift_fst_assoc, biprod.lift_snd_assoc, biprod.inl_desc, biprod.inr_desc]
    rw [hcomp, ← MonoidalCategory.comp_whiskerRight, ← MonoidalCategory.comp_whiskerRight,
      ← MonoidalPreadditive.add_whiskerRight, htot, MonoidalCategory.id_whiskerRight]
  · apply biprod.hom_ext'
    · apply biprod.hom_ext
      · simp only [Category.assoc, biprod.inl_desc_assoc, biprod.lift_fst,
          ← MonoidalCategory.comp_whiskerRight, biprod.inl_fst, MonoidalCategory.id_whiskerRight,
          Category.comp_id]
      · simp only [Category.assoc, biprod.inl_desc_assoc, biprod.lift_snd,
          ← MonoidalCategory.comp_whiskerRight, biprod.inl_snd,
          MonoidalPreadditive.zero_whiskerRight, Category.id_comp]
    · apply biprod.hom_ext
      · simp only [Category.assoc, biprod.inr_desc_assoc, biprod.lift_fst,
          ← MonoidalCategory.comp_whiskerRight, biprod.inr_fst,
          MonoidalPreadditive.zero_whiskerRight, Category.id_comp]
      · simp only [Category.assoc, biprod.inr_desc_assoc, biprod.lift_snd,
          ← MonoidalCategory.comp_whiskerRight, biprod.inr_snd, MonoidalCategory.id_whiskerRight,
          Category.comp_id]

private lemma nonempty_finSumTensorIso (L M : X.Modules) :
    ∀ r : ℕ, Nonempty (finSum L r ⊗ M ≅ finSum (L ⊗ M) r)
  | 0 => nonempty_zeroTensorIso M
  | r + 1 =>
    let ⟨e₁⟩ := nonempty_biprodTensorIso (finSum L r) L M
    let ⟨e₂⟩ := nonempty_finSumTensorIso L M r
    ⟨e₁ ≪≫ biprod.mapIso e₂ (Iso.refl _)⟩

private lemma nonempty_finSumMapIso {L₁ L₂ : X.Modules} (he : Nonempty (L₁ ≅ L₂)) :
    ∀ r : ℕ, Nonempty (finSum L₁ r ≅ finSum L₂ r)
  | 0 => ⟨Iso.refl 0⟩
  | r + 1 =>
    let ⟨e⟩ := he
    let ⟨er⟩ := nonempty_finSumMapIso he r
    ⟨biprod.mapIso er e⟩

end FinSum

/-! ### 2. Standard Charts, Twisting Identities, and Serre's Theorem A on `Proj (Sym_K K^{N+1})` -/

section ProjSymCharts

/-- Homogeneous submodule grading of `Sym_K (Fin (N + 1) → K)`. -/
abbrev symHom (K : Type u) [Field K] (N : ℕ) :=
  TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin (N + 1) → K)

/-- Coordinate model `Proj (Sym_K (Fin (N + 1) → K))` of projective `N`-space over `K`. -/
abbrev projSym (K : Type u) [Field K] (N : ℕ) : Scheme.{u} :=
  Proj (symHom K N)

/-- `i`-th standard homogeneous coordinate generator of `Sym_K (Fin (N + 1) → K)`. -/
def stdCoord (K : Type u) [Field K] (N : ℕ) (i : Fin (N + 1)) :
    SymmetricAlgebra K (Fin (N + 1) → K) :=
  SymmetricAlgebra.ι K (Fin (N + 1) → K) (Pi.basisFun K (Fin (N + 1)) i)

lemma stdCoord_def (K : Type u) [Field K] (N : ℕ) (i : Fin (N + 1)) :
    stdCoord K N i = SymmetricAlgebra.ι K (Fin (N + 1) → K) (Pi.basisFun K (Fin (N + 1)) i) := by
  rfl

lemma stdCoord_mem (K : Type u) [Field K] (N : ℕ) (i : Fin (N + 1)) :
    stdCoord K N i ∈ symHom K N 1 :=
  TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule K (Fin (N + 1) → K)
    (Pi.basisFun K (Fin (N + 1)) i)

/-- Standard `i`-th affine open chart `D_+(x_i)` of `projSym K N`. -/
abbrev stdOpen (K : Type u) [Field K] (N : ℕ) (i : Fin (N + 1)) :
    (projSym K N).Opens :=
  Proj.basicOpen (symHom K N) (stdCoord K N i)

lemma stdOpen_def (K : Type u) [Field K] (N : ℕ) (i : Fin (N + 1)) :
    stdOpen K N i = Proj.basicOpen (symHom K N) (stdCoord K N i) := by
  rfl

lemma isAffineOpen_stdOpen (K : Type u) [Field K] (N : ℕ) (i : Fin (N + 1)) :
    IsAffineOpen (stdOpen K N i) :=
  Proj.isAffineOpen_basicOpen (symHom K N) (stdCoord K N i) (stdCoord_mem K N i) one_pos

lemma iSup_stdOpen_eq_top (K : Type u) [Field K] (N : ℕ) :
    ⨆ i : Fin (N + 1), stdOpen K N i = ⊤ :=
  TauCeti.SymmetricAlgebra.iSup_basicOpen_ι_eq_top K (Fin (N + 1) → K)
    (Pi.basisFun K (Fin (N + 1))) (Pi.basisFun K (Fin (N + 1))).span_eq

/-- Standard chart ratio `x_i / x_j ∈ Γ(projSym K N, D_+(x_j))`. -/
private def chartRatio (K : Type u) [Field K] (N : ℕ) (i j : Fin (N + 1)) :
    Γ(projSym K N, stdOpen K N j) :=
  Proj.awayToSection (symHom K N) (stdCoord K N j)
    (HomogeneousLocalization.Away.mk (symHom K N) (stdCoord_mem K N j) 1
      (stdCoord K N i) (by simpa only [one_smul] using stdCoord_mem K N i))

private def chartGen (K : Type u) [Field K] (N : ℕ) (k : ℤ) (i : Fin (N + 1)) :
    Γ(Proj.twistingSheaf (symHom K N) k, stdOpen K N i) :=
  Proj.twistingSheaf.chartGenerator k (stdCoord K N i) (stdCoord_mem K N i)
    (stdOpen K N i) le_rfl

end ProjSymCharts

section SerreTheoremA

variable {K : Type u} [Field K] {N : ℕ}

private lemma chartRatio_val_apply (i j : Fin (N + 1)) (x : stdOpen K N j) :
    ((chartRatio K N i j).1 x).val =
      Localization.mk (stdCoord K N i) ⟨stdCoord K N j, x.2⟩ := by
  have h := Proj.val_awayToSection_mk_apply (stdCoord_mem K N j) 1
    (stdCoord K N i) (by simpa only [one_smul] using stdCoord_mem K N i) x
  simpa only [chartRatio, pow_one] using h

private lemma chartRatio_self (i : Fin (N + 1)) :
    chartRatio K N i i = 1 := by
  apply Subtype.ext
  funext x
  apply HomogeneousLocalization.val_injective
  have hx : stdCoord K N i ∉ x.1.asHomogeneousIdeal := x.2
  have h := chartRatio_val_apply (K := K) (N := N) i i ⟨x.1, hx⟩
  have h1 : ((1 : Γ(projSym K N, stdOpen K N i)).1 x).val = 1 := HomogeneousLocalization.val_one
  exact h.trans ((Localization.mk_self ⟨stdCoord K N i, hx⟩).trans h1.symm)

private lemma chartRatio_mul_on_inter (i j l : Fin (N + 1)) :
    (projSym K N).presheaf.map (homOfLE (inf_le_right : stdOpen K N j ⊓ stdOpen K N l ≤ _)).op
        (chartRatio K N i l) *
      (projSym K N).presheaf.map (homOfLE (inf_le_left : stdOpen K N j ⊓ stdOpen K N l ≤ _)).op
        (chartRatio K N l j) =
      (projSym K N).presheaf.map (homOfLE (inf_le_left : stdOpen K N j ⊓ stdOpen K N l ≤ _)).op
        (chartRatio K N i j) := by
  apply Subtype.ext
  funext x
  apply HomogeneousLocalization.val_injective
  have hxj : stdCoord K N j ∉ x.1.asHomogeneousIdeal := x.2.1
  have hxl : stdCoord K N l ∉ x.1.asHomogeneousIdeal := x.2.2
  have hval : (((projSym K N).presheaf.map
        (homOfLE (inf_le_right : stdOpen K N j ⊓ stdOpen K N l ≤ _)).op (chartRatio K N i l) *
      (projSym K N).presheaf.map
        (homOfLE (inf_le_left : stdOpen K N j ⊓ stdOpen K N l ≤ _)).op (chartRatio K N l j)).1
        x).val =
      ((chartRatio K N i l).1 ⟨x.1, hxl⟩).val * ((chartRatio K N l j).1 ⟨x.1, hxj⟩).val :=
    HomogeneousLocalization.val_mul _ _
  have hvalR : (((projSym K N).presheaf.map
        (homOfLE (inf_le_left : stdOpen K N j ⊓ stdOpen K N l ≤ _)).op (chartRatio K N i j)).1
        x).val = ((chartRatio K N i j).1 ⟨x.1, hxj⟩).val := rfl
  let x' : projSym K N := x.1
  have hl := chartRatio_val_apply (K := K) (N := N) i l ⟨x', hxl⟩
  have hj := chartRatio_val_apply (K := K) (N := N) l j ⟨x', hxj⟩
  have hij := chartRatio_val_apply (K := K) (N := N) i j ⟨x', hxj⟩
  refine hval.trans ((congrArg₂ (· * ·) hl hj).trans (Eq.trans ?_ (hij.symm.trans hvalR.symm)))
  rw [Localization.mk_mul]
  apply Localization.mk_eq_mk_iff.mpr
  apply Localization.r_of_eq
  change stdCoord K N j * (stdCoord K N i * stdCoord K N l) =
    stdCoord K N l * stdCoord K N j * stdCoord K N i
  ring

private lemma basicOpen_chartRatio (i j : Fin (N + 1)) :
    (projSym K N).basicOpen (chartRatio K N i j) = stdOpen K N j ⊓ stdOpen K N i := by
  rw [chartRatio, Proj.basicOpen_awayToSection_mk, Proj.basicOpen_mul]

private lemma chartRatio_pow_val_apply (l j : Fin (N + 1)) (x : stdOpen K N j) :
    ∀ k : ℕ, (((chartRatio K N l j).1 x) ^ k).val =
      Localization.mk (stdCoord K N l ^ k)
        ⟨stdCoord K N j ^ k, fun h ↦ x.2 (x.1.isPrime.mem_of_pow_mem k h)⟩ := by
  intro k
  induction k with
  | zero =>
    let _ := x.1.isPrime
    simp only [pow_zero, HomogeneousLocalization.val_one]
    exact (Localization.mk_self (1 : x.1.asHomogeneousIdeal.toIdeal.primeCompl)).symm
  | succ m ih =>
    rw [pow_succ, HomogeneousLocalization.val_mul, ih,
      chartRatio_val_apply l j x, Localization.mk_mul]
    apply Localization.mk_eq_mk_iff.mpr
    apply Localization.r_of_eq
    change (stdCoord K N j ^ (m + 1)) * (stdCoord K N l ^ m * stdCoord K N l) =
      (stdCoord K N j ^ m * stdCoord K N j) * stdCoord K N l ^ (m + 1)
    ring

private lemma res_chartGen_eq_pow_smul (k : ℕ) (j l : Fin (N + 1)) :
    (Proj.twistingSheaf (symHom K N) (k : ℤ)).presheaf.map
        (homOfLE (inf_le_right : stdOpen K N j ⊓ stdOpen K N l ≤ _)).op
        (chartGen K N (k : ℤ) l) =
      ((projSym K N).presheaf.map
          (homOfLE (inf_le_left : stdOpen K N j ⊓ stdOpen K N l ≤ _)).op
          (chartRatio K N l j)) ^ k •
        (Proj.twistingSheaf (symHom K N) (k : ℤ)).presheaf.map
          (homOfLE (inf_le_left : stdOpen K N j ⊓ stdOpen K N l ≤ _)).op
          (chartGen K N (k : ℤ) j) := by
  refine Proj.twistingSheaf.ext fun x ↦ Eq.trans ?_ (Proj.twistingSheaf.smul_apply _ _ x).symm
  let _ := x.1.isPrime
  have hL : ((Proj.twistingSheaf (symHom K N) (k : ℤ)).presheaf.map
      (homOfLE (inf_le_right : stdOpen K N j ⊓ stdOpen K N l ≤ _)).op
      (chartGen K N (k : ℤ) l)).1 x =
      Localization.mk (stdCoord K N l ^ (k : ℤ).toNat)
        ⟨stdCoord K N l ^ (-(k : ℤ)).toNat,
          fun h ↦ x.2.2 (x.1.isPrime.mem_of_pow_mem _ h)⟩ := by
    dsimp only [chartGen]
    erw [Proj.twistingSheaf.res_chartGenerator, Proj.twistingSheaf.chartGenerator_apply]
  have hR : ((Proj.twistingSheaf (symHom K N) (k : ℤ)).presheaf.map
      (homOfLE (inf_le_left : stdOpen K N j ⊓ stdOpen K N l ≤ _)).op
      (chartGen K N (k : ℤ) j)).1 x =
      Localization.mk (stdCoord K N j ^ (k : ℤ).toNat)
        ⟨stdCoord K N j ^ (-(k : ℤ)).toNat,
          fun h ↦ x.2.1 (x.1.isPrime.mem_of_pow_mem _ h)⟩ := by
    dsimp only [chartGen]
    erw [Proj.twistingSheaf.res_chartGenerator, Proj.twistingSheaf.chartGenerator_apply]
  have hpow : ((((projSym K N).presheaf.map
      (homOfLE (inf_le_left : stdOpen K N j ⊓ stdOpen K N l ≤ _)).op
      (chartRatio K N l j)) ^ k).1 x).val =
      Localization.mk (stdCoord K N l ^ k)
        ⟨stdCoord K N j ^ k, fun h ↦ x.2.1 (x.1.isPrime.mem_of_pow_mem k h)⟩ :=
    chartRatio_pow_val_apply l j ⟨x.1, x.2.1⟩ k
  refine hL.trans (Eq.trans ?_ (congrArg₂ (· * ·) hpow.symm hR.symm))
  rw [Localization.mk_mul]
  apply Localization.mk_eq_mk_iff.mpr
  apply Localization.r_of_eq
  have h1 : (k : ℤ).toNat = k := Int.toNat_natCast k
  have h2 : (-(k : ℤ)).toNat = 0 := by omega
  change (stdCoord K N j ^ k * stdCoord K N j ^ (-(k : ℤ)).toNat) *
      stdCoord K N l ^ (k : ℤ).toNat =
    stdCoord K N l ^ (-(k : ℤ)).toNat *
      (stdCoord K N l ^ k * stdCoord K N j ^ (k : ℤ).toNat)
  rw [h1, h2, pow_zero, pow_zero, mul_one, one_mul, mul_comm]

/-- Pure tensor section `s ⊗ₜ t ∈ Γ(M ⊗ N, U)` via the lax monoidal structure of
`Scheme.Modules.sectionsFunctor U`. -/
private def tensorSection {X : Scheme.{u}} (M N : X.Modules) (U : X.Opens)
    (s : Γ(M, U)) (t : Γ(N, U)) : Γ(M ⊗ N, U) :=
  Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor U) M N
    (TensorProduct.tmul (Γ(X, U))
      (s : (Scheme.Modules.sectionsFunctor U).obj M)
      (t : (Scheme.Modules.sectionsFunctor U).obj N))

private def tensorSectionBilin {X : Scheme.{u}} (M N : X.Modules) (U : X.Opens) :
    ((Scheme.Modules.sectionsFunctor U).obj M) →ₗ[Γ(X, U)]
      ((Scheme.Modules.sectionsFunctor U).obj N) →ₗ[Γ(X, U)]
        ((Scheme.Modules.sectionsFunctor U).obj (M ⊗ N)) :=
  LinearMap.compr₂ (TensorProduct.mk Γ(X, U) _ _)
    (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor U) M N).hom

private lemma sectionsFunctor_map_apply {X : Scheme.{u}} {M N : X.Modules} (φ : M ⟶ N)
    (U : X.Opens) (x : (Scheme.Modules.sectionsFunctor U).obj M) :
    ((Scheme.Modules.sectionsFunctor U).map φ) x = φ.app U x := rfl

private lemma sectionsFunctor_ε_apply {X : Scheme.{u}} (U : X.Opens)
    (r : (𝟙_ (ModuleCat.{u} Γ(X, U)) : ModuleCat.{u} Γ(X, U))) :
    Functor.LaxMonoidal.ε (Scheme.Modules.sectionsFunctor U) r =
      (r : (Scheme.Modules.sectionsFunctor U).obj (𝟙_ X.Modules)) :=
  ConcreteCategory.congr_hom (Scheme.Modules.sectionsFunctor_ε U) r

private lemma map_tensorSection {X : Scheme.{u}} (M N : X.Modules) {U V : X.Opens} (j : V ⟶ U)
    (s : Γ(M, U)) (t : Γ(N, U)) :
    (M ⊗ N).presheaf.map j.op (tensorSection M N U s t) =
      tensorSection M N V (M.presheaf.map j.op s) (N.presheaf.map j.op t) :=
  Scheme.Modules.presheaf_map_sectionsFunctor_μ_tmul M N j s t

private lemma tensorSection_smul_left {X : Scheme.{u}} (M N : X.Modules) (U : X.Opens)
    (r : Γ(X, U)) (s : Γ(M, U)) (t : Γ(N, U)) :
    tensorSection M N U (r • s) t = r • tensorSection M N U s t :=
  LinearMap.map_smul₂ (tensorSectionBilin M N U) r s t

private lemma tensorSection_smul_right {X : Scheme.{u}} (M N : X.Modules) (U : X.Opens)
    (r : Γ(X, U)) (s : Γ(M, U)) (t : Γ(N, U)) :
    tensorSection M N U s (r • t) = r • tensorSection M N U s t :=
  map_smul (tensorSectionBilin M N U s) r t

private lemma tensorSection_naturality {X : Scheme.{u}} {M M' N N' : X.Modules}
    (f : M ⟶ M') (g : N ⟶ N') (U : X.Opens) (s : Γ(M, U)) (t : Γ(N, U)) :
    (f ⊗ₘ g).app U (tensorSection M N U s t) =
      tensorSection M' N' U (f.app U s) (g.app U t) := by
  let s' : (Scheme.Modules.sectionsFunctor U).obj M := s
  let t' : (Scheme.Modules.sectionsFunctor U).obj N := t
  have hnat := ConcreteCategory.congr_hom
    (Functor.LaxMonoidal.μ_natural (Scheme.Modules.sectionsFunctor U) f g) (s' ⊗ₜ t')
  simp only [CategoryTheory.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul,
    sectionsFunctor_map_apply] at hnat
  exact hnat.symm

private lemma tensorSection_assoc {X : Scheme.{u}} (A B C : X.Modules) (U : X.Opens)
    (a : Γ(A, U)) (b : Γ(B, U)) (c : Γ(C, U)) :
    (α_ A B C).hom.app U (tensorSection (A ⊗ B) C U (tensorSection A B U a b) c) =
      tensorSection A (B ⊗ C) U a (tensorSection B C U b c) := by
  let a' : (Scheme.Modules.sectionsFunctor U).obj A := a
  let b' : (Scheme.Modules.sectionsFunctor U).obj B := b
  let c' : (Scheme.Modules.sectionsFunctor U).obj C := c
  have hassoc := ConcreteCategory.congr_hom
    (Functor.LaxMonoidal.associativity (Scheme.Modules.sectionsFunctor U) A B C)
    ((a' ⊗ₜ b') ⊗ₜ c')
  simp only [CategoryTheory.comp_apply, sectionsFunctor_map_apply] at hassoc
  exact hassoc

private lemma leftUnitor_hom_app_tensorSection {X : Scheme.{u}} (M : X.Modules) (U : X.Opens)
    (r : Γ(X, U)) (s : Γ(M, U)) :
    (λ_ M).hom.app U (tensorSection (𝟙_ X.Modules) M U r s) = r • s := by
  let r' : (𝟙_ (ModuleCat.{u} Γ(X, U)) : ModuleCat.{u} Γ(X, U)) := r
  let s' : (Scheme.Modules.sectionsFunctor U).obj M := s
  have hlu := ConcreteCategory.congr_hom
    (Functor.LaxMonoidal.left_unitality (Scheme.Modules.sectionsFunctor U) M) (r' ⊗ₜ s')
  simp only [ModuleCat.MonoidalCategory.leftUnitor_hom_apply, CategoryTheory.comp_apply,
    ModuleCat.MonoidalCategory.whiskerRight_apply, sectionsFunctor_ε_apply,
    sectionsFunctor_map_apply] at hlu
  exact hlu.symm

private lemma leftUnitor_inv_app_eq_tensorSection {X : Scheme.{u}} (M : X.Modules) (U : X.Opens)
    (s : Γ(M, U)) :
    (λ_ M).inv.app U s = tensorSection (𝟙_ X.Modules) M U (1 : Γ(X, U)) s := by
  have h1 := leftUnitor_hom_app_tensorSection M U 1 s
  rw [one_smul] at h1
  have h2 := congrArg ((λ_ M).inv.app U) h1.symm
  have hid :
      (λ_ M).inv.app U
          ((λ_ M).hom.app U (tensorSection (𝟙_ X.Modules) M U (1 : Γ(X, U)) s)) =
        tensorSection (𝟙_ X.Modules) M U (1 : Γ(X, U)) s := by
    rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, (λ_ M).hom_inv_id,
      Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply]
  exact h2.trans hid

private lemma rightUnitor_hom_app_tensorSection {X : Scheme.{u}} (M : X.Modules) (U : X.Opens)
    (s : Γ(M, U)) (r : Γ(X, U)) :
    (ρ_ M).hom.app U (tensorSection M (𝟙_ X.Modules) U s r) = r • s := by
  let s' : (Scheme.Modules.sectionsFunctor U).obj M := s
  let r' : (𝟙_ (ModuleCat.{u} Γ(X, U)) : ModuleCat.{u} Γ(X, U)) := r
  have hru := ConcreteCategory.congr_hom
    (Functor.LaxMonoidal.right_unitality (Scheme.Modules.sectionsFunctor U) M) (s' ⊗ₜ r')
  simp only [ModuleCat.MonoidalCategory.rightUnitor_hom_apply, CategoryTheory.comp_apply,
    ModuleCat.MonoidalCategory.whiskerLeft_apply, sectionsFunctor_ε_apply,
    sectionsFunctor_map_apply] at hru
  exact hru.symm

/-- Canonical isomorphism `𝒪(m) ⊗ 𝒪(n) ≅ 𝒪(m + n)` on `projSym K N`. -/
def twistTensorIso (m n : ℤ) :
    Proj.twistingSheaf (symHom K N) m ⊗ Proj.twistingSheaf (symHom K N) n ≅
      Proj.twistingSheaf (symHom K N) (m + n) :=
  ((Proj.twistingSheaf (symHom K N) m).tensorUnderlyingIso
      (Proj.twistingSheaf (symHom K N) n)) ≪≫
    (TauCeti.SheafOfModules.tensorProductIso (projSym K N).sheaf
      (Proj.twistingSheaf (symHom K N) m) (Proj.twistingSheaf (symHom K N) n)).symm ≪≫
    Proj.twistingSheaf.tensorProductIso (stdCoord K N) (stdCoord_mem K N)
      (iSup_stdOpen_eq_top K N) m n

private lemma sheafificationForgetAdjunction_unit_app_app {X : Scheme.{u}}
    (P : PresheafOfModules (TauCeti.SheafOfModules.ringCatSheaf X.sheaf).obj)
    (U : X.Opens) (w : P.obj (op U)) :
    ((TauCeti.SheafOfModules.sheafificationForgetAdjunction X.sheaf).unit.app P).app (op U) w =
      ((PresheafOfModules.sheafificationAdjunction
        (𝟙 (TauCeti.SheafOfModules.ringCatSheaf X.sheaf).obj)).unit.app P).app (op U) w := by
  let R₀ := TauCeti.SheafOfModules.ringCatSheaf X.sheaf
  let adj₁ := TauCeti.SheafOfModules.sheafificationForgetAdjunction X.sheaf
  let adj₂ := PresheafOfModules.sheafificationAdjunction (𝟙 R₀.obj)
  let L := PresheafOfModules.sheafification (𝟙 R₀.obj)
  let u₂ : P ⟶ (_root_.SheafOfModules.forget R₀).obj (L.obj P) := adj₂.unit.app P
  have hc : adj₁.counit.app (L.obj P) = adj₂.counit.app (L.obj P) :=
    (TauCeti.SheafOfModules.sheafificationForgetAdjunction_counit_app X.sheaf (L.obj P)).trans
      (TauCeti.SheafOfModules.sheafificationIso_hom _ (L.obj P))
  have htri : L.map u₂ ≫ adj₁.counit.app (L.obj P) = 𝟙 (L.obj P) :=
    (congrArg (L.map u₂ ≫ ·) hc).trans (adj₂.left_triangle_components P)
  have h1 : adj₁.homEquiv P (L.obj P) (L.map u₂ ≫ adj₁.counit.app (L.obj P)) =
      adj₁.unit.app P := by
    refine (congrArg (adj₁.homEquiv P (L.obj P)) htri).trans ?_
    refine (adj₁.homEquiv_unit P (L.obj P) (𝟙 (L.obj P))).trans ?_
    rw [CategoryTheory.Functor.map_id]
    exact Category.comp_id _
  have h2 : adj₁.homEquiv P (L.obj P) (L.map u₂ ≫ adj₁.counit.app (L.obj P)) = u₂ := by
    rw [adj₁.homEquiv_unit, CategoryTheory.Functor.map_comp, ← Category.assoc]
    erw [← adj₁.unit.naturality u₂]
    rw [Category.assoc, adj₁.right_triangle_components (L.obj P)]
    exact Category.comp_id _
  exact ConcreteCategory.congr_hom (congrArg (fun f ↦ f.app (op U)) (h1.symm.trans h2)) w

private lemma tensorUnderlyingIso_hom_app_tensorSection {X : Scheme.{u}} (M N : X.Modules)
    (U : X.Opens) (s : Γ(M, U)) (t : Γ(N, U)) :
    (M.tensorUnderlyingIso N).hom.val.app (op U) (tensorSection M N U s t) =
      ((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app
        (PresheafOfModulesOfCommRing.Monoidal.tensorObj (R := X.sheaf.obj) M.val N.val)).app
        (op U) (s ⊗ₜ t) := by
  let M' : _root_.SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf X.sheaf) := M
  let N' : _root_.SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf X.sheaf) := N
  let s' : M'.val.obj (op U) := s
  let t' : N'.val.obj (op U) := t
  have hμ := ConcreteCategory.congr_hom
    (congrArg (fun f : (M'.val ⊗ N'.val) ⟶ (M' ⊗ N').val ↦ f.app (op U))
      (TauCeti.SheafOfModules.forget_μ X.sheaf M' N'))
    (s' ⊗ₜ[(X.sheaf.obj).obj (op U)] t')
  exact (congrArg ((M'.tensorUnderlyingIso N').hom.val.app (op U)) hμ).trans <|
    (ConcreteCategory.congr_hom
      (congrArg (fun f ↦ f.val.app (op U)) (M'.tensorUnderlyingIso N').inv_hom_id) _).trans <|
      sheafificationForgetAdjunction_unit_app_app (M'.val ⊗ N'.val) U
        (s' ⊗ₜ[(X.sheaf.obj).obj (op U)] t')

private lemma twistTensorIso_hom_app_tensorSection (m n : ℤ) (U : (projSym K N).Opens)
    (s : Γ(Proj.twistingSheaf (symHom K N) m, U))
    (t : Γ(Proj.twistingSheaf (symHom K N) n, U)) :
    (twistTensorIso (K := K) (N := N) m n).hom.app U (tensorSection _ _ U s t) =
      Proj.twistingSheaf.mul (symHom K N) U m n s t := by
  exact (congrArg
    (Scheme.Modules.Hom.app
      ((TauCeti.SheafOfModules.tensorProductIso (projSym K N).sheaf
        (Proj.twistingSheaf (symHom K N) m) (Proj.twistingSheaf (symHom K N) n)).inv ≫
      (Proj.twistingSheaf.tensorProductIso (stdCoord K N) (stdCoord_mem K N)
        (iSup_stdOpen_eq_top K N) m n).hom) U)
    (tensorUnderlyingIso_hom_app_tensorSection (Proj.twistingSheaf (symHom K N) m)
      (Proj.twistingSheaf (symHom K N) n) U s t)).trans
    (Proj.twistingSheaf.tensorProductIso_hom_tmul (stdCoord K N) (stdCoord_mem K N)
      (iSup_stdOpen_eq_top K N) m n U s t)

/-- Canonical pairing isomorphism `𝒪(m) ⊗ 𝒪(-m) ≅ 𝟙_ (projSym K N).Modules`. -/
def twistPairIso (m : ℤ) :
    Proj.twistingSheaf (symHom K N) m ⊗ Proj.twistingSheaf (symHom K N) (-m) ≅
      𝟙_ (projSym K N).Modules :=
  twistTensorIso m (-m) ≪≫ eqToIso (by rw [add_neg_cancel]) ≪≫
    (Proj.unitIsoTwistingSheafZero (symHom K N)).symm

private lemma eqToHom_app_chartGen {a b : ℤ} (h : a = b) (i : Fin (N + 1)) :
    Scheme.Modules.Hom.app
      (eqToHom (congrArg (Proj.twistingSheaf (symHom K N)) h)) (stdOpen K N i)
      (chartGen K N a i) = chartGen K N b i := by
  subst h
  simp [Scheme.Modules.Hom.id_app]

private lemma chartGen_zero_eq (i : Fin (N + 1)) :
    chartGen K N 0 i =
      Proj.sectionsLinearEquivTwistingSheafZero (symHom K N) (stdOpen K N i) 1 := by
  apply Proj.twistingSheaf.ext
  intro y
  let _ := y.1.isPrime
  dsimp only [chartGen]
  erw [Proj.twistingSheaf.chartGenerator_apply,
    Proj.sectionsLinearEquivTwistingSheafZero_apply_apply]
  have h1 : (1 : Γ(projSym K N, stdOpen K N i)).1 y = 1 := rfl
  erw [h1]
  have hv : (1 : HomogeneousLocalization.AtPrime (symHom K N) y.1.asHomogeneousIdeal.toIdeal).val
      = 1 := HomogeneousLocalization.val_one
  rw [hv]
  change Localization.mk (stdCoord K N i ^ (0 : ℤ).toNat) _ = 1
  simp

private lemma twistPairIso_hom_app_chartGen (m : ℤ) (i : Fin (N + 1)) :
    (twistPairIso (K := K) (N := N) m).hom.app (stdOpen K N i)
      (tensorSection _ _ (stdOpen K N i) (chartGen K N m i) (chartGen K N (-m) i)) =
      (1 : Γ(projSym K N, stdOpen K N i)) := by
  have h1 : (twistTensorIso (K := K) (N := N) m (-m)).hom.app (stdOpen K N i)
      (tensorSection _ _ (stdOpen K N i) (chartGen K N m i) (chartGen K N (-m) i)) =
      chartGen K N (m + -m) i := by
    rw [twistTensorIso_hom_app_tensorSection]
    exact Proj.twistingSheaf.mul_chartGenerator (-m) (stdCoord K N i) (stdCoord_mem K N i)
      (stdOpen K N i) le_rfl m
  have hcomp : (twistPairIso (K := K) (N := N) m).hom.app (stdOpen K N i)
      (tensorSection _ _ (stdOpen K N i) (chartGen K N m i) (chartGen K N (-m) i)) =
      Scheme.Modules.Hom.app (Proj.unitIsoTwistingSheafZero (symHom K N)).inv (stdOpen K N i)
        (Scheme.Modules.Hom.app (eqToHom (congrArg (Proj.twistingSheaf (symHom K N))
          (add_neg_cancel m))) (stdOpen K N i) (chartGen K N (m + -m) i)) := by
    change Scheme.Modules.Hom.app (Proj.unitIsoTwistingSheafZero (symHom K N)).inv (stdOpen K N i)
      (Scheme.Modules.Hom.app (eqToHom (congrArg (Proj.twistingSheaf (symHom K N))
        (add_neg_cancel m))) (stdOpen K N i)
        ((twistTensorIso (K := K) (N := N) m (-m)).hom.app (stdOpen K N i)
          (tensorSection _ _ (stdOpen K N i) (chartGen K N m i) (chartGen K N (-m) i)))) = _
    rw [h1]
  rw [hcomp, eqToHom_app_chartGen (add_neg_cancel m) i, chartGen_zero_eq i,
    Proj.unitIsoTwistingSheafZero_inv_app_apply, LinearEquiv.symm_apply_apply]

private lemma presheaf_map_res_res {X : Scheme.{u}} (M : X.Modules)
    {U V W : X.Opens} (hWV : W ≤ V) (hVU : V ≤ U) (s : Γ(M, U)) :
    M.presheaf.map (homOfLE hWV).op (M.presheaf.map (homOfLE hVU).op s) =
      M.presheaf.map (homOfLE (hWV.trans hVU)).op s := by
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, homOfLE_comp]

private lemma ring_presheaf_map_res_res {X : Scheme.{u}}
    {U V W : X.Opens} (hWV : W ≤ V) (hVU : V ≤ U) (f : Γ(X, U)) :
    X.presheaf.map (homOfLE hWV).op (X.presheaf.map (homOfLE hVU).op f) =
      X.presheaf.map (homOfLE (hWV.trans hVU)).op f := by
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, homOfLE_comp]

private lemma inf_inf_inf_left {α : Type*} [SemilatticeInf α] (a b c : α) :
    a ⊓ b ⊓ (a ⊓ c) = a ⊓ b ⊓ c := by
  rw [← inf_assoc, inf_right_comm a b a, inf_idem]

private lemma exists_global_section_of_compatible {X : Scheme.{u}} (M : X.Modules)
    {ι : Type*} (U : ι → X.Opens) (hcov : ⨆ j, U j = ⊤) (z : ∀ j, Γ(M, U j))
    (hcompat : ∀ j l,
      M.presheaf.map (homOfLE (inf_le_left : U j ⊓ U l ≤ U j)).op (z j) =
        M.presheaf.map (homOfLE (inf_le_right : U j ⊓ U l ≤ U l)).op (z l)) :
    ∃ u : Γ(M, ⊤), ∀ j, M.presheaf.map (homOfLE (le_top : U j ≤ ⊤)).op u = z j := by
  obtain ⟨u, hu, _⟩ := TopCat.Sheaf.existsUnique_gluing'
    (⟨M.presheaf, M.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat X) U ⊤ (fun _ ↦ homOfLE le_top)
    hcov.ge z hcompat
  exact ⟨u, hu⟩

private lemma exists_kill_chart_diff_pair
    (F : (projSym K N).Modules) [F.IsQuasicoherent] (i j l : Fin (N + 1))
    (t : Γ(F, stdOpen K N i)) (m : ℕ)
    (vj : Γ(F, stdOpen K N j)) (vl : Γ(F, stdOpen K N l))
    (hvj : ((projSym K N).presheaf.map
        (homOfLE (inf_le_left : stdOpen K N j ⊓ stdOpen K N i ≤ _)).op
        (chartRatio K N i j)) ^ m •
        F.presheaf.map (homOfLE (inf_le_right : stdOpen K N j ⊓ stdOpen K N i ≤ _)).op t =
      F.presheaf.map (homOfLE (inf_le_left : stdOpen K N j ⊓ stdOpen K N i ≤ _)).op vj)
    (hvl : ((projSym K N).presheaf.map
        (homOfLE (inf_le_left : stdOpen K N l ⊓ stdOpen K N i ≤ _)).op
        (chartRatio K N i l)) ^ m •
        F.presheaf.map (homOfLE (inf_le_right : stdOpen K N l ⊓ stdOpen K N i ≤ _)).op t =
      F.presheaf.map (homOfLE (inf_le_left : stdOpen K N l ⊓ stdOpen K N i ≤ _)).op vl) :
    ∃ d : ℕ,
      ((projSym K N).presheaf.map (homOfLE (inf_le_left : stdOpen K N j ⊓ stdOpen K N l ≤ _)).op
          (chartRatio K N i j)) ^ d •
        (F.presheaf.map (homOfLE (inf_le_left : stdOpen K N j ⊓ stdOpen K N l ≤ _)).op vj -
         ((projSym K N).presheaf.map
            (homOfLE (inf_le_left : stdOpen K N j ⊓ stdOpen K N l ≤ _)).op
            (chartRatio K N l j)) ^ m •
          F.presheaf.map (homOfLE (inf_le_right : stdOpen K N j ⊓ stdOpen K N l ≤ _)).op vl) =
        0 := by
  have hO : IsAffineOpen (stdOpen K N j ⊓ stdOpen K N l) := by
    rw [← basicOpen_chartRatio l j]
    exact (isAffineOpen_stdOpen K N j).basicOpen (chartRatio K N l j)
  let fij : Γ(projSym K N, stdOpen K N j ⊓ stdOpen K N l) :=
    (projSym K N).presheaf.map (homOfLE inf_le_left).op (chartRatio K N i j)
  have hbasic : (projSym K N).basicOpen fij =
      (stdOpen K N j ⊓ stdOpen K N l) ⊓ stdOpen K N i := by
    have h1 := (projSym K N).basicOpen_res (chartRatio K N i j)
      (homOfLE (inf_le_left : stdOpen K N j ⊓ stdOpen K N l ≤ stdOpen K N j)).op
    rw [basicOpen_chartRatio i j] at h1
    exact h1.trans (inf_inf_inf_left _ _ _)
  refine F.exists_pow_smul_eq_zero_of_isCompact hO.isCompact fij _ ?_
  rw [Scheme.Modules.basicOpenRestrict_apply]
  have hWO : (projSym K N).basicOpen fij ≤ stdOpen K N j ⊓ stdOpen K N l :=
    (projSym K N).basicOpen_le fij
  have hWi : (projSym K N).basicOpen fij ≤ stdOpen K N i := hbasic.le.trans inf_le_right
  have hWj : (projSym K N).basicOpen fij ≤ stdOpen K N j ⊓ stdOpen K N i :=
    le_inf (hWO.trans inf_le_left) hWi
  have hWl : (projSym K N).basicOpen fij ≤ stdOpen K N l ⊓ stdOpen K N i :=
    le_inf (hWO.trans inf_le_right) hWi
  have h1 : F.presheaf.map (homOfLE hWO).op
        (F.presheaf.map (homOfLE (inf_le_left : stdOpen K N j ⊓ stdOpen K N l ≤ _)).op vj) =
      ((projSym K N).presheaf.map (homOfLE (hWO.trans inf_le_left)).op
          (chartRatio K N i j)) ^ m •
        F.presheaf.map (homOfLE hWi).op t := by
    have h := congrArg (F.presheaf.map (homOfLE hWj).op) hvj
    rw [Scheme.Modules.map_smul, map_pow, ring_presheaf_map_res_res, presheaf_map_res_res,
      presheaf_map_res_res] at h
    rw [presheaf_map_res_res]
    exact h.symm
  have h2 : F.presheaf.map (homOfLE hWO).op
        (F.presheaf.map (homOfLE (inf_le_right : stdOpen K N j ⊓ stdOpen K N l ≤ _)).op vl) =
      ((projSym K N).presheaf.map (homOfLE (hWO.trans inf_le_right)).op
          (chartRatio K N i l)) ^ m •
        F.presheaf.map (homOfLE hWi).op t := by
    have h := congrArg (F.presheaf.map (homOfLE hWl).op) hvl
    rw [Scheme.Modules.map_smul, map_pow, ring_presheaf_map_res_res, presheaf_map_res_res,
      presheaf_map_res_res] at h
    rw [presheaf_map_res_res]
    exact h.symm
  have hmul : (projSym K N).presheaf.map (homOfLE (hWO.trans inf_le_left)).op
        (chartRatio K N l j) *
      (projSym K N).presheaf.map (homOfLE (hWO.trans inf_le_right)).op
        (chartRatio K N i l) =
      (projSym K N).presheaf.map (homOfLE (hWO.trans inf_le_left)).op
        (chartRatio K N i j) := by
    have h := congrArg ((projSym K N).presheaf.map (homOfLE hWO).op)
      (chartRatio_mul_on_inter (K := K) (N := N) i j l)
    rw [map_mul, ring_presheaf_map_res_res, ring_presheaf_map_res_res,
      ring_presheaf_map_res_res, mul_comm] at h
    exact h
  rw [map_sub, Scheme.Modules.map_smul, map_pow, ring_presheaf_map_res_res, h1, h2,
    smul_smul, ← mul_pow, hmul, sub_self]

private lemma compat_twist_chart_section
    (F : (projSym K N).Modules) (i j l : Fin (N + 1)) (m dp k : ℕ) (hk : m + dp ≤ k)
    (vj : Γ(F, stdOpen K N j)) (vl : Γ(F, stdOpen K N l))
    (h0 : ((projSym K N).presheaf.map
        (homOfLE (inf_le_left : stdOpen K N j ⊓ stdOpen K N l ≤ _)).op
        (chartRatio K N i j)) ^ dp •
      (F.presheaf.map (homOfLE (inf_le_left : stdOpen K N j ⊓ stdOpen K N l ≤ _)).op vj -
       ((projSym K N).presheaf.map
          (homOfLE (inf_le_left : stdOpen K N j ⊓ stdOpen K N l ≤ _)).op
          (chartRatio K N l j)) ^ m •
        F.presheaf.map (homOfLE (inf_le_right : stdOpen K N j ⊓ stdOpen K N l ≤ _)).op vl) = 0) :
    (F ⊗ Proj.twistingSheaf (symHom K N) (k : ℤ)).presheaf.map
        (homOfLE (inf_le_left : stdOpen K N j ⊓ stdOpen K N l ≤ _)).op
        (tensorSection F (Proj.twistingSheaf (symHom K N) (k : ℤ)) (stdOpen K N j)
          ((chartRatio K N i j) ^ (k - m) • vj) (chartGen K N (k : ℤ) j)) =
      (F ⊗ Proj.twistingSheaf (symHom K N) (k : ℤ)).presheaf.map
        (homOfLE (inf_le_right : stdOpen K N j ⊓ stdOpen K N l ≤ _)).op
        (tensorSection F (Proj.twistingSheaf (symHom K N) (k : ℤ)) (stdOpen K N l)
          ((chartRatio K N i l) ^ (k - m) • vl) (chartGen K N (k : ℤ) l)) := by
  have hmul := chartRatio_mul_on_inter (K := K) (N := N) i j l
  have hpow_eq :
      ((projSym K N).presheaf.map
          (homOfLE (inf_le_left : stdOpen K N j ⊓ stdOpen K N l ≤ _)).op
          (chartRatio K N l j)) ^ k *
        ((projSym K N).presheaf.map
          (homOfLE (inf_le_right : stdOpen K N j ⊓ stdOpen K N l ≤ _)).op
          (chartRatio K N i l)) ^ (k - m) =
      ((projSym K N).presheaf.map
          (homOfLE (inf_le_left : stdOpen K N j ⊓ stdOpen K N l ≤ _)).op
          (chartRatio K N i j)) ^ (k - m) *
        ((projSym K N).presheaf.map
          (homOfLE (inf_le_left : stdOpen K N j ⊓ stdOpen K N l ≤ _)).op
          (chartRatio K N l j)) ^ m := by
    have hk_split : k = (k - m) + m := by omega
    calc _
        = (((projSym K N).presheaf.map (homOfLE inf_le_left).op (chartRatio K N l j)) ^ (k - m) *
            ((projSym K N).presheaf.map (homOfLE inf_le_left).op (chartRatio K N l j)) ^ m) *
          ((projSym K N).presheaf.map
            (homOfLE inf_le_right).op (chartRatio K N i l)) ^ (k - m) := by
          rw [← pow_add, ← hk_split]
      _ = (((projSym K N).presheaf.map (homOfLE inf_le_right).op (chartRatio K N i l)) *
            ((projSym K N).presheaf.map (homOfLE inf_le_left).op (chartRatio K N l j))) ^ (k - m) *
          ((projSym K N).presheaf.map (homOfLE inf_le_left).op (chartRatio K N l j)) ^ m := by
          rw [mul_pow]; ring
      _ = _ := by rw [hmul]
  rw [map_tensorSection, Scheme.Modules.map_smul, map_pow,
    map_tensorSection, Scheme.Modules.map_smul, map_pow]
  conv_rhs =>
    rw [res_chartGen_eq_pow_smul k j l, tensorSection_smul_right, tensorSection_smul_left,
      smul_smul, hpow_eq, mul_smul, ← tensorSection_smul_left, ← tensorSection_smul_left]
  refine congrArg (fun x ↦ tensorSection _ _ _ x _) ?_
  have hdle : dp ≤ k - m := by omega
  have hsplit : k - m = (k - m - dp) + dp := (Nat.sub_add_cancel hdle).symm
  have hzero : ((projSym K N).presheaf.map
        (homOfLE (inf_le_left : stdOpen K N j ⊓ stdOpen K N l ≤ _)).op
        (chartRatio K N i j)) ^ (k - m) •
      (F.presheaf.map (homOfLE (inf_le_left : stdOpen K N j ⊓ stdOpen K N l ≤ _)).op vj -
       ((projSym K N).presheaf.map
          (homOfLE (inf_le_left : stdOpen K N j ⊓ stdOpen K N l ≤ _)).op
          (chartRatio K N l j)) ^ m •
        F.presheaf.map (homOfLE (inf_le_right : stdOpen K N j ⊓ stdOpen K N l ≤ _)).op vl) = 0 := by
    rw [hsplit, pow_add, mul_smul, h0, smul_zero]
  rw [smul_sub] at hzero
  exact sub_eq_zero.mp hzero

/-- Extending a section of a quasi-coherent sheaf `F` on a standard affine chart `D_+(x_i)` to a
global section of `F ⊗ 𝒪(k)` for all sufficiently large `k : ℕ`. -/
private lemma exists_global_section_twist_of_section_basicOpen
    (F : (projSym K N).Modules) [F.IsQuasicoherent] (i : Fin (N + 1))
    (t : Γ(F, stdOpen K N i)) :
    ∃ m₀ : ℕ, ∀ k : ℕ, m₀ ≤ k →
      ∃ u : Γ(F ⊗ Proj.twistingSheaf (symHom K N) (k : ℤ), ⊤),
        (F ⊗ Proj.twistingSheaf (symHom K N) (k : ℤ)).presheaf.map
            (homOfLE (le_top : stdOpen K N i ≤ ⊤)).op u =
          tensorSection F (Proj.twistingSheaf (symHom K N) (k : ℤ)) (stdOpen K N i)
            t (chartGen K N (k : ℤ) i) := by
  have hext : ∀ j : Fin (N + 1), ∃ (m : ℕ) (v : Γ(F, stdOpen K N j)),
      ((projSym K N).presheaf.map (homOfLE (inf_le_left : stdOpen K N j ⊓ stdOpen K N i ≤ _)).op
          (chartRatio K N i j)) ^ m •
        F.presheaf.map (homOfLE (inf_le_right : stdOpen K N j ⊓ stdOpen K N i ≤ _)).op t =
      F.presheaf.map (homOfLE (inf_le_left : stdOpen K N j ⊓ stdOpen K N i ≤ _)).op v := fun j ↦
    F.exists_pow_smul_eq_map (isAffineOpen_stdOpen K N j)
      (chartRatio K N i j) (basicOpen_chartRatio i j) inf_le_left
      (F.presheaf.map (homOfLE (inf_le_right : stdOpen K N j ⊓ stdOpen K N i ≤ _)).op t)
  obtain ⟨m, v, hvi, hv_res⟩ :
      ∃ (m : ℕ) (v : ∀ j : Fin (N + 1), Γ(F, stdOpen K N j)),
        v i = t ∧ ∀ j : Fin (N + 1),
          ((projSym K N).presheaf.map
              (homOfLE (inf_le_left : stdOpen K N j ⊓ stdOpen K N i ≤ _)).op
              (chartRatio K N i j)) ^ m •
            F.presheaf.map (homOfLE (inf_le_right : stdOpen K N j ⊓ stdOpen K N i ≤ _)).op t =
          F.presheaf.map (homOfLE (inf_le_left : stdOpen K N j ⊓ stdOpen K N i ≤ _)).op (v j) := by
    choose mj vj hvj using hext
    let m : ℕ := Finset.univ.sup mj
    refine ⟨m, fun j ↦ if hji : j = i then hji ▸ t else (chartRatio K N i j) ^ (m - mj j) • vj j,
      by simp, fun j ↦ ?_⟩
    by_cases hji : j = i
    · subst hji
      simp only [↓reduceDIte, chartRatio_self, map_one, one_pow, one_smul]
    · simp only [hji, ↓reduceDIte]
      have hle : mj j ≤ m := Finset.le_sup (f := mj) (Finset.mem_univ j)
      have hsplit : m = (m - mj j) + mj j := (Nat.sub_add_cancel hle).symm
      conv_lhs => rw [hsplit]
      rw [pow_add, mul_smul, hvj j, Scheme.Modules.map_smul, map_pow]
  have hkill : ∀ p : Fin (N + 1) × Fin (N + 1), ∃ d : ℕ,
      ((projSym K N).presheaf.map
          (homOfLE (inf_le_left : stdOpen K N p.1 ⊓ stdOpen K N p.2 ≤ _)).op
          (chartRatio K N i p.1)) ^ d •
        (F.presheaf.map (homOfLE (inf_le_left : stdOpen K N p.1 ⊓ stdOpen K N p.2 ≤ _)).op (v p.1) -
         ((projSym K N).presheaf.map
            (homOfLE (inf_le_left : stdOpen K N p.1 ⊓ stdOpen K N p.2 ≤ _)).op
            (chartRatio K N p.2 p.1)) ^ m •
          F.presheaf.map
            (homOfLE (inf_le_right : stdOpen K N p.1 ⊓ stdOpen K N p.2 ≤ _)).op (v p.2)) = 0 :=
    fun p ↦ exists_kill_chart_diff_pair F i p.1 p.2 t m (v p.1) (v p.2) (hv_res p.1) (hv_res p.2)
  choose dp hdp using hkill
  refine ⟨m + Finset.univ.sup dp, fun k hk ↦ ?_⟩
  obtain ⟨u, hu⟩ := exists_global_section_of_compatible
    (F ⊗ Proj.twistingSheaf (symHom K N) (k : ℤ)) (stdOpen K N) (iSup_stdOpen_eq_top K N)
    (fun j ↦ tensorSection F (Proj.twistingSheaf (symHom K N) (k : ℤ)) (stdOpen K N j)
      ((chartRatio K N i j) ^ (k - m) • v j) (chartGen K N (k : ℤ) j))
    (fun j l ↦ compat_twist_chart_section F i j l m (dp (j, l)) k
      ((Nat.add_le_add_left (Finset.le_sup (f := dp) (Finset.mem_univ (j, l))) m).trans hk)
      (v j) (v l) (hdp (j, l)))
  refine ⟨u, (hu i).trans ?_⟩
  rw [hvi, chartRatio_self, one_pow, one_smul]

private lemma epi_of_surjective_on_affineCover {X : Scheme.{u}} {M N : X.Modules}
    [N.IsQuasicoherent] (φ : M ⟶ N)
    {ι : Type*} (U : ι → X.Opens) (hU : ∀ i, IsAffineOpen (U i)) (hcov : ⨆ i, U i = ⊤)
    (hsurj : ∀ i, Function.Surjective (φ.app (U i))) : Epi φ := by
  have : Sheaf.IsLocallySurjective ((Scheme.Modules.toSheaf X).map φ) := by
    constructor
    intro W s x hxW
    obtain ⟨i, hxi⟩ := Opens.mem_iSup.mp (hcov.ge (Set.mem_univ x))
    obtain ⟨g, hVW, hx_g⟩ := (hU i).exists_basicOpen_le ⟨x, hxW⟩ hxi
    let V : X.Opens := X.basicOpen g
    have hVU : V ≤ U i := X.basicOpen_le g
    let sV : Γ(N, V) := N.presheaf.map (homOfLE hVW).op s
    obtain ⟨n, y, hy⟩ := N.exists_pow_smul_eq_map (hU i) g rfl hVU sV
    obtain ⟨a, ha⟩ := hsurj i y
    have hunit : IsUnit (X.presheaf.map (homOfLE hVU).op g) :=
      X.toRingedSpace.isUnit_res_basicOpen g
    let ginv : Γ(X, V) := (hunit.unit⁻¹ : (Γ(X, V))ˣ)
    let b : Γ(M, V) := ginv ^ n • M.presheaf.map (homOfLE hVU).op a
    refine ⟨V, homOfLE hVW, ⟨b, ?_⟩, hx_g⟩
    change φ.app V b = sV
    have hnat : φ.app V (M.presheaf.map (homOfLE hVU).op a) =
        N.presheaf.map (homOfLE hVU).op (φ.app (U i) a) :=
      φ.mapPresheaf.naturality_apply (homOfLE hVU).op a
    calc φ.app V b
        = ginv ^ n • φ.app V (M.presheaf.map (homOfLE hVU).op a) :=
          Scheme.Modules.Hom.app_smul φ _ _
      _ = ginv ^ n • N.presheaf.map (homOfLE hVU).op y := by rw [hnat, ha]
      _ = ginv ^ n • (X.presheaf.map (homOfLE hVU).op g ^ n • sV) := by rw [← hy]
      _ = (ginv * X.presheaf.map (homOfLE hVU).op g) ^ n • sV := by rw [smul_smul, mul_pow]
      _ = sV := by
        have hmul : ginv * X.presheaf.map (homOfLE hVU).op g = 1 := hunit.val_inv_mul
        rw [hmul, one_pow, one_smul]
  exact (Scheme.Modules.toSheaf X).epi_of_epi_map (Sheaf.epi_of_isLocallySurjective _)

private lemma unitHomEquivTop_symm_app_one {X : Scheme.{u}} (M : X.Modules) (t : Γ(M, ⊤))
    (U : X.Opens) :
    Scheme.Modules.Hom.app (M := 𝟙_ X.Modules) (M.unitHomEquivTop.symm t) U (1 : Γ(X, U)) =
      M.presheaf.map (homOfLE le_top).op t := by
  let s : Γ(M, U) := M.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op t
  have h : Scheme.Modules.Hom.app (M := 𝟙_ X.Modules) (M.unitHomEquivTop.symm t) U (1 : Γ(X, U)) =
      (1 : Γ(X, U)) • s :=
    Scheme.Modules.unitHomEquivTop_symm_val_app M t U (1 : Γ(X, U))
  exact h.trans (one_smul (Γ(X, U)) s)

private lemma eval_twist_hom {X : Scheme.{u}} (F Lk Lnk : X.Modules)
    (fp : 𝟙_ X.Modules ⟶ F ⊗ Lk) (pair : Lk ⊗ Lnk ⟶ 𝟙_ X.Modules) (U : X.Opens)
    (s : Γ(F, U)) (gk : Γ(Lk, U)) (gnk : Γ(Lnk, U))
    (hfp : fp.app U (1 : Γ(X, U)) = tensorSection F Lk U s gk)
    (hpair : pair.app U (tensorSection Lk Lnk U gk gnk) = (1 : Γ(X, U))) :
    ((λ_ Lnk).inv ≫ (fp ▷ Lnk) ≫ (α_ F Lk Lnk).hom ≫
      (F ◁ pair) ≫ (ρ_ F).hom).app U gnk = s := by
  let oneU : Γ(𝟙_ X.Modules, U) := (1 : Γ(X, U))
  have h1 : (λ_ Lnk).inv.app U gnk = tensorSection (𝟙_ X.Modules) Lnk U oneU gnk :=
    leftUnitor_inv_app_eq_tensorSection Lnk U gnk
  have h2 : (fp ▷ Lnk).app U (tensorSection (𝟙_ X.Modules) Lnk U oneU gnk) =
      tensorSection (F ⊗ Lk) Lnk U (tensorSection F Lk U s gk) gnk := by
    rw [← MonoidalCategory.tensorHom_id, tensorSection_naturality, hfp,
      Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply]
  have h3 : (α_ F Lk Lnk).hom.app U
      (tensorSection (F ⊗ Lk) Lnk U (tensorSection F Lk U s gk) gnk) =
      tensorSection F (Lk ⊗ Lnk) U s (tensorSection Lk Lnk U gk gnk) :=
    tensorSection_assoc F Lk Lnk U s gk gnk
  have h4 : (F ◁ pair).app U (tensorSection F (Lk ⊗ Lnk) U s (tensorSection Lk Lnk U gk gnk)) =
      tensorSection F (𝟙_ X.Modules) U s oneU := by
    rw [← MonoidalCategory.id_tensorHom, tensorSection_naturality,
      Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply, hpair]
  have h5 : (ρ_ F).hom.app U (tensorSection F (𝟙_ X.Modules) U s oneU) = s := by
    rw [rightUnitor_hom_app_tensorSection, one_smul]
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  rw [h1, h2, h3, h4, h5]

/-- **Serre's Theorem A on projective space `Proj (Sym_K K^{N+1})`**: every quasi-coherent
finite-type `𝒪_P`-module `F` admits a finite global surjection
`finSum 𝒪(-k) r ↠ F` for all sufficiently large `k : ℕ`. -/
theorem serre_thmA_projSym (F : (projSym K N).Modules) [F.IsQuasicoherent] [F.IsFiniteType] :
    ∃ (r : ℕ) (m₀ : ℕ), ∀ k : ℕ, m₀ ≤ k →
      ∃ Φ : finSum (Proj.twistingSheaf (symHom K N) (-(k : ℤ))) r ⟶ F, Epi Φ := by
  have hgen : ∀ i : Fin (N + 1), ∃ (s : Finset Γ(F, stdOpen K N i)),
      Submodule.span Γ(projSym K N, stdOpen K N i) (s : Set Γ(F, stdOpen K N i)) = ⊤ :=
    fun i ↦ by
      let _ := F.finite_sections_of_isAffineOpen (stdOpen K N i) (isAffineOpen_stdOpen K N i)
      exact Module.Finite.fg_top
  choose s hs using hgen
  let ι := Σ i : Fin (N + 1), s i
  have : Fintype ι := inferInstance
  let eFin : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  have hext : ∀ p : ι, ∃ m₀ : ℕ, ∀ k : ℕ, m₀ ≤ k →
      ∃ u : Γ(F ⊗ Proj.twistingSheaf (symHom K N) (k : ℤ), ⊤),
        (F ⊗ Proj.twistingSheaf (symHom K N) (k : ℤ)).presheaf.map
            (homOfLE (le_top : stdOpen K N p.1 ≤ ⊤)).op u =
          tensorSection F (Proj.twistingSheaf (symHom K N) (k : ℤ)) (stdOpen K N p.1)
            p.2.1 (chartGen K N (k : ℤ) p.1) := fun p ↦
    exists_global_section_twist_of_section_basicOpen F p.1 p.2.1
  choose mp hmp using hext
  let m₀ : ℕ := Finset.univ.sup mp
  refine ⟨Fintype.card ι, m₀, fun k hk ↦ ?_⟩
  let Lk := Proj.twistingSheaf (symHom K N) (k : ℤ)
  let Lnk := Proj.twistingSheaf (symHom K N) (-(k : ℤ))
  have hu_ex : ∀ p : ι, ∃ u : Γ(F ⊗ Lk, ⊤),
      (F ⊗ Lk).presheaf.map (homOfLE (le_top : stdOpen K N p.1 ≤ ⊤)).op u =
        tensorSection F Lk (stdOpen K N p.1) p.2.1 (chartGen K N (k : ℤ) p.1) := fun p ↦
    hmp p k ((Finset.le_sup (f := mp) (Finset.mem_univ p)).trans hk)
  choose up hup using hu_ex
  let g : Fin (Fintype.card ι) → (Lnk ⟶ F) := fun q ↦
    let p := eFin.symm q
    let fp : 𝟙_ (projSym K N).Modules ⟶ F ⊗ Lk := (F ⊗ Lk).unitHomEquivTop.symm (up p)
    (λ_ Lnk).inv ≫ (fp ▷ Lnk) ≫ (α_ F Lk Lnk).hom ≫
      (F ◁ (twistPairIso (K := K) (N := N) (k : ℤ)).hom) ≫ (ρ_ F).hom
  let Φ : finSum Lnk (Fintype.card ι) ⟶ F := finSum.desc g
  have hΦ_gen : ∀ p : ι,
      Φ.app (stdOpen K N p.1)
        ((finSum.ι Lnk (eFin p)).app (stdOpen K N p.1)
          (chartGen K N (-(k : ℤ)) p.1)) = p.2.1 := by
    intro p
    have hcomp : finSum.ι Lnk (eFin p) ≫ Φ = g (eFin p) := finSum.ι_desc g (eFin p)
    have h1 : Φ.app (stdOpen K N p.1)
        ((finSum.ι Lnk (eFin p)).app (stdOpen K N p.1)
          (chartGen K N (-(k : ℤ)) p.1)) =
        (g (eFin p)).app (stdOpen K N p.1) (chartGen K N (-(k : ℤ)) p.1) := by
      have := ConcreteCategory.congr_hom
        ((Scheme.Modules.sectionsFunctor (stdOpen K N p.1)).map_comp
          (finSum.ι Lnk (eFin p)) Φ)
        (chartGen K N (-(k : ℤ)) p.1)
      rw [hcomp] at this
      exact this.symm
    rw [h1]
    dsimp only [g]
    rw [Equiv.symm_apply_apply]
    refine eval_twist_hom F Lk Lnk ((F ⊗ Lk).unitHomEquivTop.symm (up p))
      (twistPairIso (K := K) (N := N) (k : ℤ)).hom (stdOpen K N p.1) p.2.1
      (chartGen K N (k : ℤ) p.1) (chartGen K N (-(k : ℤ)) p.1)
      ((unitHomEquivTop_symm_app_one (F ⊗ Lk) (up p) (stdOpen K N p.1)).trans (hup p))
      (twistPairIso_hom_app_chartGen (K := K) (N := N) (k : ℤ) p.1)
  have _ : (finSum Lnk (Fintype.card ι)).IsQuasicoherent :=
    isQuasicoherent_finSum Lnk (Fintype.card ι)
  refine ⟨Φ, epi_of_surjective_on_affineCover Φ (stdOpen K N) (isAffineOpen_stdOpen K N)
    (iSup_stdOpen_eq_top K N) fun i y ↦ ?_⟩
  have hy : y ∈ Submodule.span Γ(projSym K N, stdOpen K N i)
      (s i : Set Γ(F, stdOpen K N i)) := by
    rw [hs i]
    trivial
  refine Submodule.span_induction ?_ ⟨0, map_zero _⟩ ?_ ?_ hy
  · intro z hz
    exact ⟨(finSum.ι Lnk (eFin ⟨i, ⟨z, hz⟩⟩)).app (stdOpen K N i)
      (chartGen K N (-(k : ℤ)) i), hΦ_gen ⟨i, ⟨z, hz⟩⟩⟩
  · rintro _ _ _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, map_add _ a b⟩
  · rintro r _ _ ⟨a, rfl⟩
    exact ⟨r • a, Scheme.Modules.Hom.app_smul Φ r a⟩

end SerreTheoremA

/-! ### 3. Coherent Finiteness and Serre Vanishing on Projective `K`-Schemes -/

section ProjectiveCohomologyFiniteness

lemma isLocallyNoetherian_projSym (K : Type u) [Field K] (N : ℕ) :
    IsLocallyNoetherian (projSym K N) := by
  have : LocallyOfFiniteType (projSym K N ↘ Spec (.of K)) := inferInstance
  exact LocallyOfFiniteType.isLocallyNoetherian (projSym K N ↘ Spec (.of K))

private lemma isAffine_projSym_zero (K : Type u) [Field K] : IsAffine (projSym K 0) := by
  have htop : stdOpen K 0 0 = ⊤ := by
    have h := iSup_stdOpen_eq_top K 0
    simpa [iSup_unique] using h
  have : IsAffine (stdOpen K 0 0).toScheme := isAffineOpen_stdOpen K 0 0
  have hsurj : Surjective (stdOpen K 0 0).ι :=
    ⟨fun x ↦ ⟨⟨x, htop.symm ▸ trivial⟩, rfl⟩⟩
  have : IsIso (stdOpen K 0 0).ι :=
    (isIso_iff_isOpenImmersion_and_surjective _).mpr ⟨inferInstance, hsurj⟩
  exact IsAffine.of_isIso (inv (stdOpen K 0 0).ι)

variable {K : Type u} [Field K]

private lemma moduleFinite_sections_twistingSheaf_projSym_zero (m : ℤ) :
    Module.Finite K Γ(Proj.twistingSheaf (symHom K 0) m, ⊤) := by
  have : IsAffine (projSym K 0) := isAffine_projSym_zero K
  have htop : stdOpen K 0 0 = ⊤ := by
    have h := iSup_stdOpen_eq_top K 0
    simpa [iSup_unique] using h
  have hfin : IsFinite (projSym K 0 ↘ Spec (.of K)) :=
    IsFinite.iff_isProper_and_isAffineHom.mpr ⟨inferInstance, isAffineHom_of_isAffine _⟩
  let f := projSym K 0 ↘ Spec (.of K)
  let eK : K ≃+* Γ(Spec (.of K), ⊤) :=
    (Scheme.ΓSpecIso (.of K)).symm.commRingCatIsoToRingEquiv
  let _ : Algebra K Γ(Spec (.of K), ⊤) := eK.toRingHom.toAlgebra
  let _ : Algebra Γ(Spec (.of K), ⊤) Γ(projSym K 0, ⊤) := f.appTop.hom.toAlgebra
  let _ : Algebra K Γ(projSym K 0, ⊤) :=
    (Scheme.Modules.baseRingToGlobalSections K (projSym K 0)).toAlgebra
  have htower : IsScalarTower K Γ(Spec (.of K), ⊤) Γ(projSym K 0, ⊤) :=
    IsScalarTower.of_algebraMap_eq fun c ↦ by
      change (Scheme.Modules.baseRingToGlobalSections K (projSym K 0)) c = f.appTop (eK c)
      exact Scheme.Modules.baseRingToGlobalSections_apply K (projSym K 0) c
  have hf : Module.Finite Γ(Spec (.of K), ⊤) Γ(projSym K 0, ⊤) :=
    f.finite_app ⊤ (isAffineOpen_top _)
  let eKLin : K ≃ₗ[K] Γ(Spec (.of K), ⊤) :=
    { toEquiv := eK.toEquiv
      map_add' := eK.map_add
      map_smul' := fun c x ↦ by
        change eK (c * x) = algebraMap K Γ(Spec (.of K), ⊤) c * eK x
        exact eK.map_mul c x }
  have he_fin : Module.Finite K Γ(Spec (.of K), ⊤) :=
    Module.Finite.equiv eKLin
  have hK : Module.Finite K Γ(projSym K 0, ⊤) :=
    Module.Finite.trans Γ(Spec (.of K), ⊤) Γ(projSym K 0, ⊤)
  let eSec : Γ(projSym K 0, ⊤) ≃ₗ[Γ(projSym K 0, ⊤)]
      Γ(Proj.twistingSheaf (symHom K 0) m, ⊤) :=
    Proj.twistingSheaf.chartSectionsLinearEquiv m (stdCoord K 0 0) (stdCoord_mem K 0 0)
      ⊤ htop.ge
  let eSecK : Γ(projSym K 0, ⊤) ≃ₗ[K] Γ(Proj.twistingSheaf (symHom K 0) m, ⊤) :=
    { toEquiv := eSec.toEquiv
      map_add' := eSec.map_add
      map_smul' := fun c x ↦ by
        change eSec ((Scheme.Modules.baseRingToGlobalSections K (projSym K 0) c) • x) =
          c • eSec x
        rw [eSec.map_smul]
        exact (Scheme.Modules.base_smul_globalSections K (projSym K 0) _ c (eSec x)).symm }
  exact Module.Finite.equiv eSecK

private lemma twistingSheaf_isCoherent (N : ℕ) (m : ℤ) :
    (Proj.twistingSheaf (symHom K N) m).IsCoherent := by
  have _ : IsLocallyNoetherian (projSym K N) := isLocallyNoetherian_projSym K N
  let E : FiniteLocallyFreeSheaf (projSym K N) :=
    (InvertibleSheaf.toFiniteLocallyFree (projSym K N)).obj
      ⟨Proj.twistingSheaf (symHom K N) m, inferInstance⟩
  have _ : E.obj.IsFinitePresentation := inferInstance
  exact (Scheme.Modules.isCoherent_iff_isFinitePresentation_of_isLocallyNoetherian E.obj).mpr
    inferInstance

private lemma finiteDimensional_cohomology_twistingSheaf_projSym (N : ℕ) (m : ℤ) (q : ℕ) :
    FiniteDimensional K (Cohomology (Proj.twistingSheaf (symHom K N) m) q) := by
  cases N with
  | zero =>
    have : IsAffine (projSym K 0) := isAffine_projSym_zero K
    cases q with
    | zero =>
      have _ := moduleFinite_sections_twistingSheaf_projSym_zero (K := K) m
      exact Module.Finite.equiv
        (Scheme.Modules.cohomologyZeroBaseLinearEquiv K (projSym K 0) _).symm
    | succ q' =>
      have : Subsingleton (Cohomology (Proj.twistingSheaf (symHom K 0) m) (q' + 1)) :=
        Scheme.Modules.subsingleton_cohomology_succ_of_isAffine _ q'
      infer_instance
  | succ n =>
    exact (Pi.basisFun K (Fin (n + 2))).finite_cohomology_twistingSheaf m q

/-- **Coherent finiteness on `projSym K N`** (under standard Lean axioms): every coherent sheaf on
`Proj (Sym_K K^{N+1})` has finite-dimensional cohomology over `K` in every degree `q`. -/
theorem finiteDimensional_cohomology_projSym_of_isCoherent (N : ℕ)
    (F : (projSym K N).Modules) [F.IsCoherent] (q : ℕ) :
    FiniteDimensional K (Cohomology F q) := by
  suffices h : ∀ d : ℕ, ∀ (G : (projSym K N).Modules) [G.IsCoherent],
      FiniteDimensional K (Cohomology G (N + 1 - d)) by
    by_cases hq : q ≤ N + 1
    · have heq : N + 1 - (N + 1 - q) = q := by omega
      rw [← heq]
      exact h (N + 1 - q) F
    · have : Subsingleton (Cohomology F q) :=
        (Pi.basisFun K (Fin (N + 1))).subsingleton_cohomology_proj_of_card_le F q
          (by simp; omega)
      infer_instance
  intro d
  induction d with
  | zero =>
    intro G _
    have : Subsingleton (Cohomology G (N + 1 - 0)) :=
      (Pi.basisFun K (Fin (N + 1))).subsingleton_cohomology_proj_of_card_le G (N + 1 - 0)
        (by simp)
    infer_instance
  | succ d ih =>
    intro G _
    by_cases hd : N + 1 ≤ d
    · have : N + 1 - (d + 1) = N + 1 - d := by omega
      rw [this]
      exact ih G
    · have _ : IsLocallyNoetherian (projSym K N) := isLocallyNoetherian_projSym K N
      obtain ⟨r, m₀, hA⟩ := serre_thmA_projSym G
      obtain ⟨Φ, hΦ⟩ := hA m₀ le_rfl
      let L := Proj.twistingSheaf (symHom K N) (-(m₀ : ℤ))
      let E := finSum L r
      have _ : L.IsCoherent := twistingSheaf_isCoherent N (-(m₀ : ℤ))
      have _ : E.IsCoherent := isCoherent_finSum L r
      have _ : (kernel Φ).IsCoherent := inferInstance
      let SC : ShortComplex (projSym K N).Modules :=
        ShortComplex.mk (kernel.ι Φ) Φ (kernel.condition Φ)
      have hSC : SC.ShortExact :=
        ShortComplex.ShortExact.mk' (SC.exact_of_f_is_kernel (kernelIsKernel Φ)) inferInstance hΦ
      have _ : FiniteDimensional K (Cohomology L (N + 1 - (d + 1))) :=
        finiteDimensional_cohomology_twistingSheaf_projSym (K := K) N (-(m₀ : ℤ)) _
      have _ : FiniteDimensional K (Cohomology E (N + 1 - (d + 1))) :=
        finiteDimensional_cohomology_finSum (K := K) L (N + 1 - (d + 1)) r
      have hstep : N + 1 - (d + 1) + 1 = N + 1 - d := by omega
      have _ : FiniteDimensional K (Cohomology (kernel Φ) (N + 1 - (d + 1) + 1)) := by
        rw [hstep]
        exact ih (kernel Φ)
      exact finiteDimensional_of_exact
        (Scheme.Modules.exact_cohomologyMapBaseLinear_cohomologyδBaseLinear K (projSym K N)
          hSC (N + 1 - (d + 1)))

private lemma subsingleton_cohomology_of_nonempty_iso {X : Scheme.{u}} {M N : X.Modules}
    (he : Nonempty (M ≅ N)) (q : ℕ) (hN : Subsingleton (Cohomology N q)) :
    Subsingleton (Cohomology M q) := by
  obtain ⟨e⟩ := he
  exact (((cohomologyFunctor X q).mapIso e).addCommGroupIsoToAddEquiv.toEquiv).subsingleton_congr
    |>.mpr hN

private lemma subsingleton_cohomology_of_pushforward_iso {X Y : Scheme.{u}} (i : X ⟶ Y)
    [IsClosedImmersion i] (M : X.Modules) (N : Y.Modules)
    (he : Nonempty ((Scheme.Modules.pushforward i).obj M ≅ N)) (q : ℕ)
    (hN : Subsingleton (Cohomology N q)) :
    Subsingleton (Cohomology M q) :=
  (cohomologyPushforwardIso i M q).addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr.mp
    (subsingleton_cohomology_of_nonempty_iso he q hN)

private lemma subsingleton_cohomology_tensor_of_pushforward_invertible {X Y : Scheme.{u}}
    (i : X ⟶ Y) [IsClosedImmersion i] (F L' : X.Modules) (Om : InvertibleSheaf Y)
    (hL : Nonempty (L' ≅ ((InvertibleSheaf.pullback i).obj Om).obj)) (q : ℕ)
    (hsub : Subsingleton (Cohomology ((Scheme.Modules.pushforward i).obj F ⊗ Om.obj) q)) :
    Subsingleton (Cohomology (F ⊗ L') q) := by
  obtain ⟨eL⟩ := hL
  let EOm : FiniteLocallyFreeSheaf Y := (InvertibleSheaf.toFiniteLocallyFree Y).obj Om
  have hpullObj : ((InvertibleSheaf.pullback i).obj Om).obj =
      ((FiniteLocallyFreeSheaf.pullback i).obj EOm).obj :=
    (InvertibleSheaf.pullback_obj_obj i Om).trans
      (FiniteLocallyFreeSheaf.pullback_obj_obj i EOm).symm
  refine subsingleton_cohomology_of_pushforward_iso i (F ⊗ L')
    ((Scheme.Modules.pushforward i).obj F ⊗ Om.obj)
    ⟨(Scheme.Modules.pushforward i).mapIso
        (tensorIso (Iso.refl F) (eL ≪≫ eqToIso hpullObj) ≪≫ β_ F _) ≪≫
      ((FiniteLocallyFreeSheaf.pushforwardTensorLeftIso i EOm).app F).symm ≪≫
      β_ EOm.obj ((Scheme.Modules.pushforward i).obj F)⟩ q hsub

private lemma nonempty_twistTensorIso (N : ℕ) (m n : ℤ) :
    Nonempty (Proj.twistingSheaf (symHom K N) m ⊗ Proj.twistingSheaf (symHom K N) n ≅
      Proj.twistingSheaf (symHom K N) (m + n)) :=
  ⟨twistTensorIso m n⟩

private lemma subsingleton_cohomology_twistingSheaf_projSym_of_neg_lt (N : ℕ) (m : ℤ) (q : ℕ)
    (hm : -(N + 1 : ℤ) < m) (hq : 0 < q) :
    Subsingleton (Cohomology (Proj.twistingSheaf (symHom K N) m) q) := by
  cases N with
  | zero =>
    have : IsAffine (projSym K 0) := isAffine_projSym_zero K
    cases q with
    | zero => omega
    | succ q' => exact Scheme.Modules.subsingleton_cohomology_succ_of_isAffine _ q'
  | succ n =>
    exact (Pi.basisFun K (Fin (n + 2))).subsingleton_cohomology_twistingSheaf_of_neg_card_lt
      (by simp; omega) hq

/-- **Serre vanishing on `projSym K N`** (under standard Lean axioms): for every coherent
`𝒪_P`-module `F`, there
exists `m₀ : ℤ` such that `H^q(P, F ⊗ 𝒪(m)) = 0` for all `m ≥ m₀` and all `q > 0`. -/
theorem serre_vanishing_projSym_of_isCoherent (N : ℕ)
    (F : (projSym K N).Modules) [F.IsCoherent] :
    ∃ m₀ : ℤ, ∀ m : ℤ, m₀ ≤ m → ∀ q : ℕ, 0 < q →
      Subsingleton (Cohomology (F ⊗ Proj.twistingSheaf (symHom K N) m) q) := by
  have hdeg : ∀ d : ℕ, ∀ (G : (projSym K N).Modules) [G.IsCoherent],
      0 < N + 1 - d →
      ∃ m₀ : ℤ, ∀ m : ℤ, m₀ ≤ m →
        Subsingleton (Cohomology (G ⊗ Proj.twistingSheaf (symHom K N) m) (N + 1 - d)) := by
    intro d
    induction d with
    | zero =>
      intro G _ _
      exact ⟨0, fun m _ ↦
        (Pi.basisFun K (Fin (N + 1))).subsingleton_cohomology_proj_of_card_le _ (N + 1 - 0)
          (by simp)⟩
    | succ d ih =>
      intro G _ hpos
      have _ : IsLocallyNoetherian (projSym K N) := isLocallyNoetherian_projSym K N
      obtain ⟨r, k, hA⟩ := serre_thmA_projSym G
      obtain ⟨Φ, hΦ⟩ := hA k le_rfl
      let L := Proj.twistingSheaf (symHom K N) (-(k : ℤ))
      let E := finSum L r
      have _ : L.IsCoherent := twistingSheaf_isCoherent N (-(k : ℤ))
      have _ : E.IsCoherent := isCoherent_finSum L r
      have _ : (kernel Φ).IsCoherent := inferInstance
      let SC : ShortComplex (projSym K N).Modules :=
        ShortComplex.mk (kernel.ι Φ) Φ (kernel.condition Φ)
      have hSC : SC.ShortExact :=
        ShortComplex.ShortExact.mk' (SC.exact_of_f_is_kernel (kernelIsKernel Φ)) inferInstance hΦ
      have hstep : N + 1 - (d + 1) + 1 = N + 1 - d := by omega
      obtain ⟨m₁, hm₁⟩ := ih (kernel Φ) (by omega)
      refine ⟨max m₁ ((k : ℤ) - (N : ℤ)), fun m hm ↦ ?_⟩
      let Lm := Proj.twistingSheaf (symHom K N) m
      let ELm : FiniteLocallyFreeSheaf (projSym K N) :=
        (InvertibleSheaf.toFiniteLocallyFree (projSym K N)).obj ⟨Lm, inferInstance⟩
      have _ : Lm.IsLocallyFree := ELm.property.1
      have _ : Lm.IsFiniteType := inferInstanceAs ELm.obj.IsFiniteType
      have hSCm : (SC.map (tensorRight Lm)).ShortExact :=
        Scheme.Modules.shortExact_map_tensorRight Lm hSC
      have hsub1 : Subsingleton
          (Cohomology (SC.map (tensorRight Lm)).X₁ (N + 1 - (d + 1) + 1)) := by
        change Subsingleton (Cohomology (kernel Φ ⊗ Lm) (N + 1 - (d + 1) + 1))
        rw [hstep]
        exact hm₁ m ((le_max_left _ _).trans hm)
      have hE_iso : Nonempty
          (E ⊗ Lm ≅ finSum (Proj.twistingSheaf (symHom K N) (-(k : ℤ) + m)) r) := by
        obtain ⟨e₁⟩ := nonempty_finSumTensorIso L Lm r
        obtain ⟨e₂⟩ := nonempty_finSumMapIso (nonempty_twistTensorIso (K := K) N (-(k : ℤ)) m) r
        exact ⟨e₁ ≪≫ e₂⟩
      have hsub2 : Subsingleton (Cohomology (SC.map (tensorRight Lm)).X₂ (N + 1 - (d + 1))) := by
        change Subsingleton (Cohomology (E ⊗ Lm) (N + 1 - (d + 1)))
        have _ : Subsingleton
            (Cohomology (Proj.twistingSheaf (symHom K N) (-(k : ℤ) + m)) (N + 1 - (d + 1))) := by
          have hm_gt : -(N + 1 : ℤ) < -(k : ℤ) + m := by
            have := (le_max_right m₁ ((k : ℤ) - (N : ℤ))).trans hm; omega
          exact subsingleton_cohomology_twistingSheaf_projSym_of_neg_lt (K := K)
            N (-(k : ℤ) + m) (N + 1 - (d + 1)) hm_gt hpos
        exact subsingleton_cohomology_of_nonempty_iso hE_iso (N + 1 - (d + 1))
          (subsingleton_cohomology_finSum (K := K) _ (N + 1 - (d + 1)) r)
      exact Scheme.Modules.subsingleton_cohomology_X₃ hSCm
        (N + 1 - (d + 1)) (N + 1 - (d + 1) + 1) rfl hsub2 hsub1
  have hall : ∀ q : Fin N, ∃ mq : ℤ, ∀ m : ℤ, mq ≤ m →
      Subsingleton (Cohomology (F ⊗ Proj.twistingSheaf (symHom K N) m) (q.1 + 1)) := by
    intro q
    have heq : N + 1 - (N - q.1) = q.1 + 1 := by omega
    obtain ⟨mq, hmq⟩ := hdeg (N - q.1) F (by omega)
    exact ⟨mq, fun m hm ↦ heq ▸ hmq m hm⟩
  choose mq hmq using hall
  by_cases hN : N = 0
  · subst hN
    exact ⟨0, fun m _ q hq ↦
      (Pi.basisFun K (Fin 1)).subsingleton_cohomology_proj_of_card_le _ q (by simp; omega)⟩
  · have hne : (Finset.univ : Finset (Fin N)).Nonempty :=
      ⟨⟨0, Nat.pos_of_ne_zero hN⟩, Finset.mem_univ _⟩
    refine ⟨Finset.univ.sup' hne mq, fun m hm q hq ↦ ?_⟩
    by_cases hqN : q ≤ N
    · have hq' : q - 1 < N := by omega
      have hsub := hmq ⟨q - 1, hq'⟩ m
        ((Finset.le_sup' mq (Finset.mem_univ ⟨q - 1, hq'⟩)).trans hm)
      have heq : q - 1 + 1 = q := by omega
      exact heq ▸ hsub
    · exact (Pi.basisFun K (Fin (N + 1))).subsingleton_cohomology_proj_of_card_le _ q
        (by simp; omega)

private lemma exists_closedImmersion_projSym_of_isVeryAmpleOver
    {X : Scheme.{u}} [X.Over (Spec (.of K))] {a : LineBundleClass X}
    (ha : a.IsVeryAmpleOver K) :
    ∃ (n : ℕ) (i : X ⟶ projSym K n), IsClosedImmersion i ∧ i.IsOver (Spec (.of K)) ∧
      a = LineBundleClass.pullback i
        (LineBundleClass.mk ⟨Proj.twistingSheaf (symHom K n) 1, inferInstance⟩) := by
  obtain ⟨M, _, _, _, f, hfClosed, hfOver, hmkL⟩ := LineBundleClass.isVeryAmpleOver_iff K |>.mp ha
  obtain ⟨n, g₀, hg₀⟩ := Module.Finite.exists_fin' K M
  let π : (Fin (n + 1) → K) →ₗ[K] (Fin n → K) := LinearMap.funLeft K K Fin.succ
  have hπ : Function.Surjective π :=
    fun w ↦ ⟨Fin.cases (0 : K) w, funext fun j ↦ by simp [π]⟩
  let g : (Fin (n + 1) → K) →ₗ[K] M := g₀.comp π
  have hg : Function.Surjective g := hg₀.comp hπ
  let φ := _root_.SymmetricAlgebra.gradedMap K g
  have hφ_surj : Function.Surjective φ := fun x ↦ by
    obtain ⟨y, rfl⟩ := _root_.SymmetricAlgebra.map_surjective K g hg x
    exact ⟨y, _root_.SymmetricAlgebra.gradedMap_apply K g y⟩
  have hφ_irrel := HomogeneousIdeal.irrelevant_le_map_of_surjective φ hφ_surj
  let j : Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule K M) ⟶ projSym K n :=
    Proj.map φ hφ_irrel
  have _ : IsClosedImmersion j := Proj.isClosedImmersion_map φ hφ_irrel hφ_surj
  have _ : j.IsOver (Spec (.of K)) := ⟨by
    rw [TauCeti.SymmetricAlgebra.over_eq_projToSpec, TauCeti.SymmetricAlgebra.over_eq_projToSpec,
      TauCeti.SymmetricAlgebra.projToSpec_def, TauCeti.SymmetricAlgebra.projToSpec_def,
      ← Proj.toSpecCoeff_def, ← Proj.toSpecCoeff_def]
    refine Proj.map_toSpecCoeff _ φ hφ_irrel fun r ↦ Subtype.ext ?_
    change φ (algebraMap K _ r) = algebraMap K _ r
    rw [_root_.SymmetricAlgebra.gradedMap_apply, AlgHom.commutes]⟩
  have hpj : LineBundleClass.pullback j
      (LineBundleClass.mk ⟨Proj.twistingSheaf (symHom K n) 1, inferInstance⟩) =
      LineBundleClass.mk ⟨Proj.twistingSheaf
        (TauCeti.SymmetricAlgebra.homogeneousSubmodule K M) 1, inferInstance⟩ := by
    rw [LineBundleClass.pullback_mk, LineBundleClass.mk_eq_mk_iff]
    exact ⟨Proj.pullbackTwistingSheafIso φ hφ_irrel
      (_root_.SymmetricAlgebra.ι K (Fin (n + 1) → K))
      (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule K (Fin (n + 1) → K))
      (TauCeti.SymmetricAlgebra.iSup_basicOpen_ι_eq_top K (Fin (n + 1) → K) id (by simp)) 1⟩
  refine ⟨n, f ≫ j, inferInstance, inferInstance, ?_⟩
  rw [hmkL, ← hpj, LineBundleClass.pullback_comp]

/-- Every projective `K`-scheme admits a closed immersion over `Spec K` into `projSym K N`. -/
theorem exists_closedImmersion_projSym {X : Scheme.{u}} [X.Over (Spec (.of K))]
    [hX : X.IsProjectiveOver K] :
    ∃ (N : ℕ) (f : X ⟶ projSym K N), IsClosedImmersion f ∧ f.IsOver (Spec (.of K)) := by
  obtain ⟨a, ha⟩ := (Scheme.isProjectiveOver_iff_exists_isVeryAmpleOver K (X := X)).mp hX
  obtain ⟨n, i, hiClosed, hiOver, -⟩ := exists_closedImmersion_projSym_of_isVeryAmpleOver ha
  exact ⟨n, i, hiClosed, hiOver⟩

/-- **Coherent finiteness on arbitrary projective `K`-schemes** (under standard Lean axioms):
every coherent sheaf
`F` on a projective `K`-scheme `X` has finite-dimensional cohomology `H^q(X, F)` over `K`. -/
theorem finiteDimensional_cohomology_of_isProjectiveOver {X : Scheme.{u}} [X.Over (Spec (.of K))]
    [X.IsProjectiveOver K] (F : X.Modules) [F.IsCoherent] (q : ℕ) :
    FiniteDimensional K (Cohomology F q) := by
  obtain ⟨N, f, hfClosed, hfOver⟩ := exists_closedImmersion_projSym (K := K) (X := X)
  have _ : IsLocallyNoetherian (projSym K N) := isLocallyNoetherian_projSym K N
  have _ : ((Scheme.Modules.pushforward f).obj F).IsCoherent := inferInstance
  have _ : FiniteDimensional K (Cohomology ((Scheme.Modules.pushforward f).obj F) q) :=
    finiteDimensional_cohomology_projSym_of_isCoherent N ((Scheme.Modules.pushforward f).obj F) q
  exact Module.Finite.equiv (f.cohomologyPushforwardBaseLinearEquiv K F q)

private lemma mk_twistingSheaf_projSym_eq_zpow (N : ℕ) (m : ℤ) :
    LineBundleClass.mk
        (⟨Proj.twistingSheaf (symHom K N) m, inferInstance⟩ : InvertibleSheaf (projSym K N)) =
      (LineBundleClass.mk (⟨Proj.twistingSheaf (symHom K N) 1, inferInstance⟩ :
        InvertibleSheaf (projSym K N))) ^ m := by
  have hcov : (⨆ i : ULift.{u} (Fin (N + 1)),
      Proj.basicOpen (symHom K N) (stdCoord K N i.down)) = ⊤ :=
    eq_top_iff.mpr <| (iSup_stdOpen_eq_top K N).ge.trans <|
      iSup_le fun i ↦ le_iSup
        (fun j : ULift.{u} (Fin (N + 1)) ↦ Proj.basicOpen (symHom K N) (stdCoord K N j.down))
        (ULift.up i)
  exact Proj.lineBundleClass_twistingSheaf_eq_zpow
    (fun i : ULift.{u} (Fin (N + 1)) ↦ stdCoord K N i.down)
    (fun i ↦ stdCoord_mem K N i.down) hcov m

/-- **Serre vanishing for any very ample invertible sheaf over `K`** (under standard Lean axioms):
for every coherent
`𝒪_X`-module `F` and every very ample `L` over `Spec K`, `H^q(X, F ⊗ L^{⊗ m}) = 0` for all
sufficiently large `m : ℤ` and all `q > 0`. -/
theorem serre_vanishing_of_isVeryAmpleOver {X : Scheme.{u}} [X.Over (Spec (.of K))]
    (L : InvertibleSheaf X) (hL : L.IsVeryAmpleOver K) (F : X.Modules) [F.IsCoherent] :
    ∃ m₀ : ℤ, ∀ m : ℤ, m₀ ≤ m → ∀ q : ℕ, 0 < q →
      Subsingleton (Cohomology (F ⊗ (L.zpow m).obj) q) := by
  obtain ⟨n, i, _, -, hpull1⟩ :=
    exists_closedImmersion_projSym_of_isVeryAmpleOver
      ((InvertibleSheaf.isVeryAmpleOver_iff K).mp hL)
  have _ : IsLocallyNoetherian (projSym K n) := isLocallyNoetherian_projSym K n
  have _ : ((Scheme.Modules.pushforward i).obj F).IsCoherent := inferInstance
  obtain ⟨m₀, hm₀⟩ :=
    serre_vanishing_projSym_of_isCoherent n ((Scheme.Modules.pushforward i).obj F)
  refine ⟨m₀, fun m hm q hq ↦ ?_⟩
  let Om : InvertibleSheaf (projSym K n) := ⟨Proj.twistingSheaf (symHom K n) m, inferInstance⟩
  have hmk_m : LineBundleClass.mk (L.zpow m) =
      LineBundleClass.mk ((InvertibleSheaf.pullback i).obj Om) := by
    rw [InvertibleSheaf.mk_zpow, hpull1, ← LineBundleClass.pullback_zpow,
      ← mk_twistingSheaf_projSym_eq_zpow, LineBundleClass.pullback_mk]
  exact subsingleton_cohomology_tensor_of_pushforward_invertible i F (L.zpow m).obj Om
    (LineBundleClass.mk_eq_mk_iff.mp hmk_m) q (hm₀ m hm q hq)

end ProjectiveCohomologyFiniteness

end AlgebraicGeometry.K3Projective
